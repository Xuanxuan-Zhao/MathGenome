import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ElementaryBlockFactorization
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.RelativeWhitehead

/-! The relative Whitehead lemma for stable general linear groups. -/

noncomputable section

universe u v

namespace KTheoryFoundations.RelativeWhitehead

open ElementaryBlockFactorization
open Specs.ElementaryBlockFactorization (blockPositions)

variable {R : Type u} {S : Type v} [Ring R] [Ring S] {n m : ℕ}

/-- The kernel of entrywise reduction in the stable general linear group. -/
abbrev congruenceSubgroup := @Specs.RelativeWhitehead.congruenceSubgroup

/-- The normal closure of the ideal transvections in the stable elementary group. -/
abbrev relativeElementaryInElementary := @Specs.RelativeWhitehead.relativeElementaryInElementary

/-- The relative elementary subgroup of the stable general linear group. -/
abbrev relativeElementarySubgroup := @Specs.RelativeWhitehead.relativeElementarySubgroup

/-- The relative K₁ quotient. -/
abbrev relativeKOne (I : TwoSidedIdeal R) : Type u :=
  (congruenceSubgroup I) ⧸ ((relativeElementarySubgroup I).subgroupOf (congruenceSubgroup I))

variable (I : TwoSidedIdeal R)

instance relativeElementaryInElementary_normal : (relativeElementaryInElementary I).Normal :=
  Subgroup.normalClosure_normal

theorem relativeElementary_le_elementary :
    relativeElementarySubgroup I ≤ ElementarySubgroup R := by
  rintro _ ⟨e, _, rfl⟩
  exact e.property

private theorem mk_eq_zero_iff {a : R} : I.ringCon.mk' a = 0 ↔ a ∈ I := by
  rw [← TwoSidedIdeal.mem_ker, TwoSidedIdeal.ker_ringCon_mk']

private theorem finiteTransvection_zero {i j : Fin n} (hij : i ≠ j) :
    finiteTransvection i j hij (0 : R) = 1 := by
  apply Units.ext
  simp [finiteTransvection_val]

private theorem transvection_zero (g : ElementaryGenerator R) (hg : g.coeff = 0) :
    transvection g = 1 := by
  let k := max g.row g.col + 1
  have hi : g.row < k := Nat.lt_succ_of_le (le_max_left _ _)
  have hj : g.col < k := Nat.lt_succ_of_le (le_max_right _ _)
  rw [transvection_eq_ofFinite g hi hj, hg, finiteTransvection_zero, map_one]

theorem relativeElementary_le_congruence :
    relativeElementarySubgroup I ≤ congruenceSubgroup I := by
  let reduction := (StableGL.map I.ringCon.mk').comp (ElementarySubgroup R).subtype
  have hker : relativeElementaryInElementary I ≤ reduction.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨g, hg, rfl⟩
    change StableGL.map I.ringCon.mk' (transvection g) = 1
    rw [StableGL.map_transvection]
    exact transvection_zero _ ((mk_eq_zero_iff I).2 hg)
  rintro _ ⟨e, he, rfl⟩
  exact hker he

private theorem ofFinite_transvection_mem_relative (i j : Fin n) (hij : i ≠ j)
    (a : R) (ha : a ∈ I) :
    StableGL.ofFinite n (finiteTransvection i j hij a) ∈ relativeElementarySubgroup I := by
  let g : ElementaryGenerator R := ⟨i, j, fun e => hij (Fin.ext e), a⟩
  refine ⟨elementary g, Subgroup.subset_normalClosure ⟨g, ha, rfl⟩, ?_⟩
  exact transvection_eq_ofFinite g i.isLt j.isLt

private theorem ofFinite_upperBlock_mem_relative (X : Matrix (Fin n) (Fin n) R)
    (hX : ∀ i j, X i j ∈ I) :
    StableGL.ofFinite (n + n) (upperBlock X) ∈ relativeElementarySubgroup I := by
  change upperBlock X ∈ (relativeElementarySubgroup I).comap (StableGL.ofFinite (n + n))
  rw [upperBlock_factorization]
  apply list_prod_mem
  rintro _ h
  obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.mp h
  exact ofFinite_transvection_mem_relative I _ _ _ _ (hX i j)

private theorem ofFinite_lowerBlock_mem_relative (X : Matrix (Fin n) (Fin n) R)
    (hX : ∀ i j, X i j ∈ I) :
    StableGL.ofFinite (n + n) (lowerBlock X) ∈ relativeElementarySubgroup I := by
  change lowerBlock X ∈ (relativeElementarySubgroup I).comap (StableGL.ofFinite (n + n))
  rw [lowerBlock_factorization]
  apply list_prod_mem
  rintro _ h
  obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.mp h
  exact ofFinite_transvection_mem_relative I _ _ _ _ (hX i j)

private theorem coe_mem_relative_iff {e : Elementary R} :
    (e : StableGL R) ∈ relativeElementarySubgroup I ↔ e ∈ relativeElementaryInElementary I := by
  constructor
  · rintro ⟨f, hf, he⟩
    exact (Subtype.ext he : f = e) ▸ hf
  · intro he
    exact ⟨e, he, rfl⟩

private theorem ofFinite_mem_congruence_iff (g : FiniteGL R n) :
    StableGL.ofFinite n g ∈ congruenceSubgroup I ↔ FiniteGL.map I.ringCon.mk' n g = 1 := by
  change StableGL.map I.ringCon.mk' (StableGL.ofFinite n g) = 1 ↔ _
  rw [StableGL.map_ofFinite, ← (StableGL.ofFinite (R := I.ringCon.Quotient) n).map_one,
    (StableGL.ofFinite_injective n).eq_iff]

private theorem entries_sub_one_mem (g : FiniteGL R n)
    (hg : FiniteGL.map I.ringCon.mk' n g = 1) (i j : Fin n) :
    (g.val - 1) i j ∈ I := by
  apply (mk_eq_zero_iff I).1
  have hentry := congrArg (fun A : FiniteGL I.ringCon.Quotient n => A.val i j) hg
  rw [FiniteGL.map_apply] at hentry
  change I.ringCon.mk' (g.val i j - (1 : Matrix (Fin n) (Fin n) R) i j) = 0
  rw [map_sub, hentry]
  simp [Matrix.one_apply]

/-- The block sum of a congruence matrix and its inverse is relatively elementary. -/
theorem blockDiagonal_inv_mem_relative (I : TwoSidedIdeal R) {n : ℕ} (g : FiniteGL R n)
    (hg : StableGL.ofFinite n g ∈ congruenceSubgroup I) :
    StableGL.ofFinite (n + n) (blockDiagonal g g⁻¹) ∈ relativeElementarySubgroup I := by
  let lift : FiniteElementary R (n + n) →* Elementary R :=
    ((StableGL.ofFinite (n + n)).comp (FiniteElementarySubgroup R (n + n)).subtype).codRestrict
      (ElementarySubgroup R) (fun e => mem_elementarySubgroup.mpr ⟨n + n, e.val, e.property, rfl⟩)
  let q := (QuotientGroup.mk' (relativeElementaryInElementary I)).comp lift
  have kills (e : FiniteElementary R (n + n))
      (he : StableGL.ofFinite (n + n) e.val ∈ relativeElementarySubgroup I) : q e = 1 :=
    (QuotientGroup.eq_one_iff (lift e)).2 ((coe_mem_relative_iff I).1 he)
  have hg' := (ofFinite_mem_congruence_iff I g).1 hg
  have hginv : FiniteGL.map I.ringCon.mk' n g⁻¹ = 1 := by rw [map_inv, hg', inv_one]
  have hUpper :
      q ⟨upperBlock g.val, upperBlock_mem _⟩ = q ⟨upperBlock 1, upperBlock_mem _⟩ := by
    have he : (⟨upperBlock g.val, upperBlock_mem _⟩ : FiniteElementary R (n + n)) =
        ⟨upperBlock (g.val - 1), upperBlock_mem _⟩ * ⟨upperBlock 1, upperBlock_mem _⟩ := by
      apply Subtype.ext
      change upperBlock g.val = upperBlock (g.val - 1) * upperBlock 1
      rw [← upperBlock_add, sub_add_cancel]
    rw [he, map_mul, kills _ (ofFinite_upperBlock_mem_relative I _ (entries_sub_one_mem I g hg')),
      one_mul]
  have hLower :
      q ⟨lowerBlock (-g.inv), lowerBlock_mem _⟩ = q ⟨lowerBlock (-1), lowerBlock_mem _⟩ := by
    have he : (⟨lowerBlock (-g.inv), lowerBlock_mem _⟩ : FiniteElementary R (n + n)) =
        ⟨lowerBlock (-(g.inv - 1)), lowerBlock_mem _⟩ * ⟨lowerBlock (-1), lowerBlock_mem _⟩ := by
      apply Subtype.ext
      change lowerBlock (-g.inv) = lowerBlock (-(g.inv - 1)) * lowerBlock (-1)
      rw [← lowerBlock_add, ← neg_add, sub_add_cancel]
    have hm : ∀ i j, (-(g.inv - 1)) i j ∈ I :=
      fun i j => I.neg_mem (entries_sub_one_mem I g⁻¹ hginv i j)
    rw [he, map_mul, kills _ (ofFinite_lowerBlock_mem_relative I _ hm), one_mul]
  let wg : FiniteElementary R (n + n) := ⟨whiteheadBlock g, whiteheadBlock_mem g⟩
  let w1 : FiniteElementary R (n + n) := ⟨whiteheadBlock 1, whiteheadBlock_mem 1⟩
  have hw : q wg = q w1 := by
    change q (⟨upperBlock g.val, upperBlock_mem _⟩ *
        ⟨lowerBlock (-g.inv), lowerBlock_mem _⟩ * ⟨upperBlock g.val, upperBlock_mem _⟩) =
      q (⟨upperBlock 1, upperBlock_mem _⟩ *
        ⟨lowerBlock (-1), lowerBlock_mem _⟩ * ⟨upperBlock 1, upperBlock_mem _⟩)
    simp only [map_mul, hUpper, hLower]
  have hq : q (wg * w1⁻¹) = 1 := by rw [map_mul, map_inv, hw, mul_inv_cancel]
  have hmem := (coe_mem_relative_iff I).2 ((QuotientGroup.eq_one_iff (lift (wg * w1⁻¹))).1 hq)
  change StableGL.ofFinite (n + n) (whiteheadBlock g * (whiteheadBlock 1)⁻¹) ∈
    relativeElementarySubgroup I at hmem
  rwa [whiteheadBlock_mul_inv_one] at hmem

private theorem blockDiagonal_mul (g g' : FiniteGL R n) (h h' : FiniteGL R m) :
    blockDiagonal g h * blockDiagonal g' h' = blockDiagonal (g * g') (h * h') := by
  apply Units.ext
  let e := Matrix.reindexRingEquiv R (finSumFinEquiv (m := n) (n := m))
  change e (Matrix.fromBlocks g.val 0 0 h.val) * e (Matrix.fromBlocks g'.val 0 0 h'.val) =
    e (Matrix.fromBlocks (g.val * g'.val) 0 0 (h.val * h'.val))
  rw [← e.map_mul]
  simp [Matrix.fromBlocks_multiply]

private theorem blockDiagonal_first (g : FiniteGL R n) :
    blockDiagonal g (1 : FiniteGL R m) = blockGL (Nat.le_add_right n m) g := by
  apply Units.ext
  ext i j
  change (Matrix.fromBlocks g.val 0 0 (1 : Matrix (Fin m) (Fin m) R))
    (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = _
  rw [blockGL_apply]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp [Matrix.one_apply]

private theorem blockDiagonal_one :
    blockDiagonal (1 : FiniteGL R n) (1 : FiniteGL R m) = 1 := by
  rw [blockDiagonal_first, map_one]

private theorem blockDiagonal_map (f : R →+* S) (g : FiniteGL R n) (h : FiniteGL R m) :
    FiniteGL.map f (n + m) (blockDiagonal g h) =
      blockDiagonal (FiniteGL.map f n g) (FiniteGL.map f m h) := by
  apply Units.ext
  ext i j
  rw [FiniteGL.map_apply]
  change f (Matrix.fromBlocks g.val 0 0 h.val (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) =
    Matrix.fromBlocks (FiniteGL.map f n g).val 0 0 (FiniteGL.map f m h).val
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;>
    simp [FiniteGL.map_apply]

private theorem exists_common_stage (g h : StableGL R) :
    ∃ (k : ℕ) (A B : FiniteGL R k), StableGL.ofFinite k A = g ∧ StableGL.ofFinite k B = h := by
  obtain ⟨n, A, rfl⟩ := StableGL.exists_ofFinite g
  obtain ⟨m, B, rfl⟩ := StableGL.exists_ofFinite h
  exact ⟨max n m, blockGL (le_max_left n m) A, blockGL (le_max_right n m) B,
    StableGL.ofFinite_blockGL _ _, StableGL.ofFinite_blockGL _ _⟩

/-- The relative elementary subgroup is normal in the stable congruence subgroup. -/
instance relativeElementary_normal :
    ((relativeElementarySubgroup I).subgroupOf (congruenceSubgroup I)).Normal := by
  apply (Subgroup.normal_subgroupOf_iff (relativeElementary_le_congruence I)).2
  intro h g hh hg
  obtain ⟨k, A, B, rfl, rfl⟩ := exists_common_stage g h
  let s := StableGL.ofFinite (R := R) (k + k)
  have hA : s (blockDiagonal A A⁻¹) ∈ relativeElementarySubgroup I :=
    blockDiagonal_inv_mem_relative I A hg
  have hB : s (blockDiagonal B (1 : FiniteGL R k)) ∈ relativeElementarySubgroup I := by
    simpa only [s, blockDiagonal_first, StableGL.ofFinite_blockGL] using hh
  have hconj : blockDiagonal A A⁻¹ * blockDiagonal B (1 : FiniteGL R k) *
      (blockDiagonal A A⁻¹)⁻¹ = blockDiagonal (A * B * A⁻¹) (1 : FiniteGL R k) := by
    rw [mul_inv_eq_iff_eq_mul, blockDiagonal_mul, blockDiagonal_mul]
    simp
  have hc := (relativeElementarySubgroup I).mul_mem
    ((relativeElementarySubgroup I).mul_mem hA hB) ((relativeElementarySubgroup I).inv_mem hA)
  rw [← map_inv, ← map_mul, ← map_mul, hconj] at hc
  rw [show s (blockDiagonal (A * B * A⁻¹) (1 : FiniteGL R k)) =
    StableGL.ofFinite k (A * B * A⁻¹) by
      simp only [s, blockDiagonal_first, StableGL.ofFinite_blockGL]] at hc
  simpa only [map_mul, map_inv] using hc

/-- The two orders of multiplication give the same class in the relative quotient. -/
theorem relativeKOne_abelian (g h : congruenceSubgroup I) :
    (QuotientGroup.mk (g * h) : relativeKOne I) = QuotientGroup.mk (h * g) := by
  obtain ⟨k, A, B, hA, hB⟩ := exists_common_stage g.val h.val
  let s := StableGL.ofFinite (R := R) (k + k)
  have hAg : s (blockDiagonal A (1 : FiniteGL R k)) = g.val := by
    simpa only [s, blockDiagonal_first, StableGL.ofFinite_blockGL] using hA
  have hBh : s (blockDiagonal B (1 : FiniteGL R k)) = h.val := by
    simpa only [s, blockDiagonal_first, StableGL.ofFinite_blockGL] using hB
  have hBmem : StableGL.ofFinite k B ∈ congruenceSubgroup I := hB ▸ h.property
  have hBred := (ofFinite_mem_congruence_iff I B).1 hBmem
  let other : congruenceSubgroup I :=
    ⟨s (blockDiagonal (1 : FiniteGL R k) B), (ofFinite_mem_congruence_iff I _).2 (by
      rw [blockDiagonal_map, map_one, hBred, blockDiagonal_one])⟩
  have hd := blockDiagonal_inv_mem_relative I B hBmem
  let d : congruenceSubgroup I := ⟨s (blockDiagonal B B⁻¹), relativeElementary_le_congruence I hd⟩
  let q := QuotientGroup.mk' ((relativeElementarySubgroup I).subgroupOf (congruenceSubgroup I))
  have hq_d : q d = 1 := (QuotientGroup.eq_one_iff d).2 hd
  have hmove : d * other = h := by
    apply Subtype.ext
    change s (blockDiagonal B B⁻¹) * s (blockDiagonal 1 B) = h.val
    rw [← map_mul, blockDiagonal_mul, mul_one, inv_mul_cancel, hBh]
  have hq_other : q other = q h := by rw [← hmove, map_mul, hq_d, one_mul]
  have hcomm : g * other = other * g := by
    apply Subtype.ext
    change g.val * s (blockDiagonal 1 B) = s (blockDiagonal 1 B) * g.val
    rw [← hAg, ← map_mul, ← map_mul, blockDiagonal_mul, blockDiagonal_mul]
    simp
  change q (g * h) = q (h * g)
  rw [map_mul, map_mul, ← hq_other, ← map_mul, ← map_mul, hcomm]

instance (I : TwoSidedIdeal R) : CommGroup (relativeKOne I) where
  mul_comm a b := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective b
    exact relativeKOne_abelian I g h

end KTheoryFoundations.RelativeWhitehead
