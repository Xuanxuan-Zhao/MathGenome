import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.NormalSublattice
import Mathlib.LinearAlgebra.Basis.SMul
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
import Mathlib.GroupTheory.OrderOfElement

open scoped BigOperators

namespace LocalUniformity.NormalSublattice

open NormalSublatticeSpec

universe u v

private theorem dvd_choose_factorial_mul (k M j : ℕ) (hj : 0 < j) (hjk : j ≤ k) :
    M ∣ (k.factorial * M).choose j := by
  have h := Nat.dvd_factorial hj hjk
  obtain ⟨a, ha⟩ := h
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  subst j
  by_cases hM : M = 0
  · simp [hM]
  have hP : 0 < k.factorial * M := Nat.mul_pos (Nat.factorial_pos _) (Nat.pos_of_ne_zero hM)
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
  have he := Nat.add_one_mul_choose_eq l r
  change k.factorial * M = l + 1 at hl
  rw [← hl] at he
  conv_lhs at he => rw [ha]
  have he' : (r + 1) * ((a * M) * l.choose r) =
      (r + 1) * ((k.factorial * M).choose (r + 1)) := by
    calc
      _ = ((r + 1) * a * M) * l.choose r := by ac_rfl
      _ = _ := by
        conv_rhs => rw [Nat.mul_comm]
        rw [← he]
  have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r) he'
  exact ⟨a * l.choose r, by rw [← hcancel]; ac_rfl⟩

private theorem dvd_choose_shift (k M j : ℕ) (hj : j ≤ k) (n : ℤ) :
    (M : ℤ) ∣ Ring.choose (n + ((k.factorial * M : ℕ) : ℤ)) j - Ring.choose n j := by
  let P := k.factorial * M
  change (M : ℤ) ∣ Ring.choose (n + (P : ℤ)) j - Ring.choose n j
  rw [add_comm n, Ring.add_choose_eq j (Commute.all _ _)]
  have hsplit : (0, j) ∈ Finset.antidiagonal j := by simp
  rw [← Finset.add_sum_erase _ _ hsplit, Ring.choose_zero_right, one_mul, add_comm, add_sub_cancel_right]
  apply Finset.dvd_sum
  intro i hi
  have hmem := Finset.mem_erase.mp hi
  have hii : i.1 + i.2 = j := Finset.mem_antidiagonal.mp hmem.2
  have hpos : 0 < i.1 := by
    by_contra! h
    have hz : i.1 = 0 := by omega
    exact hmem.1 (Prod.ext hz (by omega))
  rw [Ring.choose_natCast]
  exact dvd_mul_of_dvd_left
    (Int.natCast_dvd_natCast.mpr (dvd_choose_factorial_mul k M i.1 hpos (by omega))) _

private theorem zpow_choose_shift {G : Type*} [Group G] (x : G) (k j : ℕ)
    (hj : j ≤ k) (n : ℤ) :
    x ^ Ring.choose (n + ((k.factorial * Nat.card G : ℕ) : ℤ)) j =
      x ^ Ring.choose n j := by
  obtain ⟨a, ha⟩ := dvd_choose_shift k (Nat.card G) j hj n
  have hpow : x ^ (Nat.card G : ℤ) = 1 := by
    rw [zpow_natCast, pow_card_eq_one']
  have he : Ring.choose (n + ((k.factorial * Nat.card G : ℕ) : ℤ)) j =
      Ring.choose n j + (Nat.card G : ℤ) * a := by omega
  rw [he, zpow_add, zpow_mul, hpow, one_zpow, mul_one]

theorem commonPeriod : commonPeriodStatement.{u,v} := by
  intro N k F L U _ hnormal hfinite g hg
  let : (L.subgroupOf U).Normal := hnormal
  let Q := U ⧸ L.subgroupOf U
  let π : U →* Q := QuotientGroup.mk' _
  obtain ⟨c, hc, _⟩ := Word.taylor N k F 1 zero_lt_one g hg.1
  have hcoeff : ∀ j, c.coefficient j ∈ U := (Word.grid N k F 1 zero_lt_one U c).mp (hc ▸ hg)
  let a : Fin (k + 1) → U := fun j => ⟨c.coefficient j, hcoeff j⟩
  let w : ℤ → U := fun n => (List.ofFn fun j : Fin (k + 1) => a j ^ Ring.choose n j.val).prod
  have hw (n : ℤ) : (w n : N.G) = g n := by
    rw [← hc]
    change U.subtype (w n) = _
    simp only [w, map_list_prod, List.map_ofFn, a]
    unfold WordSpec.taylorWord
    simp only [div_one]
    congr 2
    funext j
    change c.coefficient j ^ Ring.choose n j.val = _
    have he : ((Ring.choose n j.val : ℤ) : ℝ) = Ring.choose (n : ℝ) j.val :=
      Ring.map_choose (Int.castRingHom ℝ) n j.val
    rw [← he]
    exact (Bch.integerPower N (c.coefficient j) _).symm
  have hwπ (n : ℤ) : π (w (n + ((k.factorial * (L.subgroupOf U).index : ℕ) : ℤ))) = π (w n) := by
    simp only [w, map_list_prod, List.map_ofFn]
    congr 2
    funext j
    change π (a j ^ _) = π (a j ^ _)
    rw [map_zpow, map_zpow]
    exact zpow_choose_shift (π (a j)) k j.val (by omega) n
  intro n
  change QuotientGroup.mk (s := L) (g ((n + _) : ℤ)) = QuotientGroup.mk (s := L) (g n)
  rw [← hw, ← hw]
  have hmem := (QuotientGroup.eq (s := L.subgroupOf U)).mp (hwπ n)
  exact QuotientGroup.eq.mpr hmem


open GridsSpec

/-- Reducing the ordinary logarithmic coefficients determines the entire
integer-sampled table whenever reduction of point coordinates determines
the coset. The representative of each coefficient residue is arbitrary. -/
theorem decodeCoefficientTables {N : NilpotentLieGroup.{u,v}} {d k m : ℕ}
    {F : FilteredLieGroup N k} (E : Module.Basis (Fin d) ℝ N.Algebra) (L : Subgroup N.G)
    (hreduce : ∀ x y : Fin d → ℤ, (∀ i, (x i : ZMod m) = (y i : ZMod m)) →
      QuotientGroup.mk (s := L) (expCoords E fun i => (x i : ℝ)) =
      QuotientGroup.mk (s := L) (expCoords E fun i => (y i : ℝ))) :
    ∃ decode : (Fin (k + 1) → Fin d → ZMod m) → (ℤ → N.G ⧸ L),
      ∀ (p : F.AdaptedPolynomial) (z : Fin (k + 1) → Fin d → ℤ),
        (∀ j i, E.repr (p.coefficient j) i = (z j i : ℝ)) →
        decode (fun j i => (z j i : ZMod m)) =
          (fun n : ℤ => QuotientGroup.mk (s := L) (p.eval n)) := by
  let representative (r : Fin (k + 1) → Fin d → ZMod m) (n : ℤ) (i : Fin d) : ℤ :=
    ∑ j : Fin (k + 1), n ^ j.val * ZMod.cast (r j i)
  refine ⟨fun r n => QuotientGroup.mk (s := L)
    (expCoords E fun i => (representative r n i : ℝ)), ?_⟩
  intro p z hz
  funext n
  let value (i : Fin d) : ℤ := ∑ j : Fin (k + 1), n ^ j.val * z j i
  have heval : expCoords E (fun i => (value i : ℝ)) = p.eval n := by
    unfold expCoords FilteredLieGroup.AdaptedPolynomial.eval
    congr 1
    apply E.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext i
    simp [value, hz, Module.Basis.equivFun_apply]
  rw [← heval]
  apply hreduce
  intro i
  simp [representative, value]


/-- The residue decoder bounds the cardinality of any family of decoded tables. -/
theorem coefficientTableCard {d k m : ℕ} {T : Type*} (hm : 0 < m)
    (decode : (Fin (k + 1) → Fin d → ZMod m) → T) {tables : Set T}
    (h : tables ⊆ Set.range decode) :
    tables.Finite ∧ tables.ncard ≤ m ^ (d * (k + 1)) := by
  let : NeZero m := ⟨hm.ne'⟩
  have hr := Set.finite_range decode
  refine ⟨hr.subset h, (Set.ncard_le_ncard h hr).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le (f := decode) (s := Set.univ)).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  simp [← pow_mul]

open scoped LocalUniformity.BchPolynomialSpec
open LieAlgebrasAndRepresentations LieAlgebrasAndRepresentations.NilpotentBCH
open private nonlinearBch nonlinearBch_eq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart

private def dilate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : Submodule ℤ V) (r : ℝ) : Submodule ℤ V :=
  A.map ((r • (LinearMap.id : V →ₗ[ℝ] V)).restrictScalars ℤ)

private theorem mem_dilate {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : Submodule ℤ V} {r : ℝ} {x : V} :
    x ∈ dilate A r ↔ ∃ y ∈ A, r • y = x := Iff.rfl

private theorem dilate_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : Submodule ℤ V) : dilate A 1 = A := by
  ext x
  simp [mem_dilate]

private theorem smul_mem_dilate {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : Submodule ℤ V} {r t : ℝ} {x : V} (hx : x ∈ dilate A t) :
    r • x ∈ dilate A (r * t) := by
  obtain ⟨y, hy, rfl⟩ := mem_dilate.mp hx
  exact mem_dilate.mpr ⟨y, hy, mul_smul _ _ _⟩

private theorem dilate_le_of_int {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : Submodule ℤ V} {r t : ℝ} (z : ℤ) (h : r = t * (z : ℝ)) :
    dilate A r ≤ dilate A t := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_dilate.mp hx
  exact mem_dilate.mpr ⟨z • y, A.smul_mem z hy, by rw [h, mul_smul, Int.cast_smul_eq_zsmul]⟩

private theorem lie_mem_dilate {V : Type*} [LieRing V] [LieAlgebra ℝ V]
    {A : Submodule ℤ V} {r t D : ℝ} {x y : V}
    (h : ∀ a ∈ A, ∀ b ∈ A, ⁅a, b⁆ ∈ dilate A D)
    (hx : x ∈ dilate A r) (hy : y ∈ dilate A t) :
    ⁅x, y⁆ ∈ dilate A (r * t * D) := by
  obtain ⟨a, ha, rfl⟩ := mem_dilate.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_dilate.mp hy
  rw [smul_lie, lie_smul, ← mul_smul]
  exact smul_mem_dilate (h a ha b hb)

private theorem lie_sub_mem_dilate {V : Type*} [LieRing V] [LieAlgebra ℝ V]
    {A : Submodule ℤ V} {r m D : ℝ} {x y x' y' : V}
    (h : ∀ a ∈ A, ∀ b ∈ A, ⁅a, b⁆ ∈ dilate A D)
    (hx : x - x' ∈ dilate A (m * r)) (hy : y - y' ∈ dilate A (m * r))
    (hx' : x' ∈ dilate A r) (hy₀ : y ∈ dilate A r) :
    ⁅x, y⁆ - ⁅x', y'⁆ ∈ dilate A (m * (r * r * D)) := by
  have hab := lie_mem_dilate h hx hy₀
  have hcd := lie_mem_dilate h hx' hy
  rw [show m * r * r * D = m * (r * r * D) by ring] at hab
  rw [show r * (m * r) * D = m * (r * r * D) by ring] at hcd
  have he : ⁅x, y⁆ - ⁅x', y'⁆ = ⁅x - x', y⁆ + ⁅x', y - y'⁆ := by
    rw [sub_lie, lie_sub]
    abel
  rw [he]
  exact (dilate A _).add_mem hab hcd

private def wordLetters {ι : Type*} : Word ι → List ι
  | .letter i => [i]
  | .bracket a b => wordLetters a ++ wordLetters b

private theorem word_mem_dilate {V ι : Type*} [LieRing V] [LieAlgebra ℝ V]
    {A : Submodule ℤ V} {D : ℕ} (hD : D ≠ 0)
    (h : ∀ a ∈ A, ∀ b ∈ A, ⁅a, b⁆ ∈ dilate A ((D : ℝ) ^ 3))
    (f : ι → V) (w : Word ι) (hf : ∀ i ∈ wordLetters w, f i ∈ dilate A (D : ℝ)⁻¹) :
    w.eval (k := ℝ) f ∈ dilate A (D : ℝ)⁻¹ := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  induction w with
  | letter i => exact hf i (by simp [wordLetters])
  | bracket a b ha hb =>
    change ⁅a.eval (k := ℝ) f, b.eval (k := ℝ) f⁆ ∈ _
    apply dilate_le_of_int ((D ^ 2 : ℕ) : ℤ) _
      (lie_mem_dilate h (ha fun i hi => hf i (by simp [wordLetters, hi]))
        (hb fun i hi => hf i (by simp [wordLetters, hi])))
    push_cast
    field_simp

private theorem word_sub_mem_dilate {V ι : Type*} [LieRing V] [LieAlgebra ℝ V]
    {A : Submodule ℤ V} {D : ℕ} (hD : D ≠ 0)
    (h : ∀ a ∈ A, ∀ b ∈ A, ⁅a, b⁆ ∈ dilate A ((D : ℝ) ^ 3))
    {m : ℝ} (f f' : ι → V) (w : Word ι)
    (hf : ∀ i ∈ wordLetters w, f i ∈ dilate A (D : ℝ)⁻¹)
    (hf' : ∀ i ∈ wordLetters w, f' i ∈ dilate A (D : ℝ)⁻¹)
    (hd : ∀ i ∈ wordLetters w, f i - f' i ∈ dilate A (m * (D : ℝ)⁻¹)) :
    w.eval (k := ℝ) f - w.eval (k := ℝ) f' ∈ dilate A (m * (D : ℝ)⁻¹) := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  induction w with
  | letter i => exact hd i (by simp [wordLetters])
  | bracket a b ha hb =>
    change ⁅a.eval (k := ℝ) f, b.eval (k := ℝ) f⁆ -
      ⁅a.eval (k := ℝ) f', b.eval (k := ℝ) f'⁆ ∈ _
    have hleft (i : ι) (hi : i ∈ wordLetters a) : i ∈ wordLetters (.bracket a b) := by
      simp [wordLetters, hi]
    have hright (i : ι) (hi : i ∈ wordLetters b) : i ∈ wordLetters (.bracket a b) := by
      simp [wordLetters, hi]
    apply dilate_le_of_int ((D ^ 2 : ℕ) : ℤ) _
      (lie_sub_mem_dilate h
        (ha (fun i hi => hf i (hleft i hi)) (fun i hi => hf' i (hleft i hi))
          (fun i hi => hd i (hleft i hi)))
        (hb (fun i hi => hf i (hright i hi)) (fun i hi => hf' i (hright i hi))
          (fun i hi => hd i (hright i hi)))
        (word_mem_dilate hD h f' a (fun i hi => hf' i (hleft i hi)))
        (word_mem_dilate hD h f b (fun i hi => hf i (hright i hi))))
    push_cast
    field_simp


open private rational_word_eval from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart

private theorem mem_dilate_div_of_rat {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : Submodule ℤ V} {D : ℕ} {m : ℝ} {x : V} {q : ℚ}
    (hD : D ≠ 0) (hq : q.den ∣ D) (hx : x ∈ dilate A m) :
    (q : ℝ) • x ∈ dilate A (m * (D : ℝ)⁻¹) := by
  obtain ⟨a, ha⟩ := hq
  apply dilate_le_of_int (q.num * (a : ℤ)) _ (smul_mem_dilate (r := (q : ℝ)) hx)
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have hq' : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  rw [hq']
  push_cast
  field_simp
  have hcast : (D : ℝ) = (q.den : ℝ) * (a : ℝ) := by exact_mod_cast ha
  rw [hcast]
  ring

private theorem mem_dilate_rat_of_mul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : Submodule ℤ V} {D : ℕ} {m : ℝ} {x : V} {q : ℚ}
    (hq : q.den ∣ D) (hx : x ∈ dilate A (m * (D : ℝ))) :
    (q : ℝ) • x ∈ dilate A m := by
  obtain ⟨a, ha⟩ := hq
  apply dilate_le_of_int (q.num * (a : ℤ)) _ (smul_mem_dilate (r := (q : ℝ)) hx)
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have hq' : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  rw [hq']
  push_cast
  field_simp
  have hcast : (D : ℝ) = (q.den : ℝ) * (a : ℝ) := by exact_mod_cast ha
  rw [hcast]
  ring

private def ClearsBch (s D : ℕ) : Prop :=
  ∀ a ∈ BchPolynomialSpec.polynomialValue s,
    a.1.den ∣ D ∧ ∀ t ∈ wordLetters a.2, (t 0).den ∣ D ∧ (t 1).den ∣ D


private theorem exists_bchDenominator (s : ℕ) : ∃ D : ℕ, 0 < D ∧ ClearsBch s D := by
  let polys := BchPolynomialSpec.polynomialValue s
  let dens (a : ℚ × Word (FormalBCH.Two ℚ)) :=
    a.1.den :: (wordLetters a.2).flatMap (fun t => [(t 0).den, (t 1).den])
  let all := polys.flatMap dens
  refine ⟨all.prod, List.prod_pos ?_, ?_⟩
  · intro n hn
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hn
    rcases List.mem_cons.mp ha with rfl | ht
    · exact a.1.den_pos
    · obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> exact Rat.den_pos _
  · intro a ha
    refine ⟨List.dvd_prod (List.mem_flatMap.mpr ⟨a, ha, by simp [dens]⟩), ?_⟩
    intro t ht
    constructor <;> apply List.dvd_prod <;>
      exact List.mem_flatMap.mpr ⟨a, ha, List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)⟩

private theorem bch_sub_mem_dilate {N : NilpotentLieGroup.{u,v}}
    {s D : ℕ} (hs : N.lowerCentral (s + 1) = ⊥) (hD : D ≠ 0) (hclear : ClearsBch s D)
    {A : Submodule ℤ N.Algebra}
    (hbr : ∀ a ∈ A, ∀ b ∈ A, ⁅a, b⁆ ∈ dilate A ((D : ℝ)^3))
    {x y x' y' : N.Algebra} {m : ℝ}
    (hx : x ∈ A) (hy : y ∈ A) (hx' : x' ∈ A) (hy' : y' ∈ A)
    (hxd : x - x' ∈ dilate A m) (hyd : y - y' ∈ dilate A m) :
    BchPolynomialSpec.lawValue s x y - BchPolynomialSpec.lawValue s x' y' ∈ dilate A m := by
  rw [← dilate_one A] at hx hy hx' hy'
  let f := inputMap (k := ℚ) x y
  let f' := inputMap (k := ℚ) x' y'
  have hterm (a : ℚ × Word (FormalBCH.Two ℚ)) (ha : a ∈ BchPolynomialSpec.polynomialValue s)
      (hb : (match a.2 with | .letter _ => false | .bracket _ _ => true) = true) :
      a.1 • a.2.eval (k := ℚ) f - a.1 • a.2.eval (k := ℚ) f' ∈ dilate A m := by
    obtain ⟨q, w⟩ := a
    obtain ⟨hq, hletters⟩ := hclear (q, w) ha
    have hfun (z t : N.Algebra) (hz : z ∈ dilate A 1) (ht : t ∈ dilate A 1)
        (i : FormalBCH.Two ℚ) (hi : i ∈ wordLetters w) :
        inputMap (k := ℚ) z t i ∈ dilate A (D : ℝ)⁻¹ := by
      obtain ⟨h₀,h₁⟩ := hletters i hi
      change (i 0 : ℝ) • z + (i 1 : ℝ) • t ∈ _
      exact (dilate A _).add_mem
        (by simpa only [one_mul] using mem_dilate_div_of_rat hD h₀ hz)
        (by simpa only [one_mul] using mem_dilate_div_of_rat hD h₁ ht)
    have hdiff (i : FormalBCH.Two ℚ) (hi : i ∈ wordLetters w) :
        f i - f' i ∈ dilate A (m * (D : ℝ)⁻¹) := by
      obtain ⟨h₀,h₁⟩ := hletters i hi
      change (i 0 : ℝ) • x + (i 1 : ℝ) • y - ((i 0 : ℝ) • x' + (i 1 : ℝ) • y') ∈ _
      rw [show (i 0 : ℝ) • x + (i 1 : ℝ) • y - ((i 0 : ℝ) • x' + (i 1 : ℝ) • y') =
        (i 0 : ℝ) • (x - x') + (i 1 : ℝ) • (y - y') by simp only [smul_sub]; abel]
      exact (dilate A _).add_mem (mem_dilate_div_of_rat hD h₀ hxd) (mem_dilate_div_of_rat hD h₁ hyd)
    cases w with
    | letter i => simp at hb
    | bracket l r =>
      have wl (i : FormalBCH.Two ℚ) (hi : i ∈ wordLetters l) : i ∈ wordLetters (.bracket l r) :=
        List.mem_append_left (wordLetters r) hi
      have wr (i : FormalBCH.Two ℚ) (hi : i ∈ wordLetters r) : i ∈ wordLetters (.bracket l r) :=
        List.mem_append_right (wordLetters l) hi
      have hleft := word_sub_mem_dilate hD hbr f f' l
        (fun i hi => hfun x y hx hy i (wl i hi)) (fun i hi => hfun x' y' hx' hy' i (wl i hi))
        (fun i hi => hdiff i (wl i hi))
      have hright := word_sub_mem_dilate hD hbr f f' r
        (fun i hi => hfun x y hx hy i (wr i hi)) (fun i hi => hfun x' y' hx' hy' i (wr i hi))
        (fun i hi => hdiff i (wr i hi))
      have hl := word_mem_dilate hD hbr f' l (fun i hi => hfun x' y' hx' hy' i (wl i hi))
      have hr := word_mem_dilate hD hbr f r (fun i hi => hfun x y hx hy i (wr i hi))
      have hbracket := lie_sub_mem_dilate hbr hleft hright hl hr
      have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
      rw [show (D : ℝ)⁻¹ * (D : ℝ)⁻¹ * (D : ℝ)^3 = D by field_simp] at hbracket
      simp only [rational_word_eval, Word.eval]
      change (q : ℝ) • ⁅l.eval (k := ℝ) f, r.eval (k := ℝ) f⁆ -
        (q : ℝ) • ⁅l.eval (k := ℝ) f', r.eval (k := ℝ) f'⁆ ∈ _
      rw [← smul_sub]
      exact mem_dilate_rat_of_mul hq hbracket
  have hlist {ι : Type} (p : List ι) (f g : ι → N.Algebra)
      (h : ∀ a ∈ p, f a - g a ∈ dilate A m) :
      (p.map f).sum - (p.map g).sum ∈ dilate A m := by
    induction p with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [show f a + (r.map f).sum - (g a + (r.map g).sum) =
        (f a - g a) + ((r.map f).sum - (r.map g).sum) by abel]
      exact (dilate A m).add_mem (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  have hn : nonlinearBch s x y - nonlinearBch s x' y' ∈ dilate A m := by
    unfold nonlinearBch NilpotentBCH.Polynomial.eval
    apply hlist
    intro a ha
    exact hterm a (List.mem_filter.mp ha).1 (List.mem_filter.mp ha).2
  rw [nonlinearBch_eq Bch.diffeomorphism Bch.integerPower Bch.coordinateLaw s hs,
    nonlinearBch_eq Bch.diffeomorphism Bch.integerPower Bch.coordinateLaw s hs] at hn
  have he : BchPolynomialSpec.lawValue s x y - BchPolynomialSpec.lawValue s x' y' =
      (x - x') + (y - y') +
        ((BchPolynomialSpec.lawValue s x y - x - y) -
          (BchPolynomialSpec.lawValue s x' y' - x' - y')) := by abel
  rw [he]
  exact (dilate A _).add_mem ((dilate A _).add_mem hxd hyd) hn


private theorem log_one (N : NilpotentLieGroup.{u,v}) : N.log 1 = 0 := by
  have h : N.exp 0 = (1 : N.G) := by
    simpa [NilpotentLieGroup.realPower] using Bch.integerPower N (1 : N.G) 0
  exact h ▸ (Bch.diffeomorphism N).1 0

private theorem log_inv {N : NilpotentLieGroup.{u,v}} (g : N.G) : N.log g⁻¹ = -N.log g := by
  have h : N.exp (-N.log g) = g⁻¹ := by
    simpa [NilpotentLieGroup.realPower] using Bch.integerPower N g (-1)
  rw [← h, (Bch.diffeomorphism N).1]

private def logSubgroup {N : NilpotentLieGroup.{u,v}}
    (A : Submodule ℤ N.Algebra) (h : ∀ g h : N.G, N.log g ∈ A → N.log h ∈ A →
      N.log (g * h) ∈ A) : Subgroup N.G where
  carrier := N.log ⁻¹' (A : Set N.Algebra)
  one_mem' := by change N.log 1 ∈ A; rw [log_one]; exact A.zero_mem
  mul_mem' := h _ _
  inv_mem' := by
    intro g hg
    change N.log g ∈ A at hg
    change N.log g⁻¹ ∈ A
    rw [log_inv]
    exact A.neg_mem hg

private theorem logGridSubgroups {N : NilpotentLieGroup.{u,v}}
    {s D m : ℕ} (hs : N.lowerCentral (s + 1) = ⊥) (hD : D ≠ 0) (hclear : ClearsBch s D)
    (A : Submodule ℤ N.Algebra) (hbr : ∀ a ∈ A, ∀ b ∈ A, ⁅a, b⁆ ∈ dilate A ((D : ℝ)^3)) :
    ∃ (U L : Subgroup N.G),
      (∀ g, g ∈ U ↔ N.log g ∈ A) ∧
      (∀ g, g ∈ L ↔ N.log g ∈ dilate A m) ∧
      L ≤ U ∧ (L.subgroupOf U).Normal ∧
      ∀ g ∈ U, ∀ h ∈ U, QuotientGroup.mk (s := L) g = QuotientGroup.mk (s := L) h ↔
        N.log h - N.log g ∈ dilate A m := by
  have hle : dilate A (m : ℝ) ≤ A := by
    calc
      dilate A (m : ℝ) ≤ dilate A 1 := dilate_le_of_int (m : ℤ) (by simp)
      _ = A := dilate_one A
  have hcomp (a b a' b' : N.G)
      (ha : N.log a ∈ A) (hb : N.log b ∈ A) (ha' : N.log a' ∈ A) (hb' : N.log b' ∈ A)
      (hda : N.log a - N.log a' ∈ dilate A m) (hdb : N.log b - N.log b' ∈ dilate A m) :
      N.log (a * b) - N.log (a' * b') ∈ dilate A m := by
    rw [Bch.coordinateLaw N s hs, Bch.coordinateLaw N s hs]
    exact bch_sub_mem_dilate hs hD hclear hbr ha hb ha' hb' hda hdb
  have hU (a b : N.G) (ha : N.log a ∈ A) (hb : N.log b ∈ A) : N.log (a * b) ∈ A := by
    rw [Bch.coordinateLaw N s hs]
    have hd := bch_sub_mem_dilate hs hD hclear hbr ha hb A.zero_mem A.zero_mem
      (m := 1) (by simpa [dilate_one] using ha) (by simpa [dilate_one] using hb)
    have h0 := Bch.coordinateLaw N s hs (1 : N.G) 1
    simp only [mul_one, log_one] at h0
    simpa [← h0, dilate_one] using hd
  have hL (a b : N.G) (ha : N.log a ∈ dilate A m) (hb : N.log b ∈ dilate A m) :
      N.log (a * b) ∈ dilate A m := by
    simpa [log_one] using hcomp a b 1 1 (hle ha) (hle hb) (by simp [log_one]) (by simp [log_one])
      (by simpa [log_one] using ha) (by simpa [log_one] using hb)
  let U := logSubgroup A hU
  let L := logSubgroup (dilate A m) hL
  refine ⟨U, L, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ hx => hle hx, ⟨?_⟩, ?_⟩
  · intro a ha g
    have ha' : N.log (a : N.G) ∈ dilate A m := ha
    have hg : (g : N.G) ∈ U := g.property
    change N.log ((g : N.G) * a * (g : N.G)⁻¹) ∈ dilate A m
    have h₁ := hcomp g a g 1 hg (hle ha') (by exact hg) (by simp [log_one])
      (by simp) (by simpa [log_one] using ha')
    have h₂ := hcomp (g * a) (g : N.G)⁻¹ g (g : N.G)⁻¹
      (U.mul_mem hg (hle ha')) (U.inv_mem hg) hg (U.inv_mem hg) (by simpa using h₁) (by simp)
    simpa [log_one] using h₂
  · intro g hg h hh
    rw [QuotientGroup.eq]
    constructor
    · intro he
      change N.log (g⁻¹ * h) ∈ dilate A m at he
      have hpair := hcomp g (g⁻¹ * h) g 1 hg (hle he) hg (by simp [log_one])
        (by simp) (by simpa [log_one] using he)
      simpa using hpair
    · intro he
      have hpair := hcomp g⁻¹ h g⁻¹ g (U.inv_mem hg) hh (U.inv_mem hg) hg (by simp) he
      change N.log (g⁻¹ * h) ∈ dilate A m
      simpa [log_one] using hpair


private def integerCoordinates {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (E : Module.Basis (Fin d) ℝ N.Algebra) : Submodule ℤ N.Algebra where
  carrier := {x | ∀ i, ∃ z : ℤ, E.repr x i = (z : ℝ)}
  add_mem' := by
    intro x y hx hy i
    obtain ⟨a, ha⟩ := hx i
    obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b, by simp [ha, hb]⟩
  zero_mem' := fun _ => ⟨0, by simp⟩
  smul_mem' := by
    intro c x hx i
    obtain ⟨a, ha⟩ := hx i
    refine ⟨c * a, ?_⟩
    change E.repr (c • x) i = _
    rw [← Int.cast_smul_eq_zsmul ℝ c x]
    simp [ha]

private theorem mem_dilate_coordinates {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    {E : Module.Basis (Fin d) ℝ N.Algebra} {r : ℝ} {x : N.Algebra} :
    x ∈ dilate (integerCoordinates E) r ↔ ∀ i, ∃ z : ℤ, E.repr x i = r * (z : ℝ) := by
  constructor
  · rintro ⟨y, hy, hxy⟩ i
    obtain ⟨z, hz⟩ := (show ∀ i, ∃ z : ℤ, E.repr y i = (z : ℝ) from hy) i
    change r • y = x at hxy
    exact ⟨z, by rw [← hxy]; simp [hz]⟩
  · intro h
    choose z hz using h
    refine mem_dilate.mpr ⟨E.equivFun.symm (fun i => (z i : ℝ)), ?_, ?_⟩
    · intro i
      exact ⟨z i, congrFun (LinearEquiv.apply_symm_apply E.equivFun _) i⟩
    · apply E.equivFun.injective
      rw [map_smul, LinearEquiv.apply_symm_apply]
      ext i
      exact (hz i).symm

private theorem quotient_grid_reduction {N : NilpotentLieGroup.{u,v}} {d m : ℕ}
    (E : Module.Basis (Fin d) ℝ N.Algebra) (U L : Subgroup N.G)
    (hU : ∀ g, g ∈ U ↔ N.log g ∈ integerCoordinates E)
    (hcoset : ∀ g ∈ U, ∀ h ∈ U, QuotientGroup.mk (s := L) g = QuotientGroup.mk (s := L) h ↔
      N.log h - N.log g ∈ dilate (integerCoordinates E) (m : ℝ)) :
    ∀ x y : Fin d → ℤ, (∀ i, (x i : ZMod m) = (y i : ZMod m)) →
      QuotientGroup.mk (s := L) (expCoords E fun i => (x i : ℝ)) =
      QuotientGroup.mk (s := L) (expCoords E fun i => (y i : ℝ)) := by
  intro x y hr
  have hc (z : Fin d → ℤ) (i : Fin d) :
      E.repr (N.log (expCoords E fun j => (z j : ℝ))) i = (z i : ℝ) := by
    unfold expCoords
    rw [(Bch.diffeomorphism N).1]
    exact congrFun (E.equivFun.apply_symm_apply _) i
  have hu (z : Fin d → ℤ) : expCoords E (fun j => (z j : ℝ)) ∈ U :=
    (hU _).mpr (fun i => ⟨z i, hc z i⟩)
  apply (hcoset _ (hu x) _ (hu y)).mpr
  apply mem_dilate_coordinates.mpr
  intro i
  have hd : (m : ℤ) ∣ y i - x i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [hr i]
  obtain ⟨q, hq⟩ := hd
  refine ⟨q, ?_⟩
  simp only [map_sub, Finsupp.sub_apply, hc]
  exact_mod_cast hq

private theorem quotient_grid_index {N : NilpotentLieGroup.{u,v}} {d m : ℕ} (hm : 0 < m)
    (E : Module.Basis (Fin d) ℝ N.Algebra) (U L : Subgroup N.G)
    (hU : ∀ g, g ∈ U ↔ N.log g ∈ integerCoordinates E)
    (hreduce : ∀ x y : Fin d → ℤ, (∀ i, (x i : ZMod m) = (y i : ZMod m)) →
      QuotientGroup.mk (s := L) (expCoords E fun i => (x i : ℝ)) =
      QuotientGroup.mk (s := L) (expCoords E fun i => (y i : ℝ))) :
    Finite (U ⧸ L.subgroupOf U) ∧ (L.subgroupOf U).index ≤ m ^ d := by
  let : NeZero m := ⟨hm.ne'⟩
  let e (z : Fin d → ℤ) : U := ⟨expCoords E (fun i => (z i : ℝ)), (hU _).mpr (by
    intro i
    refine ⟨z i, ?_⟩
    unfold expCoords
    rw [(Bch.diffeomorphism N).1]
    exact congrFun (E.equivFun.apply_symm_apply _) i)⟩
  let f (z : Fin d → ZMod m) : U ⧸ L.subgroupOf U :=
    QuotientGroup.mk (e (fun i => ZMod.cast (z i)))
  have he : Function.Surjective e := by
    intro g
    have hg : ∀ i, ∃ z : ℤ, E.repr (N.log g) i = (z : ℝ) := (hU _).mp g.property
    choose z hz using hg
    refine ⟨z, Subtype.ext ?_⟩
    change expCoords E (fun i => (z i : ℝ)) = _
    rw [← (Bch.diffeomorphism N).2.1 (g : N.G)]
    unfold expCoords
    congr 1
    apply E.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    exact funext fun i => (hz i).symm
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨z, rfl⟩ := he g
    refine ⟨fun i => (z i : ZMod m), QuotientGroup.eq.mpr ?_⟩
    exact (QuotientGroup.eq (s := L)).mp (hreduce _ _ (by simp))
  have hfinite := Finite.of_surjective f hf
  let := Fintype.ofFinite (U ⧸ L.subgroupOf U)
  refine ⟨hfinite, ?_⟩
  have hle := Fintype.card_le_of_surjective f hf
  simpa [Subgroup.index, Nat.card_eq_fintype_card, Fintype.card_fun] using hle


open GridsInducedCoordinates (mem_tail_iff)

private theorem basisWeights {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X d) :
    ∃ w : Fin d → ℕ, (∀ i, 1 ≤ w i ∧ w i ≤ k) ∧
      ∀ i j l, B.basis.repr ⁅B.basis i, B.basis j⁆ l ≠ 0 → w i + w j ≤ w l := by
  classical
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k X.toFilteredLieGroup
  let w (i : Fin d) := Nat.findGreatest (fun n => B.basis i ∈ L.layer n) k
  have htop (i : Fin d) : B.basis i ∈ L.layer 1 := by rw [L.layer_one]; trivial
  have hlast (n : ℕ) (hn : k < n) (i : Fin d) : B.basis i ∉ L.layer n := by
    rw [L.trivial n hn]
    exact fun h => B.basis.ne_zero i (by simpa using h)
  have hw1 (i : Fin d) : 1 ≤ k := by
    by_contra! hc
    exact hlast 1 hc i (htop i)
  have hp (i : Fin d) : B.basis i ∈ L.layer (w i) :=
    Nat.findGreatest_spec (P := fun n => B.basis i ∈ L.layer n) (hw1 i) (htop i)
  refine ⟨w, fun i => ⟨Nat.le_findGreatest (P := fun n => B.basis i ∈ L.layer n) (hw1 i) (htop i), Nat.findGreatest_le _⟩, ?_⟩
  intro i j l hne
  let n := w i + w j
  have hl := L.bracket_mem (w i) (w j) (hp i) (hp j)
  have hn : n ≤ k := by
    by_contra! hc
    rw [L.trivial n hc] at hl
    exact hne (by simp [show ⁅B.basis i, B.basis j⁆ = 0 from by simpa using hl])
  obtain ⟨a, _, ha⟩ := B.adapted_tail n
  have ht : (L.layer n : Set N.Algebra) = (basisTail (fun i => B.basis i) a : Set N.Algebra) :=
    (hL n).1.trans ha
  have hbel : a ≤ l.val := by
    by_contra! h
    have hb : ⁅B.basis i, B.basis j⁆ ∈ (basisTail (fun i => B.basis i) a : Set N.Algebra) := by
      rw [← ht]
      exact hl
    exact hne ((mem_tail_iff B.basis a _).mp hb l h)
  have hBl : B.basis l ∈ L.layer n := by
    change B.basis l ∈ (L.layer n : Set N.Algebra)
    rw [ht]
    exact Submodule.subset_span ⟨l, hbel, rfl⟩
  exact Nat.le_findGreatest (P := fun n => B.basis l ∈ L.layer n) hn hBl

private noncomputable def scaledBasis {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (B : Module.Basis (Fin d) ℝ N.Algebra) (q : Fin d → ℕ) (hq : ∀ i, 0 < q i) :
    Module.Basis (Fin d) ℝ N.Algebra :=
  B.unitsSMul (fun i => Units.mk0 (q i : ℝ)⁻¹ (inv_ne_zero (by exact_mod_cast (hq i).ne')))

private theorem scaledBasis_apply {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (B : Module.Basis (Fin d) ℝ N.Algebra) (q : Fin d → ℕ) (hq : ∀ i, 0 < q i) (i : Fin d) :
    scaledBasis B q hq i = (q i : ℝ)⁻¹ • B i := by
  rw [scaledBasis, Module.Basis.unitsSMul_apply]
  rfl

private theorem scaledBasis_repr {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (B : Module.Basis (Fin d) ℝ N.Algebra) (q : Fin d → ℕ) (hq : ∀ i, 0 < q i)
    (x : N.Algebra) (i : Fin d) :
    (scaledBasis B q hq).repr x i = (q i : ℝ) * B.repr x i := by
  rw [← Module.Basis.coord_apply, scaledBasis, Module.Basis.coord_unitsSMul]
  change ((q i : ℝ)⁻¹)⁻¹ * B.repr x i = _
  rw [inv_inv]

private theorem bracket_mem_dilate_of_basis {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (E : Module.Basis (Fin d) ℝ N.Algebra) (R : ℝ)
    (h : ∀ i j, ⁅E i, E j⁆ ∈ dilate (integerCoordinates E) R) :
    ∀ a ∈ integerCoordinates E, ∀ b ∈ integerCoordinates E,
      ⁅a, b⁆ ∈ dilate (integerCoordinates E) R := by
  intro a ha b hb
  change ∀ i, ∃ z : ℤ, E.repr a i = (z : ℝ) at ha
  change ∀ i, ∃ z : ℤ, E.repr b i = (z : ℝ) at hb
  choose x hx using ha
  choose y hy using hb
  rw [← E.sum_repr a, ← E.sum_repr b]
  simp only [sum_lie, lie_sum, hx, hy, Int.cast_smul_eq_zsmul, zsmul_lie, lie_zsmul]
  apply Submodule.sum_mem
  intro j _
  apply (dilate _ _).smul_mem
  apply Submodule.sum_mem
  intro i _
  exact (dilate _ _).smul_mem _ (h i j)

private def weightExponent (w : ℕ) : ℕ := 5 * w - 4

private theorem scaled_bracket_mem {N : NilpotentLieGroup.{u,v}} {d D : ℕ}
    (B : Module.Basis (Fin d) ℝ N.Algebra) (hD : 0 < D)
    (w : Fin d → ℕ) (hw : ∀ i, 1 ≤ w i)
    (hwt : ∀ i j l, B.repr ⁅B i, B j⁆ l ≠ 0 → w i + w j ≤ w l)
    (hclears : ∀ i j l, ∃ z : ℤ, (D : ℝ) * B.repr ⁅B i, B j⁆ l = (z : ℝ)) :
    let q := fun i => D ^ weightExponent (w i)
    let E := scaledBasis B q (fun _ => pow_pos hD _)
    ∀ a ∈ integerCoordinates E, ∀ b ∈ integerCoordinates E,
      ⁅a, b⁆ ∈ dilate (integerCoordinates E) ((D : ℝ) ^ 3) := by
  intro q E
  apply bracket_mem_dilate_of_basis
  intro i j
  apply mem_dilate_coordinates.mpr
  intro l
  dsimp [E]
  rw [scaledBasis_repr, scaledBasis_apply, scaledBasis_apply, smul_lie, lie_smul]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases hzero : B.repr ⁅B i, B j⁆ l = 0
  · exact ⟨0, by simp [hzero]⟩
  have hle : weightExponent (w i) + weightExponent (w j) + 4 ≤ weightExponent (w l) := by
    have h₁ := hw i
    have h₂ := hw j
    have h₃ := hwt i j l hzero
    simp only [weightExponent]
    omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨z, hz⟩ := hclears i j l
  refine ⟨(D : ℤ)^r * z, ?_⟩
  simp only [q, Nat.cast_pow, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [hr, pow_add, pow_add]
  have hD' : (D : ℝ) ≠ 0 := by positivity
  rw [← hz]
  field_simp
  ring


private theorem mem_integral_of_basis_denominator {N : NilpotentLieGroup.{u,v}} {d b : ℕ}
    (E A : Module.Basis (Fin d) ℝ N.Algebra)
    (h : ∀ i, (b : ℝ)⁻¹ • A i ∈ integerCoordinates E)
    {x : N.Algebra} (hx : ∀ i, ∃ z : ℤ, A.repr x i = (z : ℝ) / (b : ℝ)) :
    x ∈ integerCoordinates E := by
  choose z hz using hx
  rw [← A.sum_repr x]
  simp only [hz, div_eq_mul_inv, mul_smul, Int.cast_smul_eq_zsmul]
  exact (integerCoordinates E).sum_mem (fun i _ => (integerCoordinates E).smul_mem (z i) (h i))

private theorem denominator_basis_mem_scaled {N : NilpotentLieGroup.{u,v}} {d b Q : ℕ}
    (B A : Module.Basis (Fin d) ℝ N.Algebra) (hb : 0 < b) (hQ : 0 < Q)
    (q : Fin d → ℕ) (hq : ∀ i, 0 < q i)
    (hdiv : ∀ i, b * Q ∣ q i)
    (hclear : ∀ i j, ∃ z : ℤ, B.repr (A i) j = (z : ℝ) / (Q : ℝ)) :
    ∀ i, (b : ℝ)⁻¹ • A i ∈ integerCoordinates (scaledBasis B q hq) := by
  intro i j
  obtain ⟨z, hz⟩ := hclear i j
  obtain ⟨r, hr⟩ := hdiv j
  refine ⟨(r : ℤ) * z, ?_⟩
  have hb' : (b : ℝ) ≠ 0 := by positivity
  have hQ' : (Q : ℝ) ≠ 0 := by positivity
  rw [scaledBasis_repr]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, hz]
  rw [hr]
  push_cast
  field_simp

open private repr_fromCoords from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart

private theorem scaled_logGrids {N : NilpotentLieGroup.{u,v}} {d P c m : ℕ}
    (B : Module.Basis (Fin d) ℝ N.Algebra) (q : Fin d → ℕ) (hq : ∀ i, 0 < q i)
    (hP : 0 < P) (hc : 0 < c) (hdiv : ∀ i, q i ∣ P) (hcm : m ∣ c)
    (L : Subgroup N.G)
    (hL : ∀ g, g ∈ L ↔ N.log g ∈ dilate (integerCoordinates (scaledBasis B q hq)) (m : ℝ)) :
    HasLogarithmicGrids B L P c := by
  refine ⟨hP, hc, ?_, ?_⟩
  · intro z
    apply (hL _).mpr
    rw [(Bch.diffeomorphism N).1, mem_dilate_coordinates]
    intro i
    obtain ⟨t, ht⟩ := hcm
    refine ⟨(q i : ℤ) * (t : ℤ) * z i, ?_⟩
    rw [scaledBasis_repr, congrFun (repr_fromCoords B _) i, ht]
    push_cast
    ring
  · intro g hg
    have hre := mem_dilate_coordinates.mp ((hL g).mp hg)
    choose z hz using hre
    have hqd (i : Fin d) := hdiv i
    choose r hr using hqd
    refine ⟨fun i => (r i : ℤ) * (m : ℤ) * z i, ?_⟩
    intro i
    have h := hz i
    rw [scaledBasis_repr] at h
    change B.repr (N.log g) i = _
    apply (eq_div_iff (by positivity : (P : ℝ) ≠ 0)).2
    rw [hr i]
    push_cast
    linear_combination (r i : ℝ) * h

private theorem scaled_logGrid_mem_inner {N : NilpotentLieGroup.{u,v}} {d P c : ℕ}
    (B : Module.Basis (Fin d) ℝ N.Algebra) (q : Fin d → ℕ) (hq : ∀ i, 0 < q i)
    (hdiv : ∀ i, q i ∣ P)
    (Γ : Subgroup N.G) (hout : ∀ z : Fin d → ℤ,
      N.exp (ChartSpec.fromCoords B (fun i => (c : ℝ) * (z i : ℝ))) ∈ Γ)
    (g : N.G)
    (hg : N.log g ∈ dilate (integerCoordinates (scaledBasis B q hq)) ((c * P : ℕ) : ℝ)) :
    g ∈ Γ := by
  have he := mem_dilate_coordinates.mp hg
  choose z hz using he
  have hd (i : Fin d) := hdiv i
  choose r hr using hd
  let a : Fin d → ℤ := fun i => (r i : ℤ) * z i
  have ha : N.log g = ChartSpec.fromCoords B (fun i => (c : ℝ) * (a i : ℝ)) := by
    apply B.equivFun.injective
    ext i
    change B.repr (N.log g) i = B.repr (ChartSpec.fromCoords B _) i
    rw [congrFun (repr_fromCoords B _) i]
    have hi := hz i
    rw [scaledBasis_repr, Nat.cast_mul, hr i, Nat.cast_mul] at hi
    have hq' : (q i : ℝ) ≠ 0 := by exact_mod_cast (hq i).ne'
    apply mul_left_cancel₀ hq'
    dsimp [a]
    push_cast
    linear_combination hi
  rw [← (Bch.diffeomorphism N).2.1 g, ha]
  exact hout a


open private basis_entry_height entryHeight_mono entryHeight_sum_mul
  budget_mono_depth from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

private theorem entryHeight_nat {n T : ℕ} (hn : n ≤ T) (hT : 1 ≤ T) :
    RationalEntryHeightAtMost (n : ℝ) (T : ℕ) := by
  exact ⟨(n : ℚ), by simp, by exact_mod_cast (show max n 1 ≤ T from max_le hn hT)⟩

private theorem entryHeight_inv_nat {n T : ℕ} (hn : n ≤ T) (hT : 1 ≤ T) :
    RationalEntryHeightAtMost (n : ℝ)⁻¹ (T : ℕ) := by
  refine ⟨(n : ℚ)⁻¹, by simp, ?_⟩
  have h₁ : RationalOpsSpec.height (n : ℚ) ≤ T := by
    simpa [RationalOpsSpec.height] using (show max n 1 ≤ T from max_le hn hT)
  exact_mod_cast (RationalOps.arithmetic (n : ℚ) 0).2.2.2.trans h₁

private theorem scaledBasis_height {N : NilpotentLieGroup.{u,v}} {d H : ℕ}
    (B : Module.Basis (Fin d) ℝ N.Algebra) (q : Fin d → ℕ) (hq : ∀ i, 0 < q i)
    (Hpos : 1 ≤ H) (hH : ∀ i, q i ≤ H) : BoundedChange B (scaledBasis B q hq) H := by
  classical
  constructor
  · intro i j
    rw [scaledBasis_apply]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
    split
    · simpa using entryHeight_inv_nat (hH i) Hpos
    · simpa using entryHeight_nat (n := 0) (Nat.zero_le H) Hpos
  · intro i j
    rw [scaledBasis_repr]
    simp only [Module.Basis.repr_self, Finsupp.single_apply]
    split
    · simpa using entryHeight_nat (hH j) Hpos
    · simpa using entryHeight_nat (n := 0) (Nat.zero_le H) Hpos

private theorem boundedChange_mono {N : NilpotentLieGroup.{u,v}} {d H K : ℕ}
    {B E : Module.Basis (Fin d) ℝ N.Algebra} (h : H ≤ K) (hBE : BoundedChange B E H) :
    BoundedChange B E K :=
  ⟨fun i j => entryHeight_mono h (hBE.1 i j), fun i j => entryHeight_mono h (hBE.2 i j)⟩

private theorem changeHeight_trans {N : NilpotentLieGroup.{u,v}} {d T : ℕ}
    (A B C : Module.Basis (Fin d) ℝ N.Algebra) (hT : 1 ≤ T)
    (hAB : BoundedChange A B T) (hBC : BoundedChange B C T) :
    BoundedChange A C (RationalOpsSpec.sumBound d (T * T)) := by
  constructor
  · intro i j
    rw [← B.sum_repr (C i)]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    exact entryHeight_sum_mul hT _ _ (fun t => hBC.1 i t) (fun t => hAB.1 t j)
  · intro i j
    rw [← B.sum_repr (A i)]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    exact entryHeight_sum_mul hT _ _ (fun t => hAB.2 i t) (fun t => hBC.2 t j)

private theorem real_commonDenominator {ι : Type} [Fintype ι] {M : ℕ}
    (hM : 1 ≤ M) (f : ι → ℝ) (h : ∀ i, RationalEntryHeightAtMost (f i) M) :
    ∃ Q : ℕ, 0 < Q ∧ Q ≤ M ^ Fintype.card ι ∧
      ∀ i, ∃ z : ℤ, f i = (z : ℝ) / (Q : ℝ) := by
  choose a ha hav using h
  have hd (i : ι) : (a i).den ≤ M := by
    have H : rationalHeight (a i) ≤ M := by exact_mod_cast hav i
    exact (le_max_right _ _).trans H
  obtain ⟨Q, hQ, hpos, hz⟩ := RationalOps.commonDenominator a M hM hd
  refine ⟨Q, hpos, hQ, ?_⟩
  intro i
  obtain ⟨z, hz⟩ := hz i
  exact ⟨z, (ha i).symm.trans (by exact_mod_cast hz)⟩

private theorem pow_budget_le {d M C e t : ℕ} (hM : 1 ≤ M) :
    (budget d M C) ^ (e * (d + 2) ^ t) ≤ budget d M (C + e + t) := by
  unfold GridsSpec.budget RationalOpsSpec.iteratedBudget
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by positivity)
  have he2 (i : ℕ) : i + 1 ≤ 2 ^ i := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ]; omega
  have he : e ≤ (d + 2) ^ e :=
    (Nat.le_succ e).trans ((he2 e).trans (Nat.pow_le_pow_left (by omega) _))
  have hm : ((d + 2) ^ (3 * C)) * (e * (d + 2) ^ t) ≤
      (d + 2) ^ (3 * C + e + t) := by
    calc
      _ ≤ ((d + 2) ^ (3 * C)) * (((d + 2) ^ e) * (d + 2) ^ t) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)
      _ = _ := by rw [pow_add, pow_add, mul_assoc]
  exact hm.trans (Nat.pow_le_pow_right (by omega) (by omega))


private theorem budget_mono_input {d M T C : ℕ} (h : M ≤ T) :
    budget d M C ≤ budget d T C := by
  unfold GridsSpec.budget RationalOpsSpec.iteratedBudget
  gcongr

private theorem power_budget {d M C e : ℕ} (hM : 1 ≤ M) :
    (budget d M C) ^ e ≤ budget d M (C + e) := by
  simpa using pow_budget_le (d := d) (C := C) (e := e) (t := 0) hM

private theorem positive_le_pow {x n : ℕ} (hx : 0 < x) (hn : 0 < n) : x ≤ x ^ n := by
  simpa using Nat.pow_le_pow_right hx (show 1 ≤ n from hn)

private theorem grid_budget {d M b C k S inner outer R Q : ℕ}
    (hM : 1 ≤ M) (hb : 0 < b)
    (hi : inner ≤ budget d M C) (ho : outer ≤ budget d M C)
    (hR : R ≤ M ^ (d * (d * d))) (hQ : Q ≤ M ^ (d * d)) :
    let D := (S * (outer * R)) * (b * Q)
    let P := D ^ (5 * k)
    let m := inner * P
    let J := C + (S + 4) + 3 + 5 * k + 2 + (k.factorial + k + 2) + 1
    let T := budget d (M * b) J
    P ≤ T ∧ m ≤ T ∧ m ^ (d * (k + 1)) ≤ T ∧ k.factorial * m ^ d ≤ T := by
  intro D P m J T
  let W := M * b
  have hW : 1 ≤ W := Nat.mul_pos hM hb
  let B := budget d W C
  have hB : 1 ≤ B := hW.trans (GridsInducedCoordinates.inputHeight_le_budget hW)
  have hMB : M ≤ B := (Nat.le_mul_of_pos_right M hb).trans
    (GridsInducedCoordinates.inputHeight_le_budget hW)
  have hbB : b ≤ B := (Nat.le_mul_of_pos_left b hM).trans
    (GridsInducedCoordinates.inputHeight_le_budget hW)
  have hiB : inner ≤ B := hi.trans (budget_mono_input (Nat.le_mul_of_pos_right M hb))
  have hoB : outer ≤ B := ho.trans (budget_mono_input (Nat.le_mul_of_pos_right M hb))
  have hS : S ≤ B ^ S := by
    have hbase : 2 ≤ B := by
      unfold B GridsSpec.budget RationalOpsSpec.iteratedBudget
      exact (show 2 ≤ (d+2) * W by nlinarith).trans (positive_le_pow (by positivity) (by positivity))
    have aux (i : ℕ) : i + 1 ≤ 2 ^ i := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ]; omega
    exact (Nat.le_succ S).trans ((aux S).trans (Nat.pow_le_pow_left hbase S))
  have hD : D ≤ B ^ (S + 1 + d * (d * d) + 1 + d * d) := by
    calc
      D ≤ (B ^ S * (B * B ^ (d * (d * d)))) * (B * B ^ (d * d)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hS (Nat.mul_le_mul hoB (hR.trans (Nat.pow_le_pow_left hMB _))))
          (Nat.mul_le_mul hbB (hQ.trans (Nat.pow_le_pow_left hMB _)))
      _ = _ := by simp only [← pow_succ', ← pow_add]; ring_nf
  have hD' : D ≤ budget d W (C + (S + 4) + 3) := by
    apply hD.trans
    apply (Nat.pow_le_pow_right hB ?_).trans (pow_budget_le (e := S + 4) (t := 3) hW)
    have h₁ : d * (d * d) ≤ (d + 2)^3 := by nlinarith
    have h₂ : d * d ≤ (d + 2)^3 := by nlinarith
    have h₃ : (1 : ℕ) ≤ (d + 2)^3 := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_left S h₃]
  let CP := C + (S + 4) + 3 + 5 * k
  let CM := CP + 2
  have hP : P ≤ budget d W CP :=
    (Nat.pow_le_pow_left hD' _).trans (power_budget hW)
  have hI : inner ≤ budget d W CP := hiB.trans (budget_mono_depth hW (by dsimp [CP]; omega))
  have hm : m ≤ budget d W CM := by
    apply (Nat.mul_le_mul hI hP).trans
    rw [← pow_two]
    exact power_budget hW
  have hlast : (budget d W CM) ^ ((k.factorial + k + 2) * (d + 2)) ≤ T := by
    simpa only [pow_one] using pow_budget_le (C := CM) (e := k.factorial + k + 2) (t := 1) hW
  have hmono : 1 ≤ budget d W CM := hW.trans (GridsInducedCoordinates.inputHeight_le_budget hW)
  refine ⟨hP.trans (budget_mono_depth hW (by dsimp [CP, J]; omega)),
    hm.trans (budget_mono_depth hW (by dsimp [CM, CP, J]; omega)), ?_, ?_⟩
  · exact (Nat.pow_le_pow_left hm _).trans
      ((Nat.pow_le_pow_right hmono (by nlinarith)).trans hlast)
  · have hfac : k.factorial ≤ (budget d W CM) ^ k.factorial :=
      hSaux (k.factorial) _ (by
        exact (show 2 ≤ B from
          by unfold B GridsSpec.budget RationalOpsSpec.iteratedBudget
             exact (show 2 ≤ (d+2) * W by nlinarith).trans
               (positive_le_pow (by positivity) (by positivity))).trans
          (budget_mono_depth hW (by dsimp [CM, CP]; omega)))
    calc
      _ ≤ (budget d W CM) ^ k.factorial * (budget d W CM) ^ d :=
        Nat.mul_le_mul hfac (Nat.pow_le_pow_left hm _)
      _ = (budget d W CM) ^ (k.factorial + d) := (pow_add _ _ _).symm
      _ ≤ T := (Nat.pow_le_pow_right hmono (by nlinarith)).trans hlast
where
  hSaux (n x : ℕ) (hx : 2 ≤ x) : n ≤ x ^ n := by
    have aux (i : ℕ) : i + 1 ≤ 2 ^ i := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ]; omega
    exact (Nat.le_succ n).trans ((aux n).trans (Nat.pow_le_pow_left hx n))


theorem cover : coverStatement.{u,v} := by
  classical
  intro s k
  obtain ⟨S, hS, hSclear⟩ := exists_bchDenominator s
  obtain ⟨Cg, hgrids⟩ := Grids.ambientGrids.{u,v} s k
  obtain ⟨Ca, hbasis⟩ := Grids.adaptedBasisFromGrids.{u,v} s k
  let J := Cg + (S + 4) + 3 + 5 * k + 2 + (k.factorial + k + 2) + 1
  refine ⟨J + Ca + 2 + 1, ?_⟩
  intro N d M X B A hs hM hB hA b hb
  let W := M * b
  let T := budget d W J
  let K := budget d W (J + Ca + 2)
  let H := budget d W (J + Ca + 2 + 1)
  have hW : 1 ≤ W := Nat.mul_pos hM hb
  have hMW : M ≤ W := Nat.le_mul_of_pos_right _ hb
  have hWT : W ≤ T := GridsInducedCoordinates.inputHeight_le_budget hW
  have hMT : M ≤ T := hMW.trans hWT
  have hT : 1 ≤ T := hW.trans hWT
  have hTK : T ≤ K := budget_mono_depth hW (by omega)
  have hKH : K ≤ H := budget_mono_depth hW (by omega)
  have hK : 1 ≤ K := hT.trans hTK
  have hGK : budget d T Ca ≤ K :=
    (GridsInducedCoordinates.iteratedBudget_comp (d := d) (C := J) (D := Ca) hW).trans
      (budget_mono_depth hW (by omega))
  obtain ⟨inner, outer, hi, ho, hgrid, _⟩ := hgrids N d M X B hs hM hB
  obtain ⟨R, hR, hRbound, hRclear⟩ := real_commonDenominator hM
    (fun ijl : Fin d × Fin d × Fin d => B.basis.repr ⁅B.basis ijl.1, B.basis ijl.2.1⁆ ijl.2.2)
    (fun ijl => hB ijl.1 ijl.2.1 ijl.2.2)
  obtain ⟨Q, hQ, hQbound, hQclear⟩ := real_commonDenominator hM
    (fun ij : Fin d × Fin d => B.basis.repr (A ij.1) ij.2) (fun ij => hA ij.1 ij.2)
  let D := (S * (outer * R)) * (b * Q)
  let P := D ^ (5 * k)
  let m := inner * P
  have hD : 0 < D := by dsimp [D]; have := hgrid.1; positivity
  have hP : 0 < P := pow_pos hD _
  have hm : 0 < m := Nat.mul_pos hgrid.2.1 hP
  obtain ⟨hPT, hmT, htableT, hperiodT⟩ :=
    grid_budget (C := Cg) (k := k) (S := S) hM hb hi ho
      (by simpa using hRbound) (by simpa using hQbound)
  obtain ⟨w, hw, hwt⟩ := basisWeights B
  let q (i : Fin d) := D ^ weightExponent (w i)
  have hq (i : Fin d) : 0 < q i := pow_pos hD _
  have hDq (i : Fin d) : D ∣ q i := by
    have he : 1 ≤ weightExponent (w i) := by
      have := (hw i).1
      simp only [weightExponent]
      omega
    simpa only [pow_one] using pow_dvd_pow D he
  have hqP (i : Fin d) : q i ∣ P :=
    pow_dvd_pow _ (by have := (hw i).2; simp [weightExponent]; omega)
  have hqT (i : Fin d) : q i ≤ T := (Nat.le_of_dvd hP (hqP i)).trans hPT
  have hSD : S ∣ D := ⟨(outer * R) * (b * Q), by dsimp [D]; ac_rfl⟩
  have hRD : R ∣ D := ⟨S * outer * (b * Q), by dsimp [D]; ac_rfl⟩
  have houterD : outer ∣ D := ⟨S * R * (b * Q), by dsimp [D]; ac_rfl⟩
  have hbQD : b * Q ∣ D := dvd_mul_left _ _
  have hbD : b ∣ D := (dvd_mul_right b Q).trans hbQD
  have hDClear : ClearsBch s D := by
    intro a ha
    obtain ⟨hqa, haL⟩ := hSclear a ha
    exact ⟨hqa.trans hSD, fun t ht => ⟨(haL t ht).1.trans hSD, (haL t ht).2.trans hSD⟩⟩
  have hbrClear (i j l : Fin d) : ∃ z : ℤ,
      (D : ℝ) * B.basis.repr ⁅B.basis i, B.basis j⁆ l = (z : ℝ) := by
    obtain ⟨z, hz⟩ := hRclear (i,j,l)
    obtain ⟨a, ha⟩ := hRD
    refine ⟨(a : ℤ) * z, ?_⟩
    change B.basis.repr ⁅B.basis i, B.basis j⁆ l = _ at hz
    have hR' : (R : ℝ) ≠ 0 := by positivity
    rw [hz, ha]
    push_cast
    field_simp
  let E := scaledBasis B.basis q hq
  have hbr := scaled_bracket_mem B.basis hD w (fun i => (hw i).1) hwt hbrClear
  obtain ⟨U, L, hU, hL, hLU, hnorm, hcoset⟩ :=
    logGridSubgroups (m := m) hs hD.ne' hDClear (integerCoordinates E) hbr
  have hreduce := quotient_grid_reduction E U L hU hcoset
  obtain ⟨hfinite, hindex⟩ := quotient_grid_index hm E U L hU hreduce
  have hbase (n : ℕ) (hn : 0 < n) (hd : n ∣ D) (x : N.Algebra)
      (hx : ∀ i, ∃ z : ℤ, B.basis.repr x i = (z : ℝ) / (n : ℝ)) :
      x ∈ integerCoordinates E := by
    apply mem_integral_of_basis_denominator E B.basis (b := n) ?_ hx
    apply denominator_basis_mem_scaled B.basis B.basis hn Nat.one_pos q hq
      (by simpa using fun i => hd.trans (hDq i))
    intro i j
    by_cases he : i = j
    · exact ⟨1, by simp [he]⟩
    · exact ⟨0, by simp [Module.Basis.repr_self, he]⟩
  have hchanged (x : N.Algebra) (hx : ∀ i, ∃ z : ℤ, A.repr x i = (z : ℝ) / (b : ℝ)) :
      x ∈ integerCoordinates E :=
    mem_integral_of_basis_denominator E A
      (denominator_basis_mem_scaled B.basis A hb hQ q hq
        (fun i => hbQD.trans (hDq i)) (fun i j => hQclear (i,j))) hx
  have hincU : X.lattice ≤ U := by
    intro g hg
    obtain ⟨z, hz⟩ := hgrid.2.2.2 g hg
    exact (hU g).mpr (hbase outer hgrid.1 houterD _ (fun i => ⟨z i, hz i⟩))
  have hincL : L ≤ X.lattice := fun g hg =>
    scaled_logGrid_mem_inner B.basis q hq hqP X.lattice hgrid.2.2.1 g ((hL g).mp hg)
  have hULog : HasLogarithmicGrids B.basis U P 1 :=
    scaled_logGrids B.basis q hq hP Nat.one_pos hqP dvd_rfl U
      (fun g => by simpa only [Nat.cast_one, dilate_one] using hU g)
  have hLLog : HasLogarithmicGrids B.basis L P m :=
    scaled_logGrids B.basis q hq hP hm hqP dvd_rfl L hL
  have hflag := GridsInducedCoordinates.adaptedIntegralBasis_isAdaptedFlag B
  have hB' : ChartSpec.RationalBasis B.basis T := fun i j l =>
    entryHeight_mono hMT (hB i j l)
  obtain ⟨Ystar, Bstar, hYL, hFYstar, _, hBstar, hRstar⟩ :=
    hbasis N d T X.toFilteredLieGroup L B.basis hs hT hB' hflag m P hmT hPT hLLog
  obtain ⟨Yplus, Bplus, hYU, hFYplus, _, hBplus, hRplus⟩ :=
    hbasis N d T X.toFilteredLieGroup U B.basis hs hT hB' hflag 1 P hT hPT hULog
  have filtration_eq (Y : FilteredNilmanifold N k) (h : ∀ i, Y.layer i = X.layer i) :
      Y.toFilteredLieGroup = X.toFilteredLieGroup := by
    cases X
    cases Y
    simpa only [FilteredNilmanifold.toFilteredLieGroup, FilteredLieGroup.mk.injEq] using funext h
  have hBKA : BoundedChange B.basis A K := by
    constructor
    · intro i j
      exact entryHeight_mono (hMT.trans hTK) (hA i j)
    · have hInv := GridsInducedCoordinates.boundedInverseBasis B.basis A hT
        (fun i j => entryHeight_mono hMT (hA i j))
      have hbound := (RationalOps.iteratedGrowth d W J d hW le_rfl).1.2.2.2.2.1
      intro i j
      exact entryHeight_mono (hbound.trans (budget_mono_depth hW (by omega))) (hInv i j)
  have htrans (C : Module.Basis (Fin d) ℝ N.Algebra)
      (hBC : BoundedChange B.basis C (budget d T Ca)) : BoundedChange A C H := by
    apply boundedChange_mono (RationalOps.iteratedGrowth d W (J + Ca + 2) d hW le_rfl).1.2.2.1
    exact changeHeight_trans A B.basis C hK ⟨hBKA.2, hBKA.1⟩
      (boundedChange_mono hGK hBC)
  refine ⟨Ystar, Yplus, Bstar, Bplus, filtration_eq _ hFYstar, filtration_eq _ hFYplus,
    by rwa [hYL], by rwa [hYU], ?_⟩
  dsimp only
  rw [hYL, hYU]
  refine ⟨hnorm, hfinite, ?_,
    boundedChange_mono (hGK.trans hKH) hBstar, boundedChange_mono (hGK.trans hKH) hBplus,
    htrans _ hBstar, htrans _ hBplus,
    (fun i j l => entryHeight_mono (hGK.trans hKH) (hRstar i j l)),
    (fun i j l => entryHeight_mono (hGK.trans hKH) (hRplus i j l)),
    ?_, ?_, commonPeriod N k X.toFilteredLieGroup L U hLU hnorm hfinite, ?_⟩
  · intro x hx
    have hxd (i : Fin d) : ∃ z : ℤ, x i = (z : ℝ) / (b : ℝ) := by
      obtain ⟨z, hz⟩ := hx i
      have hcast : (b : ℝ) ≠ 0 := by positivity
      exact ⟨z, (eq_div_iff hcast).mpr (by simpa [mul_comm] using hz)⟩
    exact ⟨(hU _).mpr (hbase b hb hbD _ (by
        unfold expCoords
        rw [(Bch.diffeomorphism N).1]
        intro i
        simpa only [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using hxd i)),
      (hU _).mpr (hchanged _ (by
        unfold expCoords
        rw [(Bch.diffeomorphism N).1]
        intro i
        simpa only [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using hxd i))⟩
  · have hle : m ^ d ≤ k.factorial * m ^ d := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    exact hindex.trans (hle.trans (hperiodT.trans (hTK.trans hKH)))
  · exact (Nat.mul_le_mul_left _ hindex).trans (hperiodT.trans (hTK.trans hKH))
  · obtain ⟨decode, hdecode⟩ := decodeCoefficientTables (k := k) (F := X.toFilteredLieGroup) E L hreduce
    refine ⟨E, m, hm, htableT.trans (hTK.trans hKH),
      boundedChange_mono (hTK.trans hKH) (scaledBasis_height B.basis q hq hT hqT), decode, ?_⟩
    intro p hp
    have hc (j : Fin (k + 1)) : p.coefficient j ∈ integerCoordinates E :=
      hp.elim (fun h => hbase b hb hbD _ (h j)) (fun h => hchanged _ (h j))
    change ∀ j i, ∃ z : ℤ, E.repr (p.coefficient j) i = (z : ℝ) at hc
    choose z hz using hc
    exact ⟨z, hz, hdecode p z hz⟩

end LocalUniformity.NormalSublattice
