import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.SymbolHomomorphism
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.SteinbergNormalForm
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.SymbolSurjectivity
import Batteries.Tactic.OpenPrivate
import Mathlib.GroupTheory.NoncommPiCoprod

/-! Surjectivity of Matsumoto's symbol map over an arbitrary field. -/

noncomputable section

universe u

namespace KTheoryFoundations.Milnor

open RootLifts SteinbergNormalForm

open private ker_project_le_center project_h_mul monomial_entries_pad diagonal_image_mul
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.RootLifts
open private conj_h diagonal_le_monomial h_mem_diagonal
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.SteinbergNormalForm

variable {F : Type u} [Field F]

private def symbolSubgroup (F : Type u) [Field F] : Subgroup (Steinberg F) :=
  Subgroup.closure {z | ∃ a b : Fˣ, z = (symbol a b : Steinberg F)}

private theorem symbolSubgroup_le_kernel : symbolSubgroup F ≤ K₂ F :=
  (Subgroup.closure_le _).mpr fun _ ⟨a, b, h⟩ => h ▸ (symbol a b).property

private theorem project_eq_one_of_kernel (z : K₂ F) : project (z : Steinberg F) = 1 := by
  change ((Steinberg.toElementary (z : Steinberg F) : Elementary F) : StableGL F) = 1
  have hz : Steinberg.toElementary (z : Steinberg F) = 1 := z.property
  rw [hz]
  rfl

private instance : (symbolSubgroup F).Normal :=
  Subgroup.normal_of_le_center fun z hz =>
    ker_project_le_center (show z ∈ project.ker from
      project_eq_one_of_kernel ⟨z, symbolSubgroup_le_kernel hz⟩)

private abbrev SymbolQuotient (F : Type u) [Field F] := Steinberg F ⧸ symbolSubgroup F

private def quotient (F : Type u) [Field F] : Steinberg F →* SymbolQuotient F :=
  QuotientGroup.mk' (symbolSubgroup F)

private def defect {i j : ℕ} (hij : i ≠ j) (a b : Fˣ) : Steinberg F :=
  h hij a * h hij b * (h hij (a * b))⁻¹

private theorem h_one {i j : ℕ} (hij : i ≠ j) : h hij (1 : Fˣ) = 1 := by
  change w hij 1 * w hij (-1) = 1
  rw [w_neg hij (1 : Fˣ), mul_inv_cancel]

private theorem defect_center {i j : ℕ} (hij : i ≠ j) (a b : Fˣ) :
    defect hij a b ∈ Subgroup.center (Steinberg F) := by
  apply ker_project_le_center
  rw [MonoidHom.mem_ker, defect, map_mul, map_inv, ← project_h_mul, mul_inv_cancel]

private theorem defect_reindex {g : Steinberg F} {σ : Equiv.Perm ℕ} {d : ℕ → Fˣ}
    (hg : HasMonomialImage g σ d) {i j : ℕ} (hij : i ≠ j) (hd : d i = d j) (a b : Fˣ) :
    defect hij a b = defect (σ.injective.ne hij) a b := by
  have hh (c : Fˣ) : (MulAut.conj g) (h hij c) = h (σ.injective.ne hij) c := by
    change g * h hij c * g⁻¹ = _
    rw [conj_h hg, hd, div_self', one_mul, h_one, inv_one, mul_one]
  calc
    defect hij a b = (MulAut.conj g) (defect hij a b) := by
      change _ = g * defect hij a b * g⁻¹
      rw [Subgroup.mem_center_iff.mp (defect_center hij a b) g, mul_inv_cancel_right]
    _ = defect (σ.injective.ne hij) a b := by
      simp only [defect, map_mul, map_inv, hh]

private theorem defect_move_left {i j k : ℕ} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (a b : Fˣ) : defect hij a b = defect hkj a b := by
  have hd : signedScale k i (1 : Fˣ) i = signedScale k i 1 j := by
    simp [Specs.RootLifts.signedScale, hki.symm, hkj.symm, hij.symm]
  have e := defect_reindex (w_image hki (1 : Fˣ)) hij hd a b
  simpa only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hkj.symm hij.symm] using e

private theorem defect_move_right {i j k : ℕ} (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k)
    (a b : Fˣ) : defect hij a b = defect hik a b := by
  have hd : signedScale k j (1 : Fˣ) i = signedScale k j 1 j := by
    simp [Specs.RootLifts.signedScale, hik, hij, hkj.symm]
  have e := defect_reindex (w_image hkj (1 : Fˣ)) hij hd a b
  simpa only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hik hij] using e

/-- A fresh coordinate lets both endpoints move without rescaling the root. -/
private theorem all_defects {i j : ℕ} (hij : i ≠ j) (a b : Fˣ) :
    defect hij a b = (symbol a b : Steinberg F) := by
  let k := max (max i j) 1 + 1
  have hk0 : k ≠ 0 := by dsimp [k]; omega
  have hk1 : k ≠ 1 := by dsimp [k]; omega
  have hki : k ≠ i := by dsimp [k]; omega
  have hkj : k ≠ j := by dsimp [k]; omega
  rw [symbol_defect a b]
  change defect hij a b = defect (show (0 : ℕ) ≠ 1 by decide) a b
  rw [defect_move_left (by decide : (0 : ℕ) ≠ 1) hk0 hk1]
  by_cases hj : j = 1
  · subst j
    exact (defect_move_left hk1 hki.symm hij a b).symm
  · rw [defect_move_right hk1 hj hkj, defect_move_left hkj hki.symm hij]

private theorem quotient_h_mul {i j : ℕ} (hij : i ≠ j) (a b : Fˣ) :
    quotient F (h hij a) * quotient F (h hij b) = quotient F (h hij (a * b)) := by
  have hz : quotient F (defect hij a b) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [all_defects]
    exact Subgroup.subset_closure ⟨a, b, rfl⟩
  rw [defect, map_mul, map_mul, map_inv] at hz
  exact mul_inv_eq_one.mp hz

private def diagonalLift {i j : ℕ} (hij : i ≠ j) : Fˣ →* SymbolQuotient F where
  toFun a := quotient F (h hij a)
  map_one' := by rw [h_one, map_one]
  map_mul' a b := (quotient_h_mul hij a b).symm

private theorem diagonalLift_commute {i j k l : ℕ} (hij : i ≠ j) (hkl : k ≠ l) (a b : Fˣ) :
    Commute (diagonalLift hij a) (diagonalLift hkl b) := by
  let d := diagonalScale i j a
  have e : h hij a * h hkl b * (h hij a)⁻¹ =
      h hkl (d k / d l * b) * (h hkl (d k / d l))⁻¹ :=
    conj_h (h_image hij a) hkl b
  have e' := congrArg (quotient F) e
  simp only [map_mul, map_inv] at e'
  change diagonalLift hij a * diagonalLift hkl b * (diagonalLift hij a)⁻¹ =
    diagonalLift hkl (d k / d l * b) * (diagonalLift hkl (d k / d l))⁻¹ at e'
  rw [mul_comm (d k / d l) b, map_mul, mul_inv_cancel_right] at e'
  exact eq_mul_of_mul_inv_eq e'

private theorem diagonalLift_ratio {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : Fˣ) : diagonalLift hik a * (diagonalLift hjk a)⁻¹ = diagonalLift hij a := by
  let W := w hij (1 : Fˣ)
  have hconj : W * h hjk a * W⁻¹ = h hik a := by
    have e := conj_h (w_image hij (1 : Fˣ)) hjk a
    have h1 : signedScale i j (1 : Fˣ) j / signedScale i j 1 k = 1 := by
      simp [Specs.RootLifts.signedScale, hij.symm, hik.symm, hjk.symm]
    rw [h1, one_mul] at e
    simpa only [W, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
      h_one, inv_one, mul_one] using e
  have hw : h hjk a * W⁻¹ * (h hjk a)⁻¹ = w hij (-a⁻¹) := by
    rw [← w_neg]
    have e := conj_w (h_image hjk a) hij (-1)
    simpa [W, Specs.RootLifts.diagonalScale, hij, hik, hjk] using e
  have hw' : W * w hij (-a⁻¹) * W⁻¹ = w hij (-a) := by
    have e := conj_w (w_image hij (1 : Fˣ)) hij (-a⁻¹)
    have h1 : signedScale i j (1 : Fˣ) i / signedScale i j 1 j * -a⁻¹ = a⁻¹ := by
      simp [Specs.RootLifts.signedScale, hij.symm]
    rw [h1] at e
    have er := w_reverse hij (-a)
    rw [inv_neg, neg_neg] at er
    simpa only [W, Equiv.swap_apply_left, Equiv.swap_apply_right, er] using e
  have e : h hik a * (h hjk a)⁻¹ = h hij (-a) * (h hij (-1))⁻¹ := by
    calc
      _ = W * (h hjk a * W⁻¹ * (h hjk a)⁻¹) := by rw [← hconj]; group
      _ = W * w hij (-a⁻¹) := by rw [hw]
      _ = w hij (-a) * W := eq_mul_of_mul_inv_eq hw'
      _ = _ := ?_
    change w hij (-a) * w hij 1 = (w hij (-a) * w hij (-1)) *
      (w hij (-1) * w hij (-1))⁻¹
    have hneg : w hij (-1 : Fˣ) = (w hij (1 : Fˣ))⁻¹ := w_neg hij 1
    rw [hneg]
    group
  have e' := congrArg (quotient F) e
  simp only [map_mul, map_inv] at e'
  change diagonalLift hik a * (diagonalLift hjk a)⁻¹ =
    diagonalLift hij (-a) * (diagonalLift hij (-1))⁻¹ at e'
  rwa [← mul_neg_one, map_mul, mul_inv_cancel_right] at e'

/-! A diagonal lift in a given block has well-defined unit coordinates. -/

private theorem diagonal_image_unique {g q : Steinberg F} {d e : ℕ → Fˣ}
    (hg : HasMonomialImage g 1 d) (hq : HasMonomialImage q 1 e)
    (heq : project g = project q) : d = e := by
  obtain ⟨n, A, hA, hAo, hAe⟩ := hg
  obtain ⟨m, B, hB, hBo, hBe⟩ := hq
  funext k
  let s := max (max n m) (k + 1)
  have hns : n ≤ s := (le_max_left n m).trans (le_max_left _ _)
  have hms : m ≤ s := (le_max_right n m).trans (le_max_left _ _)
  let t : Fin s := ⟨k, (Nat.lt_succ_self k).trans_le (le_max_right _ _)⟩
  rw [hA, hB, ← StableGL.ofFinite_blockGL hns A, ← StableGL.ofFinite_blockGL hms B] at heq
  have hAB := StableGL.ofFinite_injective s heq
  have hm := congrArg (fun C : FiniteGL F s => C.val t t) hAB
  rw [monomial_entries_pad hns A hAo hAe, monomial_entries_pad hms B hBo hBe] at hm
  exact Units.ext (by simpa [t] using hm)

private theorem diagonal_has_image {n : ℕ} (hn : 3 ≤ n) (g : diagonal F n) :
    ∃ d, HasMonomialImage g.val 1 d := by
  obtain ⟨π, _, himage, hker⟩ := permutation_projection (F := F) n hn
  let m : monomial F n := ⟨g.val, diagonal_le_monomial n g.property⟩
  have hm := (hker m).mpr g.property
  simpa only [hm, Subgroup.coe_one] using himage m

private theorem one_diagonal_image : HasMonomialImage (1 : Steinberg F) 1 (fun _ => 1) := by
  refine ⟨1, 1, by rw [map_one, map_one], fun _ _ => ⟨rfl, rfl⟩, ?_⟩
  intro i j
  change (1 : Matrix (Fin 1) (Fin 1) F) i j = if i.val = j.val then 1 else 0
  simp [Matrix.one_apply, Fin.ext_iff]

private def diagonalCoordinates {n : ℕ} (hn : 3 ≤ n) : diagonal F n →* (Fin n → Fˣ) where
  toFun g k := (diagonal_has_image hn g).choose k
  map_one' := by
    have e := diagonal_image_unique (diagonal_has_image (F := F) hn 1).choose_spec
      one_diagonal_image rfl
    funext k
    exact congrFun e k
  map_mul' g q := by
    have e := diagonal_image_unique (diagonal_has_image hn (g * q)).choose_spec
      (diagonal_image_mul (diagonal_has_image hn g).choose_spec
        (diagonal_has_image hn q).choose_spec) rfl
    funext k
    exact congrFun e k

private def liftCoordinates (F : Type u) [Field F] (n : ℕ) :
    (Fin n → Fˣ) →* SymbolQuotient F :=
  MonoidHom.noncommPiCoprod
    (fun i : Fin n => diagonalLift (Nat.ne_of_lt i.isLt))
    (fun _ _ _ a b => diagonalLift_commute _ _ a b)

/-- The quotient class is the product of the lifts at the fixed outside coordinate `n`. -/
private theorem quotient_eq_coordinates {n : ℕ} (hn : 3 ≤ n) (g : diagonal F n) :
    quotient F g.val = liftCoordinates F n (diagonalCoordinates hn g) := by
  let lhs : diagonal F n →* SymbolQuotient F := (quotient F).comp (diagonal F n).subtype
  let rhs : diagonal F n →* SymbolQuotient F := (liftCoordinates F n).comp (diagonalCoordinates hn)
  change lhs g = rhs g
  refine Subgroup.closure_induction
    (p := fun v hv => lhs ⟨v, hv⟩ = rhs ⟨v, hv⟩) ?_ ?_ ?_ ?_ g.property
  · rintro v ⟨i, j, hi, hj, hij, a, rfl⟩
    let p : Fin n := ⟨i, hi⟩
    let q : Fin n := ⟨j, hj⟩
    let v : diagonal F n := ⟨h hij a, h_mem_diagonal hi hj hij a⟩
    change diagonalLift hij a = liftCoordinates F n (diagonalCoordinates hn v)
    have he := diagonal_image_unique (diagonal_has_image hn v).choose_spec (h_image hij a) rfl
    have e : diagonalCoordinates hn v = Pi.mulSingle p a * (Pi.mulSingle q a)⁻¹ := by
      funext k
      change (diagonal_has_image hn v).choose k = _
      rw [he]
      simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_apply, Specs.RootLifts.diagonalScale,
        Fin.ext_iff, p, q]
      by_cases hki : k.val = i
      · simp [hki, hij]
      · by_cases hkj : k.val = j
        · simp [hkj, hij.symm]
        · simp [hki, hkj]
    have single (r : Fin n) :
        liftCoordinates F n (Pi.mulSingle r a) = diagonalLift r.isLt.ne a :=
      MonoidHom.noncommPiCoprod_mulSingle _ _ _
    rw [e, map_mul, map_inv, single, single]
    exact (diagonalLift_ratio hij hi.ne hj.ne a).symm
  · change lhs 1 = rhs 1
    rw [map_one, map_one]
  · intro x y hx hy ex ey
    change lhs (⟨x, hx⟩ * ⟨y, hy⟩) = rhs (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, map_mul, ex, ey]
  · intro x hx ex
    change lhs (⟨x, hx⟩⁻¹) = rhs (⟨x, hx⟩⁻¹)
    rw [map_inv, map_inv, ex]

/-- The central kernel is generated by the prescribed commutators of diagonal lifts. -/
theorem kernel_generated_by_symbols : Specs.SymbolSurjectivity.KernelGeneratedBySymbols := by
  intro F _
  change symbolSubgroup F = K₂ F
  apply le_antisymm symbolSubgroup_le_kernel
  intro z hz
  obtain ⟨n, hn, hdiag⟩ := kernel_reduction (⟨z, hz⟩ : K₂ F)
  let g : diagonal F n := ⟨z, hdiag⟩
  have hg : project (g : Steinberg F) = 1 := project_eq_one_of_kernel ⟨z, hz⟩
  have he := diagonal_image_unique (diagonal_has_image hn g).choose_spec one_diagonal_image
    (hg.trans (map_one project).symm)
  have hd : diagonalCoordinates hn g = 1 := by
    funext k
    exact congrFun he k
  apply (QuotientGroup.eq_one_iff z).mp
  change quotient F g.val = 1
  rw [quotient_eq_coordinates hn g, hd, map_one]

/-- The comparison homomorphism sending Milnor symbols to Steinberg symbols is onto. -/
theorem symbolMap_surjective : Specs.SymbolSurjectivity.SymbolMapSurjective := by
  intro F _
  let f : Multiplicative (MilnorK F 2) →* Steinberg F :=
    (K₂ F).subtype.comp (symbolMap F).toMultiplicative
  have hr : K₂ F ≤ f.range := by
    have he : symbolSubgroup F = K₂ F := kernel_generated_by_symbols F
    rw [← he]
    refine (Subgroup.closure_le _).mpr ?_
    rintro z ⟨a, b, rfl⟩
    let t : Fin 2 → Fˣ := ![a, b]
    refine ⟨Multiplicative.ofAdd (MilnorAlgebra.symbol F t), ?_⟩
    change ((symbolMap F (MilnorAlgebra.symbol F t)).toMul : Steinberg F) = _
    simp [t, symbolMap_symbol]
  intro z
  obtain ⟨x, hx⟩ := hr z.toMul.property
  refine ⟨x.toAdd, Additive.toMul.injective (Subtype.ext ?_)⟩
  exact hx

end KTheoryFoundations.Milnor
