import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.StableSteinbergPresentation
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.RootLifts
import MathGenome.Internal.GroupTheorySupplement.ALG02GroupTheory.Extensions.SteinbergCentrality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group

/-! Monomial conjugation and the Steinberg relation in the stable Steinberg group. -/

noncomputable section

universe u

namespace KTheoryFoundations.Milnor.RootLifts

open ALG02GroupTheory.Extensions
open scoped commutatorElement

abbrev x := @Specs.RootLifts.x
abbrev w := @Specs.RootLifts.w
abbrev h := @Specs.RootLifts.h
abbrev project := @Specs.RootLifts.project
abbrev HasMonomialImage := @Specs.RootLifts.HasMonomialImage
abbrev signedScale := @Specs.RootLifts.signedScale
abbrev diagonalScale := @Specs.RootLifts.diagonalScale
abbrev symbol := @Specs.RootLifts.symbol

variable {F : Type u} [Field F]

theorem x_add {i j : ℕ} (hij : i ≠ j) (a b : F) :
    x hij a * x hij b = x hij (a + b) :=
  (StableSteinberg.steinberg_satisfiesRelations (R := F)).1 i j hij a b

@[simp] theorem x_zero {i j : ℕ} (hij : i ≠ j) : x hij (0 : F) = 1 := by
  have e := x_add hij (0 : F) 0
  rw [add_zero] at e
  exact mul_left_cancel (e.trans (mul_one _).symm)

@[simp] theorem x_neg {i j : ℕ} (hij : i ≠ j) (a : F) :
    x hij (-a) = (x hij a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [x_add, neg_add_cancel, x_zero]

theorem x_chain {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (a b : F) : ⁅x hij a, x hjk b⁆ = x hik (a * b) :=
  (StableSteinberg.steinberg_satisfiesRelations (R := F)).2.2 i j k hij hjk hik a b

theorem project_x {n i j : ℕ} (hij : i ≠ j) (hi : i < n) (hj : j < n) (t : F) :
    project (x hij t) = StableGL.ofFinite n
      (finiteTransvection ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (congrArg Fin.val e)) t) := by
  change ((Steinberg.toElementary (Steinberg.generator ⟨i, j, hij, t⟩) : Elementary F) :
    StableGL F) = _
  rw [Steinberg.toElementary_generator]
  exact StableSteinberg.transvection_eq_ofFinite ⟨i, j, hij, t⟩ hi hj

private def finiteW {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a : Fˣ) : FiniteGL F n :=
  finiteTransvection i j hij (a : F) *
    finiteTransvection j i hij.symm (-(↑(a⁻¹) : F)) *
    finiteTransvection i j hij (a : F)

private theorem finiteW_val {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a : Fˣ) :
    (finiteW i j hij a).val = 1 + Matrix.single i j (a : F) +
      Matrix.single j i (-(↑(a⁻¹) : F)) + Matrix.single i i (-1) + Matrix.single j j (-1) := by
  have ha : (a : F) * (↑(a⁻¹) : F) = 1 := a.val_inv
  have ha' : (↑(a⁻¹) : F) * (a : F) = 1 := a.inv_val
  change (1 + Matrix.single i j (a : F)) * (1 + Matrix.single j i (-(↑(a⁻¹) : F))) *
    (1 + Matrix.single i j (a : F)) = _
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm _, ha, ha', add_zero,
    mul_neg, neg_mul, ← Matrix.single_neg]
  abel

private theorem finiteW_apply {n : ℕ} {i j : ℕ} (hij : i ≠ j) (hi : i < n) (hj : j < n)
    (a : Fˣ) (p q : Fin n) :
    (finiteW ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (congrArg Fin.val e)) a).val p q =
      if (p : ℕ) = Equiv.swap i j q then (signedScale i j a q : F) else 0 := by
  rw [finiteW_val]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Fin.ext_iff,
    Specs.RootLifts.signedScale]
  by_cases hqi : (q : ℕ) = i
  · simp only [hqi, Equiv.swap_apply_left, ite_true, Units.val_neg]
    by_cases hpj : (p : ℕ) = j <;> by_cases hpi : (p : ℕ) = i <;>
      simp_all [eq_comm]
  · by_cases hqj : (q : ℕ) = j
    · simp only [hqj, Equiv.swap_apply_right, ite_true]
      by_cases hpj : (p : ℕ) = j <;> by_cases hpi : (p : ℕ) = i <;>
        simp_all [eq_comm]
    · rw [Equiv.swap_apply_of_ne_of_ne hqi hqj]
      simp [hqi, hqj, Ne.symm hqi, Ne.symm hqj]

private theorem project_w {n i j : ℕ} (hij : i ≠ j) (hi : i < n) (hj : j < n) (a : Fˣ) :
    project (w hij a) = StableGL.ofFinite n
      (finiteW ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (congrArg Fin.val e)) a) := by
  unfold w Specs.RootLifts.w
  simp only [map_mul, project_x hij hi hj, project_x hij.symm hj hi, finiteW]

theorem w_image {i j : ℕ} (hij : i ≠ j) (a : Fˣ) :
    HasMonomialImage (w hij a) (Equiv.swap i j) (signedScale i j a) := by
  let n := max i j + 1
  have hi : i < n := by dsimp [n]; omega
  have hj : j < n := by dsimp [n]; omega
  refine ⟨n, _, project_w hij hi hj a, ?_, finiteW_apply hij hi hj a⟩
  intro k hk
  have hki : k ≠ i := by omega
  have hkj : k ≠ j := by omega
  exact ⟨Equiv.swap_apply_of_ne_of_ne hki hkj, by simp [signedScale, Specs.RootLifts.signedScale, hki, hkj]⟩

private theorem mul_apply_of_column {n : ℕ} (A B : Matrix (Fin n) (Fin n) F)
    (p q r : Fin n) (b : F) (hb : ∀ k, B k q = if k = r then b else 0) :
    (A * B) p q = A p r * b := by
  simp [Matrix.mul_apply, hb, mul_ite]

private theorem perm_lt_iff {σ : Equiv.Perm ℕ} {n : ℕ}
    (hσ : ∀ k, n ≤ k → σ k = k) (k : ℕ) : σ k < n ↔ k < n := by
  constructor
  · intro hk
    by_contra! hkn
    rw [hσ k hkn] at hk
    omega
  · intro hk
    by_contra! hkn
    have e : σ (σ k) = σ k := hσ _ hkn
    have h := σ.injective e
    omega

private theorem monomial_entries_pad {σ : Equiv.Perm ℕ} {d : ℕ → Fˣ} {n m : ℕ}
    (hnm : n ≤ m) (A : FiniteGL F n)
    (hout : ∀ k, n ≤ k → σ k = k ∧ d k = 1)
    (hA : ∀ p q : Fin n, A.val p q = if (p : ℕ) = σ q then (d q : F) else 0)
    (p q : Fin m) :
    (blockGL hnm A).val p q = if (p : ℕ) = σ q then (d q : F) else 0 := by
  rw [blockGL_apply]
  by_cases hp : (p : ℕ) < n <;> by_cases hq : (q : ℕ) < n
  · simp [hp, hq, hA]
  · obtain ⟨hs, hd⟩ := hout q (Nat.le_of_not_gt hq)
    have hpq : (p : ℕ) ≠ q := by omega
    simp [hp, hq, hs, hpq]
  · have hsq := (perm_lt_iff (fun k hk => (hout k hk).1) q).2 hq
    have hpq : (p : ℕ) ≠ σ q := by omega
    simp [hp, hq, hpq]
  · obtain ⟨hs, hd⟩ := hout q (Nat.le_of_not_gt hq)
    simp [hp, hq, hs, hd, Matrix.one_apply, Fin.ext_iff]

theorem h_image {i j : ℕ} (hij : i ≠ j) (a : Fˣ) :
    HasMonomialImage (h hij a) 1 (diagonalScale i j a) := by
  let n := max i j + 1
  have hi : i < n := by dsimp [n]; omega
  have hj : j < n := by dsimp [n]; omega
  let σ := Equiv.swap i j
  have hout (k : ℕ) (hk : n ≤ k) : σ k = k := by
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  let W := finiteW (F := F) ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (congrArg Fin.val e))
  refine ⟨n, W a * W (-1), ?_, ?_, ?_⟩
  · unfold h Specs.RootLifts.h
    simp only [map_mul, project_w hij hi hj, W]
  · intro k hk
    have hki : k ≠ i := by omega
    have hkj : k ≠ j := by omega
    exact ⟨rfl, by simp [diagonalScale, Specs.RootLifts.diagonalScale, hki, hkj]⟩
  · intro p q
    let r : Fin n := ⟨σ q, (perm_lt_iff hout q).2 q.isLt⟩
    change (_ * _ : Matrix (Fin n) (Fin n) F) p q = _
    rw [mul_apply_of_column _ _ p q r (↑(signedScale i j (-1 : Fˣ) q) : F)]
    · rw [finiteW_apply hij hi hj]
      have hr : Equiv.swap i j (r : ℕ) = q := Equiv.swap_apply_self i j q
      simp only [hr, Equiv.Perm.one_apply, ite_mul, zero_mul]
      congr 1
      change (signedScale i j a (σ q) : F) * (↑(signedScale i j (-1 : Fˣ) q) : F) =
        (diagonalScale i j a q : F)
      by_cases hqi : (q : ℕ) = i
      · simp [σ, hqi, Ne.symm hij, signedScale, Specs.RootLifts.signedScale,
          diagonalScale, Specs.RootLifts.diagonalScale]
      · by_cases hqj : (q : ℕ) = j
        · simp [σ, hqj, Ne.symm hij, signedScale, Specs.RootLifts.signedScale,
            diagonalScale, Specs.RootLifts.diagonalScale]
        · simp [σ, Equiv.swap_apply_of_ne_of_ne hqi hqj, hqi, hqj,
            signedScale, Specs.RootLifts.signedScale, diagonalScale, Specs.RootLifts.diagonalScale]
    · intro k
      rw [finiteW_apply hij hi hj]
      by_cases hk : k = r
      · subst k
        simp [r, σ]
      · have hk' : (k : ℕ) ≠ σ q := fun e => hk (Fin.ext e)
        simp [hk, hk', ← show σ = Equiv.swap i j from rfl]

private theorem ker_project_le_center : (project (F := F)).ker ≤ Subgroup.center (Steinberg F) := by
  intro g hg
  apply (isCentralExtension_iff_ker_le_center (StableSteinberg.steinbergExtension F)).mp
    (StableSteinberg.steinbergExtension_isCentral F)
  apply (ElementarySubgroup F).subtype_injective
  exact (MonoidHom.mem_ker.mp hg).trans (map_one _).symm

private theorem center_of_same_image {g g' : Steinberg F} (e : project g = project g') :
    g'⁻¹ * g ∈ Subgroup.center (Steinberg F) := by
  apply ker_project_le_center
  rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]

theorem comm_of_lifts {g g' q q' : Steinberg F}
    (eg : project g = project g') (eq : project q = project q') : ⁅g, q⁆ = ⁅g', q'⁆ := by
  have hgc := Subgroup.mem_center_iff.mp (center_of_same_image eg)
  have hqc := Subgroup.mem_center_iff.mp (center_of_same_image eq)
  calc
    ⁅g, q⁆ = ⁅g' * (g'⁻¹ * g), q⁆ := by rw [mul_inv_cancel_left]
    _ = ⁅g', q⁆ := by
      rw [commutatorElement_mul_left_eq_conj_mul, commutatorElement_eq_one_iff_mul_comm.mpr (hgc q).symm]
      simp
    _ = ⁅g', q' * (q'⁻¹ * q)⁆ := by rw [mul_inv_cancel_left]
    _ = ⁅g', q'⁆ := by
      rw [commutatorElement_mul_right_eq_mul_conj, commutatorElement_eq_one_iff_mul_comm.mpr (hqc g')]
      simp

private theorem project_conj_root {g : Steinberg F} {σ : Equiv.Perm ℕ} {d : ℕ → Fˣ}
    (hg : HasMonomialImage g σ d) {i j : ℕ} (hij : i ≠ j) (t : F) :
    project (g * x hij t * g⁻¹) = project (x (σ.injective.ne hij) ((d i : F) / (d j : F) * t)) := by
  obtain ⟨n, A, hg, hout, hA⟩ := hg
  let m := max n (max i j + 1)
  have hnm : n ≤ m := le_max_left _ _
  have hi : i < m := by dsimp [m]; omega
  have hj : j < m := by dsimp [m]; omega
  have hσ (k : ℕ) (hk : m ≤ k) : σ k = k := (hout k (hnm.trans hk)).1
  have his := (perm_lt_iff hσ i).2 hi
  have hjs := (perm_lt_iff hσ j).2 hj
  let B := blockGL hnm A
  have hB := monomial_entries_pad hnm A hout hA
  simp only [map_mul, map_inv, hg, project_x hij hi hj, project_x (σ.injective.ne hij) his hjs]
  apply mul_inv_eq_iff_eq_mul.mpr
  rw [← StableGL.ofFinite_blockGL hnm A, ← map_mul, ← map_mul]
  apply congrArg (StableGL.ofFinite m)
  apply Units.ext
  let I : Fin m := ⟨i, hi⟩
  let J : Fin m := ⟨j, hj⟩
  let Is : Fin m := ⟨σ i, his⟩
  let Js : Fin m := ⟨σ j, hjs⟩
  change B.val * (1 + Matrix.single I J t) =
    (1 + Matrix.single Is Js ((d i : F) / (d j : F) * t)) * B.val
  rw [mul_add, add_mul, mul_one, one_mul]
  ext p q
  simp only [Matrix.add_apply]
  apply congrArg (B.val p q + ·)
  by_cases hp : p = Is <;> by_cases hq : q = J
  · subst p
    subst q
    rw [Matrix.mul_single_apply_same, Matrix.single_mul_apply_same, hB, hB]
    simp only [I, J, Is, Js, ite_true]
    field_simp [Units.ne_zero]
  · subst p
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hq, Matrix.single_mul_apply_same, hB]
    have hq' : σ j ≠ σ q := fun e => hq (Fin.ext (σ.injective e).symm)
    simp [Js, hq']
  · subst q
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hp, Matrix.mul_single_apply_same, hB]
    have hp' : (p : ℕ) ≠ σ i := fun e => hp (Fin.ext e)
    simp [I, hp']
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hq, Matrix.single_mul_apply_of_ne _ _ _ _ _ hp]

theorem conj_root {g : Steinberg F} {σ : Equiv.Perm ℕ} {d : ℕ → Fˣ}
    (hg : HasMonomialImage g σ d) {i j : ℕ} (hij : i ≠ j) (t : F) :
    g * x hij t * g⁻¹ = x (σ.injective.ne hij) ((d i : F) / (d j : F) * t) := by
  obtain ⟨n, A, hgA, hout, hA⟩ := hg
  let k := max n (max i j + 1)
  have hik : i ≠ k := by dsimp [k]; omega
  have hkj : k ≠ j := by dsimp [k]; omega
  have hdk : d k = 1 := (hout k (le_max_left _ _)).2
  have hg' : HasMonomialImage g σ d := ⟨n, A, hgA, hout, hA⟩
  have e₁ := project_conj_root hg' hik t
  have e₂ := project_conj_root hg' hkj (1 : F)
  have hc := map_commutatorElement (MulAut.conj g) (x hik t) (x hkj (1 : F))
  change g * ⁅x hik t, x hkj (1 : F)⁆ * g⁻¹ =
    ⁅g * x hik t * g⁻¹, g * x hkj (1 : F) * g⁻¹⁆ at hc
  rw [x_chain hik hkj hij, mul_one] at hc
  rw [hc, comm_of_lifts e₁ e₂, x_chain (σ.injective.ne hik) (σ.injective.ne hkj)
    (σ.injective.ne hij), hdk]
  congr 1
  simp only [Units.val_one, div_one, mul_one]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem conj_w {g : Steinberg F} {σ : Equiv.Perm ℕ} {d : ℕ → Fˣ}
    (hg : HasMonomialImage g σ d) {i j : ℕ} (hij : i ≠ j) (a : Fˣ) :
    g * w hij a * g⁻¹ = w (σ.injective.ne hij) (d i / d j * a) := by
  change (MulAut.conj g) (w hij a) = _
  simp only [w, Specs.RootLifts.w, map_mul]
  rw [show (MulAut.conj g) (x hij (a : F)) = _ from conj_root hg hij (a : F),
    show (MulAut.conj g) (x hij.symm (-(↑(a⁻¹) : F))) = _ from
      conj_root hg hij.symm (-(↑(a⁻¹) : F))]
  simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val, mul_inv_rev,
    inv_div, ← neg_mul, mul_comm ((d j : F) / (d i : F))]

theorem w_neg {i j : ℕ} (hij : i ≠ j) (a : Fˣ) : w hij (-a) = (w hij a)⁻¹ := by
  simp only [w, Specs.RootLifts.w, Units.val_neg, inv_neg, neg_neg, mul_inv_rev, ← x_neg, mul_assoc]

private theorem w_reverse_word {i j : ℕ} (hij : i ≠ j) (a : Fˣ) :
    w hij a = x hij.symm (-(↑(a⁻¹) : F)) * x hij (a : F) * x hij.symm (-(↑(a⁻¹) : F)) := by
  have e := conj_root (w_image hij a) hij (a : F)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, signedScale,
    Specs.RootLifts.signedScale, ite_true, ite_eq_right (Ne.symm hij), Units.val_neg] at e
  rw [div_mul_cancel₀ _ (Units.ne_zero a)] at e
  apply (mul_left_inj (x hij (a : F))).mp
  calc
    w hij a * x hij (a : F) = x hij.symm (-(↑(a⁻¹) : F)) * w hij a :=
      mul_inv_eq_iff_eq_mul.mp e
    _ = _ := by simp only [w, Specs.RootLifts.w, mul_assoc]

theorem w_reverse {i j : ℕ} (hij : i ≠ j) (a : Fˣ) : w hij.symm (-a⁻¹) = w hij a := by
  rw [w_reverse_word hij a]
  simp only [w, Specs.RootLifts.w, Units.val_neg, inv_neg, inv_inv, neg_neg]

theorem rank_one {i j : ℕ} (hij : i ≠ j) (a b : Fˣ) (hab : (a : F) + (b : F) = 1) :
    w hij a * w hij (-1) * w hij b = w hij (a * b) := by
  have hleft : w hij a * x hij.symm (1 : F) = x hij (-(a : F)^2) * w hij a := by
    apply mul_inv_eq_iff_eq_mul.mp
    have e := conj_root (w_image hij a) hij.symm (1 : F)
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, signedScale,
      Specs.RootLifts.signedScale, ite_true, ite_eq_right (Ne.symm hij), Units.val_neg, mul_one,
      Units.val_inv_eq_inv_val, div_neg, div_inv_eq_mul] at e
    simpa only [pow_two] using e
  have hright : x hij.symm (1 : F) * w hij b = w hij b * x hij (-(b : F)^2) := by
    symm
    apply mul_inv_eq_iff_eq_mul.mp
    have e := conj_root (w_image hij b) hij (-(b : F)^2)
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, signedScale,
      Specs.RootLifts.signedScale, ite_true, ite_eq_right (Ne.symm hij), Units.val_neg,
      Units.val_inv_eq_inv_val, neg_div, neg_mul, mul_neg, neg_neg] at e
    have hb : (b : F)⁻¹ / (b : F) * (b : F)^2 = 1 := by
      field_simp [Units.ne_zero]
    simpa only [hb] using e
  have hw₁ : w hij (-1 : Fˣ) = x hij.symm 1 * x hij (-1) * x hij.symm 1 := by
    simpa using w_reverse_word hij (-1 : Fˣ)
  have hmiddle : (a : F) + (-1) + (b : F) = 0 := by
    linear_combination hab
  have hfirst : -(a : F)^2 + a = (a : F) * b := by
    linear_combination -(a : F) * hab
  have hlast : (b : F) + -(b : F)^2 = (a : F) * b := by
    linear_combination -(b : F) * hab
  have hinv : -(↑(a⁻¹) : F) + -(↑(b⁻¹) : F) = -(↑((a * b)⁻¹) : F) := by
    simp only [Units.val_inv_eq_inv_val, Units.val_mul]
    field_simp [Units.ne_zero]
    linear_combination -hab
  calc
    w hij a * w hij (-1) * w hij b =
        (w hij a * x hij.symm 1) * x hij (-1) * (x hij.symm 1 * w hij b) := by
      rw [hw₁]
      simp only [mul_assoc]
    _ = x hij (-(a : F)^2) * w hij a * x hij (-1) * w hij b * x hij (-(b : F)^2) := by
      rw [hleft, hright]
      simp only [mul_assoc]
    _ = (x hij (-(a : F)^2) * x hij (a : F)) * x hij.symm (-(↑(a⁻¹) : F)) *
        ((x hij (a : F) * x hij (-1)) * x hij (b : F)) * x hij.symm (-(↑(b⁻¹) : F)) *
        (x hij (b : F) * x hij (-(b : F)^2)) := by
      simp only [w, Specs.RootLifts.w, mul_assoc]
    _ = w hij (a * b) := by
      rw [x_add, x_add, x_add, x_add, hfirst, hmiddle, hlast, x_zero, mul_one,
        mul_assoc (x hij _) (x hij.symm _) (x hij.symm _), x_add, hinv]
      rfl

private theorem project_eq_of_monomial {g q : Steinberg F} {σ : Equiv.Perm ℕ} {d : ℕ → Fˣ}
    (hg : HasMonomialImage g σ d) (hq : HasMonomialImage q σ d) : project g = project q := by
  obtain ⟨n, A, hA, hd, hAe⟩ := hg
  obtain ⟨m, B, hB, he, hBe⟩ := hq
  let k := max n m
  have hn : n ≤ k := le_max_left _ _
  have hm : m ≤ k := le_max_right _ _
  rw [hA, hB, ← StableGL.ofFinite_blockGL hn A, ← StableGL.ofFinite_blockGL hm B]
  apply congrArg (StableGL.ofFinite k)
  apply Units.ext
  ext p q
  rw [monomial_entries_pad hn A hd hAe, monomial_entries_pad hm B he hBe]

private theorem diagonal_image_mul {g q : Steinberg F} {d e : ℕ → Fˣ}
    (hg : HasMonomialImage g 1 d) (hq : HasMonomialImage q 1 e) :
    HasMonomialImage (g * q) 1 (fun k => d k * e k) := by
  obtain ⟨n, A, hA, hd, hAe⟩ := hg
  obtain ⟨m, B, hB, he, hBe⟩ := hq
  let k := max n m
  have hn : n ≤ k := le_max_left _ _
  have hm : m ≤ k := le_max_right _ _
  refine ⟨k, blockGL hn A * blockGL hm B, ?_, ?_, ?_⟩
  · rw [map_mul, hA, hB, ← StableGL.ofFinite_blockGL hn A,
      ← StableGL.ofFinite_blockGL hm B, map_mul]
  · intro l hl
    refine ⟨rfl, ?_⟩
    change d l * e l = 1
    rw [(hd l (hn.trans hl)).2, (he l (hm.trans hl)).2, mul_one]
  · intro p q
    rw [Units.val_mul]
    rw [mul_apply_of_column _ _ p q q (e q : F)]
    · rw [monomial_entries_pad hn A hd hAe]
      simp only [Equiv.Perm.one_apply, Units.val_mul]
      by_cases hpq : (p : ℕ) = q <;> simp [hpq]
    · intro j
      rw [monomial_entries_pad hm B he hBe]
      simp only [Equiv.Perm.one_apply]
      by_cases hjq : j = q
      · subst j
        simp
      · have hjq' : (j : ℕ) ≠ q := fun e => hjq (Fin.ext e)
        simp [hjq, hjq']

private theorem commute_diagonal_images {g q : Steinberg F} {d e : ℕ → Fˣ}
    (hg : HasMonomialImage g 1 d) (hq : HasMonomialImage q 1 e) :
    Commute (project g) (project q) := by
  have heq := project_eq_of_monomial (diagonal_image_mul hg hq)
    (by simpa only [mul_comm (d _) (e _)] using diagonal_image_mul hq hg)
  show project g * project q = project q * project g
  simpa only [map_mul] using heq

private theorem project_h_mul {i j : ℕ} (hij : i ≠ j) (a b : Fˣ) :
    project (h hij (a * b)) = project (h hij a * h hij b) := by
  apply project_eq_of_monomial (h_image hij (a * b))
  have e : diagonalScale i j (a * b) = fun k => diagonalScale i j a k * diagonalScale i j b k := by
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;>
      simp [diagonalScale, Specs.RootLifts.diagonalScale, hi, hj, hij.symm, mul_inv_rev, mul_comm]
  rw [e]
  exact diagonal_image_mul (h_image hij a) (h_image hij b)

private theorem comm_of_commuting_images_mem {g q : Steinberg F}
    (e : Commute (project g) (project q)) : ⁅g, q⁆ ∈ K₂ F := by
  change Steinberg.toElementary ⁅g, q⁆ = 1
  apply (ElementarySubgroup F).subtype_injective
  change project ⁅g, q⁆ = _
  rw [map_commutatorElement, e.commutator_eq, map_one]

private theorem comm_of_commuting_images_center {g q : Steinberg F}
    (e : Commute (project g) (project q)) : ⁅g, q⁆ ∈ Subgroup.center (Steinberg F) := by
  apply ker_project_le_center
  rw [MonoidHom.mem_ker, map_commutatorElement, e.commutator_eq]

local notation "h₁₂" => h (i := 0) (j := 1) (by decide)
local notation "h₁₃" => h (i := 0) (j := 2) (by decide)

private theorem diagonal_comm (a b : Fˣ) : Commute (project (h₁₂ a)) (project (h₁₃ b)) :=
  commute_diagonal_images (h_image _ a) (h_image _ b)

theorem symbol_coe (a b : Fˣ) : (symbol a b : Steinberg F) = ⁅h₁₂ a, h₁₃ b⁆ := by
  have hm : Specs.RootLifts.symbolWord a b ∈ K₂ F :=
    comm_of_commuting_images_mem (diagonal_comm a b)
  simp only [symbol, Specs.RootLifts.symbol, dite_eq_left hm]
  rfl

theorem symbol_mul_left (a b c : Fˣ) :
    symbol (a * b) c = symbol a c * symbol b c := by
  apply Subtype.ext
  change (symbol (a * b) c : Steinberg F) = (symbol a c : Steinberg F) * (symbol b c : Steinberg F)
  simp only [symbol_coe]
  rw [comm_of_lifts (project_h_mul _ a b) rfl, commutatorElement_mul_left_eq_conj_mul]
  have hc := Subgroup.mem_center_iff.mp (comm_of_commuting_images_center (diagonal_comm b c))
  rw [hc (h₁₂ a), mul_inv_cancel_right,
    hc ⁅h₁₂ a, h₁₃ c⁆]

theorem symbol_mul_right (a b c : Fˣ) :
    symbol a (b * c) = symbol a b * symbol a c := by
  apply Subtype.ext
  change (symbol a (b * c) : Steinberg F) = (symbol a b : Steinberg F) * (symbol a c : Steinberg F)
  simp only [symbol_coe]
  rw [comm_of_lifts rfl (project_h_mul _ b c), commutatorElement_mul_right_eq_mul_conj]
  have hc := Subgroup.mem_center_iff.mp (comm_of_commuting_images_center (diagonal_comm a c))
  rw [mul_assoc ⁅h₁₂ a, h₁₃ b⁆ (h₁₃ b) ⁅h₁₂ a, h₁₃ c⁆, hc (h₁₃ b)]
  simp only [mul_assoc, mul_inv_cancel, mul_one]

private theorem conj_h₁₃_w₁₂ (a b : Fˣ) :
    h₁₃ b * w (i := 0) (j := 1) (by decide) a * (h₁₃ b)⁻¹ =
      w (i := 0) (j := 1) (by decide) (b * a) := by
  simpa [diagonalScale, Specs.RootLifts.diagonalScale] using
    (conj_w (h_image (i := 0) (j := 2) (by decide) b) (i := 0) (j := 1) (by decide) a)

theorem symbol_defect (a b : Fˣ) :
    (symbol a b : Steinberg F) = h₁₂ a * h₁₂ b * (h₁₂ (a * b))⁻¹ := by
  let W := w (F := F) (i := 0) (j := 1) (by decide)
  have e : h₁₃ b * h₁₂ a * (h₁₃ b)⁻¹ = W (a * b) * (W b)⁻¹ := by
    change (MulAut.conj (h₁₃ b)) (W a * W (-1)) = _
    rw [map_mul]
    change (h₁₃ b * W a * (h₁₃ b)⁻¹) * (h₁₃ b * W (-1) * (h₁₃ b)⁻¹) = _
    rw [conj_h₁₃_w₁₂ a b, conj_h₁₃_w₁₂ (-1) b, mul_neg_one, w_neg, mul_comm b a]
  rw [symbol_coe, commutatorElement_def]
  calc
    h₁₂ a * h₁₃ b * (h₁₂ a)⁻¹ * (h₁₃ b)⁻¹ =
        h₁₂ a * (h₁₃ b * h₁₂ a * (h₁₃ b)⁻¹)⁻¹ := by group
    _ = h₁₂ a * h₁₂ b * (h₁₂ (a * b))⁻¹ := by
      rw [e]
      change W a * W (-1) * (W (a * b) * (W b)⁻¹)⁻¹ =
        W a * W (-1) * (W b * W (-1)) * (W (a * b) * W (-1))⁻¹
      group

theorem symbol_steinberg (a b : Fˣ) (hab : (a : F) + (b : F) = 1) : symbol a b = 1 := by
  apply Subtype.ext
  change (symbol a b : Steinberg F) = 1
  rw [symbol_defect]
  have hm : h₁₂ a * h₁₂ b = h₁₂ (a * b) := by
    simp only [Specs.RootLifts.h]
    rw [← mul_assoc, rank_one _ a b hab]
  rw [hm, mul_inv_cancel]

/-- The Steinberg relation in field-element form. -/
theorem symbol_one_sub (a : F) (ha : a ≠ 0) (ha₁ : a ≠ 1) :
    symbol (Units.mk0 a ha) (Units.mk0 (1 - a) (sub_ne_zero.mpr ha₁.symm)) = 1 := by
  apply symbol_steinberg
  change a + (1 - a) = 1
  exact add_sub_cancel _ _

end KTheoryFoundations.Milnor.RootLifts
