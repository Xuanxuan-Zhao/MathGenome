import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.RootLifts
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.SteinbergNormalForm
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Matrix.Block

noncomputable section

universe u

namespace KTheoryFoundations.Milnor.SteinbergNormalForm

open RootLifts
open scoped commutatorElement

abbrev block := Specs.SteinbergNormalForm.block
abbrev upper := Specs.SteinbergNormalForm.upper
abbrev monomial := Specs.SteinbergNormalForm.monomial
abbrev diagonal := Specs.SteinbergNormalForm.diagonal
abbrev HasUpperImage := @Specs.SteinbergNormalForm.HasUpperImage
abbrev blockPermutations := Specs.SteinbergNormalForm.blockPermutations

variable {F : Type u} [Field F]

private theorem x_mem_block {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (t : F) :
    x hij t ∈ block F n :=
  Subgroup.subset_closure ⟨i, j, hi, hj, hij, t, rfl⟩

private theorem x_mem_upper {n i j : ℕ} (hij : i < j) (hj : j < n) (t : F) :
    x hij.ne t ∈ upper F n :=
  Subgroup.subset_closure ⟨i, j, hij, hj, t, rfl⟩

private theorem w_mem_monomial {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (a : Fˣ) : w hij a ∈ monomial F n :=
  Subgroup.subset_closure ⟨i, j, hi, hj, hij, a, rfl⟩

private theorem h_mem_diagonal {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (a : Fˣ) : h hij a ∈ diagonal F n :=
  Subgroup.subset_closure ⟨i, j, hi, hj, hij, a, rfl⟩

private theorem diagonal_le_monomial (n : ℕ) : diagonal F n ≤ monomial F n := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, j, hi, hj, hij, a, rfl⟩
  exact (monomial F n).mul_mem (w_mem_monomial hi hj hij a) (w_mem_monomial hi hj hij (-1))

private theorem exists_mem_block (g : Steinberg F) : ∃ n, 3 ≤ n ∧ g ∈ block F n := by
  have hm : Monotone (block F) := by
    intro n m hnm
    apply Subgroup.closure_mono
    rintro _ ⟨i, j, hi, hj, hij, t, rfl⟩
    exact ⟨i, j, hi.trans_le hnm, hj.trans_le hnm, hij, t, rfl⟩
  suffices ∃ n, g ∈ block F n by
    obtain ⟨n, hn⟩ := this
    exact ⟨max 3 n, le_max_left _ _, hm (le_max_right _ _) hn⟩
  apply (Subgroup.mem_iSup_of_directed hm.directed_le).mp
  apply PresentedGroup.generated_by
  rintro ⟨i, j, hij, t⟩
  exact (le_iSup (block F) (max i j + 1))
    (x_mem_block (Nat.lt_succ_of_le (le_max_left i j))
      (Nat.lt_succ_of_le (le_max_right i j)) hij t)

private theorem upper_image_one (n : ℕ) : HasUpperImage n (1 : Steinberg F) := by
  exact ⟨1, by simp, fun i j hij => by simp [hij.ne.symm], by simp⟩

private theorem upper_image_mul {n : ℕ} {g q : Steinberg F}
    (hg : HasUpperImage n g) (hq : HasUpperImage n q) : HasUpperImage n (g * q) := by
  obtain ⟨A, hA, hAt, hAd⟩ := hg
  obtain ⟨B, hB, hBt, hBd⟩ := hq
  have ha : A.val.IsUpperTriangular := hAt
  have hb : B.val.IsUpperTriangular := hBt
  refine ⟨A * B, by rw [map_mul, hA, hB, map_mul], ha.mul hb, fun i => ?_⟩
  change (A.val * B.val) i i = 1
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hAd, hBd, mul_one]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hk | hk
    · rw [hAt _ _ hk, zero_mul]
    · rw [hBt _ _ hk, mul_zero]
  · simp

private theorem upper_image_x {n i j : ℕ} (hij : i < j) (hj : j < n) (t : F) :
    HasUpperImage n (x hij.ne t) := by
  let p : Fin n := ⟨i, hij.trans hj⟩
  let q : Fin n := ⟨j, hj⟩
  have hpq : p < q := hij
  refine ⟨finiteTransvection p q hpq.ne t, project_x hij.ne (hij.trans hj) hj t, ?_, ?_⟩
  · change (Matrix.transvection p q t).IsUpperTriangular
    exact Matrix.blockTriangular_transvection (b := id) (le_of_lt hpq) t
  · intro k
    rw [finiteTransvection_val, Matrix.add_apply, Matrix.one_apply_eq]
    by_cases e : p = k
    · have e' : q ≠ k := by exact hpq.ne.symm ∘ (·.trans e.symm)
      simp [e, e']
    · simp [e]

private theorem upper_image {n : ℕ} {g : Steinberg F} (hg : g ∈ upper F n) :
    HasUpperImage n g := by
  induction hg using Subgroup.closure_induction_left with
  | one => exact upper_image_one n
  | mul_left x hx y hy ih =>
    obtain ⟨i, j, hij, hj, t, rfl⟩ := hx
    exact upper_image_mul (upper_image_x hij hj t) ih
  | inv_mul_cancel x hx y hy ih =>
    obtain ⟨i, j, hij, hj, t, rfl⟩ := hx
    rw [← x_neg]
    exact upper_image_mul (upper_image_x hij hj (-t)) ih

/-! The commuting last-column roots and their matrices come from the stable centrality proof. -/

open private Axis Axis.subgroup Axis.generator_mem rankSubgroup_le_normalizer
  Axis.finiteMatrix Axis.lift_toStableGL Axis.matrixPart_apply Axis.rowIndex Axis.colIndex
  Axis.matrixPart Axis.lift rankSubgroup from
  MathGenome.Internal.GroupTheorySupplement.ALG02GroupTheory.Extensions.SteinbergCentrality

private theorem upper_le_rank (n : ℕ) : upper F n ≤ rankSubgroup n := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, j, hij, hj, t, rfl⟩
  exact Subgroup.subset_closure ⟨⟨i, j, hij.ne, t⟩, hij.trans hj, hj, rfl⟩

private theorem upper_split_last {n : ℕ} {g : Steinberg F} (hg : g ∈ upper F (n + 1)) :
    ∃ c ∈ Axis.subgroup (R := F) (n := n) Axis.column,
      ∃ v ∈ upper F n, g = c * v := by
  have step : ∀ {i j : ℕ} (hij : i < j) (hj : j < n + 1) (t : F) {y : Steinberg F},
      (∃ c ∈ Axis.subgroup (R := F) (n := n) Axis.column,
        ∃ v ∈ upper F n, y = c * v) →
      ∃ c ∈ Axis.subgroup (R := F) (n := n) Axis.column,
        ∃ v ∈ upper F n, x hij.ne t * y = c * v := by
    rintro i j hij hj t y ⟨c, hc, v, hv, rfl⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | he
    · have hx := x_mem_upper hij h t
      have hnorm := (rankSubgroup_le_normalizer (n := n) Axis.column)
        (upper_le_rank n hx)
      have hc' := (Subgroup.mem_set_normalizer_iff.mp hnorm c).mp hc
      exact ⟨_, hc', _, (upper F n).mul_mem hx hv, by group⟩
    · subst j
      have hx := Axis.generator_mem (R := F) Axis.column (n := n) ⟨i, hij⟩ t
      exact ⟨_, Subgroup.mul_mem _ hx hc, v, hv, (mul_assoc _ _ _).symm⟩
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, (one_mul _).symm⟩
  | mul_left a ha y hy ih =>
    obtain ⟨i, j, hij, hj, t, rfl⟩ := ha
    exact step hij hj t ih
  | inv_mul_cancel a ha y hy ih =>
    obtain ⟨i, j, hij, hj, t, rfl⟩ := ha
    rw [← x_neg]
    exact step hij hj (-t) ih

private theorem upper_project_eq_one {n : ℕ} {g : Steinberg F} (hg : g ∈ upper F n)
    (hproj : project g = 1) : g = 1 := by
  induction n generalizing g with
  | zero =>
    have e : upper F 0 = ⊥ := by
      apply le_antisymm ((Subgroup.closure_le _).mpr ?_) bot_le
      rintro _ ⟨_, j, _, hj, _, _⟩
      omega
    simpa [e] using hg
  | succ n ih =>
    obtain ⟨c, hc, v, hv, rfl⟩ := upper_split_last hg
    obtain ⟨A, hA, _, _⟩ := upper_image hv
    have hc' : project c = StableGL.ofFinite (n + 1) (blockGL (Nat.le_succ n) A⁻¹) := by
      rw [map_mul, hA, mul_eq_one_iff_eq_inv, ← map_inv] at hproj
      rw [hproj, StableGL.ofFinite_blockGL]
    have hc1 : c = 1 := by
      obtain ⟨f, rfl⟩ := hc
      have e := DFunLike.congr_fun (Axis.lift_toStableGL (R := F) (n := n) Axis.column) f
      have he := StableGL.ofFinite_injective (R := F) (n + 1) (e.symm.trans hc')
      have hf : f = 1 := by
        funext a
        have ha := congrArg (fun B : FiniteGL F (n + 1) => B.val a.castSucc (Fin.last n)) he
        change (1 + Axis.matrixPart Axis.column f) a.castSucc (Fin.last n) =
          (blockGL (Nat.le_succ n) A⁻¹).val a.castSucc (Fin.last n) at ha
        have hentry : Axis.matrixPart Axis.column f a.castSucc (Fin.last n) = (f a).toAdd :=
          Axis.matrixPart_apply Axis.column f a
        rw [Matrix.add_apply, hentry, blockGL_apply] at ha
        have hne : a.castSucc ≠ Fin.last n := Fin.castSucc_ne_last a
        apply Multiplicative.toAdd.injective
        simpa [Matrix.one_apply, hne, a.isLt] using ha
      rw [hf, map_one]
    subst c
    rw [one_mul] at hproj ⊢
    exact ih hv hproj

theorem upper_embedding : Specs.SteinbergNormalForm.UpperEmbedding := by
  intro F _ n _
  refine ⟨fun _ hg => upper_image hg, fun g q e => Subtype.ext ?_⟩
  change project g.val = project q.val at e
  have h := upper_project_eq_one ((upper F n).mul_mem g.property ((upper F n).inv_mem q.property))
    (by rw [map_mul, map_inv, e, mul_inv_cancel])
  exact mul_inv_eq_one.mp h


/-! Monomial representatives at the original block size, with scales on source columns. -/

open private finiteW finiteW_apply project_w mul_apply_of_column perm_lt_iff
  monomial_entries_pad from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.RootLifts

private theorem perm_in_block {n : ℕ} {σ : Equiv.Perm ℕ}
    (hσ : σ ∈ blockPermutations n) {k : ℕ} (hk : k < n) : σ k < n :=
  (perm_lt_iff hσ k).mpr hk

private def blockSwap {n i j : ℕ} (hi : i < n) (hj : j < n) : blockPermutations n :=
  ⟨Equiv.swap i j, fun k hk => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩

private def AtBlock {n : ℕ} (g : Steinberg F) (σ : blockPermutations n)
    (d : ℕ → Fˣ) : Prop :=
  (∀ k, n ≤ k → d k = 1) ∧
    ∃ A : FiniteGL F n, project g = StableGL.ofFinite n A ∧
      ∀ p q : Fin n, A.val p q = if (p : ℕ) = σ.val q then (d q : F) else 0

private theorem AtBlock.hasMonomialImage {n : ℕ} {g : Steinberg F} {σ : blockPermutations n}
    {d : ℕ → Fˣ} (hg : AtBlock g σ d) : HasMonomialImage g σ.val d := by
  obtain ⟨hout, A, hp, hA⟩ := hg
  exact ⟨n, A, hp, fun k hk => ⟨σ.property k hk, hout k hk⟩, hA⟩

private theorem atBlock_one (n : ℕ) : AtBlock (1 : Steinberg F) (1 : blockPermutations n)
    (fun _ => 1) := by
  refine ⟨fun _ _ => rfl, 1, by simp, ?_⟩
  intro p q
  change (1 : Matrix (Fin n) (Fin n) F) p q = if p.val = q.val then 1 else 0
  simp [Matrix.one_apply, Fin.ext_iff]

private theorem atBlock_w {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (a : Fˣ) :
    AtBlock (w hij a) (blockSwap hi hj) (signedScale i j a) := by
  refine ⟨fun k hk => ?_, _, project_w hij hi hj a, finiteW_apply hij hi hj a⟩
  simp [signedScale, Specs.RootLifts.signedScale, show k ≠ i by omega, show k ≠ j by omega]

private theorem AtBlock.mul {n : ℕ} {g q : Steinberg F} {σ τ : blockPermutations n}
    {d e : ℕ → Fˣ} (hg : AtBlock g σ d) (hq : AtBlock q τ e) :
    AtBlock (g * q) (σ * τ) (fun k => d (τ.val k) * e k) := by
  obtain ⟨hd, A, hA, hAe⟩ := hg
  obtain ⟨he, B, hB, hBe⟩ := hq
  refine ⟨fun k hk => by
    change d (τ.val k) * e k = 1
    rw [τ.property k hk, hd k hk, he k hk, mul_one],
    A * B, by rw [map_mul, hA, hB, map_mul], ?_⟩
  intro p j
  let r : Fin n := ⟨τ.val j, perm_in_block τ.property j.isLt⟩
  rw [Units.val_mul, mul_apply_of_column A.val B.val p j r (e j : F)]
  · rw [hAe]
    change (if p.val = σ.val r then (d r : F) else 0) * (e j : F) =
      if p.val = σ.val r then (↑(d r * e j) : F) else 0
    split <;> simp
  · intro k
    rw [hBe]
    simp [Fin.ext_iff, r]

private theorem monomial_atBlock {n : ℕ} {g : Steinberg F} (hg : g ∈ monomial F n) :
    ∃ (σ : blockPermutations n) (d : ℕ → Fˣ), AtBlock g σ d := by
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨1, fun _ => 1, atBlock_one n⟩
  | mul_left x hx y hy ih =>
    obtain ⟨i, j, hi, hj, hij, a, rfl⟩ := hx
    obtain ⟨σ, d, hd⟩ := ih
    exact ⟨_, _, (atBlock_w hi hj hij a).mul hd⟩
  | inv_mul_cancel x hx y hy ih =>
    obtain ⟨i, j, hi, hj, hij, a, rfl⟩ := hx
    obtain ⟨σ, d, hd⟩ := ih
    rw [← w_neg]
    exact ⟨_, _, (atBlock_w hi hj hij (-a)).mul hd⟩

private theorem monomial_perm_unique {g : Steinberg F} {σ τ : Equiv.Perm ℕ} {d e : ℕ → Fˣ}
    (hg : HasMonomialImage g σ d) (hq : HasMonomialImage g τ e) : σ = τ := by
  classical
  obtain ⟨n, A, hA, hout, hAe⟩ := hg
  obtain ⟨m, B, hB, hout', hBe⟩ := hq
  let k := max n m
  have hn : n ≤ k := le_max_left _ _
  have hm : m ≤ k := le_max_right _ _
  have hab : blockGL hn A = blockGL hm B := by
    apply StableGL.ofFinite_injective (R := F) k
    rw [StableGL.ofFinite_blockGL, StableGL.ofFinite_blockGL, ← hA, ← hB]
  ext j
  by_cases hj : j < k
  · have hs : σ j < k := perm_in_block (fun i hi => (hout i (hn.trans hi)).1) hj
    let p : Fin k := ⟨σ j, hs⟩
    let q : Fin k := ⟨j, hj⟩
    have e₀ := congrArg (fun C : FiniteGL F k => C.val p q) hab
    have e₁ := monomial_entries_pad hn A hout hAe p q
    have e₂ := monomial_entries_pad hm B hout' hBe p q
    rw [e₁, e₂] at e₀
    change (if σ j = σ j then (d j : F) else 0) =
      (if σ j = τ j then (e j : F) else 0) at e₀
    by_contra hne
    simp [hne, Units.ne_zero] at e₀
  · exact (hout j (hn.trans (Nat.le_of_not_gt hj))).1.trans
      (hout' j (hm.trans (Nat.le_of_not_gt hj))).1.symm

private def permutation {n : ℕ} : monomial F n →* blockPermutations n where
  toFun g := (monomial_atBlock g.property).choose
  map_one' := by
    apply Subtype.ext
    exact monomial_perm_unique (monomial_atBlock (Subgroup.one_mem (monomial F n))).choose_spec.choose_spec.hasMonomialImage
      (atBlock_one (F := F) n).hasMonomialImage
  map_mul' g q := by
    have hg := (monomial_atBlock g.property).choose_spec.choose_spec
    have hq := (monomial_atBlock q.property).choose_spec.choose_spec
    have h := (monomial_atBlock (g * q).property).choose_spec.choose_spec
    exact Subtype.ext (monomial_perm_unique h.hasMonomialImage (hg.mul hq).hasMonomialImage)

private theorem permutation_image {n : ℕ} (g : monomial F n) :
    ∃ d, AtBlock g.val (permutation g) d :=
  (monomial_atBlock g.property).choose_spec

private theorem permutation_w {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (a : Fˣ) : permutation (F := F) ⟨w hij a, w_mem_monomial hi hj hij a⟩ = blockSwap hi hj := by
  obtain ⟨d, hd⟩ := permutation_image (F := F) ⟨w hij a, w_mem_monomial hi hj hij a⟩
  exact Subtype.ext (monomial_perm_unique hd.hasMonomialImage (atBlock_w hi hj hij a).hasMonomialImage)

private theorem permutation_h {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (a : Fˣ) : permutation (F := F)
      ⟨h hij a, diagonal_le_monomial n (h_mem_diagonal hi hj hij a)⟩ = 1 := by
  obtain ⟨d, hd⟩ := permutation_image (F := F)
    ⟨h hij a, diagonal_le_monomial n (h_mem_diagonal hi hj hij a)⟩
  exact Subtype.ext (monomial_perm_unique hd.hasMonomialImage (h_image hij a))


private theorem x_disjoint {i j k l : ℕ} (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hil : i ≠ l) (a b : F) : ⁅x hij a, x hkl b⁆ = 1 :=
  (ALG02GroupTheory.Extensions.StableSteinberg.steinberg_satisfiesRelations (R := F)).2.1
    ⟨i, j, hij, a⟩ ⟨k, l, hkl, b⟩ hjk hil

private theorem x_reverse_chain {i j k : ℕ} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) (a b : F) : ⁅x hij a, x hki b⁆ = x hkj (-(b * a)) :=
  ALG02GroupTheory.Extensions.StableSteinberg.SatisfiesRelations.reverse_chain
    (ALG02GroupTheory.Extensions.StableSteinberg.steinberg_satisfiesRelations (R := F))
    hij hki hkj a b

/-! To move an adjacent reflection through an upper word, separate the one root it reverses. -/

private def omitted (F : Type u) [Field F] (n a : ℕ) : Subgroup (Steinberg F) :=
  Subgroup.closure {g | ∃ (i j : ℕ) (hij : i < j) (_ : j < n) (_ : ¬ (i = a ∧ j = a + 1))
    (t : F), g = x hij.ne t}

private theorem x_mem_omitted {n a i j : ℕ} (hij : i < j) (hj : j < n)
    (he : ¬ (i = a ∧ j = a + 1)) (t : F) : x hij.ne t ∈ omitted F n a :=
  Subgroup.subset_closure ⟨i, j, hij, hj, he, t, rfl⟩

private theorem conj_simple_omitted {n a : ℕ} (ha : a + 1 < n) (s : F)
    {g : Steinberg F} (hg : g ∈ omitted F n a) :
    x (Nat.lt_succ_self a).ne s * g * (x (Nat.lt_succ_self a).ne s)⁻¹ ∈ omitted F n a := by
  let p := x (Nat.lt_succ_self a).ne s
  change g ∈ (omitted F n a).comap (MulAut.conj p).toMonoidHom
  refine (Subgroup.closure_le _).mpr ?_ hg
  rintro _ ⟨i, j, hij, hj, he, t, rfl⟩
  change MulAut.conj p (x hij.ne t) ∈ omitted F n a
  rw [conj_eq_commutatorElement_mul]
  refine (omitted F n a).mul_mem ?_ (x_mem_omitted hij hj he t)
  dsimp [p]
  by_cases hi : i = a + 1
  · subst i
    have haj : a < j := by omega
    rw [x_chain (Nat.lt_succ_self a).ne hij.ne haj.ne]
    exact x_mem_omitted haj hj (by omega) _
  · by_cases hj' : j = a
    · subst j
      have hib : i < a + 1 := by omega
      rw [x_reverse_chain (Nat.lt_succ_self a).ne hij.ne hib.ne]
      exact x_mem_omitted hib ha (by omega) _
    · rw [x_disjoint _ _ (Ne.symm hi) (Ne.symm hj')]
      exact Subgroup.one_mem _

private theorem upper_split_simple {n a : ℕ} (ha : a + 1 < n)
    {g : Steinberg F} (hg : g ∈ upper F n) :
    ∃ (v : Steinberg F) (s : F), v ∈ omitted F n a ∧
      g = v * x (Nat.lt_succ_self a).ne s := by
  have step : ∀ {i j : ℕ} (hij : i < j) (hj : j < n) (t : F) {y : Steinberg F},
      (∃ (v : Steinberg F) (s : F), v ∈ omitted F n a ∧
        y = v * x (Nat.lt_succ_self a).ne s) →
      ∃ (v : Steinberg F) (s : F), v ∈ omitted F n a ∧
        x hij.ne t * y = v * x (Nat.lt_succ_self a).ne s := by
    rintro i j hij hj t y ⟨v, s, hv, rfl⟩
    by_cases he : i = a ∧ j = a + 1
    · obtain ⟨rfl, rfl⟩ := he
      refine ⟨_, t + s, conj_simple_omitted ha t hv, ?_⟩
      rw [← x_add]
      group
    · exact ⟨_, s, (omitted F n a).mul_mem (x_mem_omitted hij hj he t) hv,
        (mul_assoc _ _ _).symm⟩
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨1, 0, Subgroup.one_mem _, by simp⟩
  | mul_left a ha y hy ih =>
    obtain ⟨i, j, hij, hj, t, rfl⟩ := ha
    exact step hij hj t ih
  | inv_mul_cancel a ha y hy ih =>
    obtain ⟨i, j, hij, hj, t, rfl⟩ := ha
    rw [← x_neg]
    exact step hij hj (-t) ih

private theorem swap_adjacent_lt {a i j : ℕ} (hij : i < j) (he : ¬ (i = a ∧ j = a + 1)) :
    Equiv.swap a (a + 1) i < Equiv.swap a (a + 1) j := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> omega

private theorem conj_w_omitted {n a : ℕ} (ha : a + 1 < n)
    {g : Steinberg F} (hg : g ∈ omitted F n a) :
    w (Nat.lt_succ_self a).ne (1 : Fˣ) * g * (w (Nat.lt_succ_self a).ne (1 : Fˣ))⁻¹
      ∈ upper F n := by
  let p := w (Nat.lt_succ_self a).ne (1 : Fˣ)
  change g ∈ (upper F n).comap (MulAut.conj p).toMonoidHom
  refine (Subgroup.closure_le _).mpr ?_ hg
  rintro _ ⟨i, j, hij, hj, he, t, rfl⟩
  change p * x hij.ne t * p⁻¹ ∈ upper F n
  rw [conj_root (w_image (Nat.lt_succ_self a).ne (1 : Fˣ))]
  exact x_mem_upper (swap_adjacent_lt hij he)
    (perm_in_block (blockSwap (by omega : a < n) ha).property hj) _

private theorem conj_upper_of_diagonal_image {n : ℕ} {g : Steinberg F} {d : ℕ → Fˣ}
    (hg : HasMonomialImage g 1 d) {v : Steinberg F} (hv : v ∈ upper F n) :
    g * v * g⁻¹ ∈ upper F n := by
  change v ∈ (upper F n).comap (MulAut.conj g).toMonoidHom
  refine (Subgroup.closure_le _).mpr ?_ hv
  rintro _ ⟨i, j, hij, hj, t, rfl⟩
  change g * x hij.ne t * g⁻¹ ∈ upper F n
  rw [conj_root hg]
  exact x_mem_upper hij hj _

private theorem w_one_mul_x {i j : ℕ} (hij : i ≠ j) (a : Fˣ) :
    w hij (1 : Fˣ) * x hij (a : F) =
      x hij (-(↑(a⁻¹) : F)) * (h hij (-a))⁻¹ * x hij.symm (↑(a⁻¹) : F) := by
  have hw : (h hij (-a))⁻¹ = w hij (1 : Fˣ) * w hij a := by
    change (w hij (-a) * w hij (-(1 : Fˣ)))⁻¹ = _
    rw [mul_inv_rev, w_neg hij a, w_neg hij (1 : Fˣ), inv_inv, inv_inv]
  have hc := conj_root (h_image hij (-a)) hij (-(↑(a⁻¹) : F))
  have he : h hij (-a) * x hij (-(↑(a⁻¹) : F)) * (h hij (-a))⁻¹ =
      x hij (-(a : F)) := by
    rw [hc]
    congr 1
    simp [diagonalScale, Specs.RootLifts.diagonalScale, hij.symm,
      Units.val_inv_eq_inv_val, div_eq_mul_inv, Units.ne_zero]
  have hc' : x hij (-(↑(a⁻¹) : F)) * (h hij (-a))⁻¹ =
      (h hij (-a))⁻¹ * x hij (-(a : F)) := by
    rw [← he]
    group
  rw [hc', hw]
  change _ = w hij (1 : Fˣ) *
    (x hij (a : F) * x hij.symm (-(↑(a⁻¹) : F)) * x hij (a : F)) *
    x hij (-(a : F)) * x hij.symm (↑(a⁻¹) : F)
  simp only [x_neg]
  group

private def InDoubleProduct (n : ℕ) (g : Steinberg F) : Prop :=
  ∃ (l m r : Steinberg F),
    l ∈ upper F n ∧ m ∈ monomial F n ∧ r ∈ upper F n ∧ g = l * m * r

private theorem double_left_upper {n : ℕ} {q g : Steinberg F} (hq : q ∈ upper F n)
    (hg : InDoubleProduct n g) : InDoubleProduct n (q * g) := by
  obtain ⟨l, m, r, hl, hm, hr, rfl⟩ := hg
  exact ⟨q * l, m, r, (upper F n).mul_mem hq hl, hm, hr, by simp [mul_assoc]⟩

private theorem double_left_monomial_of_diagonal {n : ℕ} {q g : Steinberg F}
    (hq : q ∈ monomial F n) {d : ℕ → Fˣ} (hdi : HasMonomialImage q 1 d)
    (hg : InDoubleProduct n g) : InDoubleProduct n (q * g) := by
  obtain ⟨l, m, r, hl, hm, hr, rfl⟩ := hg
  exact ⟨q * l * q⁻¹, q * m, r, conj_upper_of_diagonal_image hdi hl,
    (monomial F n).mul_mem hq hm, hr, by group⟩

private theorem double_left_w_one {n a : ℕ} (ha : a + 1 < n) {g : Steinberg F}
    (hg : InDoubleProduct n g) :
    InDoubleProduct n (w (Nat.lt_succ_self a).ne (1 : Fˣ) * g) := by
  let hα := (Nat.lt_succ_self a).ne
  let p := w hα (1 : Fˣ)
  have hai : a < n := by omega
  have hp := w_mem_monomial hai ha hα (1 : Fˣ)
  obtain ⟨l, m, r, hl, hm, hr, rfl⟩ := hg
  obtain ⟨v, t, hv, rfl⟩ := upper_split_simple ha hl
  have hv' := conj_w_omitted ha hv
  suffices hred : InDoubleProduct n (p * x hα t * m * r) by
    have he : p * ((v * x hα t) * m * r) =
        (p * v * p⁻¹) * (p * x hα t * m * r) := by group
    change InDoubleProduct n (p * ((v * x hα t) * m * r))
    rw [he]
    exact double_left_upper hv' hred
  let q : monomial F n := ⟨m⁻¹, (monomial F n).inv_mem hm⟩
  let σ := permutation q
  obtain ⟨d, hd⟩ := permutation_image q
  have move {i j : ℕ} (hij : i ≠ j) (s : F) :
      m⁻¹ * x hij s * m = x (σ.val.injective.ne hij) ((d i : F) / (d j : F) * s) := by
    have he := conj_root hd.hasMonomialImage hij s
    change m⁻¹ * x hij s * (m⁻¹)⁻¹ = _ at he
    simpa only [inv_inv] using he
  have hstep {i j : ℕ} (hs : σ.val i < σ.val j) (hj : j < n)
      (hij : i ≠ j) (b : F) :
      ∃ y ∈ upper F n, x hij b * m = m * y := by
    refine ⟨m⁻¹ * x hij b * m, ?_, by group⟩
    rw [move]
    exact x_mem_upper hs (perm_in_block σ.property hj) _
  by_cases ht : t = 0
  · subst t
    exact ⟨1, p * m, r, Subgroup.one_mem _, (monomial F n).mul_mem hp hm, hr, by simp⟩
  by_cases hpos : σ.val a < σ.val (a + 1)
  · obtain ⟨y, hy, he⟩ := hstep hpos ha hα t
    refine ⟨1, p * m, y * r, Subgroup.one_mem _, (monomial F n).mul_mem hp hm,
      (upper F n).mul_mem hy hr, ?_⟩
    simpa [mul_assoc] using congrArg (fun z => p * z * r) he
  · have hneg : σ.val (a + 1) < σ.val a :=
      lt_of_le_of_ne (le_of_not_gt hpos) (σ.val.injective.ne hα.symm)
    let b : Fˣ := Units.mk0 t ht
    obtain ⟨y, hy, he⟩ := hstep hneg hai hα.symm (↑(b⁻¹) : F)
    have hh := diagonal_le_monomial n (h_mem_diagonal hai ha hα (-b))
    refine ⟨x hα (-(↑(b⁻¹) : F)), (h hα (-b))⁻¹ * m, y * r,
      x_mem_upper (Nat.lt_succ_self a) ha _, (monomial F n).mul_mem
        ((monomial F n).inv_mem hh) hm, (upper F n).mul_mem hy hr, ?_⟩
    change w hα (1 : Fˣ) * x hα (b : F) * m * r = _
    rw [w_one_mul_x]
    simpa [mul_assoc] using congrArg
      (fun z => x hα (-(↑(b⁻¹) : F)) * (h hα (-b))⁻¹ * z * r) he

private def doubleStabilizer (F : Type u) [Field F] (n : ℕ) : Subgroup (Steinberg F) where
  carrier := {q | ∀ g : Steinberg F, InDoubleProduct n (q * g) ↔ InDoubleProduct n g}
  one_mem' := by simp
  mul_mem' := by
    intro q p hq hp g
    rw [mul_assoc, hq, hp]
  inv_mem' := by
    intro q hq g
    have he := hq (q⁻¹ * g)
    simpa [← mul_assoc] using he.symm

private theorem mem_doubleStabilizer {n : ℕ} {q : Steinberg F}
    (hq : ∀ {g}, InDoubleProduct n g → InDoubleProduct n (q * g))
    (hi : ∀ {g}, InDoubleProduct n g → InDoubleProduct n (q⁻¹ * g)) :
    q ∈ doubleStabilizer F n := by
  intro g
  exact ⟨fun hg => by simpa [← mul_assoc] using hi hg, hq⟩

private theorem simple_w_mem_stabilizer {n a : ℕ} (ha : a + 1 < n) :
    w (Nat.lt_succ_self a).ne (1 : Fˣ) ∈ doubleStabilizer F n := by
  apply mem_doubleStabilizer (double_left_w_one ha)
  intro g hg
  let hij := (Nat.lt_succ_self a).ne
  have he : (w hij (1 : Fˣ))⁻¹ = h hij (-1 : Fˣ) * w hij 1 := by
    change _ = w hij (-1 : Fˣ) * w hij (-1 : Fˣ) * w hij 1
    rw [w_neg hij (1 : Fˣ)]
    group
  rw [he, mul_assoc]
  exact double_left_monomial_of_diagonal
    (diagonal_le_monomial n (h_mem_diagonal (by omega) ha hij (-1 : Fˣ)))
    (h_image hij (-1 : Fˣ)) (double_left_w_one ha hg)

private theorem x_upper_mem_stabilizer {n i j : ℕ} (hij : i < j) (hj : j < n) (t : F) :
    x hij.ne t ∈ doubleStabilizer F n :=
  mem_doubleStabilizer (double_left_upper (x_mem_upper hij hj t))
    (double_left_upper ((upper F n).inv_mem (x_mem_upper hij hj t)))

private theorem x_lower_simple_mem_stabilizer {n a : ℕ} (ha : a + 1 < n) (t : F) :
    x (Nat.lt_succ_self a).ne.symm t ∈ doubleStabilizer F n := by
  have hp := simple_w_mem_stabilizer (F := F) ha
  have hx := x_upper_mem_stabilizer (Nat.lt_succ_self a) ha (-t)
  have hconj := (doubleStabilizer F n).mul_mem
    ((doubleStabilizer F n).mul_mem hp hx) ((doubleStabilizer F n).inv_mem hp)
  rw [conj_root (w_image (Nat.lt_succ_self a).ne (1 : Fˣ))] at hconj
  simpa [signedScale, Specs.RootLifts.signedScale, Nat.ne_of_gt (Nat.lt_succ_self a)]
    using hconj

private theorem x_mem_stabilizer {n i j : ℕ} (hi : i < n) (hj : j < n)
    (hij : i ≠ j) (t : F) : x hij t ∈ doubleStabilizer F n := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact x_upper_mem_stabilizer hlt hj t
  · have downward : ∀ (k : ℕ) (hk : k < n) (hj' : j < k) (s : F),
        x hj'.ne.symm s ∈ doubleStabilizer F n := by
      intro k
      induction k with
      | zero => intro _ h; omega
      | succ k ih =>
        intro hk hjk s
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with hlt | he
        · have hx := ih (by omega) hlt (1 : F)
          have hy := x_lower_simple_mem_stabilizer hk s
          have hcomm : ⁅x (Nat.lt_succ_self k).ne.symm s, x hlt.ne.symm (1 : F)⁆
              ∈ doubleStabilizer F n :=
            (doubleStabilizer F n).mul_mem
              ((doubleStabilizer F n).mul_mem ((doubleStabilizer F n).mul_mem hy hx)
                ((doubleStabilizer F n).inv_mem hy)) ((doubleStabilizer F n).inv_mem hx)
          simpa only [x_chain (Nat.lt_succ_self k).ne.symm hlt.ne.symm hjk.ne.symm, mul_one]
            using hcomm
        · subst j
          exact x_lower_simple_mem_stabilizer hk s
    exact downward i hi hgt t

theorem normal_form : Specs.SteinbergNormalForm.NormalForm := by
  intro F _ n _ g hg
  have hsub : block F n ≤ doubleStabilizer F n := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, j, hi, hj, hij, t, rfl⟩
    exact x_mem_stabilizer hi hj hij t
  change InDoubleProduct n g
  have hg' := hsub hg 1
  simpa using hg'.mpr
    (show InDoubleProduct n (1 : Steinberg F) from
      ⟨1, 1, 1, Subgroup.one_mem _, Subgroup.one_mem _, Subgroup.one_mem _, by simp⟩)


private def transpositionWords {G : Type*} [Group G] (s : ℕ → ℕ → G) (k : ℕ) : Subgroup G :=
  Subgroup.closure {g | ∃ i j, i < k ∧ j < k ∧ g = s i j}

private theorem transposition_mem {G : Type*} [Group G] (s : ℕ → ℕ → G)
    {k i j : ℕ} (hi : i < k) (hj : j < k) : s i j ∈ transpositionWords s k :=
  Subgroup.subset_closure ⟨i, j, hi, hj, rfl⟩

/-- Elimination of the last letter in words in transpositions. -/
private theorem transposition_word_kernel {G : Type*} [Group G] (n : ℕ)
    (s : ℕ → ℕ → G) (φ : G →* Equiv.Perm ℕ)
    (hdiag : ∀ i, s i i = 1)
    (hsymm : ∀ i j, s i j = s j i)
    (hinv : ∀ i j, (s i j)⁻¹ = s i j)
    (hconj : ∀ {i j p q}, i < n → j < n → p < n → q < n →
      s i j * s p q * (s i j)⁻¹ = s (Equiv.swap i j p) (Equiv.swap i j q))
    (hperm : ∀ {i j}, i < n → j < n → φ (s i j) = Equiv.swap i j)
    {g : G} (hg : g ∈ transpositionWords s n) (hφ : φ g = 1) : g = 1 := by
  have hfix {k : ℕ} (hk : k ≤ n) :
      transpositionWords s k ≤ (blockPermutations k).comap φ := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, j, hi, hj, rfl⟩
    change φ (s i j) ∈ blockPermutations k
    rw [hperm (hi.trans_le hk) (hj.trans_le hk)]
    exact (blockSwap hi hj).property
  have hnotice {k : ℕ} (hk : k < n) :
      ∀ g ∈ transpositionWords s (k + 1), ∃ z ≤ k, ∃ v ∈ transpositionWords s k,
        g = s z k * v := by
    intro g hg
    have hstep : ∀ {i j z : ℕ}, i ≤ k → j ≤ k → z ≤ k →
        ∃ d ≤ k, ∃ v ∈ transpositionWords s k, s i j * s z k = s d k * v := by
      intro i j z hi hj hz
      have hlast {i : ℕ} (hi : i ≤ k) :
          ∃ d ≤ k, ∃ v ∈ transpositionWords s k, s i k * s z k = s d k * v := by
        rcases eq_or_lt_of_le hi with rfl | hik
        · exact ⟨z, hz, 1, Subgroup.one_mem _, by rw [hdiag, one_mul, mul_one]⟩
        rcases eq_or_lt_of_le hz with rfl | hzk
        · exact ⟨i, hi, 1, Subgroup.one_mem _, by rw [hdiag]⟩
        by_cases he : i = z
        · subst z
          exact ⟨k, le_rfl, 1, Subgroup.one_mem _, by
            rw [hdiag, mul_one, ← inv_mul_cancel (s i k), hinv]⟩
        · have hc := hconj (hzk.trans hk) hk (hik.trans hk) hk
          rw [Equiv.swap_apply_of_ne_of_ne he hik.ne, Equiv.swap_apply_right] at hc
          refine ⟨z, hz, s i z, transposition_mem s hik hzk, ?_⟩
          have hs : s z k * s z k = 1 := by
            calc
              _ = (s z k)⁻¹ * s z k := congrArg (· * s z k) (hinv z k).symm
              _ = 1 := inv_mul_cancel _
          calc
            s i k * s z k = s z k * (s z k * s i k * (s z k)⁻¹) := by
              rw [← mul_assoc, ← mul_assoc, hs, one_mul, hinv]
            _ = _ := congrArg (s z k * ·) hc
      rcases eq_or_lt_of_le hj with he | hjk
      · subst j
        exact hlast hi
      rcases eq_or_lt_of_le hi with he | hik
      · subst i
        rw [hsymm k j]
        exact hlast hj
      have hzk : Equiv.swap i j k = k := Equiv.swap_apply_of_ne_of_ne hik.ne.symm hjk.ne.symm
      refine ⟨Equiv.swap i j z, ?_, s i j, transposition_mem s hik hjk, ?_⟩
      · exact Nat.le_of_lt_succ
          (perm_in_block (blockSwap (hik.trans (Nat.lt_succ_self k))
            (hjk.trans (Nat.lt_succ_self k))).property (Nat.lt_succ_of_le hz))
      · have hc := hconj (hik.trans hk) (hjk.trans hk) (hz.trans_lt hk) hk
        rw [hzk] at hc
        exact mul_inv_eq_iff_eq_mul.mp hc
    have mul_step : ∀ {i j : ℕ}, i < k + 1 → j < k + 1 → ∀ {y : G},
        (∃ z ≤ k, ∃ v ∈ transpositionWords s k, y = s z k * v) →
        ∃ z ≤ k, ∃ v ∈ transpositionWords s k, s i j * y = s z k * v := by
      rintro i j hi hj y ⟨z, hz, v, hv, rfl⟩
      obtain ⟨d, hd, w, hw, he⟩ := hstep (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj) hz
      exact ⟨d, hd, w * v, (transpositionWords s k).mul_mem hw hv, by
        rw [← mul_assoc, he, mul_assoc]⟩
    induction hg using Subgroup.closure_induction_left with
    | one => exact ⟨k, le_rfl, 1, Subgroup.one_mem _, by rw [hdiag, mul_one]⟩
    | mul_left x hx y hy ih =>
      obtain ⟨i, j, hi, hj, rfl⟩ := hx
      exact mul_step hi hj ih
    | inv_mul_cancel x hx y hy ih =>
      obtain ⟨i, j, hi, hj, rfl⟩ := hx
      rw [hinv]
      exact mul_step hi hj ih
  suffices ∀ k ≤ n, ∀ g ∈ transpositionWords s k, φ g = 1 → g = 1 from this n le_rfl g hg hφ
  intro k
  induction k with
  | zero =>
    intro _ g hg _
    have hbot : transpositionWords s 0 ≤ ⊥ := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, j, hi, hj, rfl⟩
      omega
    exact hbot hg
  | succ k ih =>
    intro hk g hg hφ
    have hkn : k < n := hk
    obtain ⟨z, hz, v, hv, rfl⟩ := hnotice hkn g hg
    have hfixk : φ v k = k := hfix (le_of_lt hkn) hv k le_rfl
    have he := congrArg (fun σ : Equiv.Perm ℕ => σ k) hφ
    rw [map_mul, Equiv.Perm.mul_apply, hfixk, hperm (hz.trans_lt hkn) hkn,
      Equiv.swap_apply_right] at he
    change z = k at he
    subst z
    rw [hdiag, one_mul] at hφ ⊢
    exact ih (le_of_lt hkn) v hv hφ

private theorem blockPermutations_induction {P : Equiv.Perm ℕ → Prop} (n : ℕ)
    (hone : P 1)
    (hmul : ∀ {i j}, i < n → j < n → ∀ σ, P σ → P (Equiv.swap i j * σ))
    {σ : Equiv.Perm ℕ} (hσ : σ ∈ blockPermutations n) : P σ := by
  suffices ∀ k ≤ n, ∀ σ ∈ blockPermutations k, P σ from this n le_rfl σ hσ
  intro k
  induction k with
  | zero =>
    intro _ σ hσ
    have he : σ = 1 := Equiv.ext fun i => hσ i (Nat.zero_le _)
    rwa [he]
  | succ k ih =>
    intro hk σ hσ
    let i := σ k
    have hi : i < k + 1 := perm_in_block hσ (Nat.lt_succ_self _)
    let τ := Equiv.swap i k * σ
    have hτ : τ ∈ blockPermutations k := by
      intro l hl
      change Equiv.swap i k (σ l) = l
      rcases eq_or_lt_of_le hl with rfl | hl
      · exact Equiv.swap_apply_left i k
      · rw [hσ l (Nat.succ_le_of_lt hl)]
        exact Equiv.swap_apply_of_ne_of_ne (by omega) hl.ne.symm
    have h := hmul (hi.trans_le hk) (Nat.lt_succ_self k |>.trans_le hk) τ
      (ih (Nat.le_of_lt hk) τ hτ)
    change P (Equiv.swap i k * (Equiv.swap i k * σ)) at h
    simpa [← mul_assoc] using h

private theorem permutation_surjective (n : ℕ) :
    Function.Surjective (permutation (F := F) (n := n)) := by
  intro σ
  suffices ∃ g : monomial F n, (permutation g).val = σ.val by
    obtain ⟨g, hg⟩ := this
    exact ⟨g, Subtype.ext hg⟩
  apply blockPermutations_induction (P := fun τ => ∃ g : monomial F n,
    (permutation g).val = τ) n ?_ ?_ σ.property
  · exact ⟨1, by rw [map_one]; rfl⟩
  · rintro i j hi hj σ ⟨g, hg⟩
    by_cases hij : i = j
    · subst j
      refine ⟨g, ?_⟩
      rw [show Equiv.swap i i = 1 from Equiv.swap_self i, one_mul]
      exact hg
    · let q : monomial F n := ⟨w hij (1 : Fˣ), w_mem_monomial hi hj hij _⟩
      refine ⟨q * g, ?_⟩
      rw [map_mul, show permutation q = blockSwap hi hj from permutation_w hi hj hij _]
      change Equiv.swap i j * (permutation g).val = _
      rw [hg]

/-! Modulo the diagonal lifts, the signed transposition classes satisfy the relations
used in last-letter elimination. -/

private theorem w_div_eq_h_div {i j : ℕ} (hij : i ≠ j) (a b : Fˣ) :
    w hij a * (w hij b)⁻¹ = h hij a * (h hij b)⁻¹ := by
  change w hij a * (w hij b)⁻¹ =
    (w hij a * w hij (-1)) * (w hij b * w hij (-1))⁻¹
  group

private theorem conj_h {g : Steinberg F} {σ : Equiv.Perm ℕ} {d : ℕ → Fˣ}
    (hg : HasMonomialImage g σ d) {i j : ℕ} (hij : i ≠ j) (a : Fˣ) :
    g * h hij a * g⁻¹ = h (σ.injective.ne hij) (d i / d j * a) *
      (h (σ.injective.ne hij) (d i / d j))⁻¹ := by
  change (MulAut.conj g) (w hij a * w hij (-1)) = _
  rw [map_mul]
  rw [show (MulAut.conj g) (w hij a) = _ from conj_w hg hij a,
    show (MulAut.conj g) (w hij (-1)) = _ from conj_w hg hij (-1),
    mul_neg, mul_one, w_neg, w_div_eq_h_div]

private def diagonalInMonomial (F : Type u) [Field F] (n : ℕ) : Subgroup (monomial F n) :=
  (diagonal F n).comap (monomial F n).subtype

private instance diagonalInMonomial_normal (n : ℕ) : (diagonalInMonomial F n).Normal where
  conj_mem x hx g := by
    obtain ⟨d, hd⟩ := permutation_image g
    let σ := permutation g
    have hs : ∀ {i}, i < n → σ.val i < n := perm_in_block σ.property
    change x.val ∈ (diagonal F n).comap (MulAut.conj g.val).toMonoidHom
    refine (Subgroup.closure_le _).mpr ?_ hx
    rintro _ ⟨i, j, hi, hj, hij, a, rfl⟩
    change g.val * h hij a * g.val⁻¹ ∈ diagonal F n
    rw [conj_h hd.hasMonomialImage]
    exact (diagonal F n).mul_mem
      (h_mem_diagonal (hs hi) (hs hj) (σ.val.injective.ne hij) _)
      ((diagonal F n).inv_mem (h_mem_diagonal (hs hi) (hs hj) (σ.val.injective.ne hij) _))

private theorem diagonalInMonomial_le_ker (n : ℕ) :
    diagonalInMonomial F n ≤ (permutation (F := F) (n := n)).ker := by
  rintro ⟨g, hg⟩ hd
  change g ∈ diagonal F n at hd
  change permutation ⟨g, hg⟩ = 1
  have hh : ∀ (x : Steinberg F) (hx : x ∈ diagonal F n),
      permutation ⟨x, diagonal_le_monomial n hx⟩ = 1 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, j, hi, hj, hij, a, rfl⟩ := hx
      exact permutation_h hi hj hij a
    | one => exact map_one permutation
    | mul x y hx hy ihx ihy =>
      change permutation (⟨x, diagonal_le_monomial n hx⟩ * ⟨y, diagonal_le_monomial n hy⟩) = 1
      rw [map_mul, ihx, ihy, mul_one]
    | inv x hx ih =>
      change permutation (⟨x, diagonal_le_monomial n hx⟩ : monomial F n)⁻¹ = 1
      rw [map_inv, ih, inv_one]
  exact hh g hd

private abbrev MonomialQuotient (F : Type u) [Field F] (n : ℕ) :=
  (monomial F n) ⧸ diagonalInMonomial F n

private def quotientPermutation (F : Type u) [Field F] (n : ℕ) :
    MonomialQuotient F n →* Equiv.Perm ℕ :=
  (blockPermutations n).subtype.comp
    (QuotientGroup.lift (diagonalInMonomial F n) permutation (diagonalInMonomial_le_ker n))

private def wClass {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (a : Fˣ) :
    MonomialQuotient F n :=
  QuotientGroup.mk' (diagonalInMonomial F n) ⟨w hij a, w_mem_monomial hi hj hij a⟩

private theorem wClass_eq {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (a b : Fˣ) :
    wClass hi hj hij a = wClass hi hj hij b := by
  apply mul_inv_eq_one.mp
  rw [wClass, wClass, ← map_inv, ← map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  change w hij a * (w hij b)⁻¹ ∈ diagonal F n
  rw [w_div_eq_h_div]
  exact (diagonal F n).mul_mem (h_mem_diagonal hi hj hij a)
    ((diagonal F n).inv_mem (h_mem_diagonal hi hj hij b))

private theorem wClass_inv {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (a : Fˣ) :
    (wClass hi hj hij a)⁻¹ = wClass hi hj hij (-a) := by
  rw [wClass, wClass, ← map_inv]
  congr 1
  apply Subtype.ext
  exact (w_neg hij a).symm

private theorem wClass_reverse {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (a : Fˣ) :
    wClass hj hi hij.symm (-a⁻¹) = wClass hi hj hij a := by
  rw [wClass, wClass]
  congr 1
  apply Subtype.ext
  exact w_reverse hij a

private theorem wClass_conj {n i j p q : ℕ} (hi : i < n) (hj : j < n) (hp : p < n) (hq : q < n)
    (hij : i ≠ j) (hpq : p ≠ q) (a b : Fˣ) :
    wClass hi hj hij a * wClass hp hq hpq b * (wClass hi hj hij a)⁻¹ =
      wClass (perm_in_block (blockSwap hi hj).property hp)
        (perm_in_block (blockSwap hi hj).property hq)
        ((Equiv.swap i j).injective.ne hpq)
        (signedScale i j a p / signedScale i j a q * b) := by
  simp only [wClass, ← map_inv, ← map_mul]
  congr 1
  apply Subtype.ext
  exact conj_w (w_image hij a) hpq b

private def transposition (F : Type u) [Field F] (n i j : ℕ) : MonomialQuotient F n :=
  if h : i < n ∧ j < n ∧ i ≠ j then wClass h.1 h.2.1 h.2.2 (1 : Fˣ) else 1

private theorem transposition_eq_wClass {n i j : ℕ} (hi : i < n) (hj : j < n)
    (hij : i ≠ j) (a : Fˣ) : transposition F n i j = wClass hi hj hij a := by
  rw [transposition, dite_eq_left ⟨hi, hj, hij⟩]
  exact wClass_eq hi hj hij _ _

private theorem transposition_diag (n i : ℕ) : transposition F n i i = 1 := by
  simp [transposition]

private theorem transposition_symm (n i j : ℕ) : transposition F n i j = transposition F n j i := by
  by_cases h : i < n ∧ j < n ∧ i ≠ j
  · rw [transposition_eq_wClass h.1 h.2.1 h.2.2 (1 : Fˣ),
      transposition_eq_wClass h.2.1 h.1 h.2.2.symm (-(1 : Fˣ)⁻¹)]
    exact (wClass_reverse h.1 h.2.1 h.2.2 _).symm
  · have h' : ¬ (j < n ∧ i < n ∧ j ≠ i) := fun e => h ⟨e.2.1, e.1, e.2.2.symm⟩
    simp [transposition, h, h']

private theorem transposition_inv (n i j : ℕ) : (transposition F n i j)⁻¹ = transposition F n i j := by
  by_cases h : i < n ∧ j < n ∧ i ≠ j
  · rw [transposition_eq_wClass h.1 h.2.1 h.2.2 (1 : Fˣ), wClass_inv]
    exact wClass_eq h.1 h.2.1 h.2.2 _ _
  · simp [transposition, h]

private theorem transposition_conj {n i j p q : ℕ} (hi : i < n) (hj : j < n)
    (hp : p < n) (hq : q < n) :
    transposition F n i j * transposition F n p q * (transposition F n i j)⁻¹ =
      transposition F n (Equiv.swap i j p) (Equiv.swap i j q) := by
  by_cases he : i = j
  · subst j
    simp [transposition_diag]
  by_cases he' : p = q
  · subst q
    simp [transposition_diag]
  have hw := wClass_conj hi hj hp hq he he' (1 : Fˣ) (1 : Fˣ)
  rw [transposition_eq_wClass hi hj he (1 : Fˣ), transposition_eq_wClass hp hq he' (1 : Fˣ), hw]
  exact (transposition_eq_wClass (perm_in_block (blockSwap hi hj).property hp)
    (perm_in_block (blockSwap hi hj).property hq) ((Equiv.swap i j).injective.ne he') _).symm

private theorem transposition_perm {n i j : ℕ} (hi : i < n) (hj : j < n) :
    quotientPermutation F n (transposition F n i j) = Equiv.swap i j := by
  by_cases he : i = j
  · subst j
    rw [transposition_diag, map_one]
    exact (Equiv.swap_self i).symm
  · rw [transposition_eq_wClass hi hj he (1 : Fˣ)]
    change (QuotientGroup.lift (diagonalInMonomial F n) permutation
      (diagonalInMonomial_le_ker n)
      (QuotientGroup.mk ⟨w he (1 : Fˣ), w_mem_monomial hi hj he _⟩)).val = _
    rw [QuotientGroup.lift_mk', permutation_w hi hj he (1 : Fˣ)]
    rfl

private theorem quotient_mem_transpositionWords {n : ℕ} {g : Steinberg F} (hg : g ∈ monomial F n) :
    QuotientGroup.mk' (diagonalInMonomial F n) ⟨g, hg⟩ ∈
      transpositionWords (transposition F n) n := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, j, hi, hj, hij, a, rfl⟩ := hx
    change wClass hi hj hij a ∈ transpositionWords (transposition F n) n
    rw [← transposition_eq_wClass hi hj hij a]
    exact transposition_mem _ hi hj
  | one =>
    change QuotientGroup.mk' (diagonalInMonomial F n) 1 ∈ _
    rw [map_one]
    exact Subgroup.one_mem _
  | mul x y hx hy ihx ihy =>
    change QuotientGroup.mk' (diagonalInMonomial F n) (⟨x, hx⟩ * ⟨y, hy⟩) ∈ _
    rw [map_mul]
    exact Subgroup.mul_mem _ ihx ihy
  | inv x hx ih =>
    change QuotientGroup.mk' (diagonalInMonomial F n) (⟨x, hx⟩ : monomial F n)⁻¹ ∈ _
    rw [map_inv]
    exact Subgroup.inv_mem _ ih

private theorem permutation_eq_one_iff {n : ℕ} (g : monomial F n) :
    permutation g = 1 ↔ g.val ∈ diagonal F n := by
  constructor
  · intro hg
    have he := transposition_word_kernel n (transposition F n) (quotientPermutation F n)
      (transposition_diag (F := F) n) (transposition_symm (F := F) n) (transposition_inv (F := F) n)
      (fun hi hj hp hq => transposition_conj (F := F) hi hj hp hq) (fun hi hj => transposition_perm (F := F) hi hj)
      (quotient_mem_transpositionWords g.property) (by
        change (QuotientGroup.lift (diagonalInMonomial F n) permutation
          (diagonalInMonomial_le_ker n) (QuotientGroup.mk g)).val = _
        rw [QuotientGroup.lift_mk', hg]
        rfl)
    exact (QuotientGroup.eq_one_iff g).mp he
  · exact fun h => diagonalInMonomial_le_ker (F := F) n (show g ∈ diagonalInMonomial F n from h)

theorem permutation_projection : Specs.SteinbergNormalForm.PermutationProjection := by
  intro F _ n _
  refine ⟨permutation, permutation_surjective n, ?_, permutation_eq_one_iff⟩
  intro g
  obtain ⟨d, hd⟩ := permutation_image g
  exact ⟨d, hd.hasMonomialImage⟩


private theorem project_monomial_eq_one_of_upper {n : ℕ} {m : Steinberg F}
    (hm : m ∈ monomial F n) (ht : HasUpperImage n m) : project m = 1 := by
  classical
  obtain ⟨A, hA, _, hAd⟩ := ht
  obtain ⟨σ, d, _, B, hB, hBe⟩ := monomial_atBlock hm
  have he : A = B := StableGL.ofFinite_injective n (hA.symm.trans hB)
  subst B
  have hfix : ∀ i : Fin n, σ.val i.val = i.val := by
    intro i
    by_contra hn
    have e := hAd i
    rw [hBe, ite_eq_right (Ne.symm hn)] at e
    exact zero_ne_one e
  have hunit : ∀ i : Fin n, (d i.val : F) = 1 := by
    intro i
    simpa [hBe, hfix] using hAd i
  have hA' : A = 1 := by
    apply Units.ext
    ext i j
    simp [hBe, hfix, hunit, Matrix.one_apply, Fin.ext_iff]
  rw [hA, hA', map_one]

open private ker_project_le_center from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.RootLifts

theorem kernel_reduction : Specs.SteinbergNormalForm.KernelReduction := by
  intro F _ z
  have hz : project (z : Steinberg F) = 1 := by
    change ((Steinberg.toElementary (z : Steinberg F) : Elementary F) : StableGL F) = 1
    have he : Steinberg.toElementary (z : Steinberg F) = 1 := z.property
    rw [he]
    rfl
  obtain ⟨n, hn, hzn⟩ := exists_mem_block (z : Steinberg F)
  obtain ⟨l, m, r, hl, hm, hr, he⟩ := normal_form n hn _ hzn
  rw [he, map_mul, map_mul] at hz
  have e : project m = project (l⁻¹ * r⁻¹) := by
    calc
      project m = (project l)⁻¹ * (project l * project m * project r) * (project r)⁻¹ := by group
      _ = project (l⁻¹ * r⁻¹) := by rw [hz, mul_one, map_mul, map_inv, map_inv]
  have hm1 : project m = 1 := by
    apply project_monomial_eq_one_of_upper hm
    obtain ⟨A, hA, hAt, hAd⟩ := upper_image ((upper F n).mul_mem
      ((upper F n).inv_mem hl) ((upper F n).inv_mem hr))
    exact ⟨A, e.trans hA, hAt, hAd⟩
  have hneutral : permutation (⟨m, hm⟩ : monomial F n) = 1 := by
    obtain ⟨d, hd⟩ := permutation_image (⟨m, hm⟩ : monomial F n)
    have h1 : HasMonomialImage m 1 (fun _ => 1) := by
      exact ⟨n, 1, by rw [hm1, map_one], fun _ _ => ⟨rfl, rfl⟩,
        fun i j => by
          change (1 : Matrix (Fin n) (Fin n) F) i j = if i.val = j.val then 1 else 0
          simp [Matrix.one_apply, Fin.ext_iff]⟩
    exact Subtype.ext (monomial_perm_unique hd.hasMonomialImage h1)
  have hLR : l * r = 1 := by
    apply upper_project_eq_one ((upper F n).mul_mem hl hr)
    rw [map_mul]
    simpa [hm1] using hz
  have hc := (Subgroup.mem_center_iff.mp (ker_project_le_center (show m ∈ project.ker from hm1))) l
  rw [he, hc, mul_assoc, hLR, mul_one]
  exact ⟨n, hn, (permutation_eq_one_iff ⟨m, hm⟩).mp hneutral⟩

end KTheoryFoundations.Milnor.SteinbergNormalForm
