import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.CliffordPermutationCover
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.NoncommRing

namespace KTheoryFoundations.Milnor.CliffordPermutationCover

noncomputable section

open CliffordAlgebra
open scoped BigOperators

local instance : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

private theorem quadratic_apply {n : ℕ} (v : Fin n → ℝ) :
    quadratic n v = ∑ i, v i * v i := by
  simp [quadratic, QuadraticMap.weightedSumSquares_apply]

private theorem polar_apply {n : ℕ} (v w : Fin n → ℝ) :
    QuadraticMap.polar (quadratic n) v w = 2 * ∑ i, v i * w i := by
  simp only [QuadraticMap.polar, quadratic_apply, Pi.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib, mul_comm (w _) (v _)]
  ring

private theorem coordinate_square {n : ℕ} (i : Fin n) :
    coordinate n i * coordinate n i = 1 := by
  rw [coordinate, ι_sq_scalar, quadratic_apply]
  simp [coordinateVector, Pi.single_apply, apply_ite]

private theorem coordinate_anticomm {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    coordinate n i * coordinate n j = -(coordinate n j * coordinate n i) := by
  apply ι_mul_ι_comm_of_isOrtho
  rw [← QuadraticMap.isOrtho_polarBilin]
  change QuadraticMap.polar (quadratic n) (coordinateVector n i) (coordinateVector n j) = 0
  rw [polar_apply]
  simp [coordinateVector, Pi.single_apply, apply_ite, Ne.symm h]

private theorem coordinate_injective (n : ℕ) : Function.Injective (coordinate n) := by
  intro i j h
  have hv : coordinateVector n i = coordinateVector n j := by
    apply (ExteriorAlgebra.ι_inj ℝ _ _).mp
    have hh := congrArg (equivExterior (quadratic n)) h
    simpa only [coordinate, equivExterior, changeFormEquiv_apply, changeForm_ι] using hh
  by_contra hn
  have hi := congrFun hv i
  simp [coordinateVector, hn] at hi

private theorem scalar_injective (n : ℕ) :
    Function.Injective (algebraMap ℝ (Algebra n)) := by
  intro r s h
  apply (ExteriorAlgebra.algebraMap_leftInverse (R := ℝ) (Fin n → ℝ)).injective
  have hh := congrArg (equivExterior (quadratic n)) h
  simpa only [equivExterior, changeFormEquiv_apply, changeForm_algebraMap] using hh

theorem root_square : Spec.RootSquare := by
  intro n i j hij
  unfold root
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, sub_mul, mul_sub, mul_sub,
    coordinate_square, coordinate_square, coordinate_anticomm hij]
  have hx : ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hx]
  simp only [sub_neg_eq_add, add_sub_assoc]
  module

theorem root_reverse : Spec.RootReverse := by
  intro n i j
  rw [root, root, ← smul_neg, neg_sub]

def generator (n : ℕ) (i j : Fin n) (h : i ≠ j) : cover n :=
  ⟨⟨root n i j, root n i j, root_square n i j h, root_square n i j h⟩,
    Subgroup.subset_closure ⟨i, j, h, rfl⟩⟩

@[simp] theorem generator_value (n : ℕ) (i j : Fin n) (h : i ≠ j) :
    ((generator n i j h).1 : Algebra n) = root n i j := rfl

private theorem generator_of_value {n : ℕ} (u : (Algebra n)ˣ)
    {i j : Fin n} (h : i ≠ j) (hu : (u : Algebra n) = root n i j) :
    u = (generator n i j h).1 :=
  Units.val_injective hu

@[simp] private theorem generator_inv {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    (generator n i j h).1⁻¹ = (generator n i j h).1 :=
  Units.val_injective rfl

private theorem involute_root (n : ℕ) (i j : Fin n) :
    involute (root n i j) = -root n i j := by
  simp only [root, coordinate, map_smul, map_sub, involute_ι, ← smul_neg]
  abel_nf

private theorem reverse_root (n : ℕ) (i j : Fin n) :
    reverse (root n i j) = root n i j := by
  simp [root, coordinate]

private theorem root_swap {n : ℕ} {i j : Fin n} (h : i ≠ j) (k : Fin n) :
    involute (root n i j) * coordinate n k =
      coordinate n (Equiv.swap i j k) * root n i j := by
  rw [involute_root, neg_mul, root]
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_neg]
  congr 1
  rcases eq_or_ne k i with rfl | hki
  · rw [Equiv.swap_apply_left, sub_mul, mul_sub, coordinate_square, coordinate_square]
    abel_nf
  rcases eq_or_ne k j with rfl | hkj
  · rw [Equiv.swap_apply_right, sub_mul, mul_sub, coordinate_square, coordinate_square]
    abel_nf
  rw [Equiv.swap_apply_of_ne_of_ne hki hkj, sub_mul, mul_sub,
    coordinate_anticomm hki.symm, coordinate_anticomm hkj.symm]
  abel_nf

private def Acts {n : ℕ} (u : (Algebra n)ˣ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ k, involute (u : Algebra n) * coordinate n k = coordinate n (σ k) * (u : Algebra n)

private theorem acts_unique {n : ℕ} {u : (Algebra n)ˣ} {σ τ : Equiv.Perm (Fin n)}
    (hσ : Acts u σ) (hτ : Acts u τ) : σ = τ := by
  apply Equiv.ext
  intro k
  apply coordinate_injective n
  have h := congrArg (· * (↑u⁻¹ : Algebra n)) ((hσ k).symm.trans (hτ k))
  simpa only [mul_assoc, Units.mul_inv, mul_one] using h

private theorem acts_one (n : ℕ) : Acts (1 : (Algebra n)ˣ) 1 := by
  intro k
  simp

private theorem acts_mul {n : ℕ} {u v : (Algebra n)ˣ} {σ τ : Equiv.Perm (Fin n)}
    (hu : Acts u σ) (hv : Acts v τ) : Acts (u * v) (σ * τ) := by
  intro k
  simp only [Units.val_mul, map_mul, Equiv.Perm.mul_apply]
  rw [mul_assoc, hv k, ← mul_assoc, hu, mul_assoc]

private theorem acts_generator {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    Acts (generator n i j h).1 (Equiv.swap i j) :=
  root_swap h

private theorem cover_induction {n : ℕ} {P : (Algebra n)ˣ → Prop}
    (hroot : ∀ (i j : Fin n) (h : i ≠ j), P (generator n i j h).1)
    (hone : P 1) (hmul : ∀ u v, P u → P v → P (u * v))
    {u : (Algebra n)ˣ} (hu : u ∈ cover n) : P u := by
  unfold cover at hu
  rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at hu
  induction hu using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · obtain ⟨i, j, h, hr⟩ := hx
      rw [generator_of_value x h hr]
      exact hroot i j h
    · change ∃ i j : Fin n, i ≠ j ∧ (↑x⁻¹ : Algebra n) = root n i j at hx
      obtain ⟨i, j, h, hr⟩ := hx
      rw [← inv_inv x, generator_of_value x⁻¹ h hr, generator_inv]
      exact hroot i j h
  | one => exact hone
  | mul x y _ _ hx hy => exact hmul x y hx hy

private theorem acts_exists {n : ℕ} (u : cover n) : ∃ σ, Acts u.1 σ :=
  cover_induction (P := fun v => ∃ σ, Acts v σ) (fun _ _ h => ⟨_, acts_generator h⟩) ⟨1, acts_one n⟩
    (fun _ _ ⟨σ, hσ⟩ ⟨τ, hτ⟩ => ⟨σ * τ, acts_mul hσ hτ⟩) u.2

/-- The permutation induced by twisted conjugation. -/
def projection (n : ℕ) : cover n →* Equiv.Perm (Fin n) where
  toFun u := (acts_exists u).choose
  map_one' := acts_unique (acts_exists 1).choose_spec (acts_one n)
  map_mul' u v := acts_unique (acts_exists (u * v)).choose_spec
    (acts_mul (acts_exists u).choose_spec (acts_exists v).choose_spec)

private theorem projection_acts {n : ℕ} (u : cover n) : Acts u.1 (projection n u) :=
  (acts_exists u).choose_spec

private theorem acts_of_spec {n : ℕ} {p : cover n →* Equiv.Perm (Fin n)}
    (hp : ActsOnCoordinates n p) (u : cover n) : Acts u.1 (p u) := by
  intro k
  have h := congrArg (· * (u.1 : Algebra n)) (hp u k)
  simpa only [mul_assoc, Units.inv_mul, mul_one] using h

theorem projection_action (n : ℕ) : ActsOnCoordinates n (projection n) := by
  intro u k
  rw [projection_acts u k, mul_assoc, Units.mul_inv, mul_one]

/-- On the full coordinate space, the action permutes coefficients by the inverse permutation. -/
theorem twisted_conjugation_vector {n : ℕ} {p : cover n →* Equiv.Perm (Fin n)}
    (hp : ActsOnCoordinates n p) (u : cover n) (v : Fin n → ℝ) :
    involute (u.1 : Algebra n) * ι (quadratic n) v * (↑u.1⁻¹ : Algebra n) =
      ι (quadratic n) (fun j => v ((p u).symm j)) := by
  let left := (LinearMap.mulRight ℝ (↑u.1⁻¹ : Algebra n)).comp
    ((LinearMap.mulLeft ℝ (involute (u.1 : Algebra n))).comp (ι (quadratic n)))
  let right := (ι (quadratic n)).comp (LinearMap.funLeft ℝ ℝ (p u).symm)
  have he : left = right := by
    apply (Pi.basisFun ℝ (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply]
    change left (coordinateVector n i) = right (coordinateVector n i)
    have hv : (fun j => coordinateVector n i ((p u).symm j)) =
        coordinateVector n (p u i) := by
      ext j
      simp [coordinateVector, Pi.single_apply, (p u).symm_apply_eq]
    change involute (u.1 : Algebra n) * coordinate n i * (↑u.1⁻¹ : Algebra n) =
      ι (quadratic n) (fun j => coordinateVector n i ((p u).symm j))
    rw [hp u i, hv, coordinate]
  exact LinearMap.congr_fun he v

@[simp] theorem projection_generator (n : ℕ) (i j : Fin n) (h : i ≠ j) :
    projection n (generator n i j h) = Equiv.swap i j :=
  acts_unique (projection_acts _) (acts_generator h)

theorem projection_surjective (n : ℕ) : Function.Surjective (projection n) := by
  intro σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, map_one _⟩
  | swap_mul σ i j h ih =>
    obtain ⟨u, rfl⟩ := ih
    exact ⟨generator n i j h * u, by simp⟩

theorem projection_exists : Spec.ProjectionExists := by
  refine ⟨projection, projection_action, projection_surjective, ?_⟩
  intro n i j u h hu
  have he : u = generator n i j h := Subtype.ext (generator_of_value u.1 h hu)
  simpa only [he] using projection_generator n i j h

private theorem sign_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permutationSign n (σ * τ) = permutationSign n σ * permutationSign n τ := by
  simp [permutationSign, Units.val_mul]

private theorem involute_of_acts {n : ℕ} (u : cover n) :
    involute (u.1 : Algebra n) = permutationSign n (projection n u) • (u.1 : Algebra n) := by
  have h : ∃ σ, Acts u.1 σ ∧
      involute (u.1 : Algebra n) = permutationSign n σ • (u.1 : Algebra n) :=
    cover_induction (n := n) (P := fun v => ∃ σ, Acts v σ ∧
      involute (v : Algebra n) = permutationSign n σ • (v : Algebra n))
      (fun i j hij => ⟨Equiv.swap i j, acts_generator hij, by
        simp [permutationSign, Equiv.Perm.sign_swap hij, involute_root]⟩)
      ⟨1, acts_one n, by simp [permutationSign]⟩
      (fun v w ⟨σ, hs, hv⟩ ⟨τ, ht, hw⟩ => ⟨σ * τ, acts_mul hs ht, by
        simp only [Units.val_mul, map_mul, hv, hw, sign_mul, smul_mul_assoc,
          mul_smul_comm, smul_smul, mul_comm (permutationSign n τ)]⟩) u.2
  obtain ⟨σ, hσ, hsign⟩ := h
  rwa [acts_unique hσ (projection_acts u)] at hsign

theorem conjugation : Spec.Conjugation := by
  intro n p hp u i j
  have hπ := acts_unique (projection_acts u) (acts_of_spec hp u)
  have ht : involute (u.1 : Algebra n) * root n i j * (↑u.1⁻¹ : Algebra n) =
      root n (p u i) (p u j) := by
    simp only [root, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hp u i, hp u j]
  rw [involute_of_acts, hπ, smul_mul_assoc, smul_mul_assoc] at ht
  have hs : permutationSign n (p u) * permutationSign n (p u) = 1 := by
    unfold permutationSign
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  rw [← ht, smul_smul, hs, one_smul]

theorem negative_unit : Spec.NegativeUnit := by
  intro n hn
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp [i, j] at this
  have he : (generator n j i hij.symm).1 * (generator n i j hij).1 = -1 := by
    apply Units.val_injective
    simp only [Units.val_mul, generator_value, Units.coe_neg_one, root_reverse n i j,
      neg_mul, root_square n i j hij]
  rw [← he]
  exact (cover n).mul_mem (generator n j i hij.symm).2 (generator n i j hij).2

private theorem reverse_inv {n : ℕ} (u : cover n) :
    reverse (u.1 : Algebra n) = (↑u.1⁻¹ : Algebra n) :=
  cover_induction (P := fun v => reverse (v : Algebra n) = (↑v⁻¹ : Algebra n))
    (fun i j h => by rw [generator_inv]; exact reverse_root n i j) (by simp)
    (fun v w hv hw => by simp only [Units.val_mul, reverse.map_mul, hv, hw, mul_inv_rev]) u.2

private def coordinateWord {n : ℕ} (Q : QuadraticForm ℝ (Fin n → ℝ))
    (l : List (Fin n)) : CliffordAlgebra Q :=
  (l.map fun i => ι Q (coordinateVector n i)).prod

@[simp] private theorem coordinateWord_nil {n : ℕ} (Q : QuadraticForm ℝ (Fin n → ℝ)) :
    coordinateWord Q [] = 1 := rfl

@[simp] private theorem coordinateWord_cons {n : ℕ} (Q : QuadraticForm ℝ (Fin n → ℝ))
    (i : Fin n) (l : List (Fin n)) :
    coordinateWord Q (i :: l) = ι Q (coordinateVector n i) * coordinateWord Q l := rfl

private theorem contract_coordinateWord {n : ℕ} {Q : QuadraticForm ℝ (Fin n → ℝ)}
    (d : Module.Dual ℝ (Fin n → ℝ)) (l : List (Fin n))
    (hd : ∀ j ∈ l, d (coordinateVector n j) = 0) :
    contractLeft d (coordinateWord Q l) = 0 := by
  induction l with
  | nil => simp [coordinateWord]
  | cons j l ih =>
    rw [coordinateWord_cons, contractLeft_ι_mul, hd j (by simp), ih]
    · simp
    · exact fun k hk => hd k (by simp [hk])

private theorem exterior_coordinateWord {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) :
    equivExterior (quadratic n) (coordinateWord (quadratic n) l) =
      coordinateWord (0 : QuadraticForm ℝ (Fin n → ℝ)) l := by
  simp only [equivExterior, changeFormEquiv_apply]
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [coordinateWord_cons, coordinateWord_cons, changeForm_ι_mul, ih hl.2,
      contract_coordinateWord, sub_zero]
    intro j hj
    have hne : i ≠ j := fun h => hl.1 (h ▸ hj)
    have hp : QuadraticMap.polar (quadratic n) (coordinateVector n i) (coordinateVector n j) = 0 := by
      rw [polar_apply]
      simp [coordinateVector, Pi.single_apply, apply_ite, Ne.symm hne]
    rw [QuadraticMap.associated_apply]
    change ⅟(2 : ℝ) • QuadraticMap.polar (-(quadratic n : (Fin n → ℝ) → ℝ))
      (coordinateVector n i) (coordinateVector n j) = 0
    rw [QuadraticMap.polar_neg, hp, neg_zero, smul_zero]

private def wordBasis (n : ℕ) : Module.Basis (Finset (Fin n)) ℝ (Algebra n) :=
  (Pi.basisFun ℝ (Fin n)).ExteriorAlgebra.map (equivExterior (quadratic n)).symm

private def orderedIndices {n : ℕ} (s : Finset (Fin n)) : List (Fin n) :=
  List.ofFn (Set.powersetCard.ofFinEmbEquiv.symm
    (Set.powersetCard.ofCard (rfl : s.card = s.card)))

private theorem orderedIndices_nodup {n : ℕ} (s : Finset (Fin n)) :
    (orderedIndices s).Nodup := by
  unfold orderedIndices
  exact List.nodup_ofFn_ofInjective (Set.powersetCard.ofFinEmbEquiv.symm
    (Set.powersetCard.ofCard (rfl : s.card = s.card))).injective

private theorem wordBasis_apply {n : ℕ} (s : Finset (Fin n)) :
    wordBasis n s = coordinateWord (quadratic n) (orderedIndices s) := by
  apply (equivExterior (quadratic n)).injective
  simp only [wordBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    exterior_coordinateWord _ (orderedIndices_nodup s)]
  rw [ExteriorAlgebra.basis_apply_ofCard _ (rfl : s.card = s.card)]
  simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, Function.comp_apply,
    Pi.basisFun_apply, orderedIndices, coordinateWord, List.map_ofFn]
  rfl

private def coordinateFlip {n : ℕ} (i : Fin n) : Algebra n →ₗ[ℝ] Algebra n :=
  (LinearMap.mulRight ℝ (coordinate n i)).comp
    ((LinearMap.mulLeft ℝ (coordinate n i)).comp (involute (Q := quadratic n)).toLinearMap)

private theorem coordinateFlip_apply {n : ℕ} (i : Fin n) (x : Algebra n) :
    coordinateFlip i x = coordinate n i * involute x * coordinate n i := rfl

private theorem coordinateFlip_mul {n : ℕ} (i : Fin n) (x y : Algebra n) :
    coordinateFlip i (x * y) = coordinateFlip i x * coordinateFlip i y := by
  simp only [coordinateFlip_apply, map_mul]
  calc
    _ = (coordinate n i * involute x) * (coordinate n i * coordinate n i) *
        involute y * coordinate n i := by simp [coordinate_square, mul_assoc]
    _ = _ := by noncomm_ring

private theorem coordinateFlip_coordinate {n : ℕ} (i j : Fin n) :
    coordinateFlip i (coordinate n j) = if i = j then -coordinate n j else coordinate n j := by
  have hι : involute (coordinate n j) = -coordinate n j := involute_ι _
  rw [coordinateFlip_apply, hι, mul_neg, neg_mul]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, coordinate_square, one_mul]
  · rw [ite_eq_right h, coordinate_anticomm h, neg_mul, mul_assoc, coordinate_square, mul_one, neg_neg]

private theorem coordinateFlip_word {n : ℕ} (i : Fin n) (l : List (Fin n)) (hl : l.Nodup) :
    coordinateFlip i (coordinateWord (quadratic n) l) =
      if i ∈ l then -coordinateWord (quadratic n) l else coordinateWord (quadratic n) l := by
  induction l with
  | nil => simp [coordinateFlip_apply, coordinate_square]
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    simp only [coordinateWord_cons, coordinateFlip_mul, ih hl.2]
    change (coordinateFlip i (coordinate n j)) *
        (if i ∈ l then -coordinateWord (quadratic n) l else coordinateWord (quadratic n) l) = _
    rw [coordinateFlip_coordinate]
    by_cases hij : i = j
    · subst j
      simp [coordinate, hl.1]
    · by_cases hi : i ∈ l <;> simp [coordinate, hij, hi]

private theorem mem_orderedIndices {n : ℕ} {i : Fin n} {s : Finset (Fin n)} :
    i ∈ orderedIndices s ↔ i ∈ s := by
  simp only [orderedIndices, List.mem_ofFn]
  change (∃ j, Set.powersetCard.ofFinEmbEquiv.symm
    (Set.powersetCard.ofCard (rfl : s.card = s.card)) j = i) ↔ i ∈ s
  exact Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem _ _

/-- An element fixed by every coordinate flip is a scalar. -/
private theorem scalar_of_fixed {n : ℕ} (x : Algebra n)
    (hx : ∀ i, coordinateFlip i x = x) : ∃ r : ℝ, x = algebraMap ℝ (Algebra n) r := by
  let b := wordBasis n
  have hzero (s : Finset (Fin n)) (hs : s ≠ ∅) : b.repr x s = 0 := by
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have h := congrArg (fun y => b.repr y s) (hx i)
    conv_lhs at h => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at h
    have hb (t : Finset (Fin n)) :
        coordinateFlip i (b t) = if i ∈ t then -(b t) else b t := by
      simp only [b, wordBasis_apply, coordinateFlip_word i _ (orderedIndices_nodup t),
        mem_orderedIndices]
    simp only [hb, apply_ite (fun y => b.repr y s), map_neg, Finsupp.neg_apply,
      Module.Basis.repr_self, Finsupp.single_apply] at h
    rw [Finset.sum_eq_single s] at h
    · simp [hi] at h
      linarith
    · intro t ht hts
      simp [hts]
    · simp
  refine ⟨b.repr x ∅, ?_⟩
  calc
    x = ∑ s, b.repr x s • b s := (b.sum_repr x).symm
    _ = b.repr x ∅ • b ∅ := by
      rw [Finset.sum_eq_single ∅]
      · intro s hs hne
        simp [hzero s hne]
      · simp
    _ = algebraMap ℝ (Algebra n) (b.repr x ∅) := by
      rw [_root_.Algebra.algebraMap_eq_smul_one]
      simp [b, wordBasis_apply, orderedIndices, coordinateWord]

private theorem kernel_scalar {n : ℕ} {p : cover n →* Equiv.Perm (Fin n)}
    (hp : ActsOnCoordinates n p) {u : cover n} (hu : u ∈ p.ker) :
    ∃ r : ℝ, (u.1 : Algebra n) = algebraMap ℝ (Algebra n) r := by
  apply scalar_of_fixed
  intro i
  have hi := acts_of_spec hp u i
  change p u = 1 at hu
  rw [hu, Equiv.Perm.one_apply] at hi
  rw [coordinateFlip_apply, mul_assoc (coordinate n i), hi,
    ← mul_assoc, coordinate_square, one_mul]

private theorem kernel_iff {n : ℕ} {p : cover n →* Equiv.Perm (Fin n)}
    (hp : ActsOnCoordinates n p) (u : cover n) :
    u ∈ p.ker ↔ (u.1 : Algebra n) = 1 ∨ (u.1 : Algebra n) = -1 := by
  constructor
  · intro hu
    obtain ⟨r, hr⟩ := kernel_scalar hp hu
    have h := reverse_inv u
    rw [hr, reverse.commutes] at h
    have hh := Units.mul_inv u.1
    rw [← h, hr, ← map_mul, ← (algebraMap ℝ (Algebra n)).map_one] at hh
    have hr' := scalar_injective n hh
    rcases mul_self_eq_one_iff.mp hr' with h | h
    · exact Or.inl (by simp [hr, h])
    · exact Or.inr (by simp [hr, h])
  · intro hu
    change p u = 1
    apply acts_unique (acts_of_spec hp u)
    intro i
    rcases hu with h | h <;> simp [h]

private theorem neg_one_ne_one_algebra (n : ℕ) : (-1 : Algebra n) ≠ 1 := by
  intro h
  have he : algebraMap ℝ (Algebra n) (-1) = algebraMap ℝ (Algebra n) 1 := by simpa using h
  have := scalar_injective n he
  norm_num at this

theorem kernel : Spec.Kernel := by
  intro n p _ hp
  refine ⟨neg_one_ne_one_algebra n, kernel_iff hp, ?_⟩
  intro u hu
  rw [Subgroup.mem_center_iff]
  intro v
  apply Subtype.ext
  apply Units.val_injective
  rcases (kernel_iff hp u).mp hu with h | h <;> simp [Units.val_mul, h]

private def extendCoordinates {n m : ℕ} (f : Fin n ↪ Fin m) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun v := Function.extend f v 0
  map_add' v w := by
    ext j
    by_cases h : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := h
      simp [f.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
  map_smul' r v := by
    ext j
    by_cases h : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := h
      simp [f.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]

private theorem extendCoordinates_image {n m : ℕ} (f : Fin n ↪ Fin m)
    (v : Fin n → ℝ) (i : Fin n) : extendCoordinates f v (f i) = v i :=
  f.injective.extend_apply _ _ _

private theorem extendCoordinates_outside {n m : ℕ} (f : Fin n ↪ Fin m)
    (v : Fin n → ℝ) {j : Fin m} (hj : j ∉ Set.range f) : extendCoordinates f v j = 0 :=
  Function.extend_apply' _ _ _ hj

private theorem extendCoordinates_basis {n m : ℕ} (f : Fin n ↪ Fin m) (i : Fin n) :
    extendCoordinates f (coordinateVector n i) = coordinateVector m (f i) := by
  ext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨j, rfl⟩ := hj
    simp [extendCoordinates_image, coordinateVector, Pi.single_apply, f.injective.eq_iff]
  · have hj' : j ≠ f i := fun h => hj ⟨i, h.symm⟩
    simp [extendCoordinates_outside f _ hj, coordinateVector, hj']

private def coordinateIsometry {n m : ℕ} (f : Fin n ↪ Fin m) :
    quadratic n →qᵢ quadratic m where
  toLinearMap := extendCoordinates f
  map_app' v := by
    classical
    simp only [quadratic_apply]
    let s := Finset.univ.image f
    have h : ∑ j ∈ s, extendCoordinates f v j * extendCoordinates f v j = ∑ i, v i * v i := by
      simp only [s, Finset.sum_image f.injective.injOn, extendCoordinates_image]
    rw [← h]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hj' : j ∉ Set.range f := by simpa [s] using hj
    simp [extendCoordinates_outside f _ hj']

/-- The algebra homomorphism induced by the isometric inclusion of coordinate blocks. -/
def blockAlgebra {n m : ℕ} (f : Fin n ↪ Fin m) : Algebra n →ₐ[ℝ] Algebra m :=
  CliffordAlgebra.map (coordinateIsometry f)

@[simp] theorem blockAlgebra_coordinate {n m : ℕ} (f : Fin n ↪ Fin m) (i : Fin n) :
    blockAlgebra f (coordinate n i) = coordinate m (f i) := by
  rw [blockAlgebra, coordinate, map_apply_ι]
  change ι (quadratic m) (extendCoordinates f (coordinateVector n i)) = coordinate m (f i)
  rw [extendCoordinates_basis, coordinate]

@[simp] theorem blockAlgebra_root {n m : ℕ} (f : Fin n ↪ Fin m) (i j : Fin n) :
    blockAlgebra f (root n i j) = root m (f i) (f j) := by
  simp [root]

private theorem block_units_mem {n m : ℕ} (f : Fin n ↪ Fin m) (u : cover n) :
    Units.map (blockAlgebra f).toMonoidHom u.1 ∈ cover m := by
  apply cover_induction (P := fun v => Units.map (blockAlgebra f).toMonoidHom v ∈ cover m) ?_
    (by simp) (fun v w hv hw => by simpa only [map_mul] using (cover m).mul_mem hv hw) u.2
  intro i j hij
  apply Subgroup.subset_closure
  exact ⟨f i, f j, f.injective.ne hij, blockAlgebra_root f i j⟩

/-- The map of permutation covers induced by an inclusion of coordinate blocks. -/
def block {n m : ℕ} (f : Fin n ↪ Fin m) : cover n →* cover m :=
  ((Units.map (blockAlgebra f).toMonoidHom).comp (cover n).subtype).codRestrict
    (cover m) (block_units_mem f)

@[simp] theorem block_value {n m : ℕ} (f : Fin n ↪ Fin m) (u : cover n) :
    ((block f u).1 : Algebra m) = blockAlgebra f (u.1 : Algebra n) := rfl

@[simp] theorem block_generator {n m : ℕ} (f : Fin n ↪ Fin m) (i j : Fin n) (h : i ≠ j) :
    block f (generator n i j h) = generator m (f i) (f j) (f.injective.ne h) := by
  apply Subtype.ext
  apply Units.val_injective
  simp

private theorem swap_viaEmbedding {n m : ℕ} (f : Fin n ↪ Fin m) (i j : Fin n) :
    (Equiv.swap i j).viaEmbedding f = Equiv.swap (f i) (f j) := by
  apply Equiv.ext
  intro k
  by_cases hk : k ∈ Set.range f
  · obtain ⟨k, rfl⟩ := hk
    rw [Equiv.Perm.viaEmbedding_apply]
    rcases eq_or_ne k i with rfl | hki
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
    rcases eq_or_ne k j with rfl | hkj
    · rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj,
      Equiv.swap_apply_of_ne_of_ne (f.injective.ne hki) (f.injective.ne hkj)]
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hk,
      Equiv.swap_apply_of_ne_of_ne (fun h => hk ⟨i, h.symm⟩) (fun h => hk ⟨j, h.symm⟩)]

theorem projection_block {n m : ℕ} (f : Fin n ↪ Fin m) (u : cover n) :
    projection m (block f u) = (projection n u).viaEmbedding f := by
  let left := (projection m).comp (block f)
  let right := (Equiv.Perm.viaEmbeddingHom f).comp (projection n)
  have h : ∃ hu : u.1 ∈ cover n, left ⟨u.1, hu⟩ = right ⟨u.1, hu⟩ := by
    apply cover_induction
      (P := fun v => ∃ hv : v ∈ cover n, left ⟨v, hv⟩ = right ⟨v, hv⟩)
      ?_ ?_ ?_ u.2
    · intro i j hij
      refine ⟨(generator n i j hij).2, ?_⟩
      change projection m (block f (generator n i j hij)) =
        (projection n (generator n i j hij)).viaEmbedding f
      simp [swap_viaEmbedding]
    · refine ⟨(cover n).one_mem, ?_⟩
      change left 1 = right 1
      simp
    · intro v w ⟨hv, hleft⟩ ⟨hw, hright⟩
      refine ⟨(cover n).mul_mem hv hw, ?_⟩
      change left (⟨v, hv⟩ * ⟨w, hw⟩) = right (⟨v, hv⟩ * ⟨w, hw⟩)
      rw [map_mul, map_mul, hleft, hright]
  exact h.choose_spec

private theorem blockAlgebra_ext {n m : ℕ} {a b : Algebra n →ₐ[ℝ] Algebra m}
    (h : ∀ i, a (coordinate n i) = b (coordinate n i)) : a = b := by
  apply CliffordAlgebra.hom_ext
  apply (Pi.basisFun ℝ (Fin n)).ext
  intro i
  simpa only [Pi.basisFun_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    coordinate, coordinateVector] using h i

@[simp] theorem block_refl (n : ℕ) (u : cover n) :
    block (Function.Embedding.refl (Fin n)) u = u := by
  have ha : blockAlgebra (Function.Embedding.refl (Fin n)) = AlgHom.id ℝ (Algebra n) := by
    apply blockAlgebra_ext
    intro i
    simp
  apply Subtype.ext
  apply Units.val_injective
  simp [ha]

theorem block_trans {n m k : ℕ} (f : Fin n ↪ Fin m) (g : Fin m ↪ Fin k) (u : cover n) :
    block (f.trans g) u = block g (block f u) := by
  have ha : blockAlgebra (f.trans g) = (blockAlgebra g).comp (blockAlgebra f) := by
    apply blockAlgebra_ext
    intro i
    simp
  apply Subtype.ext
  apply Units.val_injective
  simp [ha]

theorem block_injective {n m : ℕ} (f : Fin n ↪ Fin m) : Function.Injective (block f) := by
  apply (MonoidHom.ker_eq_bot_iff (block f)).mp
  apply le_antisymm ?_ bot_le
  intro u hu
  change u = 1
  change block f u = 1 at hu
  have hp := projection_block f u
  rw [hu, map_one] at hp
  have hp' : u ∈ (projection n).ker := by
    change projection n u = 1
    apply Equiv.Perm.viaEmbeddingHom_injective (ι := f)
    simpa only [Equiv.Perm.viaEmbeddingHom_apply, map_one] using hp.symm
  rcases (kernel_iff (projection_action n) u).mp hp' with h | h
  · exact Subtype.ext (Units.val_injective h)
  · have he := congrArg (fun v : cover m => (v.1 : Algebra m)) hu
    have hc : (-1 : Algebra m) = 1 := by simpa [block_value, h] using he
    exact (neg_one_ne_one_algebra m hc).elim

theorem block_kernel {n m : ℕ} (f : Fin n ↪ Fin m) (hn : 3 ≤ n) :
    Set.BijOn (block f) (projection n).ker (projection m).ker := by
  refine ⟨?_, (block_injective f).injOn, ?_⟩
  · intro u hu
    change projection n u = 1 at hu
    change projection m (block f u) = 1
    rw [projection_block, hu, ← Equiv.Perm.viaEmbeddingHom_apply, map_one]
  · intro v hv
    rcases (kernel_iff (projection_action m) v).mp hv with h | h
    · refine ⟨1, by simp, ?_⟩
      simpa using (Subtype.ext (Units.val_injective h) : v = 1).symm
    · let u : cover n := ⟨-1, negative_unit n hn⟩
      refine ⟨u, (kernel_iff (projection_action n) u).mpr (Or.inr rfl), ?_⟩
      apply Subtype.ext
      apply Units.val_injective
      simp [u, h]

theorem block_inclusions : Spec.BlockInclusions := by
  intro p hp
  have he : p = projection := by
    funext n
    ext u : 1
    exact acts_unique (acts_of_spec (hp n) u) (projection_acts u)
  subst p
  exact ⟨@blockAlgebra, @block, @blockAlgebra_coordinate, @block_value, @blockAlgebra_root,
    @block_injective, @projection_block, fun _ hn _ => block_kernel _ hn, block_refl, @block_trans⟩

end
end KTheoryFoundations.Milnor.CliffordPermutationCover
