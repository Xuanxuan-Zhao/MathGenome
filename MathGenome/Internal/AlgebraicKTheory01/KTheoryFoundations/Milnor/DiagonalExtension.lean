import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.Switching
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.DiagonalExtension
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.Abel

/-! The diagonal part of the monomial extension by degree-two Milnor symbols. -/

namespace KTheoryFoundations.MilnorAlgebra.Diagonal

open Specs.KTheoryFoundations

open scoped BigOperators


abbrev Extension := Milnor.Diagonal.Extension
abbrev Center := Milnor.Diagonal.Center
abbrev Tuple := Milnor.Diagonal.Tuple
abbrev pair := Milnor.Diagonal.pair
abbrev identity := @Milnor.Diagonal.identity
abbrev product := @Milnor.Diagonal.product
abbrev inverse := @Milnor.Diagonal.inverse
abbrev signUnit := @Milnor.Diagonal.signUnit
abbrev padTuple := @Milnor.Diagonal.padTuple
abbrev correction := @Milnor.Diagonal.correction
abbrev center := @Milnor.Diagonal.center
abbrev project := @Milnor.Diagonal.project
abbrev coordinate := @Milnor.Diagonal.coordinate
abbrev ordered := @Milnor.Diagonal.ordered
abbrev act := @Milnor.Diagonal.act
abbrev pad := @Milnor.Diagonal.pad
noncomputable abbrev padPerm := @Milnor.Diagonal.padPerm

open private pair_mul_left pair_mul_right pair_one_left pair_one_right
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.Switching

universe u

variable {F : Type u} [Field F] {m n k : ℕ}

private theorem c_mul_left (a b c : Fˣ) :
    pair F (a * b) c = pair F a c + pair F b c :=
  pair_mul_left F a b c

private theorem c_mul_right (a b c : Fˣ) :
    pair F a (b * c) = pair F a b + pair F a c :=
  pair_mul_right F a b c

@[simp] private theorem c_one_left (a : Fˣ) : pair F 1 a = 0 := pair_one_left F a
@[simp] private theorem c_one_right (a : Fˣ) : pair F a 1 = 0 := pair_one_right F a

private theorem c_switch (a b : Fˣ) : pair F a b = -pair F b a :=
  symbol_switch F a b

private theorem correction_mul_left (d e f : Tuple F n) :
    correction (d * e) f = correction d f + correction e f := by
  simp only [Milnor.Diagonal.correction, Pi.mul_apply, c_mul_left, ← neg_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    split <;> simp_all

private theorem correction_mul_right (d e f : Tuple F n) :
    correction d (e * f) = correction d e + correction d f := by
  simp only [Milnor.Diagonal.correction, Pi.mul_apply, c_mul_right, ← neg_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    split <;> simp_all

@[simp] private theorem correction_one_left (d : Tuple F n) : correction 1 d = 0 := by
  simp [Milnor.Diagonal.correction]

@[simp] private theorem correction_one_right (d : Tuple F n) : correction d 1 = 0 := by
  simp [Milnor.Diagonal.correction]

private theorem left_identity (x : Extension F n) : (1 : Extension F n) * x = x := by
  rcases x with ⟨z, d⟩
  change Milnor.Diagonal.Extension.mk (0 + z + correction 1 d) (1 * d) = ⟨z, d⟩
  simp

private theorem right_identity (x : Extension F n) : x * 1 = x := by
  rcases x with ⟨z, d⟩
  change Milnor.Diagonal.Extension.mk (z + 0 + correction d 1) (d * 1) = ⟨z, d⟩
  simp

private theorem associative (x y z : Extension F n) : (x * y) * z = x * (y * z) := by
  rcases x with ⟨a, d⟩
  rcases y with ⟨b, e⟩
  rcases z with ⟨c, f⟩
  change Milnor.Diagonal.Extension.mk ((a + b + correction d e) + c + correction (d * e) f) ((d * e) * f) =
    ⟨a + (b + c + correction e f) + correction d (e * f), d * (e * f)⟩
  rw [correction_mul_left, correction_mul_right, mul_assoc]
  congr 1
  abel

private theorem left_inverse (x : Extension F n) : x⁻¹ * x = 1 := by
  rcases x with ⟨z, d⟩
  change Milnor.Diagonal.Extension.mk ((-z - correction d⁻¹ d) + z + correction d⁻¹ d)
    (d⁻¹ * d) = ⟨0, 1⟩
  rw [inv_mul_cancel]
  congr 1
  abel

theorem group_laws : Milnor.Diagonal.groupLaws.{u} :=
  fun _ _ _ => ⟨left_identity, right_identity, associative, left_inverse⟩

instance : Group (Extension F n) :=
  Group.ofLeftAxioms associative left_identity left_inverse

@[simp] theorem center_mul (z w : Center F) :
    center (n := n) z * center w = center (z + w) := by
  change Milnor.Diagonal.Extension.mk (z + w + correction (F := F) 1 1) (1 * 1) = ⟨z + w, 1⟩
  simp

@[simp] theorem center_zero : center (n := n) (0 : Center F) = 1 := rfl

theorem center_injective : Function.Injective (center (F := F) (n := n)) :=
  fun _ _ h => congrArg Milnor.Diagonal.Extension.central h

theorem center_commutes (z : Center F) (x : Extension F n) : center z * x = x * center z := by
  change Milnor.Diagonal.Extension.mk (z + x.central + correction 1 x.diagonal) (1 * x.diagonal) =
    ⟨x.central + z + correction x.diagonal 1, x.diagonal * 1⟩
  simp [add_comm]

def centerHom : Multiplicative (Center F) →* Extension F n where
  toFun z := center z.toAdd
  map_one' := rfl
  map_mul' z w := (center_mul z.toAdd w.toAdd).symm

def projectHom : Extension F n →* Tuple F n where
  toFun := project
  map_one' := rfl
  map_mul' _ _ := rfl

theorem project_surjective : Function.Surjective (project (F := F) (n := n)) :=
  fun d => ⟨⟨0, d⟩, rfl⟩

theorem project_eq_one_iff (x : Extension F n) : project x = 1 ↔ x ∈ Set.range center := by
  rcases x with ⟨z, d⟩
  refine ⟨fun h => ⟨z, ?_⟩, ?_⟩
  · change d = 1 at h
    subst d
    rfl
  · rintro ⟨w, hw⟩
    exact (congrArg Milnor.Diagonal.Extension.diagonal hw).symm

theorem central_extension : Milnor.Diagonal.centralExtension.{u} :=
  fun _ _ _ => ⟨center_injective, project_surjective, fun z w => (center_mul z w).symm,
    fun _ _ => rfl, center_commutes, project_eq_one_iff⟩

private theorem correction_coordinate_left (i : Fin n) (a : Fˣ) (d : Tuple F n) :
    correction (Milnor.Diagonal.coordinateTuple i a) d =
      -∑ j, if j < i then pair F a (d j) else 0 := by
  simp only [correction, Milnor.Diagonal.correction]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [Milnor.Diagonal.coordinateTuple]
  · intro j _ hj
    simp [Milnor.Diagonal.coordinateTuple, hj]
  · simp

private theorem correction_coordinates (i j : Fin n) (a b : Fˣ) :
    correction (Milnor.Diagonal.coordinateTuple i a) (Milnor.Diagonal.coordinateTuple j b) =
      -(if j < i then pair F a b else 0) := by
  rw [correction_coordinate_left]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [Milnor.Diagonal.coordinateTuple]
  · intro k _ hk
    simp [Milnor.Diagonal.coordinateTuple, hk]
  · simp

@[simp] theorem coordinate_mul (i : Fin n) (a b : Fˣ) :
    coordinate i a * coordinate i b = coordinate i (a * b) := by
  change Milnor.Diagonal.Extension.mk (0 + 0 + correction (Milnor.Diagonal.coordinateTuple i a) (Milnor.Diagonal.coordinateTuple i b))
    (Milnor.Diagonal.coordinateTuple i a * Milnor.Diagonal.coordinateTuple i b) = ⟨0, Milnor.Diagonal.coordinateTuple i (a * b)⟩
  simp only [correction_coordinates, lt_irrefl, ite_false, neg_zero, add_zero]
  congr 1
  funext j
  by_cases h : j = i <;> simp [Milnor.Diagonal.coordinateTuple, h]

@[simp] theorem coordinate_one (i : Fin n) : coordinate i (1 : Fˣ) = 1 := by
  change Milnor.Diagonal.Extension.mk 0 (Milnor.Diagonal.coordinateTuple i 1) = ⟨0, 1⟩
  congr 1
  funext j
  simp [Milnor.Diagonal.coordinateTuple]

def coordinateHom (i : Fin n) : Fˣ →* Extension F n where
  toFun := coordinate i
  map_one' := coordinate_one i
  map_mul' a b := (coordinate_mul i a b).symm

theorem coordinate_commutator (i j : Fin n) (h : i ≠ j) (a b : Fˣ) :
    coordinate i a * coordinate j b * (coordinate i a)⁻¹ * (coordinate j b)⁻¹ =
      center (-pair F a b) := by
  have hswap : coordinate i a * coordinate j b =
      center (-pair F a b) * (coordinate j b * coordinate i a) := by
    change Milnor.Diagonal.Extension.mk (0 + 0 + correction (Milnor.Diagonal.coordinateTuple i a) (Milnor.Diagonal.coordinateTuple j b))
      (Milnor.Diagonal.coordinateTuple i a * Milnor.Diagonal.coordinateTuple j b) =
      ⟨-pair F a b + (0 + 0 + correction (Milnor.Diagonal.coordinateTuple j b) (Milnor.Diagonal.coordinateTuple i a)) +
        correction 1 (Milnor.Diagonal.coordinateTuple j b * Milnor.Diagonal.coordinateTuple i a),
        1 * (Milnor.Diagonal.coordinateTuple j b * Milnor.Diagonal.coordinateTuple i a)⟩
    rw [correction_coordinates, correction_coordinates, mul_comm (Milnor.Diagonal.coordinateTuple j b)]
    simp only [zero_add, correction_one_left, add_zero, one_mul]
    congr 1
    rcases lt_or_gt_of_ne h with hij | hji
    · rw [ite_eq_left hij, ite_eq_right hij.not_gt, neg_zero, c_switch b a, neg_neg, neg_add_cancel]
    · rw [ite_eq_left hji, ite_eq_right hji.not_gt, neg_zero, add_zero]
  rw [hswap]
  simp [mul_assoc]

theorem coordinate_laws : Milnor.Diagonal.coordinateLaws.{u} :=
  fun _ _ _ => ⟨fun i a b => (coordinate_mul i a b).symm, coordinate_commutator⟩

private theorem center_mul_tuple (z w : Center F) (d : Tuple F n) :
    center z * (⟨w, d⟩ : Extension F n) = ⟨z + w, d⟩ := by
  change Milnor.Diagonal.Extension.mk (z + w + correction 1 d) (1 * d) = _
  simp

private theorem ordered_list (d : Tuple F n) (l : List (Fin n))
    (h : l.Pairwise (· < ·)) :
    (l.map fun i => coordinate i (d i)).prod =
      (⟨0, fun i => if i ∈ l then d i else 1⟩ : Extension F n) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.not_mem_nil, ite_false]
    rfl
  | cons i l ih =>
    obtain ⟨his, hl⟩ := List.pairwise_cons.mp h
    let tail : Tuple F n := fun j => if j ∈ l then d j else 1
    have hc : correction (Milnor.Diagonal.coordinateTuple i (d i)) tail = 0 := by
      rw [correction_coordinate_left, Finset.sum_eq_zero]
      · exact neg_zero
      · intro j _
        by_cases hj : j ∈ l
        · simp [not_lt_of_gt (his j hj)]
        · simp [tail, hj]
    rw [List.map_cons, List.prod_cons, ih hl]
    change Milnor.Diagonal.Extension.mk
      (0 + 0 + correction (Milnor.Diagonal.coordinateTuple i (d i)) tail)
      (Milnor.Diagonal.coordinateTuple i (d i) * tail) = _
    simp only [hc, add_zero]
    congr 1
    funext j
    by_cases hji : j = i
    · subst j
      have hi : i ∉ l := fun hi => (lt_irrefl i) (his i hi)
      simp [Milnor.Diagonal.coordinateTuple, tail, hi]
    · simp [Milnor.Diagonal.coordinateTuple, tail, hji]

theorem ordered_eq : Milnor.Diagonal.ordered_eq.{u} := by
  intro F _ n d
  have h := ordered_list d (List.finRange n) (List.pairwise_lt_finRange n)
  simp only [List.mem_finRange, ite_true] at h
  simpa only [List.map_ofFn, List.prod_eq_foldr, List.finRange, Function.comp_def,
    ordered, Milnor.Diagonal.ordered] using h

theorem eq_center_mul_ordered (x : Extension F n) :
    x = center x.central * ordered x.diagonal := by
  rw [show ordered x.diagonal = ⟨0, x.diagonal⟩ from ordered_eq F n _,
    center_mul_tuple, add_zero]

theorem normal_form : Milnor.Diagonal.normalForm.{u} := by
  intro F _ n x
  refine ⟨(x.central, x.diagonal), eq_center_mul_ordered x, ?_⟩
  rintro ⟨z, d⟩ h
  change x = center z * ordered d at h
  rw [show ordered d = ⟨0, d⟩ from ordered_eq F n d, center_mul_tuple, add_zero] at h
  cases h
  rfl

private theorem hom_ext {G : Type*} [Monoid G] (f g : Extension F n →* G)
    (hc : ∀ z, f (center z) = g (center z))
    (hd : ∀ i a, f (coordinate i a) = g (coordinate i a)) : f = g := by
  ext x
  rw [eq_center_mul_ordered x, map_mul, map_mul, hc]
  congr 1
  change f (List.ofFn fun i => coordinate i (x.diagonal i)).prod =
    g (List.ofFn fun i => coordinate i (x.diagonal i)).prod
  rw [← List.prod_hom _ f, ← List.prod_hom _ g]
  simp only [List.map_ofFn, Function.comp_def, hd]

private theorem sum_perm₂ {A : Type*} [AddCommMonoid A] (π : Equiv.Perm (Fin n))
    (f : Fin n → Fin n → A) : ∑ i, ∑ j, f (π i) (π j) = ∑ i, ∑ j, f i j := by
  calc
    _ = ∑ i, ∑ j, f (π i) j := Finset.sum_congr rfl fun i _ => Equiv.sum_comp π (f (π i))
    _ = _ := Equiv.sum_comp π fun i => ∑ j, f i j

private theorem correction_permute (π : Equiv.Perm (Fin n)) (d e : Tuple F n) :
    correction (d ∘ π.symm) (e ∘ π.symm) - correction d e =
      Milnor.Diagonal.inversionCorrection π (d * e) -
        (Milnor.Diagonal.inversionCorrection π d + Milnor.Diagonal.inversionCorrection π e) := by
  let orig (i j : Fin n) := if j < i then pair F (d i) (e j) else 0
  let perm (i j : Fin n) := if π j < π i then pair F (d i) (e j) else 0
  let cross (d e : Tuple F n) (i j : Fin n) :=
    if i < j ∧ π j < π i then pair F (d i) (e j) else 0
  have hperm : correction (d ∘ π.symm) (e ∘ π.symm) = -∑ i, ∑ j, perm i j := by
    simp only [correction, Milnor.Diagonal.correction]
    congr 1
    simpa [perm, Function.comp_apply] using
      (sum_perm₂ π fun i j => if j < i then pair F (d (π.symm i)) (e (π.symm j)) else 0).symm
  have hinv : Milnor.Diagonal.inversionCorrection π (d * e) =
      Milnor.Diagonal.inversionCorrection π d + Milnor.Diagonal.inversionCorrection π e -
        (∑ i, ∑ j, cross d e i j) - (∑ i, ∑ j, cross e d i j) := by
    have he (i j : Fin n) :
        (if i < j ∧ π j < π i then pair F ((d * e) i) ((d * e) j) else 0) =
          cross d d i j + cross e e i j + cross d e i j + cross e d i j := by
      by_cases hi : i < j ∧ π j < π i
      · simp only [cross, ite_eq_left hi, Pi.mul_apply, c_mul_left, c_mul_right]
        abel
      · simp [cross, hi]
    simp only [Milnor.Diagonal.inversionCorrection, he, cross, Finset.sum_add_distrib]
    abel
  have hpoint (i j : Fin n) : perm i j - orig i j = cross d e i j + cross e d j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · by_cases hπ : π j < π i <;> simp [perm, orig, cross, hij, hij.not_gt, hπ]
    · simp [perm, orig, cross]
    · have hne : π i ≠ π j := fun he => hji.ne (π.injective he).symm
      rcases lt_or_gt_of_ne hne with hπ | hπ
      · simpa [perm, orig, cross, hji, hji.not_gt, hπ, hπ.not_gt] using
          (c_switch (e j) (d i)).symm
      · simp [perm, orig, cross, hji, hji.not_gt, hπ, hπ.not_gt]
  have hdiff : (∑ i, ∑ j, perm i j) - (∑ i, ∑ j, orig i j) =
      (∑ i, ∑ j, cross d e i j) + (∑ i, ∑ j, cross e d i j) := by
    simp only [← Finset.sum_sub_distrib, hpoint, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => cross e d j i)]
  change _ - (-∑ i, ∑ j, orig i j) = _
  rw [hperm, hinv]
  rw [neg_sub_neg, ← neg_sub, hdiff]
  abel

private theorem sign_sum_mul (b : Fˣ) (d e : Tuple F n) :
    (∑ i, pair F b ((d * e) i)) = (∑ i, pair F b (d i)) + ∑ i, pair F b (e i) := by
  simp only [Pi.mul_apply, c_mul_right, Finset.sum_add_distrib]

theorem act_mul (π : Equiv.Perm (Fin n)) (x y : Extension F n) :
    act π (x * y) = act π x * act π y := by
  rcases x with ⟨z, d⟩
  rcases y with ⟨w, e⟩
  change Milnor.Diagonal.Extension.mk
    (z + w + correction d e + (∑ i, pair F (signUnit π) ((d * e) i)) +
      Milnor.Diagonal.inversionCorrection π (d * e)) ((d * e) ∘ π.symm) =
    ⟨(z + (∑ i, pair F (signUnit π) (d i)) + Milnor.Diagonal.inversionCorrection π d) +
      (w + (∑ i, pair F (signUnit π) (e i)) + Milnor.Diagonal.inversionCorrection π e) +
      correction (d ∘ π.symm) (e ∘ π.symm), (d ∘ π.symm) * (e ∘ π.symm)⟩
  have ht : (d * e) ∘ π.symm = (d ∘ π.symm) * (e ∘ π.symm) := rfl
  rw [ht, sign_sum_mul]
  congr 1
  have h := sub_eq_sub_iff_add_eq_add.mp (correction_permute π d e)
  calc
    _ = (z + w + (∑ i, pair F (signUnit π) (d i)) + (∑ i, pair F (signUnit π) (e i))) +
        (Milnor.Diagonal.inversionCorrection π (d * e) + correction d e) := by abel
    _ = _ := by rw [← h]; abel

@[simp] theorem act_center (π : Equiv.Perm (Fin n)) (z : Center F) :
    act π (center z : Extension F n) = center z := by
  simp [act, Milnor.Diagonal.act, center, Milnor.Diagonal.center,
    Milnor.Diagonal.inversionCorrection]

@[simp] theorem act_coordinate (π : Equiv.Perm (Fin n)) (i : Fin n) (a : Fˣ) :
    act π (coordinate i a) = center (pair F (signUnit π) a) * coordinate (π i) a := by
  rw [show coordinate (π i) a = ⟨0, Milnor.Diagonal.coordinateTuple (π i) a⟩ from rfl,
    center_mul_tuple, add_zero]
  change Milnor.Diagonal.Extension.mk
    (0 + (∑ j, pair F (signUnit π) (Milnor.Diagonal.coordinateTuple i a j)) +
      Milnor.Diagonal.inversionCorrection π (Milnor.Diagonal.coordinateTuple i a))
    (Milnor.Diagonal.coordinateTuple i a ∘ π.symm) = _
  have hs : (∑ j, pair F (signUnit π) (Milnor.Diagonal.coordinateTuple i a j)) =
      pair F (signUnit π) a := by
    rw [Finset.sum_eq_single i]
    · simp [Milnor.Diagonal.coordinateTuple]
    · intro j _ hj
      simp [Milnor.Diagonal.coordinateTuple, hj]
    · simp
  have hi : Milnor.Diagonal.inversionCorrection π (Milnor.Diagonal.coordinateTuple i a) = 0 := by
    simp only [Milnor.Diagonal.inversionCorrection]
    rw [Finset.sum_eq_zero, neg_zero]
    intro j _
    apply Finset.sum_eq_zero
    intro l _
    by_cases hj : j = i
    · subst j
      by_cases hl : l = i <;> simp [Milnor.Diagonal.coordinateTuple, hl]
    · simp [Milnor.Diagonal.coordinateTuple, hj]
  rw [hs, hi, zero_add, add_zero]
  congr 1
  funext j
  simp [Milnor.Diagonal.coordinateTuple, Equiv.symm_apply_eq]

def actionHom (π : Equiv.Perm (Fin n)) : Extension F n →* Extension F n where
  toFun := act π
  map_one' := act_center π 0
  map_mul' := act_mul π

private theorem signUnit_one : signUnit (F := F) (1 : Equiv.Perm (Fin n)) = 1 := by
  simp [signUnit, Milnor.Diagonal.signUnit]

private theorem signUnit_mul (π ρ : Equiv.Perm (Fin n)) :
    signUnit (F := F) (π * ρ) = signUnit π * signUnit ρ := by
  simp [signUnit, Milnor.Diagonal.signUnit]

@[simp] theorem act_one (x : Extension F n) : act 1 x = x := by
  have h : actionHom 1 = MonoidHom.id (Extension F n) := by
    apply hom_ext
    · exact act_center 1
    · intro i a
      change act 1 (coordinate i a) = coordinate i a
      rw [act_coordinate, signUnit_one, c_one_left, center_zero, one_mul]
      rfl
  exact DFunLike.congr_fun h x

theorem act_comp (π ρ : Equiv.Perm (Fin n)) (x : Extension F n) :
    act (π * ρ) x = act π (act ρ x) := by
  have h : actionHom (F := F) (π * ρ) = (actionHom π).comp (actionHom ρ) := by
    apply hom_ext
    · intro z
      change act (π * ρ) (center z) = act π (act ρ (center z))
      simp
    · intro i a
      change act (π * ρ) (coordinate i a) = act π (act ρ (coordinate i a))
      rw [act_coordinate ρ, act_mul, act_center, act_coordinate π, ← mul_assoc, center_mul,
        act_coordinate (π * ρ), signUnit_mul, c_mul_left, add_comm]
      rfl
  exact DFunLike.congr_fun h x

theorem permutation_action : Milnor.Diagonal.permutationAction.{u} :=
  fun _ _ _ => ⟨act_one, act_comp, act_mul, act_center, act_coordinate⟩

def actionEquiv (π : Equiv.Perm (Fin n)) : Extension F n ≃* Extension F n where
  toFun := act π
  invFun := act π⁻¹
  left_inv x := by rw [← act_comp, inv_mul_cancel, act_one]
  right_inv x := by rw [← act_comp, mul_inv_cancel, act_one]
  map_mul' := act_mul π

def permutationHom : Equiv.Perm (Fin n) →* MulAut (Extension F n) where
  toFun := actionEquiv
  map_one' := MulEquiv.ext act_one
  map_mul' π ρ := MulEquiv.ext (act_comp π ρ)


@[simp] theorem padTuple_castLE (h : m ≤ n) (d : Tuple F m) (i : Fin m) :
    (padTuple d : Tuple F n) (i.castLE h) = d i := by
  simp [padTuple, Milnor.Diagonal.padTuple, i.isLt]
  rfl

private theorem padTuple_outside (d : Tuple F m) (i : Fin n) (hi : ¬ (i : ℕ) < m) :
    (padTuple d : Tuple F n) i = 1 := by
  simp [padTuple, Milnor.Diagonal.padTuple, hi]

private theorem sum_pad {A : Type*} [AddCommMonoid A] (h : m ≤ n) (f : Fin n → A)
    (hf : ∀ i : Fin n, ¬ (i : ℕ) < m → f i = 0) :
    ∑ i, f i = ∑ i : Fin m, f (i.castLE h) := by
  let s := Finset.univ.map (Fin.castLEEmb h)
  have hs : ∑ i ∈ s, f i = ∑ i, f i := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _ hi
    apply hf i
    intro him
    exact hi (Finset.mem_map.mpr ⟨i.castLT him, Finset.mem_univ _, rfl⟩)
  rw [← hs]
  exact Finset.sum_map _ _ _

private theorem pad_correction (h : m ≤ n) (d e : Tuple F m) :
    correction (padTuple d : Tuple F n) (padTuple e) = correction d e := by
  simp only [correction, Milnor.Diagonal.correction]
  congr 1
  rw [sum_pad h]
  · apply Finset.sum_congr rfl
    intro i _
    rw [sum_pad h]
    · apply Finset.sum_congr rfl
      intro j _
      simp only [padTuple_castLE, Fin.castLE_lt_castLE_iff]
    · intro j hj
      simp [padTuple_outside e j hj]
  · intro i hi
    simp [padTuple_outside d i hi]

private theorem padTuple_mul (d e : Tuple F m) :
    (padTuple (d * e) : Tuple F n) = padTuple d * padTuple e := by
  funext i
  by_cases hi : (i : ℕ) < m <;> simp [padTuple, Milnor.Diagonal.padTuple, hi]

theorem pad_mul (h : m ≤ n) (x y : Extension F m) :
    (pad (x * y) : Extension F n) = pad x * pad y := by
  change Milnor.Diagonal.Extension.mk
    (x.central + y.central + correction x.diagonal y.diagonal)
    (padTuple (x.diagonal * y.diagonal)) =
      ⟨x.central + y.central + correction (padTuple x.diagonal : Tuple F n) (padTuple y.diagonal),
        padTuple x.diagonal * padTuple y.diagonal⟩
  rw [pad_correction h, padTuple_mul]

@[simp] theorem pad_center (z : Center F) :
    pad (center (n := m) z) = center (n := n) z := by
  change Milnor.Diagonal.Extension.mk z (padTuple (1 : Tuple F m)) = ⟨z, (1 : Tuple F n)⟩
  congr 1
  funext i
  simp [padTuple, Milnor.Diagonal.padTuple]

@[simp] theorem pad_coordinate (h : m ≤ n) (i : Fin m) (a : Fˣ) :
    pad (coordinate i a) = coordinate (i.castLE h) a := by
  change Milnor.Diagonal.Extension.mk 0 (padTuple (Milnor.Diagonal.coordinateTuple i a)) =
    ⟨0, Milnor.Diagonal.coordinateTuple (i.castLE h) a⟩
  congr 1
  funext j
  by_cases hj : (j : ℕ) < m
  · simp [padTuple, Milnor.Diagonal.padTuple, hj, Milnor.Diagonal.coordinateTuple, Fin.ext_iff]
  · have hne : j ≠ i.castLE h := fun he => hj (he.symm ▸ i.isLt)
    simp [padTuple_outside _ j hj, Milnor.Diagonal.coordinateTuple, hne]

theorem pad_injective (h : m ≤ n) : Function.Injective (pad (F := F) (m := m) (n := n)) := by
  rintro ⟨z, d⟩ ⟨w, e⟩ he
  have hc : z = w := congrArg Milnor.Diagonal.Extension.central he
  have hd : d = e := by
    funext i
    have hi := congrArg (fun x : Extension F n => x.diagonal (i.castLE h)) he
    change (padTuple d : Tuple F n) (i.castLE h) = (padTuple e : Tuple F n) (i.castLE h) at hi
    simpa only [padTuple_castLE] using hi
  rw [hc, hd]

@[simp] theorem pad_refl (x : Extension F n) : pad x = x := by
  change Milnor.Diagonal.Extension.mk x.central (padTuple x.diagonal) = _
  have h : (padTuple x.diagonal : Tuple F n) = x.diagonal := by
    funext i
    simp [padTuple, Milnor.Diagonal.padTuple, i.isLt]
    rfl
  rw [h]

theorem pad_comp (hmn : m ≤ n) (_hnk : n ≤ k) (x : Extension F m) :
    (pad (pad (n := n) x) : Extension F k) = pad x := by
  change Milnor.Diagonal.Extension.mk x.central (padTuple (padTuple x.diagonal : Tuple F n)) =
    ⟨x.central, padTuple x.diagonal⟩
  congr 1
  funext i
  by_cases hi : (i : ℕ) < n
  · by_cases him : (i : ℕ) < m
    · simp [padTuple, Milnor.Diagonal.padTuple, hi, him]
      rfl
    · simp [padTuple, Milnor.Diagonal.padTuple, hi, him]
  · have him : ¬ (i : ℕ) < m := fun h => hi (h.trans_le hmn)
    simp [padTuple, Milnor.Diagonal.padTuple, hi, him]

def padHom (h : m ≤ n) : Extension F m →* Extension F n where
  toFun := pad
  map_one' := pad_center 0
  map_mul' := pad_mul h

private theorem padPerm_castLE (h : m ≤ n) (π : Equiv.Perm (Fin m)) (i : Fin m) :
    padPerm h π (i.castLE h) = (π i).castLE h :=
  Equiv.Perm.viaEmbedding_apply π (Fin.castLEEmb h) i

private theorem padPerm_sign (h : m ≤ n) (π : Equiv.Perm (Fin m)) :
    signUnit (F := F) (padPerm h π) = signUnit π := by
  classical
  unfold signUnit Milnor.Diagonal.signUnit padPerm Milnor.Diagonal.padPerm Equiv.Perm.viaEmbedding
  rw [Equiv.Perm.sign_extendDomain]

theorem pad_act (h : m ≤ n) (π : Equiv.Perm (Fin m)) (x : Extension F m) :
    pad (act π x) = act (padPerm h π) (pad x) := by
  have he : (padHom (F := F) h).comp (actionHom π) =
      (actionHom (padPerm h π)).comp (padHom h) := by
    apply hom_ext
    · intro z
      change pad (act π (center z)) = act (padPerm h π) (pad (center z))
      simp
    · intro i a
      change pad (act π (coordinate i a)) = act (padPerm h π) (pad (coordinate i a))
      rw [act_coordinate π, pad_mul h, pad_center, pad_coordinate h, pad_coordinate h,
        act_coordinate, padPerm_castLE, padPerm_sign]
  exact DFunLike.congr_fun he x

theorem block_inclusions : Milnor.Diagonal.blockInclusions.{u} := by
  intro F _
  exact ⟨pad_injective, pad_mul, fun _ z => pad_center z, pad_coordinate,
    fun _ _ => rfl, pad_refl, pad_comp, pad_act⟩

end KTheoryFoundations.MilnorAlgebra.Diagonal
