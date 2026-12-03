import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.MonomialExtension
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.DiagonalExtension
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.CliffordPermutationCover
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Data.Matrix.Basis
import Batteries.Tactic.OpenPrivate

namespace KTheoryFoundations.Milnor.MonomialExtension

open scoped Matrix BigOperators
open _root_.Specs.KTheoryFoundations.Milnor
open _root_.Specs.KTheoryFoundations.Milnor.Monomial
open KTheoryFoundations.Specs.StableLinear (blockGL)
open private pair_mul_left pair_mul_right pair_inv_left pair_inv_right pair_one_left
  pair_one_right from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.Switching

noncomputable section

universe u

variable {F : Type u} [Field F] {n m : ℕ}

local notation "c" => MilnorAlgebra.Diagonal.pair F
local notation "C" => MilnorAlgebra.Diagonal.Center F

private theorem c_mul_left (a b d : Fˣ) : c (a * b) d = c a d + c b d :=
  pair_mul_left F a b d

private theorem c_mul_right (a b d : Fˣ) : c a (b * d) = c a b + c a d :=
  pair_mul_right F a b d

@[simp] private theorem c_one_left (a : Fˣ) : c 1 a = 0 := pair_one_left F a
@[simp] private theorem c_one_right (a : Fˣ) : c a 1 = 0 := pair_one_right F a
@[simp] private theorem c_inv_left (a b : Fˣ) : c a⁻¹ b = -c a b := pair_inv_left F a b
@[simp] private theorem c_inv_right (a b : Fˣ) : c a b⁻¹ = -c a b := pair_inv_right F a b

private theorem c_switch (a b : Fˣ) : c a b = -c b a :=
  MilnorAlgebra.symbol_switch F a b

private theorem c_diagonal (a : Fˣ) : c a a = c a (-1) :=
  MilnorAlgebra.symbol_diagonal F a

@[simp] private theorem c_neg_right_sum (a : Fˣ) : c a (-1) + c a (-1) = 0 := by
  rw [← c_mul_right, neg_mul_neg, one_mul, c_one_right]

private theorem c_sign_symm (a : Fˣ) : c (-1) a = c a (-1) := by
  rw [c_switch (-1) a]
  exact neg_eq_of_add_eq_zero_left (c_neg_right_sum a)

private theorem c_neg_inv (a : Fˣ) : c a (-a⁻¹) = 0 := by
  rw [← neg_one_mul, c_mul_right, c_inv_right, c_diagonal, add_neg_cancel]

private theorem c_neg_left (a b : Fˣ) : c (-a) b = c (-1) b + c a b := by
  rw [← neg_one_mul, c_mul_left]

private theorem c_neg_right (a b : Fˣ) : c a (-b) = c a (-1) + c a b := by
  rw [← neg_one_mul, c_mul_right]

/-- The action of the Clifford cover on the diagonal extension factors through permutations. -/
def action (F : Type u) [Field F] (n : ℕ) :
    CliffordPermutationCover.cover n →* MulAut (MilnorAlgebra.Diagonal.Extension F n) :=
  MilnorAlgebra.Diagonal.permutationHom.comp (CliffordPermutationCover.projection n)

abbrev Raw (F : Type u) [Field F] (n : ℕ) :=
  MilnorAlgebra.Diagonal.Extension F n ⋊[action F n] CliffordPermutationCover.cover n

private abbrev rawLeft : MilnorAlgebra.Diagonal.Extension F n →* Raw F n :=
  SemidirectProduct.inl

private abbrev rawRight : CliffordPermutationCover.cover n →* Raw F n :=
  SemidirectProduct.inr

private abbrev rawCenter : Coeff F →* Raw F n :=
  rawLeft.comp MilnorAlgebra.Diagonal.centerHom

def negative (hn : 3 ≤ n) : CliffordPermutationCover.cover n :=
  ⟨-1, CliffordPermutationCover.negative_unit n hn⟩

private theorem negative_ne_one (hn : 3 ≤ n) : negative hn ≠ 1 := by
  intro h
  exact (CliffordPermutationCover.kernel n _ hn
    (CliffordPermutationCover.projection_action n)).1
    (congrArg (fun z : CliffordPermutationCover.cover n =>
      ((z.1 : (CliffordPermutationCover.Algebra n)ˣ) : CliffordPermutationCover.Algebra n)) h)

private theorem spin_ker_iff (hn : 3 ≤ n) (s : CliffordPermutationCover.cover n) :
    CliffordPermutationCover.projection n s = 1 ↔ s = 1 ∨ s = negative hn := by
  rw [← MonoidHom.mem_ker, (CliffordPermutationCover.kernel n _ hn
    (CliffordPermutationCover.projection_action n)).2.1]
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext (Units.ext h))
    · exact Or.inr (Subtype.ext (Units.ext h))
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

@[simp] private theorem projection_negative (hn : 3 ≤ n) :
    CliffordPermutationCover.projection n (negative hn) = 1 :=
  (spin_ker_iff hn _).2 (Or.inr rfl)

private theorem negative_commutes (hn : 3 ≤ n) (s : CliffordPermutationCover.cover n) :
    Commute (negative hn) s := by
  have h := (CliffordPermutationCover.kernel n _ hn
    (CliffordPermutationCover.projection_action n)).2.2
    (MonoidHom.mem_ker.mpr (projection_negative hn))
  exact (Subgroup.mem_center_iff.mp h s).symm

@[simp] private theorem negative_mul_self (hn : 3 ≤ n) : negative hn * negative hn = 1 := by
  apply Subtype.ext
  exact neg_mul_neg 1 1 |>.trans (one_mul 1)

def relationGenerator (hn : 3 ≤ n) : Raw F n :=
  ⟨MilnorAlgebra.Diagonal.center (c (-1) (-1)), negative hn⟩

private theorem rawCenter_commutes (z : Coeff F) (x : Raw F n) :
    Commute (rawCenter z) x := by
  apply SemidirectProduct.ext
  · change MilnorAlgebra.Diagonal.center z.toAdd *
      MilnorAlgebra.Diagonal.act (CliffordPermutationCover.projection n 1) x.left =
      x.left * MilnorAlgebra.Diagonal.act (CliffordPermutationCover.projection n x.right)
        (MilnorAlgebra.Diagonal.center z.toAdd)
    rw [map_one, MilnorAlgebra.Diagonal.act_one, MilnorAlgebra.Diagonal.act_center]
    exact MilnorAlgebra.Diagonal.center_commutes _ _
  · change 1 * x.right = x.right * 1
    rw [one_mul, mul_one]

private theorem relation_commutes (hn : 3 ≤ n) (x : Raw F n) :
    Commute (relationGenerator hn) x := by
  apply SemidirectProduct.ext
  · change MilnorAlgebra.Diagonal.center (c (-1) (-1)) *
      MilnorAlgebra.Diagonal.act (CliffordPermutationCover.projection n (negative hn)) x.left =
      x.left * MilnorAlgebra.Diagonal.act (CliffordPermutationCover.projection n x.right)
        (MilnorAlgebra.Diagonal.center (c (-1) (-1)))
    rw [projection_negative, MilnorAlgebra.Diagonal.act_one, MilnorAlgebra.Diagonal.act_center]
    exact MilnorAlgebra.Diagonal.center_commutes _ _
  · exact negative_commutes hn x.right

@[simp] private theorem relation_mul_self (hn : 3 ≤ n) :
    relationGenerator (F := F) hn * relationGenerator hn = 1 := by
  apply SemidirectProduct.ext
  · change MilnorAlgebra.Diagonal.center (c (-1) (-1)) * MilnorAlgebra.Diagonal.act
      (CliffordPermutationCover.projection n (negative hn))
      (MilnorAlgebra.Diagonal.center (c (-1) (-1))) = 1
    rw [projection_negative, MilnorAlgebra.Diagonal.act_one, MilnorAlgebra.Diagonal.center_mul,
      c_neg_right_sum, MilnorAlgebra.Diagonal.center_zero]
  · exact negative_mul_self hn

/-- The central order-two subgroup imposing the Clifford identification. -/
def relation (hn : 3 ≤ n) : Subgroup (Raw F n) where
  carrier := {x | x = 1 ∨ x = relationGenerator hn}
  one_mem' := Or.inl rfl
  mul_mem' := by
    change ∀ {a b : Raw F n}, (a = 1 ∨ a = relationGenerator hn) →
      (b = 1 ∨ b = relationGenerator hn) → a * b = 1 ∨ a * b = relationGenerator hn
    rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by
    change ∀ {x : Raw F n}, (x = 1 ∨ x = relationGenerator hn) →
      x⁻¹ = 1 ∨ x⁻¹ = relationGenerator hn
    rintro _ (rfl | rfl)
    · simp
    · exact Or.inr (inv_eq_of_mul_eq_one_right (relation_mul_self hn))

instance (hn : 3 ≤ n) : (relation (F := F) hn).Normal :=
  (relation hn).normal_of_le_center (by
    intro x hx
    change x = 1 ∨ x = relationGenerator hn at hx
    rcases hx with (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_center_iff.mpr fun y => (relation_commutes hn y).symm)

private theorem relation_disjoint (hn : 3 ≤ n) (z : Coeff F)
    (h : rawCenter (n := n) z ∈ relation hn) : z = 1 := by
  change rawCenter (n := n) z = 1 ∨ rawCenter (n := n) z = relationGenerator hn at h
  rcases h with h | h
  · exact MilnorAlgebra.Diagonal.center_injective (congrArg SemidirectProduct.left h)
  · exact False.elim (negative_ne_one hn (congrArg SemidirectProduct.right h).symm)

abbrev Ambient (F : Type u) [Field F] {n : ℕ} (hn : 3 ≤ n) := Raw F n ⧸ relation hn

def quotient (hn : 3 ≤ n) : Raw F n →* Ambient F hn := QuotientGroup.mk' (relation hn)

private abbrev inc (hn : 3 ≤ n) : Coeff F →* Ambient F hn :=
  (quotient hn).comp rawCenter

private theorem inc_injective (hn : 3 ≤ n) : Function.Injective (inc (F := F) hn) := by
  apply (injective_iff_map_eq_one _).mpr
  intro z hz
  exact relation_disjoint hn z ((QuotientGroup.eq_one_iff _).mp hz)

private theorem inc_commutes (hn : 3 ≤ n) (z : Coeff F) (y : Ambient F hn) :
    Commute (inc hn z) y := by
  induction y using QuotientGroup.induction_on with
  | _ x => exact (rawCenter_commutes z x).map (quotient hn)

/-- The finite matrix of the projected semidirect-product element. -/
def rawMatrix (x : Raw F n) : Matrix (Fin n) (Fin n) F :=
  matrix x.left.diagonal (CliffordPermutationCover.projection n x.right)

def rawMatrixHom : Raw F n →* Matrix (Fin n) (Fin n) F where
  toFun := rawMatrix
  map_one' := by
    change matrix 1 (CliffordPermutationCover.projection n 1) = 1
    rw [map_one, matrix_one]
  map_mul' x y := by
    change matrix (x.left.diagonal * (y.left.diagonal ∘
      (CliffordPermutationCover.projection n x.right).symm))
      (CliffordPermutationCover.projection n (x.right * y.right)) = _
    rw [map_mul, ← matrix_mul]
    rfl

def rawProjection : Raw F n →* Base F n :=
  rawMatrixHom.toHomUnits.codRestrict (monomialGroup F n) fun x =>
    ⟨x.left.diagonal, CliffordPermutationCover.projection n x.right, rfl⟩

private theorem rawProjection_surjective : Function.Surjective (rawProjection (F := F) (n := n)) := by
  rintro ⟨g, d, π, hg⟩
  obtain ⟨s, hs⟩ := CliffordPermutationCover.projection_surjective n π
  refine ⟨⟨⟨0, d⟩, s⟩, Subtype.ext (Units.ext ?_)⟩
  change matrix d (CliffordPermutationCover.projection n s) = g.val
  rw [hs, hg]

private theorem rawProjection_eq_one (x : Raw F n) : rawProjection x = 1 ↔
    x.left.diagonal = 1 ∧ CliffordPermutationCover.projection n x.right = 1 := by
  constructor
  · intro h
    apply matrix_injective
    rw [matrix_one]
    exact congrArg (fun a : Base F n => a.1.val) h
  · rintro ⟨hd, hs⟩
    apply Subtype.ext
    apply Units.ext
    change rawMatrix x = 1
    rw [rawMatrix, hd, hs, matrix_one]

def projection (hn : 3 ≤ n) : Ambient F hn →* Base F n :=
  QuotientGroup.lift _ rawProjection (by
    intro x hx
    change x = 1 ∨ x = relationGenerator hn at hx
    rcases hx with (rfl | rfl)
    · exact MonoidHom.mem_ker.mpr (map_one _)
    · exact MonoidHom.mem_ker.mpr ((rawProjection_eq_one _).mpr ⟨rfl, projection_negative hn⟩))

@[simp] private theorem projection_quotient (hn : 3 ≤ n) (x : Raw F n) :
    projection hn (quotient hn x) = rawProjection x := rfl

private theorem projection_surjective (hn : 3 ≤ n) :
    Function.Surjective (projection (F := F) hn) := by
  intro x
  obtain ⟨y, rfl⟩ := rawProjection_surjective x
  exact ⟨quotient hn y, rfl⟩

@[simp] private theorem quotient_relation (hn : 3 ≤ n) :
    quotient hn (relationGenerator (F := F) hn) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Or.inr rfl)

def centralLift (hn : 3 ≤ n) (z : C) : Ambient F hn := inc hn (Multiplicative.ofAdd z)

local notation "Z[" hn "]" => centralLift hn

private theorem spin_negative_quotient (hn : 3 ≤ n) :
    quotient hn (rawRight (F := F) (negative hn)) = Z[hn] (c (-1) (-1)) := by
  have h := quotient_relation (F := F) hn
  change quotient hn (⟨MilnorAlgebra.Diagonal.center (c (-1) (-1)), negative hn⟩ : Raw F n) = 1 at h
  rw [SemidirectProduct.mk_eq_inl_mul_inr, map_mul] at h
  have hi := inv_eq_of_mul_eq_one_right h
  change (Z[hn] (c (-1) (-1)))⁻¹ = _ at hi
  refine hi.symm.trans ?_
  unfold centralLift
  rw [← map_inv]
  change Z[hn] (-c (-1) (-1)) = _
  rw [neg_eq_of_add_eq_zero_left (c_neg_right_sum (-1 : Fˣ))]
  rfl

private theorem range_inc (hn : 3 ≤ n) : (inc (F := F) hn).range = (projection hn).ker := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact MonoidHom.mem_ker.mpr ((rawProjection_eq_one _).2 ⟨rfl, map_one _⟩)
  · induction y using QuotientGroup.induction_on with
    | _ x =>
      intro hx
      have h := (rawProjection_eq_one x).mp (MonoidHom.mem_ker.mp hx)
      rcases x with ⟨⟨z, d⟩, s⟩
      change d = 1 ∧ CliffordPermutationCover.projection n s = 1 at h
      obtain ⟨rfl, hs⟩ := h
      rcases (spin_ker_iff hn s).mp hs with rfl | rfl
      · exact ⟨Multiplicative.ofAdd z, rfl⟩
      · refine ⟨Multiplicative.ofAdd (z + c (-1) (-1)), ?_⟩
        change inc hn (Multiplicative.ofAdd z * Multiplicative.ofAdd (c (-1) (-1))) =
          quotient hn (⟨MilnorAlgebra.Diagonal.center z, negative hn⟩ : Raw F n)
        rw [SemidirectProduct.mk_eq_inl_mul_inr, map_mul, map_mul]
        change _ = inc hn (Multiplicative.ofAdd z) * quotient hn (rawRight (negative hn))
        rw [spin_negative_quotient]
        rfl

def ambientExtension (hn : 3 ≤ n) : GroupExtension (Coeff F) (Ambient F hn) (Base F n) where
  inl := inc hn
  rightHom := projection hn
  inl_injective := inc_injective hn
  range_inl_eq_ker_rightHom := range_inc hn
  rightHom_surjective := projection_surjective hn

theorem ambient_central (hn : 3 ≤ n) :
    (ambientExtension (F := F) hn).inl.range ≤ Subgroup.center (Ambient F hn) := by
  rintro _ ⟨z, rfl⟩
  exact Subgroup.mem_center_iff.mpr fun x => (inc_commutes hn z x).symm

abbrev Restricted (F : Type u) [Field F] {n : ℕ} (hn : 3 ≤ n) :=
  (determinant.comp (projection (F := F) hn)).ker

def extension (hn : 3 ≤ n) : GroupExtension (Coeff F) (Restricted F hn) (Special F n) where
  inl := (inc hn).codRestrict _ fun z => by
    change determinant (projection hn (inc hn z)) = 1
    have h : projection hn (inc hn z) = 1 :=
      (rawProjection_eq_one _).2 ⟨rfl, map_one _⟩
    rw [h, map_one]
  rightHom := ((projection hn).comp (Restricted F hn).subtype).codRestrict _ fun x => x.2
  inl_injective := fun _ _ h => inc_injective hn (congrArg Subtype.val h)
  range_inl_eq_ker_rightHom := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      apply MonoidHom.mem_ker.mpr
      apply Subtype.ext
      exact (rawProjection_eq_one _).2 ⟨rfl, map_one _⟩
    · intro hx
      have h : x.1 ∈ (projection hn).ker :=
        MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
      rw [← range_inc] at h
      obtain ⟨z, hz⟩ := h
      exact ⟨z, Subtype.ext hz⟩
  rightHom_surjective := by
    intro x
    obtain ⟨y, hy⟩ := projection_surjective hn x.1
    refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
    change determinant (projection hn y) = 1
    rw [hy]
    exact x.2

theorem central (hn : 3 ≤ n) :
    (extension (F := F) hn).inl.range ≤ Subgroup.center (Restricted F hn) := by
  rintro _ ⟨z, rfl⟩
  exact Subgroup.mem_center_iff.mpr fun x => Subtype.ext (inc_commutes hn z x.1).symm

section Lifts

variable (hn : 3 ≤ n)

def diagonalLift : MilnorAlgebra.Diagonal.Extension F n →* Ambient F hn :=
  (quotient hn).comp rawLeft

def spinLift : CliffordPermutationCover.cover n →* Ambient F hn :=
  (quotient hn).comp rawRight

def coordinateLift (i : Fin n) : Fˣ →* Ambient F hn :=
  (diagonalLift hn).comp (MilnorAlgebra.Diagonal.coordinateHom i)

local notation "D" => coordinateLift hn
local notation "Z" => Z[hn]
local notation "s" => CliffordPermutationCover.generator n
local notation "P" => spinLift hn

@[simp] private theorem Z_zero : Z (0 : C) = 1 := map_one _
private theorem Z_add (z w : C) : Z (z + w) = Z z * Z w :=
  map_mul (inc hn) (Multiplicative.ofAdd z) (Multiplicative.ofAdd w)
private theorem Z_comm (z : C) (x : Ambient F hn) : Z z * x = x * Z z :=
  inc_commutes hn _ x

private theorem D_swap (i j : Fin n) (h : i ≠ j) (a b : Fˣ) :
    D i a * D j b = Z (-c a b) * (D j b * D i a) := by
  have he := congrArg (diagonalLift hn)
    (MilnorAlgebra.Diagonal.coordinate_commutator i j h a b)
  simp only [map_mul, map_inv] at he
  change D i a * D j b * (D i a)⁻¹ * (D j b)⁻¹ = Z (-c a b) at he
  calc
    _ = (D i a * D j b * (D i a)⁻¹ * (D j b)⁻¹) * (D j b * D i a) := by group
    _ = _ := by rw [he]

private theorem spin_coordinate (g : CliffordPermutationCover.cover n) (i : Fin n) (a : Fˣ) :
    P g * D i a * (P g)⁻¹ =
      Z (c (MilnorAlgebra.Diagonal.signUnit (CliffordPermutationCover.projection n g)) a) *
        D (CliffordPermutationCover.projection n g i) a := by
  have h := SemidirectProduct.inl_aut (φ := action F n) g
    (MilnorAlgebra.Diagonal.coordinate i a)
  change rawLeft (MilnorAlgebra.Diagonal.act (CliffordPermutationCover.projection n g)
      (MilnorAlgebra.Diagonal.coordinate i a)) = _ at h
  rw [MilnorAlgebra.Diagonal.act_coordinate, map_mul] at h
  have hh := congrArg (quotient hn) h
  simp only [map_mul, map_inv] at hh
  exact hh.symm

private theorem signUnit_swap (i j : Fin n) (h : i ≠ j) :
    MilnorAlgebra.Diagonal.signUnit (F := F) (Equiv.swap i j) = -1 := by
  apply Units.ext
  simp [MilnorAlgebra.Diagonal.signUnit, Specs.KTheoryFoundations.Milnor.Diagonal.signUnit,
    Equiv.Perm.sign_swap h]

private theorem spin_root_coordinate (i j : Fin n) (h : i ≠ j) (k : Fin n) (a : Fˣ) :
    P (s i j h) * D k a * (P (s i j h))⁻¹ =
      Z (c a (-1)) * D (Equiv.swap i j k) a := by
  rw [spin_coordinate, CliffordPermutationCover.projection_generator, signUnit_swap i j h, c_sign_symm]

private theorem spin_root_square (i j : Fin n) (h : i ≠ j) :
    P (s i j h) * P (s i j h) = (1 : Ambient F hn) := by
  rw [← map_mul]
  have hs : s i j h * s i j h = 1 := by
    apply Subtype.ext
    apply Units.ext
    exact CliffordPermutationCover.root_square n i j h
  rw [hs, map_one]

private theorem spin_root_reverse (i j : Fin n) (h : i ≠ j) :
    P (s j i h.symm) = Z (c (-1) (-1)) * P (s i j h) := by
  have hs : s j i h.symm = negative hn * s i j h := by
    apply Subtype.ext
    apply Units.ext
    change CliffordPermutationCover.root n j i = (-1 : CliffordPermutationCover.Algebra n) *
      CliffordPermutationCover.root n i j
    rw [CliffordPermutationCover.root_reverse, neg_one_mul]
  rw [hs, map_mul]
  change quotient hn (rawRight (negative hn)) * _ = _
  rw [spin_negative_quotient]

def W (i j : Fin n) (h : i ≠ j) (a : Fˣ) : Ambient F hn :=
  Z (c a (-1)) * D i a * D j (-a⁻¹) * P (s i j h)

def H (i j : Fin n) (h : i ≠ j) (a : Fˣ) : Ambient F hn :=
  W hn i j h a * W hn i j h (-1)

private theorem c_reverse (a : Fˣ) : c (-a⁻¹) (-1) = c (-1) (-1) + c a (-1) := by
  rw [c_neg_left, c_inv_left, neg_eq_of_add_eq_zero_left (c_neg_right_sum a)]

theorem W_reverse (i j : Fin n) (h : i ≠ j) (a : Fˣ) :
    W hn j i h.symm a = W hn i j h (-a⁻¹) := by
  have hswap : D j a * D i (-a⁻¹) = D i (-a⁻¹) * D j a := by
    rw [D_swap hn j i h.symm, c_neg_inv, neg_zero, Z_zero, one_mul]
  have ha : -(-a⁻¹)⁻¹ = a := by simp
  unfold W
  rw [c_reverse, ha, spin_root_reverse hn i j h, Z_add]
  let v := D j a * D i (-a⁻¹)
  have hv := Z_comm hn (c (-1) (-1)) (Z (c a (-1)) * v)
  calc
    _ = ((Z (c a (-1)) * v) * Z (c (-1) (-1))) * P (s i j h) := by dsimp [v]; group
    _ = _ := by rw [← hv]; dsimp [v]; rw [hswap]; group

private theorem spin_root_diagonals (i j : Fin n) (h : i ≠ j) (b : Fˣ) :
    P (s i j h) * (D i b * D j (-b⁻¹)) * (P (s i j h))⁻¹ =
      Z (c (-1) (-1)) * (D j b * D i (-b⁻¹)) := by
  calc
    _ = (P (s i j h) * D i b * (P (s i j h))⁻¹) *
        (P (s i j h) * D j (-b⁻¹) * (P (s i j h))⁻¹) := by group
    _ = _ := by
      rw [spin_root_coordinate, spin_root_coordinate, Equiv.swap_apply_left, Equiv.swap_apply_right,
        c_reverse]
      calc
        _ = Z (c b (-1)) * (D j b * Z (c (-1) (-1) + c b (-1))) * D i (-b⁻¹) := by group
        _ = (Z (c b (-1)) * Z (c (-1) (-1) + c b (-1))) * (D j b * D i (-b⁻¹)) := by
          rw [← Z_comm hn (c (-1) (-1) + c b (-1)) (D j b)]
          group
        _ = _ := by
          rw [← Z_add, add_left_comm, c_neg_right_sum, add_zero]

private theorem W_mul_W (i j : Fin n) (h : i ≠ j) (a b : Fˣ) :
    W hn i j h a * W hn i j h b =
      Z (c a (-1) + c b (-1) + c (-1) (-1)) * D i a *
        D j ((-a⁻¹) * b) * D i (-b⁻¹) := by
  let t : Ambient F hn := P (s i j h)
  have ht : t * t = 1 := spin_root_square hn i j h
  have hconj : t * (D i b * D j (-b⁻¹)) =
      (Z (c (-1) (-1)) * (D j b * D i (-b⁻¹))) * t := by
    rw [← spin_root_diagonals hn i j h b]
    change _ = (t * (D i b * D j (-b⁻¹)) * t⁻¹) * t
    group
  unfold W
  change (Z (c a (-1)) * D i a * D j (-a⁻¹) * t) *
    (Z (c b (-1)) * D i b * D j (-b⁻¹) * t) = _
  calc
    _ = Z (c a (-1)) * (D i a * D j (-a⁻¹) * (t * Z (c b (-1)))) *
        ((D i b * D j (-b⁻¹)) * t) := by group
    _ = Z (c a (-1)) * (D i a * D j (-a⁻¹) * Z (c b (-1))) *
        ((t * (D i b * D j (-b⁻¹))) * t) := by rw [← Z_comm]; group
    _ = Z (c a (-1)) * (D i a * D j (-a⁻¹) * Z (c b (-1))) *
        ((Z (c (-1) (-1)) * (D j b * D i (-b⁻¹))) * (t * t)) := by rw [hconj]; group
    _ = _ := by
      rw [ht, mul_one, ← Z_comm hn (c b (-1)) (D i a * D j (-a⁻¹))]
      calc
        _ = Z (c a (-1)) * Z (c b (-1)) *
            ((D i a * D j (-a⁻¹)) * Z (c (-1) (-1))) * (D j b * D i (-b⁻¹)) := by group
        _ = _ := by
          rw [← Z_comm hn (c (-1) (-1)) (D i a * D j (-a⁻¹)), Z_add, Z_add, map_mul]
          group

theorem W_neg (i j : Fin n) (h : i ≠ j) (a : Fˣ) :
    W hn i j h (-a) = (W hn i j h a)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  have hz : c a (-1) + c (-a) (-1) + c (-1) (-1) = 0 := by
    rw [c_neg_left, add_left_comm, c_neg_right_sum, add_zero, c_neg_right_sum]
  rw [W_mul_W, hz, Z_zero, one_mul]
  have h₁ : -a⁻¹ * -a = 1 := by simp
  have h₂ : -(-a)⁻¹ = a⁻¹ := by simp
  rw [h₁, h₂, map_one, mul_one, ← map_mul, mul_inv_cancel, map_one]

theorem H_eq (i j : Fin n) (h : i ≠ j) (a : Fˣ) :
    H hn i j h a = Z (c a (-1)) * D i a * D j a⁻¹ := by
  have h₁ : -a⁻¹ * (-1 : Fˣ) = a⁻¹ := by simp
  have h₂ : -(-1 : Fˣ)⁻¹ = 1 := by simp
  rw [H, W_mul_W, h₁, h₂, add_assoc, c_neg_right_sum, add_zero, map_one, mul_one]

theorem H_mul (i j : Fin n) (h : i ≠ j) (a b : Fˣ) :
    H hn i j h a * H hn i j h b = Z (c a b) * H hn i j h (a * b) := by
  simp only [H_eq]
  calc
    _ = Z (c a (-1)) * ((D i a * D j a⁻¹) * Z (c b (-1))) * (D i b * D j b⁻¹) := by group
    _ = Z (c a (-1)) * Z (c b (-1)) * D i a * (D j a⁻¹ * D i b) * D j b⁻¹ := by
      rw [← Z_comm]; group
    _ = Z (c a (-1)) * Z (c b (-1)) * (D i a * Z (c a b)) *
        (D i b * (D j a⁻¹ * D j b⁻¹)) := by
      rw [D_swap hn j i h.symm, c_inv_left, neg_neg]
      group
    _ = _ := by
      rw [← Z_comm hn (c a b), c_mul_left, Z_add, mul_inv,
        map_mul (D i) a b, map_mul (D j) a⁻¹ b⁻¹]
      have hz := Z_comm hn (c a b) (Z (c a (-1)) * Z (c b (-1)))
      calc
        _ = ((Z (c a (-1)) * Z (c b (-1))) * Z (c a b)) *
            (D i a * D i b * (D j a⁻¹ * D j b⁻¹)) := by group
        _ = _ := by rw [← hz]; group

theorem W_one_mul (i j : Fin n) (h : i ≠ j) (t : Fˣ) :
    W hn i j h 1 * W hn i j h t = (H hn i j h (-t))⁻¹ := by
  unfold H
  rw [mul_inv_rev, W_neg hn i j h 1, W_neg hn i j h t, inv_inv, inv_inv]

theorem H_neg_inv_mul (i j : Fin n) (h : i ≠ j) (a : Fˣ) :
    H hn i j h (-a⁻¹) * (H hn i j h (-1))⁻¹ = (H hn i j h a)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_assoc, H_mul, c_neg_inv, Z_zero, one_mul]
  have hh : a * -a⁻¹ = -1 := by simp
  rw [hh, mul_inv_cancel]

private theorem Z_pull (z : C) (x y : Ambient F hn) :
    x * (Z z * y) = Z z * (x * y) := by
  rw [← mul_assoc, ← Z_comm hn z x, mul_assoc]

private theorem Z_merge (z w : C) (x : Ambient F hn) :
    Z z * (Z w * x) = Z (z + w) * x := by rw [← mul_assoc, Z_add]

private theorem coord_merge (i : Fin n) (a b : Fˣ) (x : Ambient F hn) :
    D i a * (D i b * x) = D i (a * b) * x := by rw [← mul_assoc, map_mul]

private theorem coord_cross (i j : Fin n) (h : i ≠ j) (a b : Fˣ) (x : Ambient F hn) :
    D i a * (D j b * x) = Z (-c a b) * (D j b * (D i a * x)) := by
  rw [← mul_assoc, D_swap hn i j h, mul_assoc, mul_assoc (D j b)]

private theorem coord_same_comm (i : Fin n) (a b : Fˣ) (x : Ambient F hn) :
    D i a * (D i b * x) = D i b * (D i a * x) := by
  rw [coord_merge, coord_merge, mul_comm a b]

theorem H_commutator (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b : Fˣ) :
    H hn i j hij a * H hn i k hik b * (H hn i j hij a)⁻¹ * (H hn i k hik b)⁻¹ =
      Z (c a b) := by
  have cross : H hn i j hij a * H hn i k hik b =
      Z (c a b) * (H hn i k hik b * H hn i j hij a) := by
    simp only [H_eq, mul_assoc]
    rw [Z_pull hn (c b (-1)) (D j a⁻¹), Z_pull hn (c b (-1)) (D i a), Z_merge,
      coord_cross hn j i hij.symm, Z_pull, Z_merge, D_swap hn j k hjk,
      Z_pull, Z_pull, Z_merge, coord_same_comm hn i a b, coord_cross hn i k hik, Z_pull, Z_merge]
    have hz : c a (-1) + c b (-1) + -c a⁻¹ b + -c a⁻¹ b⁻¹ + -c a b⁻¹ =
        c a b + (c b (-1) + c a (-1)) := by
      simp only [c_inv_left, c_inv_right, neg_neg]
      abel
    rw [hz]
    rw [Z_pull hn (c a (-1)) (D k b⁻¹), Z_pull hn (c a (-1)) (D i b), Z_merge, Z_merge, add_assoc (c a b)]
  rw [cross]
  group

private theorem coord_spin_slide (i j : Fin n) (h : i ≠ j) (k : Fin n) (b : Fˣ) :
    P (s i j h) * D k b =
      Z (c b (-1)) * (D (Equiv.swap i j k) b * P (s i j h)) := by
  rw [← mul_assoc, ← spin_root_coordinate hn i j h]
  group

private theorem W_coord_slide (i j : Fin n) (h : i ≠ j) (k : Fin n) (b t : Fˣ) :
    W hn i j h t * D k b =
      Z (c t (-1) + c b (-1)) *
        (D i t * (D j (-t⁻¹) * (D (Equiv.swap i j k) b * P (s i j h)))) := by
  simp only [W, mul_assoc, coord_spin_slide hn i j h k b]
  rw [Z_pull, Z_pull, Z_merge]

set_option maxHeartbeats 600000 in
private theorem coord_conj_W (i j : Fin n) (h : i ≠ j) (k : Fin n) (a b : Fˣ) :
    D k b * W hn i j h a * (D k b)⁻¹ =
      W hn i j h (Diagonal.coordinateTuple k b i / Diagonal.coordinateTuple k b j * a) := by
  let t := Diagonal.coordinateTuple k b i / Diagonal.coordinateTuple k b j * a
  suffices he : D k b * W hn i j h a = W hn i j h t * D k b by
    rw [he]; change W hn i j h t * D k b * (D k b)⁻¹ = W hn i j h t; group
  rw [W_coord_slide hn i j h k b t]
  conv_lhs => rw [W]
  simp only [mul_assoc, Z_pull]
  by_cases hi : k = i
  · subst k
    have ht : t = b * a := by simp [t, Diagonal.coordinateTuple, h.symm]
    have hq : -(b * a)⁻¹ * b = -a⁻¹ := by simp [mul_assoc]
    have hc : c (b * a) (-1) + c b (-1) = c a (-1) := by
      rw [c_mul_left, add_right_comm, c_neg_right_sum, zero_add]
    rw [ht, hc, Equiv.swap_apply_left, coord_merge, coord_merge, hq]
  · by_cases hj : k = j
    · subst k
      have ht : t = a * b⁻¹ := by
        simp [t, Diagonal.coordinateTuple, h, div_eq_mul_inv, mul_comm]
      have hq : -(a * b⁻¹)⁻¹ = b * -a⁻¹ := by simp
      have hc : c (a * b⁻¹) (-1) + c b (-1) = c a (-1) := by
        rw [c_mul_left, c_inv_left, add_assoc, neg_add_cancel, add_zero]
      have hs : c (b * -a⁻¹) b = c b a := by
        rw [c_mul_left, c_neg_left, c_inv_left, c_diagonal, c_sign_symm,
          ← add_assoc, c_neg_right_sum, zero_add, c_switch b a]
      rw [ht, hc, hq, Equiv.swap_apply_right, coord_cross hn j i h.symm, coord_merge,
        coord_cross hn j i h.symm, hs, Z_pull hn (-c b a) (D i (a * b⁻¹)), Z_merge, Z_merge, coord_merge,
        mul_assoc, inv_mul_cancel, mul_one]
    · have ht : t = a := by
        simp [t, Diagonal.coordinateTuple, Ne.symm hi, Ne.symm hj]
      have hc : c a (-1) + -c b a + -c b (-a⁻¹) = c a (-1) + c b (-1) := by
        have hz : -c b (-1) = c b (-1) := neg_eq_of_add_eq_zero_left (c_neg_right_sum b)
        rw [c_neg_right b a⁻¹, c_inv_right, neg_add, hz]
        abel
      rw [ht, Equiv.swap_apply_of_ne_of_ne hi hj, coord_cross hn k i hi,
        coord_cross hn k j hj, Z_merge, Z_pull hn (-c b (-a⁻¹)) (D i a), Z_merge, hc]

private def conjugate {G : Type*} [Group G] (x y : G) : G := x * y * x⁻¹

private theorem conjugate_mul {G : Type*} [Group G] (x y z : G) :
    conjugate x (y * z) = conjugate x y * conjugate x z := by unfold conjugate; group

private theorem mul_conjugate {G : Type*} [Group G] (x y z : G) :
    conjugate (x * y) z = conjugate x (conjugate y z) := by
  unfold conjugate
  rw [mul_inv_rev]
  group

private theorem conjugate_center (x : Ambient F hn) (z : C) : conjugate x (Z z) = Z z := by
  unfold conjugate
  rw [← Z_comm hn z x]
  group

private theorem center_conjugate (x : Ambient F hn) (z : C) : conjugate (Z z) x = x := by
  unfold conjugate
  rw [Z_comm hn z x]
  group

private theorem spin_conj_W (g : CliffordPermutationCover.cover n)
    (i j : Fin n) (h : i ≠ j) (a : Fˣ) :
    let π := CliffordPermutationCover.projection n g
    conjugate (P g) (W hn i j h a) =
      W hn (π i) (π j) (π.injective.ne h) a := by
  dsimp only
  let π := CliffordPermutationCover.projection n g
  let t := s (π i) (π j) (π.injective.ne h)
  change conjugate (P g) (W hn i j h a) = W hn (π i) (π j) (π.injective.ne h) a
  unfold W
  simp only [conjugate_mul, conjugate_center]
  have hd (k : Fin n) (b : Fˣ) :
      conjugate (P g) (D k b) =
        Z (c (MilnorAlgebra.Diagonal.signUnit π) b) * D (π k) b :=
    spin_coordinate hn g k b
  rw [hd, hd]
  have hs : conjugate ((spinLift (F := F) hn) g) (P (s i j h)) = P (conjugate g (s i j h)) := by
    simp only [conjugate, map_mul, map_inv]
  rw [hs]
  have hv := CliffordPermutationCover.conjugation n (CliffordPermutationCover.projection n)
    (CliffordPermutationCover.projection_action n) g i j
  change _ = CliffordPermutationCover.permutationSign n π • _ at hv
  have signMap (e : ℤˣ) (he : π.sign = e) :
      MilnorAlgebra.Diagonal.signUnit (F := F) π =
        Units.map (Int.castRingHom F).toMonoidHom e := by
    unfold MilnorAlgebra.Diagonal.signUnit Diagonal.signUnit
    rw [he]
  rcases Int.units_eq_one_or π.sign with hp | hp
  · have hspin : conjugate g (s i j h) = t := by
      apply Subtype.ext
      apply Units.ext
      change (g.1 : CliffordPermutationCover.Algebra n) * CliffordPermutationCover.root n i j *
        ((g.1⁻¹ : (CliffordPermutationCover.Algebra n)ˣ) : CliffordPermutationCover.Algebra n) =
          CliffordPermutationCover.root n (π i) (π j)
      unfold CliffordPermutationCover.permutationSign at hv
      rw [hp] at hv
      simpa using hv
    rw [hspin, signMap 1 hp, map_one, c_one_left, c_one_left, Z_zero, one_mul, one_mul]
  · have hspin : conjugate g (s i j h) = negative hn * t := by
      apply Subtype.ext
      apply Units.ext
      change (g.1 : CliffordPermutationCover.Algebra n) * CliffordPermutationCover.root n i j *
        ((g.1⁻¹ : (CliffordPermutationCover.Algebra n)ˣ) : CliffordPermutationCover.Algebra n) =
          (-1 : CliffordPermutationCover.Algebra n) * CliffordPermutationCover.root n (π i) (π j)
      unfold CliffordPermutationCover.permutationSign at hv
      rw [hp] at hv
      simpa using hv
    have hsign : MilnorAlgebra.Diagonal.signUnit (F := F) π = -1 := by
      rw [signMap (-1) hp]
      apply Units.ext
      simp
    rw [hspin, hsign, map_mul]
    have he : (spinLift (F := F) hn) (negative hn) = Z (c (-1) (-1)) := spin_negative_quotient hn
    rw [he, c_sign_symm a, c_sign_symm (-a⁻¹), c_reverse]
    simp only [mul_assoc]
    rw [Z_pull hn (c (-1) (-1)) (D (π j) (-a⁻¹)),
      Z_merge hn (c (-1) (-1) + c a (-1)) (c (-1) (-1)),
      Z_pull hn (c (-1) (-1) + c a (-1) + c (-1) (-1)) (D (π i) a), Z_merge]
    have hz : c a (-1) + c a (-1) + (c (-1) (-1) + c a (-1) + c (-1) (-1)) =
        c a (-1) := by
      rw [c_neg_right_sum, add_comm (c (-1) (-1)) (c a (-1)), add_assoc,
        c_neg_right_sum, add_zero, zero_add]
    rw [Z_merge, hz]

private def scale (d : Diagonal.Tuple F n) (i j : Fin n) : Fˣ := d i / d j

private theorem scale_mul (d e : Diagonal.Tuple F n) (i j : Fin n) :
    scale (d * e) i j = scale d i j * scale e i j := by
  simp only [scale, Pi.mul_apply, div_eq_mul_inv, mul_inv]
  ac_rfl

set_option maxHeartbeats 600000 in
private theorem diag_conj_W (x : MilnorAlgebra.Diagonal.Extension F n) (i j : Fin n) (h : i ≠ j)
    (a : Fˣ) :
    conjugate (diagonalLift hn x) (W hn i j h a) = W hn i j h (scale x.diagonal i j * a) := by
  let property (y : MilnorAlgebra.Diagonal.Extension F n) : Prop :=
    ∀ b, conjugate (diagonalLift hn y) (W hn i j h b) = W hn i j h (scale y.diagonal i j * b)
  have hm (y z : MilnorAlgebra.Diagonal.Extension F n) (hy : property y) (hz : property z) :
      property (y * z) := by
    intro b
    rw [map_mul, mul_conjugate, hz, hy]
    change _ = W hn i j h (scale (y.diagonal * z.diagonal) i j * b)
    rw [scale_mul, mul_assoc]
  have ho (l : List (Diagonal.Extension F n)) (hl : ∀ y ∈ l, property y) :
      property (l.foldr (· * ·) 1) := by
    induction l with
    | nil =>
      intro b
      change conjugate (diagonalLift hn 1) (W hn i j h b) = W hn i j h ((1 / 1) * b)
      rw [map_one]
      simp [conjugate]
    | cons y l ih =>
      exact hm y (l.foldr (· * ·) 1) (hl y (List.mem_cons_self ..))
        (ih fun z hz => hl z (List.mem_cons_of_mem _ hz))
  have hc (z : C) : property (MilnorAlgebra.Diagonal.center z) := by
    intro b
    change conjugate (Z z) (W hn i j h b) = _
    rw [center_conjugate]
    simp [scale, Diagonal.center]
  have hx := MilnorAlgebra.Diagonal.eq_center_mul_ordered x
  have hproperty : property x := by
    rw [hx]
    apply hm _ _ (hc _)
    change property ((List.ofFn fun k => Diagonal.coordinate k (x.diagonal k)).foldr (· * ·) 1)
    apply ho
    intro y hy
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hy
    intro b
    exact coord_conj_W hn i j h k b (x.diagonal k)
  exact hproperty a

private theorem conjugate_W_by_raw (x : Raw F n) (i j : Fin n) (h : i ≠ j) (a : Fˣ) :
    let π := CliffordPermutationCover.projection n x.right
    conjugate (quotient hn x) (W hn i j h a) =
      W hn (π i) (π j) (π.injective.ne h) (scale x.left.diagonal (π i) (π j) * a) := by
  rcases x with ⟨d, g⟩
  change conjugate (quotient hn (⟨d, g⟩ : Raw F n)) (W hn i j h a) = _
  have hg := SemidirectProduct.mk_eq_inl_mul_inr (φ := action F n) g d
  conv_lhs => rw [hg, map_mul, mul_conjugate]
  rw [show conjugate (quotient hn (rawRight g)) (W hn i j h a) = _ from spin_conj_W hn g i j h a]
  exact diag_conj_W hn d _ _ _ _

/-- The underlying finite matrix of an element of the ambient quotient. -/
def projectMatrix (hn : 3 ≤ n) : Ambient F hn →* Matrix (Fin n) (Fin n) F :=
  ((Units.coeHom (Matrix (Fin n) (Fin n) F)).comp (monomialGroup F n).subtype).comp (projection hn)

@[simp] private theorem projectMatrix_quotient (hn : 3 ≤ n) (x : Raw F n) :
    projectMatrix hn (quotient hn x) = rawMatrix x := rfl

theorem conjugate_W (x : Ambient F hn) (d : Diagonal.Tuple F n) (π : Perm n)
    (hx : projectMatrix hn x = matrix d π) (i j : Fin n) (h : i ≠ j) (a : Fˣ) :
    x * W hn i j h a * x⁻¹ =
      W hn (π i) (π j) (π.injective.ne h) ((d (π i) / d (π j)) * a) := by
  induction x using QuotientGroup.induction_on with
  | _ y =>
    change matrix y.left.diagonal (CliffordPermutationCover.projection n y.right) = matrix d π at hx
    obtain ⟨hd, hp⟩ := matrix_injective hx
    change conjugate (quotient hn y) (W hn i j h a) = _
    rw [conjugate_W_by_raw, hd, hp]
    rfl

@[simp] private theorem projectMatrix_Z (z : C) : projectMatrix hn (Z z) = 1 :=
  congrArg (fun a : Base F n => a.1.val)
    ((rawProjection_eq_one (rawCenter (Multiplicative.ofAdd z))).2 ⟨rfl, map_one _⟩)

@[simp] private theorem projectMatrix_D (i : Fin n) (a : Fˣ) :
    projectMatrix hn (D i a) = matrix (Diagonal.coordinateTuple i a) 1 := by
  change matrix (Diagonal.coordinateTuple i a) (CliffordPermutationCover.projection n 1) = _
  rw [map_one]

@[simp] private theorem projectMatrix_spin (g : CliffordPermutationCover.cover n) :
    projectMatrix hn ((spinLift (F := F) hn) g) = matrix 1 (CliffordPermutationCover.projection n g) := rfl

theorem W_projects (i j : Fin n) (h : i ≠ j) (a : Fˣ) :
    projectMatrix hn (W hn i j h a) = rootMatrix i j a := by
  have ht (π : Perm n) : (1 : Diagonal.Tuple F n) ∘ π = 1 := rfl
  simp only [W, map_mul, projectMatrix_Z, projectMatrix_D, projectMatrix_spin, one_mul,
    CliffordPermutationCover.projection_generator, matrix_mul, ht, mul_one]
  rfl

theorem H_projects (i j : Fin n) (h : i ≠ j) (a : Fˣ) :
    projectMatrix hn (H hn i j h a) = diagonalMatrix i j a := by
  simp only [H_eq, map_mul, projectMatrix_Z, projectMatrix_D, one_mul, matrix_mul,
    Equiv.Perm.one_def, Equiv.refl_symm, Equiv.coe_refl, Function.comp_id, one_mul]
  rfl

private theorem det_matrix (d : Diagonal.Tuple F n) (π : Perm n) :
    (matrix d π).det = (∏ i, (d i : F)) * (MilnorAlgebra.Diagonal.signUnit (F := F) π : F) := by
  rw [matrix, Matrix.det_mul, Matrix.det_diagonal]
  change _ * ((π⁻¹).permMatrix F).det = _
  rw [Matrix.det_permutation, Equiv.Perm.sign_inv]
  rfl

private theorem prod_coordinate (i : Fin n) (a : Fˣ) :
    (∏ k, ((Diagonal.coordinateTuple i a k : Fˣ) : F)) = (a : F) := by
  classical
  rw [Finset.prod_eq_single i]
  · simp [Diagonal.coordinateTuple]
  · intro j _ hj
    simp [Diagonal.coordinateTuple, hj]
  · simp

theorem W_restricted (i j : Fin n) (h : i ≠ j) (a : Fˣ) :
    W hn i j h a ∈ Restricted F hn := by
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  change (projectMatrix hn (W hn i j h a)).det = 1
  rw [W_projects, rootMatrix, det_matrix, signUnit_swap i j h]
  simp only [rootWeights, Pi.mul_apply, Units.val_mul, Finset.prod_mul_distrib, prod_coordinate]
  rw [← Units.val_mul, ← Units.val_mul]
  have he : a * -a⁻¹ * (-1 : Fˣ) = 1 := by simp
  rw [he, Units.val_one]

theorem H_restricted (i j : Fin n) (h : i ≠ j) (a : Fˣ) :
    H hn i j h a ∈ Restricted F hn :=
  (Restricted F hn).mul_mem (W_restricted hn i j h a) (W_restricted hn i j h (-1))

/-- The root transposition lift in the determinant-one extension. -/
def rootLift (i j : Fin n) (h : i ≠ j) (a : Fˣ) : Restricted F hn :=
  ⟨W hn i j h a, W_restricted hn i j h a⟩

/-- The root diagonal lift in the determinant-one extension. -/
def rootDiagonalLift (i j : Fin n) (h : i ≠ j) (a : Fˣ) : Restricted F hn :=
  rootLift hn i j h a * rootLift hn i j h (-1)

/-- The matrix identity computing the transport of root parameters by a monomial. -/
theorem matrix_root_transport (d : Diagonal.Tuple F n) (π : Perm n) (i j : Fin n) (t : F) :
    matrix d π * (1 + Matrix.single i j t) =
      (1 + Matrix.single (π i) (π j) ((d (π i) / d (π j) : Fˣ) * t)) * matrix d π := by
  rw [mul_add, add_mul, mul_one, one_mul]
  congr 1
  ext r k
  by_cases hk : k = j
  · subst k
    rw [Matrix.mul_single_apply_same, matrix_apply]
    by_cases hr : r = π i
    · subst r
      rw [Matrix.single_mul_apply_same, matrix_apply, ite_eq_left rfl, ite_eq_left rfl]
      change (d (π i) : F) * t = ((d (π i) / d (π j) : Fˣ) : F) * t * (d (π j) : F)
      calc
        _ = ((d (π i) : F) / (d (π j) : F) * (d (π j) : F)) * t := by
          rw [div_mul_cancel₀ _ (Units.ne_zero _)]
        _ = _ := by rw [Units.val_div_eq_div_val, mul_right_comm]
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hr, ite_eq_right hr, zero_mul]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk]
    by_cases hr : r = π i
    · subst r
      rw [Matrix.single_mul_apply_same, matrix_apply, ite_eq_right (π.injective.ne (Ne.symm hk)), mul_zero]
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hr]

/-- Conjugation stated in terms of its effect on the actual elementary root matrix. -/
theorem conjugate_W_of_matrix_root (x : Ambient F hn) (i j k l : Fin n) (hij : i ≠ j)
    (hkl : k ≠ l) (f a : Fˣ)
    (hroot : projectMatrix hn x * (1 + Matrix.single i j 1) =
      (1 + Matrix.single k l (f : F)) * projectMatrix hn x) :
    x * W hn i j hij a * x⁻¹ = W hn k l hkl (f * a) := by
  obtain ⟨d, π, hd⟩ := (projection hn x).2
  change projectMatrix hn x = matrix d π at hd
  have ht := matrix_root_transport d π i j (1 : F)
  rw [← hd, mul_one, hroot] at ht
  have he : (1 + Matrix.single k l (f : F)) =
      1 + Matrix.single (π i) (π j) ((d (π i) / d (π j) : Fˣ) : F) := by
    have hh (B : Matrix (Fin n) (Fin n) F) :
        B * projectMatrix hn x * projectMatrix hn x⁻¹ = B := by
      rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    rw [← hh (1 + Matrix.single k l (f : F)), ht, hh]
  have hs := add_left_cancel he
  have hv := congrArg (fun M : Matrix (Fin n) (Fin n) F => M k l) hs
  have hk : k = π i := by
    by_contra h
    simp [Matrix.single, Ne.symm h] at hv
  have hl : l = π j := by
    by_contra h
    simp [Matrix.single, Ne.symm h] at hv
  subst k
  subst l
  have hf : f = d (π i) / d (π j) := Units.ext (by simpa using hv)
  rw [hf]
  exact conjugate_W hn x d π hd i j hij a

theorem rootDiagonalLift_mul (i j : Fin n) (h : i ≠ j) (a b : Fˣ) :
    rootDiagonalLift hn i j h a * rootDiagonalLift hn i j h b =
      (extension hn).inl (Multiplicative.ofAdd (c a b)) * rootDiagonalLift hn i j h (a * b) :=
  Subtype.ext (H_mul hn i j h a b)

theorem rootDiagonalLift_commutator (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (a b : Fˣ) :
    rootDiagonalLift hn i j hij a * rootDiagonalLift hn i k hik b *
      (rootDiagonalLift hn i j hij a)⁻¹ * (rootDiagonalLift hn i k hik b)⁻¹ =
        (extension hn).inl (Multiplicative.ofAdd (c a b)) :=
  Subtype.ext (H_commutator hn i j k hij hik hjk a b)

end Lifts

section Padding

open private padPerm_sign from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.DiagonalExtension

/-- Identity padding of both factors before taking the quotient. -/
def rawBlock (h : n ≤ m) : Raw F n →* Raw F m :=
  SemidirectProduct.map (MilnorAlgebra.Diagonal.padHom h)
    (CliffordPermutationCover.block (Fin.castLEEmb h)) (by
      intro g
      ext x : 1
      change Diagonal.pad (Diagonal.act (CliffordPermutationCover.projection n g) x) =
        Diagonal.act (CliffordPermutationCover.projection m
          (CliffordPermutationCover.block (Fin.castLEEmb h) g)) (Diagonal.pad x)
      rw [CliffordPermutationCover.projection_block]
      exact MilnorAlgebra.Diagonal.pad_act h _ _)

private theorem block_negative (h : n ≤ m) (hn : 3 ≤ n) (hm : 3 ≤ m) :
    CliffordPermutationCover.block (Fin.castLEEmb h) (negative hn) = negative hm := by
  apply Subtype.ext
  apply Units.ext
  rw [CliffordPermutationCover.block_value]
  change CliffordPermutationCover.blockAlgebra (Fin.castLEEmb h)
    (-1 : CliffordPermutationCover.Algebra n) = -1
  simp

private theorem rawBlock_relation (h : n ≤ m) (hn : 3 ≤ n) (hm : 3 ≤ m) :
    rawBlock h (relationGenerator (F := F) hn) = relationGenerator hm := by
  apply SemidirectProduct.ext
  · exact MilnorAlgebra.Diagonal.pad_center _
  · exact block_negative h hn hm

/-- The block homomorphism on the ambient quotient. -/
def block (h : n ≤ m) (hn : 3 ≤ n) (hm : 3 ≤ m) : Ambient F hn →* Ambient F hm :=
  QuotientGroup.map (relation hn) (relation hm) (rawBlock h) (by
    intro x hx
    change x = 1 ∨ x = relationGenerator hn at hx
    rcases hx with (rfl | rfl)
    · change rawBlock h (1 : Raw F n) ∈ relation hm
      rw [map_one]
      exact Subgroup.one_mem _
    · change rawBlock h (relationGenerator (F := F) hn) ∈ relation hm
      rw [rawBlock_relation h hn hm]
      exact Or.inr rfl)

@[simp] theorem block_quotient (h : n ≤ m) (hn : 3 ≤ n) (hm : 3 ≤ m) (x : Raw F n) :
    block h hn hm (quotient hn x) = quotient hm (rawBlock h x) := rfl

theorem block_injective (h : n ≤ m) (hn : 3 ≤ n) (hm : 3 ≤ m) :
    Function.Injective (block (F := F) h hn hm) := by
  have hb : Function.Injective (rawBlock (F := F) h) := by
    intro x y he
    apply SemidirectProduct.ext
    · exact MilnorAlgebra.Diagonal.pad_injective h (congrArg SemidirectProduct.left he)
    · exact CliffordPermutationCover.block_injective _ (congrArg SemidirectProduct.right he)
  apply (injective_iff_map_eq_one _).mpr
  intro x
  induction x using QuotientGroup.induction_on with
  | _ y =>
    change quotient hm (rawBlock h y) = 1 → quotient hn y = 1
    intro hy
    replace hy := (QuotientGroup.eq_one_iff (rawBlock h y)).1 hy
    change rawBlock h y = 1 ∨ rawBlock h y = relationGenerator hm at hy
    apply (QuotientGroup.eq_one_iff y).2
    rcases hy with h₁ | h₂
    · exact Or.inl (hb (h₁.trans (map_one _).symm))
    · exact Or.inr (hb (h₂.trans (rawBlock_relation h hn hm).symm))

@[simp] theorem block_refl (hn : 3 ≤ n) (x : Ambient F hn) :
    block le_rfl hn hn x = x := by
  induction x using QuotientGroup.induction_on with
  | _ y =>
    change quotient hn (rawBlock le_rfl y) = quotient hn y
    apply congrArg (quotient _)
    apply SemidirectProduct.ext
    · exact MilnorAlgebra.Diagonal.pad_refl _
    · change CliffordPermutationCover.block (Fin.castLEEmb le_rfl) y.right = _
      exact CliffordPermutationCover.block_refl n y.right

theorem block_comp {k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) (hn : 3 ≤ n) (hm : 3 ≤ m) (hk : 3 ≤ k)
    (x : Ambient F hn) : block hmk hm hk (block hnm hn hm x) = block (hnm.trans hmk) hn hk x := by
  induction x using QuotientGroup.induction_on with
  | _ y =>
    change quotient hk (rawBlock hmk (rawBlock hnm y)) = quotient hk (rawBlock (hnm.trans hmk) y)
    apply congrArg (quotient _)
    apply SemidirectProduct.ext
    · exact MilnorAlgebra.Diagonal.pad_comp hnm hmk _
    · exact (CliffordPermutationCover.block_trans (Fin.castLEEmb hnm) (Fin.castLEEmb hmk) _).symm

@[simp] theorem block_center (h : n ≤ m) (hn : 3 ≤ n) (hm : 3 ≤ m) (z : C) :
    block h hn hm (Z[hn] z) = Z[hm] z := by
  change quotient hm (rawBlock h (rawCenter (Multiplicative.ofAdd z))) = _
  apply congrArg (quotient _)
  apply SemidirectProduct.ext
  · exact MilnorAlgebra.Diagonal.pad_center _
  · exact map_one _

private theorem block_diagonal (h : n ≤ m) (hn : 3 ≤ n) (hm : 3 ≤ m)
    (x : Diagonal.Extension F n) :
    block h hn hm (diagonalLift hn x) = diagonalLift hm (Diagonal.pad x) := by
  change quotient hm (rawBlock h (rawLeft x)) = quotient hm (rawLeft (Diagonal.pad x))
  apply congrArg (quotient _)
  apply SemidirectProduct.ext
  · rfl
  · exact map_one _

private theorem block_spin (h : n ≤ m) (hn : 3 ≤ n) (hm : 3 ≤ m)
    (g : CliffordPermutationCover.cover n) :
    block h hn hm ((spinLift (F := F) hn) g) =
      spinLift hm (CliffordPermutationCover.block (Fin.castLEEmb h) g) := by
  change quotient hm (rawBlock h (rawRight (F := F) g)) = quotient hm (rawRight _)
  apply congrArg (quotient _)
  apply SemidirectProduct.ext
  · exact map_one (MilnorAlgebra.Diagonal.padHom h)
  · rfl

@[simp] theorem block_W (h : n ≤ m) (hn : 3 ≤ n) (hm : 3 ≤ m)
    (i j : Fin n) (hij : i ≠ j) (a : Fˣ) :
    block h hn hm (W hn i j hij a) =
      W hm (i.castLE h) (j.castLE h) ((Fin.castLEEmb h).injective.ne hij) a := by
  unfold W
  simp only [map_mul, block_center, block_spin, CliffordPermutationCover.block_generator]
  unfold coordinateLift
  simp only [MonoidHom.comp_apply, block_diagonal, MilnorAlgebra.Diagonal.coordinateHom,
    MonoidHom.coe_mk, OneHom.coe_mk]
  have hp (k : Fin n) (b : Fˣ) : (Diagonal.pad (Diagonal.coordinate k b) : Diagonal.Extension F m) =
      Diagonal.coordinate (k.castLE h) b := MilnorAlgebra.Diagonal.pad_coordinate h k b
  simp only [hp, Fin.castLEEmb_apply]

private theorem prod_pad (h : n ≤ m) (d : Diagonal.Tuple F n) :
    (∏ i : Fin m, (Diagonal.padTuple d i : F)) = ∏ i : Fin n, (d i : F) := by
  let s := Finset.univ.map (Fin.castLEEmb h)
  have hs : (∏ i ∈ s, (Diagonal.padTuple d i : F)) = ∏ i : Fin m, (Diagonal.padTuple d i : F) := by
    apply Finset.prod_subset (Finset.subset_univ s)
    intro i _ hi
    have hp : ¬ (i : ℕ) < n := fun ilt =>
      hi (Finset.mem_map.mpr ⟨i.castLT ilt, Finset.mem_univ _, rfl⟩)
    simp [Diagonal.padTuple, hp]
  rw [← hs, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg Units.val (MilnorAlgebra.Diagonal.padTuple_castLE h d i)

private theorem rawMatrix_block_det (h : n ≤ m) (x : Raw F n) :
    (rawMatrix (rawBlock h x)).det = (rawMatrix x).det := by
  unfold rawMatrix
  change (matrix (Diagonal.padTuple x.left.diagonal) (CliffordPermutationCover.projection m
    (CliffordPermutationCover.block (Fin.castLEEmb h) x.right))).det = _
  rw [CliffordPermutationCover.projection_block, det_matrix, det_matrix, prod_pad h,
    ← show MilnorAlgebra.Diagonal.signUnit (F := F)
      ((CliffordPermutationCover.projection n x.right).viaEmbedding (Fin.castLEEmb h)) = _ from
        padPerm_sign h _]

theorem block_restricted (h : n ≤ m) (hn : 3 ≤ n) (hm : 3 ≤ m)
    (x : Ambient F hn) (hx : x ∈ Restricted F hn) :
    block h hn hm x ∈ Restricted F hm := by
  induction x using QuotientGroup.induction_on with
  | _ y =>
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    change (rawMatrix (rawBlock h y)).det = 1
    rw [rawMatrix_block_det]
    exact congrArg Units.val (MonoidHom.mem_ker.mp hx)

/-- Identity padding on the determinant-one extension. -/
def specialBlock (h : n ≤ m) (hn : 3 ≤ n) (hm : 3 ≤ m) : Restricted F hn →* Restricted F hm :=
  ((block h hn hm).comp (Restricted F hn).subtype).codRestrict _ fun x => block_restricted h hn hm x.1 x.2

set_option maxHeartbeats 600000 in
theorem block_projects (h : n ≤ m) (hn : 3 ≤ n) (hm : 3 ≤ m) (x : Ambient F hn) :
    (projection hm (block h hn hm x)).1 = blockGL h (projection hn x).1 := by
  induction x using QuotientGroup.induction_on with
  | _ y =>
    apply Units.ext
    ext i j
    let π := CliffordPermutationCover.projection n y.right
    let d := y.left.diagonal
    change matrix (Diagonal.padTuple d) (CliffordPermutationCover.projection m
      (CliffordPermutationCover.block (Fin.castLEEmb h) y.right)) i j =
        (blockGL h (rawProjection y).1).val i j
    rw [CliffordPermutationCover.projection_block, matrix_apply,
      ALG02GroupTheory.Extensions.StableSteinberg.blockGL_apply]
    by_cases hi : (i : ℕ) < n
    · let i₀ := i.castLT hi
      have hie : i = i₀.castLE h := rfl
      by_cases hj : (j : ℕ) < n
      · let j₀ := j.castLT hj
        have hje : j = j₀.castLE h := rfl
        have hπj : π.viaEmbedding (Fin.castLEEmb h) j = (π j₀).castLE h := by
          exact hje.symm ▸ Equiv.Perm.viaEmbedding_apply π (Fin.castLEEmb h) j₀
        rw [hπj]
        simp only [hi, hj, dite_true]
        change (if i = (π j₀).castLE h then (Diagonal.padTuple d i : F) else 0) =
          matrix d π i₀ j₀
        have hpad : (Diagonal.padTuple d : Diagonal.Tuple F m) (i₀.castLE h) = d i₀ :=
          MilnorAlgebra.Diagonal.padTuple_castLE h d i₀
        rw [hie, hpad, matrix_apply]
        simp [Fin.ext_iff]
      · have hjr : j ∉ Set.range (Fin.castLEEmb h) := by
          rintro ⟨z, rfl⟩
          exact hj z.isLt
        have hij : i ≠ j := fun he => hj (he ▸ hi)
        rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hjr]
        simp [hi, hj, hij]
    · by_cases hj : (j : ℕ) < n
      · let j₀ := j.castLT hj
        have hje : j = j₀.castLE h := rfl
        have hiπ : i ≠ (π j₀).castLE h := fun he => hi (he.symm ▸ (π j₀).isLt)
        have hπj : π.viaEmbedding (Fin.castLEEmb h) j = (π j₀).castLE h := by
          exact hje.symm ▸ Equiv.Perm.viaEmbedding_apply π (Fin.castLEEmb h) j₀
        rw [hπj]
        simp [hi, hj, hiπ]
      · have hjr : j ∉ Set.range (Fin.castLEEmb h) := by
          rintro ⟨z, rfl⟩
          exact hj z.isLt
        rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hjr]
        by_cases hij : i = j <;> simp [hi, hj, hij, Diagonal.padTuple, Matrix.one_apply]

end Padding

/-- The concrete quotient supplies the independently specified model. -/
def model (F : Type u) [Field F] {n : ℕ} (hn : 3 ≤ n) : Model F n where
  ambient := Ambient F hn
  group := inferInstance
  extension := ambientExtension hn
  quotientMap x s := quotient hn (⟨x, s⟩ : Raw F n)
  W := W hn

private theorem quotient_laws (hn : 3 ≤ n) :
    (model F hn).QuotientLaws (CliffordPermutationCover.projection n) (negative hn) := by
  refine ⟨rfl, negative_ne_one hn, ?_, ?_, ?_, ?_, fun _ => rfl, fun _ _ => rfl⟩
  · intro z
    induction z using QuotientGroup.induction_on with
    | _ x => exact ⟨⟨x.left, x.right⟩, rfl⟩
  · exact map_one (quotient hn)
  · intro x y s t
    exact map_mul (quotient hn) (⟨x, s⟩ : Raw F n) ⟨y, t⟩
  · intro x s
    change quotient hn (⟨x, s⟩ : Raw F n) = 1 ↔ _
    rw [show quotient hn (⟨x, s⟩ : Raw F n) = 1 ↔ (⟨x, s⟩ : Raw F n) ∈ relation hn from
      QuotientGroup.eq_one_iff _]
    change ((⟨x, s⟩ : Raw F n) = 1 ∨ (⟨x, s⟩ : Raw F n) = relationGenerator hn) ↔ _
    constructor
    · rintro (he | he)
      · exact Or.inl ⟨congrArg SemidirectProduct.left he, congrArg SemidirectProduct.right he⟩
      · exact Or.inr ⟨congrArg SemidirectProduct.left he, congrArg SemidirectProduct.right he⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl

private theorem root_formula (hn : 3 ≤ n) : (model F hn).RootFormula := by
  intro i j h a
  refine ⟨CliffordPermutationCover.generator n i j h, rfl, rfl⟩

private theorem root_laws (hn : 3 ≤ n) : (model F hn).RootLaws :=
  ⟨W_projects hn, H_projects hn, W_restricted hn, H_restricted hn, W_reverse hn, W_neg hn,
    H_eq hn, H_mul hn, H_commutator hn, W_one_mul hn, H_neg_inv_mul hn, conjugate_W hn⟩

theorem construction : Construction.{u} := by
  intro F _
  refine ⟨fun n => model F n.2, fun n => CliffordPermutationCover.projection n,
    fun n m h => block h n.2 m.2, ?_, ?_⟩
  · exact ⟨fun n => block_refl n.2, fun n m k h₁ h₂ => block_comp h₁ h₂ n.2 m.2 k.2,
      fun n m h => block_injective h n.2 m.2, fun n m h => block_center h n.2 m.2,
      fun n m h => block_W h n.2 m.2, fun n m h => block_restricted h n.2 m.2,
      fun n m h => block_projects h n.2 m.2⟩
  · intro n
    exact ⟨CliffordPermutationCover.projection_action n,
      ⟨negative n.2, quotient_laws n.2⟩, ambient_central n.2, root_formula n.2, root_laws n.2,
      ⟨extension n.2, fun _ => rfl, fun _ => rfl, central n.2⟩⟩

end
end KTheoryFoundations.Milnor.MonomialExtension
