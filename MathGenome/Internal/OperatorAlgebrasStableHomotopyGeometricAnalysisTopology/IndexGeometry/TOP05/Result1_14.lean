import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_14
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.IteratedPower
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace IndexGeometry.TOP05.Adem
open UniversalSquaresSpec SteenrodSpec PowerLiftSpec IteratedPowerSpec AdemSpec
open Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private lemma complement (q m : ℕ) (hm : 0 < m) (h : m < 2^q) :
    ((2^q-1-m).choose m : k) = 0 := by
  induction q generalizing m with
  | zero => simp at h; omega
  | succ q ih =>
    rw [pow_succ] at h ⊢
    rw [(ZMod.natCast_eq_natCast_iff _ _ 2).mpr
      Choose.choose_modEq_choose_mod_mul_choose_div_nat, Nat.cast_mul]
    by_cases e : m % 2 = 0
    · rw [show (2^q*2-1-m)/2 = 2^q-1-m/2 by omega, ih (m/2) (by omega) (by omega),
        mul_zero]
    · rw [show (2^q*2-1-m)%2 = 0 by omega, show m%2 = 1 by omega]
      simp

/-- Modulo X^(a+1), (1+X)^(2^q) is one. Thus this positive
power represents the factor (1+X)^(-a-1) in the residue. -/
private def residue (a q : ℕ) (f : R) : k :=
  (f * (1+X)^(2^q-1-a)).coeff a

private lemma substitution (a q i : ℕ) (hq : a < 2^q) (c : k) :
    residue a q (C c * (X+X^2)^i * 1) = if i = a then c else 0 := by
  unfold residue
  rw [mul_one, show (X+X^2 : R) = (1+X)*X by ring, mul_pow, ← mul_assoc,
    mul_right_comm _ (X^i), mul_assoc (C c), ← pow_add, coeff_mul_X_pow']
  split_ifs with hi he he
  · subst i
    rw [coeff_C_mul, coeff_one_add_X_pow, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, mul_one]
  · rw [coeff_C_mul, coeff_one_add_X_pow,
      show i+(2^q-1-a) = 2^q-1-(a-i) by omega,
      complement q (a-i) (by omega) (by omega), mul_zero]
  · omega
  · rfl

private lemma extractTerm (a b q j : ℕ) (hq : a < 2^q) (hab : a < 2*b) (c : k) :
    residue a q (C c * (1+X)^(a+b-j) * (X^2)^j) =
      if 2*j ≤ a then ((b-j-1).choose (a-2*j) : k) * c else 0 := by
  unfold residue
  rw [← pow_mul, mul_right_comm _ (X^(2*j)), coeff_mul_X_pow']
  split_ifs with h
  · rw [mul_assoc, ← pow_add, show a+b-j+(2^q-1-a) = b-j-1+2^q by omega,
      pow_add, add_pow_char_pow (1 : R) X 2 q, one_pow, coeff_C_mul,
      mul_add, mul_one, coeff_add, coeff_mul_X_pow', ite_eq_right (by omega),
      add_zero, coeff_one_add_X_pow, mul_comm]
  · rfl

private lemma extract (a b q : ℕ) (hq : a < 2^q) (hab : a < 2*b)
    (v : Fin (a+b+1) → k)
    (h : total (a+b) v (1+X) (X^2) = total (a+b) v (X+X^2) 1) :
    v ⟨b,by omega⟩ = ∑ j : Fin (a/2+1),
      ((b-j.val-1).choose (a-2*j.val) : k) * v ⟨j.val, by omega⟩ := by
  have e := congrArg (residue a q) h.symm
  unfold total at e
  have rs (f : Fin (a+b+1) → R) : residue a q (∑ j, f j) = ∑ j, residue a q (f j) := by
    simp only [residue, Finset.sum_mul, finsetSum_coeff]
  rw [rs, rs] at e
  simp only [one_pow, substitution a q _ hq, extractTerm a b q _ hq hab] at e
  rw [Finset.sum_eq_single (⟨b,by omega⟩ : Fin (a+b+1))] at e
  · rw [ite_eq_left (by simp)] at e
    refine e.trans ?_
    symm
    let f : Fin (a/2+1) → Fin (a+b+1) := fun j => ⟨j.val,by omega⟩
    refine Fintype.sum_of_injective f (fun i j e => Fin.ext (congrArg (@Fin.val (a+b+1)) e)) _ _ ?_ ?_
    · intro i hi
      refine ite_eq_right (fun h => hi ⟨⟨i.val,by omega⟩,rfl⟩)
    · intro i
      dsimp [f]
      rw [ite_eq_left (by omega)]
  · intro i _ hi
    exact ite_eq_right (fun h => hi (Fin.ext (by dsimp; omega)))
  · simp

private lemma component_add (S : Squares) (Y : TopCat.{0}) (n a b : ℕ) (x : Abs Y n) :
    component S Y n (a+b) x b (by omega) = S.compose Y n a b x := by
  suffices ∀ (i : ℕ), i = a → ∀ e : n+(i+b) = n+(a+b),
      JointGeometry.Cartan.Specs.regrade (fun t => JointGeometry.Homology.Specs.HC k Y t)
        e (S.compose Y n i b x) = S.compose Y n a b x from
    this _ (Nat.add_sub_cancel a b) (by omega)
  rintro _ rfl _
  rfl

theorem relations : AdemSpec.relations := by
  intro S Y n x a b _ hab
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro l
  rw [map_sub, sub_eq_zero, map_sum]
  simp only [map_smul, smul_eq_mul]
  have h := extract a b a (Nat.lt_two_pow_self) hab (entry S Y n (a+b) x l)
    (IteratedPower.identity S Y n (a+b) x l X)
  rw [← component_add S Y n a b x]
  exact h

theorem low : AdemSpec.low := by
  intro S Y n x
  have h := relations S Y n x
  refine ⟨?_, ?_, ?_⟩
  · have e := h 1 1 (by decide) (by decide)
    rw [Fin.sum_univ_one] at e
    exact e.trans (zero_smul k _)
  · have e := h 1 2 (by decide) (by decide)
    rw [Fin.sum_univ_one] at e
    refine e.trans ((one_smul k (S.compose Y n 3 0 x)).trans ?_)
    unfold Squares.compose
    rw [S.laws.absolute_zero]
    rfl
  · have e := h 2 2 (by decide) (by decide)
    rw [Fin.sum_univ_two] at e
    refine e.trans ?_
    change (0 : k) • S.compose Y n 4 0 x + (1 : k) • S.compose Y n 3 1 x = _
    rw [zero_smul, zero_add, one_smul]

open CategoryTheory HomologicalComplex JointGeometry.Homology.Specs
open JointGeometry.Cartan.Specs (regrade)
open CupSquaresSpec (aug)
open P202.AlexanderDuality (ordinaryToReducedCochains ordinaryToReducedCochains_isIso_f)

/-- In degree zero the augmentation may change boundaries, but all
reduced cocycles still lift because the two cochain maps are isomorphisms. -/
private lemma onto (Y : TopCat.{0}) (n : ℕ) : Function.Surjective (aug Y n) := by
  apply (ModuleCat.epi_iff_surjective _).mp
  let f := ordinaryToReducedCochains k Y
  let g := (shortComplexFunctor _ _ (n : ℤ)).map f
  have h₂ : IsIso g.τ₂ := ordinaryToReducedCochains_isIso_f k Y n
  have h₃ : IsIso g.τ₃ := by
    change IsIso (f.f ((ComplexShape.down ℤ).symm.next (n : ℤ)))
    rw [show (ComplexShape.down ℤ).symm.next (n : ℤ) = ((n+1 : ℕ) : ℤ) from
      (ComplexShape.down ℤ).symm.next_eq' (by change _ + 1 = _; omega)]
    exact ordinaryToReducedCochains_isIso_f k Y (n+1)
  have := ShortComplex.isIso_cyclesMap_of_isIso_of_mono' g h₂ (by infer_instance)
  exact ShortComplex.epi_homologyMap_of_epi_cyclesMap' g inferInstance

private lemma transport (Y : TopCat.{0}) {i j : ℕ} (e : i = j) (x : Abs Y i) :
    aug Y j (regrade (fun t => HC k Y t) e x) =
      regrade (fun t => reducedHC k Y t) e (aug Y i x) := by
  subst j
  rfl

private lemma compose_aug (S : Squares) (Y : TopCat.{0}) (n a b : ℕ) (x : Abs Y n) :
    aug Y (n+(a+b) : ℕ) (S.compose Y n a b x) =
      reducedCompose S Y n a b (aug Y n x) := by
  unfold Squares.compose reducedCompose
  rw [transport, S.consistent.2.2.1, S.consistent.2.2.1]

private lemma component_aug (S : Squares) (Y : TopCat.{0}) (n d : ℕ) (x : Abs Y n)
    (r : ℕ) (h : r ≤ d) :
    aug Y (n+d : ℕ) (component S Y n d x r h) =
      reducedComponent S Y n d (aug Y n x) r h := by
  unfold component reducedComponent
  rw [transport, compose_aug]

theorem reducedRelations : AdemSpec.reducedRelations := by
  intro S Y n y a b ha hab
  obtain ⟨x,rfl⟩ := onto Y n y
  have h := congrArg (aug Y (n+(a+b) : ℕ)) (relations S Y n x a b ha hab)
  rw [compose_aug, map_sum] at h
  simp only [map_smul, component_aug] at h
  exact h

theorem reducedLow : AdemSpec.reducedLow := by
  intro S Y n y
  obtain ⟨x,rfl⟩ := onto Y n y
  obtain ⟨h₁,h₂,h₃⟩ := low S Y n x
  rw [← compose_aug, ← compose_aug, ← compose_aug, ← compose_aug,
    h₁, map_zero, h₂, h₃, S.consistent.2.2.1]
  exact ⟨rfl,rfl,rfl⟩

end IndexGeometry.TOP05.Adem
