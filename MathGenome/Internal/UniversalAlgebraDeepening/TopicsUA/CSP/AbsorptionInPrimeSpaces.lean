import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.AbsorptionInPrimeSpaces
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.CenterAbsorption
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Torsion.Field

/-! Affine operations, subalgebras, and absorption in a single prime characteristic. -/

namespace TopicsUA.CSP.PrimeSpaceAbsorption

open UniversalAlgebra
open scoped BigOperators

universe u

/-- Coordinatewise preservation of the quaternary relation `a - b = c - d`. -/
def PreservesEqualDifferences {V : Type u} [Sub V] {m : ℕ} (w : (Fin m → V) → V) : Prop :=
  ∀ a b c d, (∀ i, a i - b i = c i - d i) → w a - w b = w c - w d

theorem sum_preservesEqualDifferences {m : ℕ} {V : Type u} [AddCommGroup V] :
    PreservesEqualDifferences (fun a : Fin m → V => ∑ i, a i) := by
  intro a b c d h
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => h i)

section Additive

variable {V : Type u} {m : ℕ} [AddCommGroup V]

private theorem sum_single (i : Fin m) (x : V) : ∑ j, Pi.single i x j = x := by
  simp [Pi.single_apply, Finset.sum_ite_eq']

private theorem zero_input {w : (Fin m → V) → V} (hw : IsWNU w) : w 0 = 0 :=
  hw.2.1.2 0

private theorem shift_apply {w : (Fin m → V) → V} (hw : IsWNU w)
    (h : PreservesEqualDifferences w) (a : Fin m → V) (b : V) :
    w (fun i => a i + b) = w a + b := by
  have hdiff := h (fun i => a i + b) (fun _ => b) a 0 (fun i => by simp)
  rw [hw.2.1.2 b, zero_input hw, sub_zero] at hdiff
  exact sub_eq_iff_eq_add.mp hdiff

private theorem wnu_addHom {w : (Fin m → V) → V} (hw : IsWNU w)
    (h : PreservesEqualDifferences w) : ∃ f : V →+ V, ∀ a, w a = f (∑ i, a i) := by
  let g : (Fin m → V) →+ V :=
    { toFun := w
      map_zero' := zero_input hw
      map_add' := fun a b => by
        have hh := h (a + b) b a 0 (fun i => by simp)
        rw [zero_input hw, sub_zero] at hh
        exact sub_eq_iff_eq_add.mp hh }
  let k : Fin m := ⟨0, hw.2.1.1⟩
  let f : V →+ V :=
    { toFun := fun x => g (Pi.single k x)
      map_zero' := by simp
      map_add' := fun x y => by rw [Pi.single_add, g.map_add] }
  have hsingle (i : Fin m) (x : V) : g (Pi.single i x) = f x := by
    have he (j : Fin m) : oneException j 0 x = Pi.single j x := by
      funext l
      by_cases hl : l = j <;> simp [oneException, hl]
    change w (Pi.single i x) = w (Pi.single k x)
    simpa only [he] using hw.2.2 0 x i k
  refine ⟨f, fun a => ?_⟩
  have ha : (∑ i : Fin m, Pi.single i (a i)) = a := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]
  calc
    w a = g (∑ i : Fin m, Pi.single i (a i)) := by rw [ha]; rfl
    _ = ∑ i, g (Pi.single i (a i)) := map_sum _ _ _
    _ = ∑ i, f (a i) := Finset.sum_congr rfl (fun i _ => hsingle i (a i))
    _ = f (∑ i, a i) := (map_sum _ _ _).symm

end Additive

variable {p m n : ℕ} [prime : Fact p.Prime] {V : Type u} [AddCommGroup V]
  [space : Module (ZMod p) V]

/-- Equal differences force a WNU operation to be the weighted sum with weight `1/m`. -/
theorem wnu_eq_inv_smul_sum (w : (Fin m → V) → V) (hw : IsWNU w)
    (h : PreservesEqualDifferences w) :
    (Nontrivial V → (m : ZMod p) ≠ 0) ∧ ∀ a, w a = (m : ZMod p)⁻¹ • ∑ i, a i := by
  obtain ⟨f, hf⟩ := wnu_addHom hw h
  have hscale (x : V) : (m : ZMod p) • f x = x := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, map_nsmul,
      Nat.cast_smul_eq_nsmul] using (hf (fun _ => x)).symm.trans (hw.2.1.2 x)
  constructor
  · intro hV hm
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    exact hx (by simpa [hm] using (hscale x).symm)
  · intro a
    rw [hf]
    by_cases hm : (m : ZMod p) = 0
    · have hx (x : V) : x = 0 := by simpa [hm] using (hscale x).symm
      rw [hx (f _), hx (∑ i, a i), smul_zero]
    · calc
        f (∑ i, a i) = (m : ZMod p)⁻¹ • ((m : ZMod p) • f (∑ i, a i)) := by
          rw [smul_smul, inv_mul_cancel₀ hm, one_smul]
        _ = _ := by rw [hscale]

/-- With the special WNU identity, the weighted sum is ordinary summation. -/
theorem specialWNU_eq_sum (w : (Fin m → V) → V) (hw : IsSpecialWNU w)
    (h : PreservesEqualDifferences w) :
    (Nontrivial V → (m : ZMod p) = 1) ∧ ∀ a, w a = ∑ i, a i := by
  obtain ⟨f, hf⟩ := wnu_addHom hw.1 h
  have hscale (x : V) : (m : ZMod p) • f x = x := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, map_nsmul,
      Nat.cast_smul_eq_nsmul] using (hf (fun _ => x)).symm.trans (hw.1.2.1.2 x)
  let i : Fin m := ⟨0, hw.1.2.1.1⟩
  have hexception (x : V) : w (oneException i 0 x) = f x := by
    rw [hf]
    congr 1
    simp [oneException, Finset.sum_ite_eq']
  have hid (x : V) : f x = x := by
    have hh := hw.2 i (0 : V) x
    simp only [hexception] at hh
    exact (hscale (f x)).symm.trans ((congrArg ((m : ZMod p) • ·) hh).trans (hscale x))
  refine ⟨?_, fun a => (hf a).trans (hid _)⟩
  intro hV
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  apply smul_left_injective (ZMod p) hx
  simpa only [hid, one_smul] using hscale x

/-- A nonempty subset of a zero-dimensional space contains the whole carrier. -/
theorem eq_univ_of_subsingleton {X : Type u} [Subsingleton X] {U : Set X}
    (hne : U.Nonempty) : U = Set.univ := by
  obtain ⟨b, hb⟩ := hne
  exact Set.eq_univ_of_forall fun x => Subsingleton.elim b x ▸ hb

/-- Centering a nonempty closed subset at any of its members gives a linear subspace. -/
theorem closed_isAffine [Finite V] (w : (Fin m → V) → V) (hw : IsWNU w)
    (h : PreservesEqualDifferences w) (U : Set V)
    (hU : IsSubuniverse (oneOperationAlgebra w) U) (b : V) (hb : b ∈ U) :
    ∃ D : Submodule (ZMod p) V, U = {x | x - b ∈ D} := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl hV =>
    refine ⟨⊤, ?_⟩
    rw [eq_univ_of_subsingleton ⟨b, hb⟩]
    ext x
    simp
  | inr hV =>
    obtain ⟨hm, hformula⟩ := wnu_eq_inv_smul_sum (p := p) w hw h
    let c : ZMod p := (m : ZMod p)⁻¹
    have hc : c ≠ 0 := inv_ne_zero (hm hV)
    let T : Set V := {x | x + b ∈ U}
    have hzero : (0 : V) ∈ T := by simpa [T] using hb
    have hweighted (a : Fin m → V) (ha : ∀ i, a i ∈ T) : c • (∑ i, a i) ∈ T := by
      change c • (∑ i, a i) + b ∈ U
      rw [← hformula, ← shift_apply hw h a b]
      exact hU () (fun i => a i + b) ha
    let i : Fin m := ⟨0, hw.2.1.1⟩
    let j : Fin m := ⟨1, by have := hw.1; omega⟩
    have hij : i ≠ j := by
      intro e
      exact Nat.zero_ne_one (congrArg Fin.val e)
    have hsingle (x : V) (hx : x ∈ T) (k l : Fin m) : (Pi.single k x : Fin m → V) l ∈ T := by
      by_cases hl : l = k <;> simp [hl, hx, hzero]
    let dilate (x : T) : T := ⟨c • x.val, by
      simpa only [sum_single] using hweighted (Pi.single i x.val)
        (hsingle x.val x.property i)⟩
    have hsurj : Function.Surjective dilate :=
      Finite.surjective_of_injective (fun x y e =>
        Subtype.ext (smul_right_injective V hc (congrArg Subtype.val e)))
    have hcancel (x : V) (hx : c • x ∈ T) : x ∈ T := by
      obtain ⟨y, hy⟩ := hsurj ⟨c • x, hx⟩
      have he : y.val = x := smul_right_injective V hc (congrArg Subtype.val hy)
      exact he ▸ y.property
    have hadd (x y : V) (hx : x ∈ T) (hy : y ∈ T) : x + y ∈ T := by
      apply hcancel
      let a : Fin m → V := Pi.single i x + Pi.single j y
      have ha (k : Fin m) : a k ∈ T := by
        by_cases hk : k = i
        · simp [a, hk, hij, hx]
        · by_cases hkj : k = j
          · simp [a, hkj, hij.symm, hy]
          · simp [a, hk, hkj, hzero]
      simpa only [a, Pi.add_apply, Finset.sum_add_distrib, sum_single] using hweighted a ha
    have hnsmul (n : ℕ) (x : V) (hx : x ∈ T) : n • x ∈ T := by
      induction n with
      | zero => simpa using hzero
      | succ n ih => simpa only [succ_nsmul] using hadd _ _ ih hx
    have hsmul (r : ZMod p) (x : V) (hx : x ∈ T) : r • x ∈ T := by
      rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul]
      exact hnsmul r.val x hx
    let D : Submodule (ZMod p) V :=
      { carrier := T
        zero_mem' := hzero
        add_mem' := fun hx hy => hadd _ _ hx hy
        smul_mem' := hsmul }
    refine ⟨D, Set.ext fun x => ?_⟩
    change x ∈ U ↔ (x - b) + b ∈ U
    rw [sub_add_cancel]

private theorem term_eval_affine_ambient (w : (Fin m → V) → V) (hw : IsWNU w)
    (h : PreservesEqualDifferences w) (t : Term (oneOperationSignature m) (Fin n)) :
    ∃ c : Fin n → ZMod p, (∑ i, c i) = 1 ∧
      ∀ a, t.eval (oneOperationAlgebra w) a = ∑ i, c i • a i := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl hV =>
    have hn : Nonempty (Fin n) := by
      induction t with
      | var j => exact ⟨j⟩
      | app s children ih => exact ih ⟨0, hw.2.1.1⟩
    obtain ⟨j⟩ := hn
    exact ⟨Pi.single j 1, sum_single j 1, fun _ => Subsingleton.elim _ _⟩
  | inr hV =>
    obtain ⟨hm, hwform⟩ := wnu_eq_inv_smul_sum (p := p) w hw h
    let c : ZMod p := (m : ZMod p)⁻¹
    have hc : c * (m : ZMod p) = 1 := inv_mul_cancel₀ (hm hV)
    induction t with
    | var j =>
      refine ⟨Pi.single j 1, sum_single j 1, fun a => ?_⟩
      simp [Term.eval_var, Pi.single_apply, Finset.sum_ite_eq', ite_smul]
    | app s children ih =>
      choose d hd hchildren using ih
      refine ⟨fun j => ∑ i : Fin m, c * d i j, ?_, fun a => ?_⟩
      · have hslot (i : Fin m) : (∑ j, c * d i j) = c := by
          rw [← Finset.mul_sum, show (∑ j, d i j) = 1 from hd i, mul_one]
        calc
          _ = ∑ i : Fin m, ∑ j : Fin n, c * d i j := Finset.sum_comm
          _ = ∑ _ : Fin m, c := Finset.sum_congr rfl (fun i _ => hslot i)
          _ = 1 := by
            simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_comm (m : ZMod p) c] using hc
      · let b : Fin m → V := fun i => ∑ j, d i j • a j
        change w (fun i => (children i).eval (oneOperationAlgebra w) a) = _
        calc
          _ = w b := congrArg w (funext fun i : Fin m => hchildren i a)
          _ = c • ∑ i, b i := hwform b
          _ = _ := by
            simp only [b, Finset.sum_smul, mul_smul, Finset.smul_sum]
            exact Finset.sum_comm

/-- A term on a closed subset still evaluates there by affine coefficients summing to one. -/
theorem term_eval_affine (w : (Fin m → V) → V) (hw : IsWNU w)
    (h : PreservesEqualDifferences w) {U : Set V}
    (hU : IsSubuniverse (oneOperationAlgebra w) U)
    (t : Term (oneOperationSignature m) (Fin n)) :
    ∃ c : Fin n → ZMod p, (∑ i, c i) = 1 ∧
      ∀ a : Fin n → U, ((t.eval hU.algebra a : U) : V) = ∑ i, c i • (a i : V) := by
  obtain ⟨c, hsum, ht⟩ := term_eval_affine_ambient (p := p) w hw h t
  refine ⟨c, hsum, fun a => ?_⟩
  exact (hU.inclusion.map_eval a t).trans (ht fun i => a i)

include prime space in
/-- An absorbing term would have a nonzero coefficient in some slot. Varying that
slot with the other inputs fixed in the absorber takes every value in the carrier. -/
theorem no_proper_absorber [Finite V] (w : (Fin m → V) → V) (hw : IsWNU w)
    (h : PreservesEqualDifferences w) {U : Set V}
    (hU : IsSubuniverse (oneOperationAlgebra w) U) (C : Set U)
    (hC : Absorbs hU.algebra C) : C = Set.univ := by
  classical
  obtain ⟨_, ⟨x, hx⟩, n, t, _, ht⟩ := hC
  obtain ⟨c, hsum, heval⟩ := term_eval_affine (p := p) w hw h hU t
  have hex : ∃ i, c i ≠ 0 := by
    by_contra! hz
    simp [hz] at hsum
  obtain ⟨i, hi⟩ := hex
  let f (y : U) : U := t.eval hU.algebra (oneException i x y)
  have hfx (y : U) :
      (f y : V) = c i • (y : V) + ∑ j ∈ Finset.univ.erase i, c j • (x : V) := by
    change ((t.eval hU.algebra (oneException i x y) : U) : V) = _
    rw [heval, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [oneException, ite_true]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp [Finset.ne_of_mem_erase hj]
  have hsurj : Function.Surjective f :=
    Finite.surjective_of_injective (fun y z hyz =>
      Subtype.ext (smul_right_injective V hi (by
        have hh := congrArg Subtype.val hyz
        rw [hfx, hfx] at hh
        exact add_right_cancel hh)))
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨z, rfl⟩ := hsurj y
  exact ht i _ (fun j hj => by simpa [oneException, hj] using hx)

include prime space in
/-- Nonempty centers in the special WNU setting are ruled out by center absorption. -/
theorem no_proper_center [Finite V] (w : (Fin m → V) → V) (hw : IsSpecialWNU w)
    (h : PreservesEqualDifferences w) {U : Set V}
    (hU : IsSubuniverse (oneOperationAlgebra w) U) : HasNoProperCenter hU.algebra () := by
  intro C hC hne
  let v : (Fin m → U) → U := hU.algebra.op ()
  have hc : IsOneOperationCenter v C := hC
  exact no_proper_absorber (p := p) w hw.1 h hU C (hc.absorbs hne)

end TopicsUA.CSP.PrimeSpaceAbsorption
