import Mathlib.Algebra.BigOperators.Pi
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.FullBridgeAffineGroup
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.FullBridgePolynomialContext

/-! A full normalized self-bridge determines an additive group on its carrier. -/

namespace TopicsUA.CSP.Bridges

open Tame (IsPolynomial)

universe u

variable {A : Type u} {m : ℕ} {w : (Fin m → A) → A}
  {R : Set ((A × A) × (A × A))}

private theorem binaryPolynomial_mem (hR : IsFullBridgeRelation w R)
    {f : (Fin 2 → A) → A} (hf : IsPolynomial (oneOperationAlgebra w) f)
    {a b c d a' b' c' d' : A} (h : ((a, b), (c, d)) ∈ R)
    (h' : ((a', b'), (c', d')) ∈ R) :
    ((f ![a, a'], f ![b, b']), (f ![c, c'], f ![d, d'])) ∈ R := by
  apply fullBridge_polynomial_mem hR hf
  exact Fin.forall_fin_two.mpr ⟨h, h'⟩

/-- The two prescribed families of bridge tuples force the designated operation
to be a sum and the bridge to identify exactly the pairs with equal differences. -/
theorem fullBridge_affineGroup {A : Type u} [Finite A] [Nonempty A]
    {m : ℕ} {w : (Fin m → A) → A} {R : Set ((A × A) × (A × A))}
    (hm : 3 ≤ m) (hw : IsSpecialWNU w) (hR : IsFullBridgeRelation w R) :
    ∃ G : AddCommGroup A,
      letI : AddCommGroup A := G
      (∀ x : Fin m → A, w x = ∑ i, x i) ∧
        ∀ a b c d : A, ((a, b), (c, d)) ∈ R ↔ a - b = c - d := by
  classical
  obtain ⟨e⟩ := ‹Nonempty A›
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    simpa [i, j] using congrArg Fin.val h
  have update_exception (k : Fin m) (a b : A) :
      Function.update (fun _ => a) k b = oneException k a b := by
    funext l
    by_cases h : l = k <;> simp [oneException, h]
  -- A special unary section is idempotent and injective, hence is the identity.
  have section_identity (k : Fin m) (x : A) : w (oneException k e x) = x := by
    apply (fullBridge_section_bijective hm hw hR k (fun _ => e)).1
    simpa only [update_exception] using hw.2 k e x
  let f (x : Fin 2 → A) := w (Function.update (Function.update (fun _ => e) i (x 0)) j (x 1))
  obtain ⟨hf, htranslations⟩ := fullBridge_freeze_two hm hw hR i j hij (fun _ => e)
  change IsPolynomial (oneOperationAlgebra w) f at hf
  change ∀ a, Function.Bijective (fun b => f ![a, b]) ∧
    Function.Bijective (fun b => f ![b, a]) at htranslations
  let op (a b : A) := f ![a, b]
  have left_unit (x : A) : op e x = x := by
    have he : Function.update (fun _ : Fin m => e) i e = fun _ => e :=
      Function.update_eq_self_iff.mpr rfl
    change w (Function.update (Function.update (fun _ => e) i e) j x) = x
    rw [he, update_exception, section_identity]
  have right_unit (x : A) : op x e = x := by
    have he : Function.update (Function.update (fun _ : Fin m => e) i x) j e =
        Function.update (fun _ => e) i x :=
      Function.update_eq_self_iff.mpr (by simp [Ne.symm hij])
    change w (Function.update (Function.update (fun _ => e) i x) j e) = x
    rw [he, update_exception, section_identity]
  have op_mem {a b c d a' b' c' d' : A} (h : ((a, b), (c, d)) ∈ R)
      (h' : ((a', b'), (c', d')) ∈ R) :
      ((op a a', op b b'), (op c c', op d d')) ∈ R :=
    binaryPolynomial_mem hR hf h h'
  have diagonal_mem (a b : A) : ((a, a), (b, b)) ∈ R := by
    change (a, b) ∈ diagonal R
    rw [show diagonal R = Set.univ from hR.2.2.1]
    exact Set.mem_univ _
  have slice_mem (x y : A) : ((x, e), (op x y, y)) ∈ R := by
    simpa only [right_unit, left_unit] using op_mem (hR.2.1 x e) (diagonal_mem e y)
  -- Adding the same pair on both sides forces the first pair to be equal.
  have slice_eq {x z y : A} (h : ((x, e), (z, y)) ∈ R) : z = op y x := by
    have hs : ((x, x), (z, op y x)) ∈ R := by
      simpa only [right_unit, left_unit] using op_mem h (hR.2.1 e x)
    exact (hR.2.2.2 _ _ _ _ hs).mp rfl
  have comm (x y : A) : op x y = op y x := slice_eq (slice_mem x y)
  have assoc (x y z : A) : op (op x y) z = op x (op y z) := by
    have hs : ((x, e), (op (op x y) z, op y z)) ∈ R := by
      simpa only [left_unit, right_unit] using op_mem (slice_mem x y) (slice_mem e z)
    exact (slice_eq hs).trans (comm _ _)
  have inverse (a : A) : ∃ b, op b a = e := (htranslations a).2.2 e
  let neg (a : A) := Classical.choose (inverse a)
  let G : AddCommGroup A :=
    { add := op
      add_assoc := assoc
      zero := e
      zero_add := left_unit
      add_zero := right_unit
      neg := neg
      neg_add_cancel := fun a => Classical.choose_spec (inverse a)
      nsmul := @nsmulRec A ⟨e⟩ ⟨op⟩
      zsmul := @zsmulRec A ⟨e⟩ ⟨op⟩ ⟨neg⟩ (@nsmulRec A ⟨e⟩ ⟨op⟩)
      add_comm := comm }
  refine ⟨G, ?_⟩
  let : AddCommGroup A := G
  have op_eq (x y : A) : op x y = x + y := rfl
  have zero_eq : e = (0 : A) := rfl
  have add_mem {a b c d a' b' c' d' : A} (h : ((a, b), (c, d)) ∈ R)
      (h' : ((a', b'), (c', d')) ∈ R) :
      ((a + a', b + b'), (c + c', d + d')) ∈ R :=
    op_mem h h'
  have w_add (x y : Fin m → A) : w (x + y) = w x + w y := by
    have hs := fullBridge_polynomial_mem hR (IsPolynomial.op (oneOperationAlgebra w) ())
      x (fun _ => e) (x + y) y (fun k => slice_mem (x k) (y k))
    change ((w x, w (fun _ => e)), (w (x + y), w y)) ∈ R at hs
    rw [hw.1.2.1.2 e] at hs
    exact (slice_eq hs).trans ((comm _ _).trans (op_eq _ _))
  let F : (Fin m → A) →+ A :=
    { toFun := w
      map_zero' := hw.1.2.1.2 e
      map_add' := w_add }
  constructor
  · intro x
    have hsingle (k : Fin m) :
        w (Pi.single (M := fun _ : Fin m => A) k (x k)) = x k := by
      convert section_identity k (x k) using 2
      funext l
      by_cases h : l = k
      · subst l
        simp [oneException]
      · simp [oneException, h, zero_eq]
    calc
      w x = F (∑ k, Pi.single (M := fun _ : Fin m => A) k (x k)) := by
        rw [Finset.univ_sum_single]
        rfl
      _ = ∑ k, w (Pi.single (M := fun _ : Fin m => A) k (x k)) :=
        map_sum F _ _
      _ = ∑ k, x k := Finset.sum_congr rfl (fun k _ => hsingle k)
  · intro a b c d
    constructor
    · intro h
      have heq := (hR.2.2.2 _ _ _ _ (add_mem h (hR.2.1 b a))).mp (add_comm a b)
      exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm d a] using heq.symm)
    · intro h
      have hc : a + (d - b) = c := calc
        a + (d - b) = (a - b) + d := by simp only [sub_eq_add_neg]; ac_rfl
        _ = c := by rw [h, sub_add_cancel]
      have hs := add_mem (hR.2.1 a b) (diagonal_mem 0 (d - b))
      simpa only [add_zero, hc, add_comm b (d - b), sub_add_cancel] using hs

end TopicsUA.CSP.Bridges
