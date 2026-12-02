import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Affine.ExtraCoordinateLifting
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.ExtraCoordinateGraph

/-! Apply the extra-coordinate lemma to the lifts of an enlarged instance. -/

namespace TopicsUA.CSP.Affine

open UniversalAlgebra
open scoped BigOperators

universe u v

/-- The fiber of a missing zero is nonempty and closed under translating by
`(m - 1) * c` for each member `c`. A nonzero translation generates the whole
prime field, which would put zero in the fiber. -/
private theorem prime_dvd_arity_sub_one_of_missing_zero {m p : ℕ} [Fact (Nat.Prime p)]
    (P : PrimeLinearSpace m) (S : Set (P.Point × ZMod p))
    (hS : ∀ w : Fin m → P.Point × ZMod p, (∀ i, w i ∈ S) →
      (P.toPrimeSpace.sumInputs (fun i => (w i).1), ∑ i, (w i).2) ∈ S)
    {b : P.Point} {c : ZMod p} (hc : (b, c) ∈ S) (hzero : (b, 0) ∉ S) :
    p ∣ m - 1 := by
  classical
  have hm := P.validArity.1
  let i₀ : Fin m := ⟨0, by omega⟩
  have hidem : P.toPrimeSpace.sumInputs (fun _ : Fin m => b) = b :=
    P.isSpecialWNU.1.2.1.2 b
  let d : ZMod p := (m - 1 : ℕ) * c
  have hstep (z : ZMod p) (hz : (b, z) ∈ S) : (b, z + d) ∈ S := by
    let w : Fin m → P.Point × ZMod p := fun i => (b, if i = i₀ then z else c)
    have hw : ∀ i, w i ∈ S := by
      intro i
      by_cases hi : i = i₀
      · simpa [w, hi] using hz
      · simpa [w, hi] using hc
    have hsum : (∑ i, (w i).2) = z + d := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∀ i ∈ (Finset.univ : Finset (Fin m)).erase i₀, (w i).2 = c := by
        intro i hi
        simp [w, Finset.ne_of_mem_erase hi]
      rw [Finset.sum_congr rfl hrest]
      simp [w, d, Finset.card_erase_of_mem (Finset.mem_univ i₀), nsmul_eq_mul]
    have hfirst : P.toPrimeSpace.sumInputs (fun i => (w i).1) = b := hidem
    simpa only [hfirst, hsum] using hS w hw
  have hwalk (n : ℕ) : (b, c + (n : ZMod p) * d) ∈ S := by
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact hstep _ ih
  have hcz : c ≠ 0 := fun e => hzero (e ▸ hc)
  apply (ZMod.natCast_eq_zero_iff (m - 1) p).mp
  by_contra hne
  have hd : d ≠ 0 := mul_ne_zero hne hcz
  apply hzero
  simpa only [ZMod.natCast_zmod_val, div_mul_cancel₀ (-c) hd, add_neg_cancel] using
    hwalk (-c / d).val

namespace ParameterFamily

/-- Enlarging one constraint by a compatible extra field coordinate makes the
original lifting set the zero slice of a relation surjective onto the parameters. -/
theorem liftingSet_empty_or_codimension_one
    {m p : ℕ} [Fact (Nat.Prime p)] {V : Type v} {D : V → Type u}
    [∀ x, Finite (D x)] {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily A) (I : TableInstance D) (k : I.Index)
    (R : Set (ScopeTuple D (I.table k).scope × ZMod p))
    (_hlinked : I.Linked) (hI : I.Compatible A) (hdef : F.MinimallyDeficient I)
    (hR : AbsorptionSpec.compatible (Algebra.pi fun i : (I.table k).scope => A i.val)
      (OperationIdentitiesSpec.algebra fun a : Fin m → ZMod p => ∑ i, a i) R)
    (hstrict : (I.table k).rows ⊂ Prod.fst '' R)
    (hzero : ∀ r : ScopeTuple D (I.table k).scope, (r, 0) ∈ R ↔ r ∈ (I.table k).rows) :
    F.liftingSet I = ∅ ∨
      (IsAffineOfCodimension (F.liftingSet I) 1 ∧
        ∃ (q : F.space.primes) (_hq : q.val = p)
          (f : F.space.Block q →ₗ[F.space.Scalar q] F.space.Scalar q)
          (hf : f ≠ 0) (b : F.space.Scalar q),
          (Equation.linear q f hf b).points = F.liftingSet I) := by
  classical
  let S := F.liftingRelation I k R
  have hweak : (I.table k).StrictWeakening A (Prod.fst '' R) := by
    refine ⟨hstrict, ?_⟩
    intro σ rows hrows
    have hlifts (i : Fin m) : ∃ c : ZMod p, (rows i, c) ∈ R := by
      obtain ⟨⟨r, c⟩, hr, he⟩ := hrows i
      exact ⟨c, he ▸ hr⟩
    choose c hc using hlifts
    exact ⟨_, hR σ (fun i => (rows i, c i)) hc, rfl⟩
  have honto (b : F.space.Point) : ∃ c : ZMod p, (b, c) ∈ S := by
    have hb : b ∈ F.liftingSet (I.replaceByWeakenings A k) := by
      rw [hdef.2 k]
      exact Set.mem_univ b
    obtain ⟨a, ha, hφ⟩ := hb
    obtain ⟨hother, hall⟩ := (I.replaceByWeakenings_solutions_iff A k a).mp ha
    obtain ⟨⟨r, c⟩, hr, he⟩ := hall _ hweak
    exact ⟨c, a, hother, he ▸ hr, hφ⟩
  have hslice : {b | (b, (0 : ZMod p)) ∈ S} = F.liftingSet I := by
    ext b
    constructor
    · rintro ⟨a, hother, hk, hφ⟩
      refine ⟨a, ?_, hφ⟩
      intro j
      by_cases hj : j = k
      · subst j
        exact (hzero _).mp hk
      · exact hother j hj
    · rintro ⟨a, ha, hφ⟩
      exact ⟨a, fun j _ => ha j, (hzero _).mpr (ha k), hφ⟩
  have hclosed (w : Fin m → F.space.Point × ZMod p) (hw : ∀ i, w i ∈ S) :
      (F.space.toPrimeSpace.sumInputs (fun i => (w i).1), ∑ i, (w i).2) ∈ S := by
    choose a hother hk hφ using hw
    refine ⟨fun x => (A x).op () (fun i => a i x), ?_, ?_, ?_⟩
    · intro j hj
      exact hI j () (fun i t => a i t.val) (fun i => hother i j hj)
    · exact hR () (fun i => (fun t => a i t.val, (w i).2)) hk
    · intro x
      have he : (fun i => (F.quotients x).map (a i x)) =
          fun i => F.parametrization (w i).1 x := funext fun i => hφ i x
      calc
        _ = (F.quotients x).space.algebra.op () (fun i => (F.quotients x).map (a i x)) :=
          (F.quotients x).map.map_op () _
        _ = (F.quotients x).space.algebra.op () (fun i => F.parametrization (w i).1 x) :=
          congrArg (fun t : Fin m → (F.quotients x).space.Point =>
            (F.quotients x).space.algebra.op () t) he
        _ = _ := (congrFun (F.parametrization.map_op () (fun i => (w i).1)) x).symm
  have hm : ∃ b, b ∉ F.liftingSet I := by
    by_contra! hall
    exact hdef.1 (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨b, hb⟩ := hm
  have hmissing : (b, (0 : ZMod p)) ∉ S := by
    intro h
    have hmem : b ∈ {b | (b, (0 : ZMod p)) ∈ S} := h
    rw [hslice] at hmem
    exact hb hmem
  obtain ⟨c, hc⟩ := honto b
  have hp := prime_dvd_arity_sub_one_of_missing_zero F.space S hclosed hc hmissing
  simpa only [hslice] using
    zero_slice_empty_or_codimension_one F.space S hp ⟨(b, c), hc⟩ hclosed honto ⟨b, hmissing⟩

end ParameterFamily
end TopicsUA.CSP.Affine
