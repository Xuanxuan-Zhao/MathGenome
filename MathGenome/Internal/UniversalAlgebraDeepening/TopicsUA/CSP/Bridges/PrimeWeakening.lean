import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.PrimeWeakening
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.WitnessAtCover
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances.Walks

namespace TopicsUA.CSP

open UniversalAlgebra

universe s u v

namespace Table

variable {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
variable (T : Table D) (i : T.scope)

/-- Rows meeting in a column are equal exactly when intersecting column fibers are equal. -/
theorem rectangularAt_iff_fibers :
    T.RectangularAt i ↔
      ∀ (c d : ∀ j : {j : T.scope // j ≠ i}, D j.val.val),
        (∃ a, c ∈ T.row i a ∧ d ∈ T.row i a) →
        {b | c ∈ T.row i b} = {b | d ∈ T.row i b} := by
  constructor
  · intro h c d
    rintro ⟨a, hc, hd⟩
    ext b
    change c ∈ T.row i b ↔ d ∈ T.row i b
    constructor
    · intro hb
      exact (Set.ext_iff.mp (h ⟨c, hc, hb⟩) d).mp hd
    · intro hb
      exact (Set.ext_iff.mp (h ⟨d, hd, hb⟩) c).mp hc
  · intro h a b
    rintro ⟨c, ha, hb⟩
    ext d
    constructor
    · intro hd
      exact (Set.ext_iff.mp (h c d ⟨a, ha, hd⟩) b).mp hb
    · intro hd
      exact (Set.ext_iff.mp (h c d ⟨b, hb, hd⟩) a).mp ha

open private sameColumn_compatible from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances.Walks

/-- Each nonempty fiber is a class of the row congruence, which needs only full projection
at the selected coordinate. -/
theorem exists_rowCongruence_of_full_projection
    (A : ∀ x, Algebra S (D x)) (hT : T.Compatible A)
    (hfull : T.unary i = Set.univ) (hi : T.RectangularAt i) :
    ∃ σ : Congruence (A i.val), (∀ a b, σ a b ↔ T.sameColumn i a b) ∧
      ∀ c a, c ∈ T.row i a → ∀ b, c ∈ T.row i b ↔ σ a b := by
  have hrefl (a : D i.val) : T.sameColumn i a a := by
    have ha : a ∈ T.unary i := hfull.symm ▸ Set.mem_univ a
    obtain ⟨r, hr, heq⟩ := ha
    have hrow : (fun j : {j : T.scope // j ≠ i} => r j.val) ∈ T.row i a :=
      ⟨r, hr, heq, fun _ => rfl⟩
    exact ⟨_, hrow, hrow⟩
  let σ : Congruence (A i.val) :=
    { r := T.sameColumn i
      iseqv :=
        ⟨hrefl, fun ⟨c, ha, hb⟩ => ⟨c, hb, ha⟩,
          fun hab ⟨c, hb, hd⟩ => ⟨c, (hi hab).symm ▸ hb, hd⟩⟩
      compatible := sameColumn_compatible T A hT i }
  refine ⟨σ, fun _ _ => Iff.rfl, ?_⟩
  intro c a ha b
  exact ⟨fun hb => ⟨c, ha, hb⟩, fun hab => (Set.ext_iff.mp (hi hab) c).mp ha⟩

end Table

namespace Bridges

/-- Extend a rectangular table by a prime coordinate. Its zero slice recovers the table
and its projection is a strict compatible weakening on the original scope. -/
theorem primeWeakening {V : Type v} {D : V → Type u} [∀ x, Finite (D x)] {m : ℕ}
    (T : Table D) (i : T.scope) (w : DomainOperations D m)
    (σ : Congruence (oneOperationAlgebra (w i.val)))
    (R : Set ((D i.val × D i.val) × (D i.val × D i.val)))
    (hm : 3 ≤ m) (hw : ∀ j : T.scope, IsSpecialWNU (w j.val))
    (hT : T.Compatible (domainAlgebras w)) (hfull : T.unary i = Set.univ)
    (hi : T.RectangularAt i) (hσ : ∀ a b, σ a b ↔ T.sameColumn i a b)
    (hirr : IsIrreducible σ) (hR : IsBridge σ σ R) (hdiag : HasFullDiagonal R) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (m - 1) ∧
      let F := oneOperationAlgebra (fun z : Fin m → ZMod p => ∑ k, z k)
      ∃ Q' : Set (ScopeTuple D T.scope × ZMod p),
        IsCompatibleRelation (Algebra.pi (fun j : T.scope => domainAlgebras w j.val)) F Q' ∧
        T.StrictWeakening (domainAlgebras w) (leftProjection Q') ∧
        ∀ r, (r, 0) ∈ Q' ↔ r ∈ T.rows := by
  classical
  obtain ⟨hcover, p, hp, hdiv, Z, hZ, hproj, hzero⟩ :=
    primeWitnessAtCover (w i.val) σ R hm (hw i) hirr hR hdiag
  have hstrict := hcover.2.2
  rw [← hproj] at hstrict
  let M := Algebra.pi (fun j : T.scope => domainAlgebras w j.val)
  let F := oneOperationAlgebra (fun z : Fin m → ZMod p => ∑ k, z k)
  let Q' : Set (ScopeTuple D T.scope × ZMod p) :=
    {rz | ∃ t ∈ T.rows, (∀ j : {j : T.scope // j ≠ i}, t j.val = rz.1 j.val) ∧
      ((rz.1 i, t i), rz.2) ∈ Z}
  have hQ' : IsCompatibleRelation M F Q' := by
    intro f rz hrz
    choose t ht hcol hpair using hrz
    refine ⟨M.op f t, hT f t ht, ?_,
      hZ f (fun k => (((rz k).1 i, t k i), (rz k).2)) hpair⟩
    intro j
    exact congrArg ((domainAlgebras w j.val.val).op f) (funext fun k => hcol k j)
  have hslice (r : ScopeTuple D T.scope) : (r, 0) ∈ Q' ↔ r ∈ T.rows := by
    constructor
    · rintro ⟨t, ht, hcol, hz⟩
      let c : ∀ j : {j : T.scope // j ≠ i}, D j.val.val := fun j => r j.val
      have hct : c ∈ T.row i (t i) := ⟨t, ht, rfl, hcol⟩
      have hrel := (hσ (r i) (t i)).mp ((hzero _ _ _ hz).mpr rfl)
      have hcr : c ∈ T.row i (r i) := (Set.ext_iff.mp (hi hrel) c).mpr hct
      obtain ⟨u, hu, hui, huc⟩ := hcr
      suffices hu_eq : u = r from hu_eq ▸ hu
      funext j
      by_cases hj : j = i
      · subst j
        exact hui
      · exact huc ⟨j, hj⟩
    · intro hr
      have hrefl := σ.toSetoid.refl' (r i)
      obtain ⟨z, hz⟩ := mem_leftProjection.mp (hstrict.le
        (show (r i, r i) ∈ congruenceGraph σ from hrefl))
      have hz0 := (hzero _ _ _ hz).mp hrefl
      exact ⟨r, hr, fun _ => rfl, hz0 ▸ hz⟩
  refine ⟨p, hp, hdiv, Q', hQ', ⟨?_, leftProjection_compatible hQ'⟩, hslice⟩
  apply Set.ssubset_iff_exists.mpr
  refine ⟨fun r hr => mem_leftProjection.mpr ⟨0, (hslice r).mpr hr⟩, ?_⟩
  obtain ⟨⟨a, b⟩, hab, hnσ⟩ := Set.exists_of_ssubset hstrict
  obtain ⟨z, hz⟩ := mem_leftProjection.mp hab
  have hb : b ∈ T.unary i := hfull.symm ▸ Set.mem_univ b
  obtain ⟨t, ht, hti⟩ := hb
  let r := Function.update t i a
  have hri : r i = a := Function.update_self i a t
  have hcol (j : {j : T.scope // j ≠ i}) : r j.val = t j.val :=
    Function.update_of_ne j.property a t
  refine ⟨r, mem_leftProjection.mpr ⟨z, t, ht, fun j => (hcol j).symm, ?_⟩, ?_⟩
  · simpa only [hri, hti] using hz
  · intro hr
    apply hnσ
    apply (hσ a b).mpr
    exact ⟨fun j => t j.val, ⟨r, hr, hri, hcol⟩, ⟨t, ht, hti, fun _ => rfl⟩⟩

end Bridges

end TopicsUA.CSP
