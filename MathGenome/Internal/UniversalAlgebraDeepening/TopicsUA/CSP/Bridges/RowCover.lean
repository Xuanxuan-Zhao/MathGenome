import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.RowCover
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances.Walks
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.Basic

namespace TopicsUA.CSP.Table

open UniversalAlgebra Bridges

universe s u v

variable {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
variable {T : Table D} {i : T.scope}

private def column (i : T.scope) (r : ScopeTuple D T.scope) :
    ∀ j : {j : T.scope // j ≠ i}, D j.val.val :=
  fun j => r j.val

private theorem sameColumn_of_column_eq {r w : ScopeTuple D T.scope}
    (hr : r ∈ T.rows) (hw : w ∈ T.rows) (he : column i r = column i w) :
    T.sameColumn i (r i) (w i) :=
  ⟨column i w, ⟨r, hr, rfl, congrFun he⟩, ⟨w, hw, rfl, fun _ => rfl⟩⟩

private theorem mem_rows_of_sameColumn (hi : T.RectangularAt i)
    {r w : ScopeTuple D T.scope} (hw : w ∈ T.rows) (he : column i r = column i w)
    (h : T.sameColumn i (r i) (w i)) : r ∈ T.rows := by
  have hc : column i w ∈ T.rowSpec i (w i) := ⟨w, hw, rfl, fun _ => rfl⟩
  rw [← hi h] at hc
  obtain ⟨t, ht, hti, htc⟩ := hc
  have htr : t = r := by
    funext j
    by_cases hj : j = i
    · subst j
      exact hti
    · exact (htc ⟨j, hj⟩).trans (congrFun he ⟨j, hj⟩).symm
  exact htr ▸ ht

private theorem rowCongruence_proper (A : ∀ x, Algebra S (D x))
    (hc : T.Compatible A) (hs : T.Subdirect) (hi : T.RectangularAt i)
    (hd : ¬ T.Dummy i) : ProperCongruence (T.rowCongruence A i hc hs hi) := by
  classical
  intro hfull
  apply hd
  let hsub : T.scope.erase i.val ⊆ T.scope := Finset.erase_subset _ _
  apply (T.supports_iff_of_subset hsub).2
  intro r
  constructor
  · rintro ⟨w, hw, he⟩
    apply mem_rows_of_sameColumn hi hw
    · funext j
      have hj : j.val.val ≠ i.val := fun eq => j.property (Subtype.ext eq)
      let k : T.scope.erase i.val := ⟨j.val.val, Finset.mem_erase.2 ⟨hj, j.val.property⟩⟩
      exact (congrFun he k).symm
    · change (r i, w i) ∈ Spec.congruenceGraph (T.rowCongruence A i hc hs hi)
      rw [hfull]
      exact Set.mem_univ _
  · exact fun hr => ⟨r, hr, rfl⟩

private def expandedRows (T : Table D) (i : T.scope) (U : Set (D i.val × D i.val)) :
    Set (ScopeTuple D T.scope) :=
  {r | ∃ w ∈ T.rows, column i r = column i w ∧ (r i, w i) ∈ U}

private theorem expandedRows_strictWeakening (A : ∀ x, Algebra S (D x))
    (hc : T.Compatible A) (hs : T.Subdirect) (hi : T.RectangularAt i)
    {U : Set (D i.val × D i.val)} (hU : U ∈ strictExtensions (T.rowCongruence A i hc hs hi)) :
    T.StrictWeakening A (expandedRows T i U) := by
  classical
  have hsub : T.rows ⊆ expandedRows T i U := fun r hr =>
    ⟨r, hr, rfl, hU.2.2.1 ((T.rowCongruence A i hc hs hi).refl (r i))⟩
  refine ⟨(Set.ssubset_iff_of_subset hsub).2 ?_, ?_⟩
  · obtain ⟨⟨a, b⟩, hab, hnot⟩ := Set.exists_of_ssubset hU.2.2
    obtain ⟨w, hw, hwb⟩ := T.subdirect_iff.mp hs i b
    let r := Function.update w i a
    have hri : r i = a := Function.update_self i a w
    have he : column i r = column i w := by
      funext j
      change Function.update w i a j.val = w j.val
      exact Function.update_of_ne j.property a w
    refine ⟨r, ⟨w, hw, he, by rw [hri, hwb]; exact hab⟩, fun hr => hnot ?_⟩
    rw [← hri, ← hwb]
    exact sameColumn_of_column_eq hr hw he
  · intro σ r hr
    change ∀ k, ∃ w ∈ T.rows, column i (r k) = column i w ∧ (r k i, w i) ∈ U at hr
    choose w hw he hp using hr
    refine ⟨_, hc σ w hw, ?_, hU.1 σ (fun k => (r k i, w k i)) hp⟩
    funext j
    exact congrArg ((A j.val.val).op σ) (funext fun k => congrFun (he k) j)

private theorem rowCongruence_irreducible (A : ∀ x, Algebra S (D x))
    (hc : T.Critical A) (hs : T.Subdirect) (hi : T.RectangularAt i)
    (hd : ¬ T.Dummy i) : IsIrreducible (T.rowCongruence A i hc.1 hs hi) := by
  let θ := T.rowCongruence A i hc.1 hs hi
  have hproper : ProperCongruence θ := rowCongruence_proper A hc.1 hs hi hd
  apply (isIrreducible_iff_sInter θ).2
  refine ⟨hproper, (Set.ssubset_iff_of_subset (Set.subset_sInter fun U hU => hU.2.2.1)).2 ?_⟩
  have hle : T.rows ⊆ T.weakeningRows A := fun _ hr _ hR => hR.1.1 hr
  obtain ⟨r, hr, hnot⟩ := Set.not_subset.1 (fun h => hc.2.2 (Set.Subset.antisymm hle h))
  have hfull : Set.univ ∈ strictExtensions θ := by
    refine ⟨fun _ _ _ => Set.mem_univ _, ?_, Set.ssubset_univ_iff.2 hproper⟩
    intro _ _ _ _ _ _ _
    exact Set.mem_univ _
  -- The full relation gives a fixed old row in the column of the new tuple.
  obtain ⟨w, hw, he, _⟩ := hr _ (expandedRows_strictWeakening A hc.1 hs hi hfull)
  refine ⟨(r i, w i), Set.mem_sInter.2 ?_, fun h => hnot (mem_rows_of_sameColumn hi hw he h)⟩
  intro U hU
  obtain ⟨t, ht, hrt, hpair⟩ := hr _ (expandedRows_strictWeakening A hc.1 hs hi hU)
  -- Saturation replaces the witness for this extension by the fixed old row.
  have htw : θ (t i) (w i) := sameColumn_of_column_eq ht hw (hrt.symm.trans he)
  exact hU.2.1 (θ.refl (r i)) htw hpair

/-- Each row congruence of a subdirect critical rectangular table with no dummy
coordinates is proper and has a least strict compatible saturated extension. -/
theorem rowCongruences_irreducible [Finite V] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
    {n : ℕ} (f : DomainOperations D n) (T : Table D) (_ : SpecialWNUFamily f)
    (hc : T.Critical (domainAlgebras f)) (hs : T.Subdirect)
    (hrect : ∀ i : T.scope, T.RectangularAt i) (hdummy : ∀ i : T.scope, ¬ T.Dummy i)
    (i : T.scope) :
    ∃ θ : Congruence (domainAlgebras f i.val),
      (∀ a b, θ a b ↔ T.sameColumn i a b) ∧ IsIrreducible θ :=
  ⟨T.rowCongruence (domainAlgebras f) i hc.1 hs (hrect i),
    T.rowCongruence_rel (domainAlgebras f) i hc.1 hs (hrect i),
    rowCongruence_irreducible (domainAlgebras f) hc hs (hrect i) (hdummy i)⟩

end TopicsUA.CSP.Table
