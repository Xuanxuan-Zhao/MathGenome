import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Absorption

/-! An absorber of a linked relation is linked on its coordinate projections. -/

namespace TopicsUA.CSP

open UniversalAlgebra

universe s u v

variable {S : Signature.{s}} {A : Type u} {B : Type v}
  {M : Algebra S A} {N : Algebra S B} {R : Set (A × B)}

/-- Regard a relation as a relation from its left projection to its right projection. -/
def relationOnProjections (R : Set (A × B)) :
    Set ((Prod.fst '' R : Set A) × (Prod.snd '' R : Set B)) :=
  {p | (p.1.val, p.2.val) ∈ R}

theorem isLinked_relationOnProjections_iff (R : Set (A × B)) (hR : IsSubdirect R) :
    IsLinked (relationOnProjections R) ↔ IsLinked R := by
  obtain ⟨hleft, hright⟩ := (isSubdirect_iff R).mp hR
  let left (a : A) : (Prod.fst '' R : Set A) :=
    ⟨a, by obtain ⟨b, hab⟩ := hleft a; exact ⟨(a, b), hab, rfl⟩⟩
  let right (b : B) : (Prod.snd '' R : Set B) :=
    ⟨b, by obtain ⟨a, hab⟩ := hright b; exact ⟨(a, b), hab, rfl⟩⟩
  let forget : bipartiteGraph (relationOnProjections R) →g bipartiteGraph R :=
    ⟨Sum.map Subtype.val Subtype.val, by
      intro a b hab
      cases a <;> cases b <;> exact hab⟩
  let restrict : bipartiteGraph R →g bipartiteGraph (relationOnProjections R) :=
    ⟨Sum.map left right, by
      intro a b hab
      cases a <;> cases b <;> exact hab⟩
  exact ⟨fun h => h.map forget (Sum.map_surjective.mpr
    ⟨fun a => ⟨left a, rfl⟩, fun b => ⟨right b, rfl⟩⟩),
    fun h => h.map restrict (Sum.map_surjective.mpr
      ⟨fun a => ⟨a.val, Subtype.ext rfl⟩, fun b => ⟨b.val, Subtype.ext rfl⟩⟩)⟩

private def projectLeft (z : R) : (Prod.fst '' R : Set A) :=
  ⟨z.val.1, ⟨z.val, z.property, rfl⟩⟩

private def projectRight (z : R) : (Prod.snd '' R : Set B) :=
  ⟨z.val.2, ⟨z.val, z.property, rfl⟩⟩

private theorem projectLeft_surjective :
    Function.Surjective (projectLeft (R := R)) := by
  rintro ⟨a, p, hp, rfl⟩
  exact ⟨⟨p, hp⟩, rfl⟩

private theorem projectRight_surjective :
    Function.Surjective (projectRight (R := R)) := by
  rintro ⟨b, p, hp, rfl⟩
  exact ⟨⟨p, hp⟩, rfl⟩

private def imageEdge {L : Set R} (z : L) : (Subtype.val '' L : Set (A × B)) :=
  ⟨z.val.val, ⟨z.val, z.property, rfl⟩⟩

private theorem imageEdge_surjective {L : Set R} :
    Function.Surjective (imageEdge (L := L)) := by
  rintro ⟨_, z, hz, rfl⟩
  exact ⟨⟨z, hz⟩, rfl⟩

private def evalWithUpdate (hR : IsCompatibleRelation M N R)
    {L : Set R} {n : Nat} (t : Term S (Fin n)) (ht : AbsorbsWith hR.algebra L t)
    (a : Fin n → L) (i : Fin n) (p : R) : L :=
  ⟨t.eval hR.algebra (Function.update (fun j => (a j).val) i p),
    ht.2 i _ fun j hj => by rw [Function.update_of_ne hj]; exact (a j).property⟩

-- Applying the term with one input moving sends each source edge to a target edge.
private theorem reachable_eval_update (hR : IsCompatibleRelation M N R)
    {L : Set R} {n : Nat} (t : Term S (Fin n)) (ht : AbsorbsWith hR.algebra L t)
    (hlink : IsLinked (relationOnProjections R)) (a : Fin n → L) (i : Fin n)
    (z w : R) :
    (bipartiteGraph (relationOnProjections (Subtype.val '' L : Set (A × B)))).Reachable
      (.inl (projectLeft (imageEdge (evalWithUpdate hR t ht a i z))))
      (.inl (projectLeft (imageEdge (evalWithUpdate hR t ht a i w)))) := by
  let eval := evalWithUpdate hR t ht a i
  classical
  let leftHom := (Hom.prodFst M N).comp hR.inclusion
  let rightHom := (Hom.prodSnd M N).comp hR.inclusion
  have leftEq (p q : R) (hpq : projectLeft p = projectLeft q) :
      projectLeft (imageEdge (eval p)) = projectLeft (imageEdge (eval q)) := by
    apply Subtype.ext
    change leftHom (t.eval hR.algebra _) = leftHom (t.eval hR.algebra _)
    rw [leftHom.map_eval, leftHom.map_eval, Function.comp_update, Function.comp_update]
    exact congrArg (fun b => t.eval M (Function.update (leftHom ∘ (fun j => (a j).val)) i b))
      (congrArg Subtype.val hpq)
  have rightEq (p q : R) (hpq : projectRight p = projectRight q) :
      projectRight (imageEdge (eval p)) = projectRight (imageEdge (eval q)) := by
    apply Subtype.ext
    change rightHom (t.eval hR.algebra _) = rightHom (t.eval hR.algebra _)
    rw [rightHom.map_eval, rightHom.map_eval, Function.comp_update, Function.comp_update]
    exact congrArg (fun b => t.eval N (Function.update (rightHom ∘ (fun j => (a j).val)) i b))
      (congrArg Subtype.val hpq)
  let liftLeft (x : (Prod.fst '' R : Set A)) := Classical.choose (projectLeft_surjective x)
  let liftRight (y : (Prod.snd '' R : Set B)) := Classical.choose (projectRight_surjective y)
  let leftMap (x : (Prod.fst '' R : Set A)) := projectLeft (imageEdge (eval (liftLeft x)))
  let rightMap (y : (Prod.snd '' R : Set B)) := projectRight (imageEdge (eval (liftRight y)))
  have mapLeft (p : R) : leftMap (projectLeft p) = projectLeft (imageEdge (eval p)) :=
    leftEq _ _ (Classical.choose_spec (projectLeft_surjective (projectLeft p)))
  have mapRight (p : R) : rightMap (projectRight p) = projectRight (imageEdge (eval p)) :=
    rightEq _ _ (Classical.choose_spec (projectRight_surjective (projectRight p)))
  have mapEdge (x : (Prod.fst '' R : Set A)) (y : (Prod.snd '' R : Set B))
      (hxy : (x.val, y.val) ∈ R) :
      (bipartiteGraph (relationOnProjections (Subtype.val '' L : Set (A × B)))).Adj
        (.inl (leftMap x)) (.inr (rightMap y)) := by
    let p : R := ⟨(x.val, y.val), hxy⟩
    have hx : projectLeft p = x := Subtype.ext rfl
    have hy : projectRight p = y := Subtype.ext rfl
    rw [← hx, ← hy, mapLeft, mapRight]
    exact (imageEdge (eval p)).property
  let f : bipartiteGraph (relationOnProjections R) →g
      bipartiteGraph (relationOnProjections (Subtype.val '' L : Set (A × B))) :=
    ⟨Sum.map leftMap rightMap, by
      intro x y hxy
      cases x with
      | inl x =>
        cases y with
        | inl y => exact False.elim hxy
        | inr y => exact mapEdge x y hxy
      | inr x =>
        cases y with
        | inl y => exact (mapEdge y x hxy).symm
        | inr y => exact False.elim hxy⟩
  have h := (hlink.preconnected (.inl (projectLeft z)) (.inl (projectLeft w))).map f
  change (bipartiteGraph (relationOnProjections (Subtype.val '' L : Set (A × B)))).Reachable
    (.inl (leftMap (projectLeft z))) (.inl (leftMap (projectLeft w))) at h
  simpa only [mapLeft, eval] using h

/-- A nonempty absorbing subalgebra of a linked compatible relation is linked on its
own coordinate projections. Idempotence identifies the endpoints of the concatenated walk. -/
theorem isLinked_absorber (hR : IsCompatibleRelation M N R) {L : Set R}
    (hM : IsIdempotentAlgebra M) (hN : IsIdempotentAlgebra N)
    (hlink : IsLinked (relationOnProjections R)) (hL : Absorbs hR.algebra L) :
    IsLinked (relationOnProjections (Subtype.val '' L : Set (A × B))) := by
  classical
  obtain ⟨hClosed, ⟨p, hp⟩, n, t, ht⟩ := hL
  let left (z : L) := projectLeft (imageEdge z)
  let right (z : L) := projectRight (imageEdge z)
  let G := bipartiteGraph (relationOnProjections (Subtype.val '' L : Set (A × B)))
  have hdiag (z : R) : t.eval hR.algebra (fun _ => z) = z := by
    have hIdem : IsIdempotentAlgebra hR.algebra := by
      intro σ
      refine ⟨(hM σ).1, fun w => Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact (hM σ).2 w.val.1
      · exact (hN σ).2 w.val.2
    exact hIdem.eval_diagonal t z
  have leftReach (z w : L) : G.Reachable (.inl (left z)) (.inl (left w)) := by
    let inputs (k : Nat) (j : Fin n) : L := if j.val < k then w else z
    let out (k : Nat) : L :=
      ⟨t.eval hR.algebra (fun j => (inputs k j).val),
        hClosed.eval_mem t _ fun j => (inputs k j).property⟩
    have hzero : out 0 = z := by
      apply Subtype.ext
      change t.eval hR.algebra (fun j => (inputs 0 j).val) = z.val
      simpa only [inputs, Nat.not_lt_zero, ite_false] using hdiag z.val
    have hlast : out n = w := by
      apply Subtype.ext
      change t.eval hR.algebra (fun j => (inputs n j).val) = w.val
      simpa only [inputs, Fin.is_lt, ite_true] using hdiag w.val
    have step (k : Nat) (hk : k < n) :
        G.Reachable (.inl (left (out k))) (.inl (left (out (k + 1)))) := by
      let i : Fin n := ⟨k, hk⟩
      have h := reachable_eval_update hR t ht hlink (inputs k) i z.val w.val
      have hz : Function.update (fun j => (inputs k j).val) i z.val =
          fun j => (inputs k j).val := by
        have hi : (inputs k i).val = z.val := by simp [inputs, i]
        rw [← hi, Function.update_eq_self]
      have hw : Function.update (fun j => (inputs k j).val) i w.val =
          fun j => (inputs (k + 1) j).val := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [inputs, i]
        · rw [Function.update_of_ne hj]
          have hne : j.val ≠ k := fun he => hj (Fin.ext he)
          have hc : j.val < k ↔ j.val < k + 1 := by omega
          simp only [inputs, hc]
      have hoz : evalWithUpdate hR t ht (inputs k) i z.val = out k :=
        Subtype.ext (congrArg (fun a => t.eval hR.algebra a) hz)
      have how : evalWithUpdate hR t ht (inputs k) i w.val = out (k + 1) :=
        Subtype.ext (congrArg (fun a => t.eval hR.algebra a) hw)
      simpa only [hoz, how] using h
    have walk (k : Nat) (hk : k ≤ n) :
        G.Reachable (.inl (left (out 0))) (.inl (left (out k))) := by
      induction k with
      | zero => exact SimpleGraph.Reachable.rfl
      | succ k ih => exact (ih (by omega)).trans (step k (by omega))
    simpa only [hzero, hlast] using walk n le_rfl
  have leftSurj : Function.Surjective left :=
    projectLeft_surjective.comp imageEdge_surjective
  have rightSurj : Function.Surjective right :=
    projectRight_surjective.comp imageEdge_surjective
  change G.Connected
  refine G.connected_iff_exists_forall_reachable.mpr ⟨.inl (left ⟨p, hp⟩), ?_⟩
  intro v
  cases v with
  | inl x =>
    obtain ⟨z, rfl⟩ := leftSurj x
    exact leftReach ⟨p, hp⟩ z
  | inr y =>
    obtain ⟨z, rfl⟩ := rightSurj y
    have edge : G.Adj (.inl (left z)) (.inr (right z)) := (imageEdge z).property
    exact (leftReach ⟨p, hp⟩ z).trans edge.reachable

end TopicsUA.CSP
