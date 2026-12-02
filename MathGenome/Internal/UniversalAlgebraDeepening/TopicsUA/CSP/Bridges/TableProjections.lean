import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.TableProjections
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.Composition
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.RowCover

namespace TopicsUA.CSP.Bridges

open UniversalAlgebra

universe s u v w

/-- Bridges compose through an irreducible congruence, with exact composition of diagonals. -/
theorem IsBridge.comp_with_diagonal
    {S : UniversalAlgebra.Signature.{s}} {A : Type u} {B : Type v} {C : Type w}
    {M : Algebra S A} {N : Algebra S B} {P : Algebra S C}
    {σ : Congruence M} {τ : Congruence N} {η : Congruence P}
    {R : Set ((A × A) × (B × B))} {Q : Set ((B × B) × (C × C))}
    (hR : IsBridge σ τ R) (hQ : IsBridge τ η Q) (hτ : IsIrreducible τ) :
    IsBridge σ η (SetRel.comp R Q) ∧
      diagonal (SetRel.comp R Q) = SetRel.comp (diagonal R) (diagonal Q) := by
  obtain ⟨U, hU⟩ := hτ.2
  exact ⟨hR.comp hQ hU, diagonal_comp hR hQ⟩

end TopicsUA.CSP.Bridges

namespace TopicsUA.CSP.Table

open UniversalAlgebra Bridges

universe s u v

variable {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
variable {T : Table D} {i j : T.scope}

open private column sameColumn_of_column_eq mem_rows_of_sameColumn
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.RowCover

private def projectionBridge (T : Table D) (i j : T.scope) :
    Set ((D i.val × D i.val) × (D j.val × D j.val)) :=
  {p | ∃ r ∈ T.rows, ∃ t ∈ T.rows,
    (∀ k, k ≠ i → k ≠ j → r k = t k) ∧
    r i = p.1.1 ∧ t i = p.1.2 ∧ r j = p.2.1 ∧ t j = p.2.2}

private theorem diagonal_projectionBridge :
    diagonal (projectionBridge T i j) = {ab | T.binary i j ab.1 ab.2} := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨r, hr, _, _, _, hai, _, hbj, _⟩
    exact ⟨r, hr, hai, hbj⟩
  · rintro ⟨r, hr, hai, hbj⟩
    exact ⟨r, hr, r, hr, fun _ _ _ => rfl, hai, hai, hbj, hbj⟩

private theorem projectionBridge_compatible (A : ∀ x, Algebra S (D x))
    (hT : T.Compatible A) :
    IsCompatibleRelation ((A i.val).prod (A i.val)) ((A j.val).prod (A j.val))
      (projectionBridge T i j) := by
  classical
  intro f a ha
  change ∀ l, ∃ r ∈ T.rows, ∃ t ∈ T.rows,
    (∀ k, k ≠ i → k ≠ j → r k = t k) ∧
    r i = (a l).1.1 ∧ t i = (a l).1.2 ∧ r j = (a l).2.1 ∧ t j = (a l).2.2 at ha
  choose r hr t ht heq hri hti hrj htj using ha
  refine ⟨_, hT f r hr, _, hT f t ht, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hki hkj
    exact congrArg ((A k.val).op f) (funext fun l => heq l k hki hkj)
  · exact congrArg ((A i.val).op f) (funext hri)
  · exact congrArg ((A i.val).op f) (funext hti)
  · exact congrArg ((A j.val).op f) (funext hrj)
  · exact congrArg ((A j.val).op f) (funext htj)

private theorem update_mem_rows [DecidableEq T.scope] (hi : T.RectangularAt i)
    {r : ScopeTuple D T.scope} (hr : r ∈ T.rows) {a : D i.val}
    (ha : T.sameColumn i a (r i)) : Function.update r i a ∈ T.rows := by
  apply mem_rows_of_sameColumn hi hr
  · funext k
    exact Function.update_of_ne k.property a r
  · simpa only [Function.update_self] using ha

-- Interchange the first coordinate and use the resulting common column at the second.
private theorem sameColumn_of_sameColumn (hi : T.RectangularAt i)
    {r t : ScopeTuple D T.scope} (hr : r ∈ T.rows) (ht : t ∈ T.rows)
    (he : ∀ k, k ≠ i → k ≠ j → r k = t k)
    (h : T.sameColumn i (r i) (t i)) (hij : i ≠ j) :
    T.sameColumn j (r j) (t j) := by
  classical
  obtain ⟨c, hc₁, hc₂⟩ := h
  have hr' : Function.update r i (t i) ∈ T.rows :=
    update_mem_rows hi hr ⟨c, hc₂, hc₁⟩
  have he' : column j (Function.update r i (t i)) = column j t := by
    funext k
    change Function.update r i (t i) k.val = t k.val
    by_cases hk : k.val = i
    · rw [hk, Function.update_self]
    · rw [Function.update_of_ne hk]
      exact he k.val hk k.property
  have hpair := sameColumn_of_column_eq hr' ht he'
  simpa only [Function.update_of_ne hij.symm] using hpair

private theorem replace_coordinates
    (hi : T.RectangularAt i) (hj : T.RectangularAt j) (hij : i ≠ j)
    {r : ScopeTuple D T.scope} (hr : r ∈ T.rows) {a : D i.val} {b : D j.val}
    (ha : T.sameColumn i a (r i)) (hb : T.sameColumn j b (r j)) :
    ∃ t ∈ T.rows, (∀ k, k ≠ i → k ≠ j → t k = r k) ∧ t i = a ∧ t j = b := by
  classical
  let p := Function.update r i a
  have hp : p ∈ T.rows := update_mem_rows hi hr ha
  have hpj : p j = r j := Function.update_of_ne hij.symm a r
  refine ⟨Function.update p j b, update_mem_rows hj hp (hpj.symm ▸ hb), ?_, ?_, ?_⟩
  · intro k hki hkj
    exact (Function.update_of_ne hkj b p).trans (Function.update_of_ne hki a r)
  · exact (Function.update_of_ne hij b p).trans (Function.update_self i a r)
  · exact Function.update_self j b p

private theorem projectionBridge_saturated (A : ∀ x, Algebra S (D x))
    (hT : T.Compatible A) (hs : T.Subdirect) (hi : T.RectangularAt i)
    (hj : T.RectangularAt j) (hij : i ≠ j) :
    IsBridgeSaturated (T.rowCongruence A i hT hs hi) (T.rowCongruence A j hT hs hj)
      (projectionBridge T i j) := by
  rintro a a₂ a' a₂' b b₂ b' b₂' ha ha₂ hb hb₂
    ⟨r, hr, t, ht, he, rfl, rfl, rfl, rfl⟩
  let σ := T.rowCongruence A i hT hs hi
  let τ := T.rowCongruence A j hT hs hj
  obtain ⟨r', hr', hre, hri, hrj⟩ :=
    replace_coordinates hi hj hij hr (σ.symm ha) (τ.symm hb)
  obtain ⟨t', ht', hte, hti, htj⟩ :=
    replace_coordinates hi hj hij ht (σ.symm ha₂) (τ.symm hb₂)
  exact ⟨r', hr', t', ht', fun k hki hkj =>
    (hre k hki hkj).trans ((he k hki hkj).trans (hte k hki hkj).symm),
    hri, hti, hrj, htj⟩

private theorem repair_coordinate (A : ∀ x, Algebra S (D x))
    (hT : T.Compatible A) (hd : ¬ T.Dummy i)
    {r : ScopeTuple D T.scope} (hr : r ∈ T.weakeningRows A) :
    ∃ t ∈ T.rows, ∀ k, k ≠ i → t k = r k := by
  classical
  let hsub : T.scope.erase i.val ⊆ T.scope := Finset.erase_subset _ _
  let Q := T.project (T.scope.erase i.val) hsub
  have hsubRows : T.rows ⊆ (Q.cylinder T.scope hsub).rows :=
    fun t ht => ⟨t, ht, rfl⟩
  have hstrict : T.rows ⊂ (Q.cylinder T.scope hsub).rows := by
    refine (Set.ssubset_iff_of_subset hsubRows).2 ?_
    exact Set.not_subset.1 (fun h => hd ⟨hsub, Set.Subset.antisymm h hsubRows⟩)
  have hQ := (T.strictWeakening_cylinder_iff A Q hsub (T.project_compatible A hT hsub)).2 hstrict
  obtain ⟨t, ht, he⟩ := hr _ hQ
  refine ⟨t, ht, fun k hk => ?_⟩
  have hk' : k.val ≠ i.val := fun e => hk (Subtype.ext e)
  exact congrFun he ⟨k.val, Finset.mem_erase.2 ⟨hk', k.property⟩⟩

private theorem projectionBridge_strict_witness (A : ∀ x, Algebra S (D x))
    (hc : T.Critical A) (hi : T.RectangularAt i) (hj : T.RectangularAt j)
    (hdi : ¬ T.Dummy i) (hdj : ¬ T.Dummy j) (hij : i ≠ j) :
    ∃ p q, (p, q) ∈ projectionBridge T i j ∧
      ¬ T.sameColumn i p.1 p.2 ∧ ¬ T.sameColumn j q.1 q.2 := by
  have hle : T.rows ⊆ T.weakeningRows A := fun _ hr _ hR => hR.1.1 hr
  obtain ⟨r, hr, hn⟩ := Set.not_subset.1 (fun h => hc.2.2 (Set.Subset.antisymm hle h))
  obtain ⟨u, hu, hue⟩ := repair_coordinate A hc.1 hdi hr
  obtain ⟨v, hv, hve⟩ := repair_coordinate A hc.1 hdj hr
  refine ⟨(u i, v i), (u j, v j), ⟨u, hu, v, hv, ?_, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · exact fun k hki hkj => (hue k hki).trans (hve k hkj).symm
  · intro h
    apply hn
    apply mem_rows_of_sameColumn hi hu
    · exact funext fun k => (hue k.val k.property).symm
    · rw [← hve i hij]
      obtain ⟨c, huc, hvc⟩ := h
      exact ⟨c, hvc, huc⟩
  · intro h
    apply hn
    apply mem_rows_of_sameColumn hj hv
    · exact funext fun k => (hve k.val k.property).symm
    · rw [← hue j hij.symm]
      exact h

/-- The binary projection at distinct coordinates is the diagonal of a bridge
between the canonical row congruences. -/
theorem exists_rowCongruence_bridge (T : Table D) (A : ∀ x, Algebra S (D x))
    {i j : T.scope}
    (hc : T.Critical A) (hs : T.Subdirect) (hi : T.RectangularAt i)
    (hj : T.RectangularAt j) (hdi : ¬ T.Dummy i) (hdj : ¬ T.Dummy j)
    (hij : i ≠ j) :
    ∃ R, IsBridge (T.rowCongruence A i hc.1 hs hi) (T.rowCongruence A j hc.1 hs hj) R ∧
      diagonal R = {ab | T.binary i j ab.1 ab.2} := by
  let σ := T.rowCongruence A i hc.1 hs hi
  let τ := T.rowCongruence A j hc.1 hs hj
  let R := projectionBridge T i j
  have hsat := projectionBridge_saturated A hc.1 hs hi hj hij
  obtain ⟨p, q, hpq, hp, hq⟩ := projectionBridge_strict_witness A hc hi hj hdi hdj hij
  have hσ : ProperCongruence σ := by
    intro h
    apply hp
    change p ∈ Spec.congruenceGraph σ
    rw [h]
    exact Set.mem_univ p
  have hτ : ProperCongruence τ := by
    intro h
    apply hq
    change q ∈ Spec.congruenceGraph τ
    rw [h]
    exact Set.mem_univ q
  refine ⟨R, ⟨hσ, hτ, projectionBridge_compatible A hc.1, hsat, ?_, ?_, ?_⟩,
    diagonal_projectionBridge⟩
  · refine Set.ssubset_iff_exists.2 ⟨?_, p, mem_leftProjection.2 ⟨q, hpq⟩, hp⟩
    rintro ⟨a, a'⟩ ha
    obtain ⟨r, hr, hra⟩ := T.subdirect_iff.mp hs i a
    subst a
    have hd : ((r i, r i), (r j, r j)) ∈ R :=
      ⟨r, hr, r, hr, fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
    exact mem_leftProjection.2 ⟨(r j, r j), hsat (σ.refl _) ha (τ.refl _) (τ.refl _) hd⟩
  · refine Set.ssubset_iff_exists.2 ⟨?_, q, mem_rightProjection.2 ⟨p, hpq⟩, hq⟩
    rintro ⟨b, b'⟩ hb
    obtain ⟨r, hr, hrb⟩ := T.subdirect_iff.mp hs j b
    subst b
    have hd : ((r i, r i), (r j, r j)) ∈ R :=
      ⟨r, hr, r, hr, fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
    exact mem_rightProjection.2 ⟨(r i, r i), hsat (σ.refl _) (σ.refl _) (τ.refl _) hb hd⟩
  · rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨r, hr, t, ht, he, rfl, rfl, rfl, rfl⟩
    exact ⟨fun h => sameColumn_of_sameColumn hi hr ht he h hij,
      fun h => sameColumn_of_sameColumn hj hr ht (fun k hkj hki => he k hki hkj) h hij.symm⟩

/-- The within-table bridge of BL02 for the designated special WNU operations. -/
theorem exists_projectionBridge [Finite V] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
    {n : ℕ} (f : DomainOperations D n) (T : Table D) (_ : SpecialWNUFamily f)
    (hc : T.Critical (domainAlgebras f)) (hs : T.Subdirect)
    (hrect : ∀ i : T.scope, T.RectangularAt i) (hdummy : ∀ i : T.scope, ¬ T.Dummy i)
    (i j : T.scope) (hij : i ≠ j) :
    ∃ (σ : Congruence (domainAlgebras f i.val)) (τ : Congruence (domainAlgebras f j.val))
      (R : Set ((D i.val × D i.val) × (D j.val × D j.val))),
      (∀ a b, σ a b ↔ T.sameColumn i a b) ∧
      (∀ a b, τ a b ↔ T.sameColumn j a b) ∧
      IsBridge σ τ R ∧ diagonal R = {ab | T.binary i j ab.1 ab.2} := by
  let A := domainAlgebras f
  let σ := T.rowCongruence A i hc.1 hs (hrect i)
  let τ := T.rowCongruence A j hc.1 hs (hrect j)
  obtain ⟨R, hR, hdiag⟩ :=
    T.exists_rowCongruence_bridge A hc hs (hrect i) (hrect j) (hdummy i) (hdummy j) hij
  exact ⟨σ, τ, R, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, hR, hdiag⟩

end TopicsUA.CSP.Table
