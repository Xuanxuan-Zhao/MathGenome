import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.Steps
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.LinkedFullNeighbors

/-! Simultaneous representatives modulo an ambient congruence (SA12). -/

namespace TopicsUA.CSP.Strong

open UniversalAlgebra

open private isSpecialWNU_pi from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.Projections

universe s u

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

private theorem quotientImage_pair_representatives
    {σ α : Congruence M} {B : Set A}
    (hB : B ×ˢ B ⊆ leastExtension σ) (hα : ¬ α ≤ σ)
    (q r : quotientImage σ B) :
    ∃ a b : A, σ.quotientMap a = q.val ∧ σ.quotientMap b = r.val ∧ α a b := by
  classical
  -- Pull the image of the α-relation back to the ambient carrier.
  let R : Set (A × A) := {p | ∃ a b : A,
    σ.quotientMap a = σ.quotientMap p.1 ∧ σ.quotientMap b = σ.quotientMap p.2 ∧ α a b}
  have hR : R ∈ Bridges.strictExtensions σ := by
    refine ⟨?_, ?_, lt_of_le_not_ge ?_ ?_⟩
    · intro f p hp
      choose a b ha hb hab using hp
      refine ⟨M.op f a, M.op f b, ?_, ?_, α.compatible f a b hab⟩
      · change σ.quotientMap (M.op f a) = σ.quotientMap (M.op f (fun i => (p i).1))
        rw [σ.quotientMap.map_op, σ.quotientMap.map_op, funext ha]
      · change σ.quotientMap (M.op f b) = σ.quotientMap (M.op f (fun i => (p i).2))
        rw [σ.quotientMap.map_op, σ.quotientMap.map_op, funext hb]
    · intro x x' y y' hx hy hxy
      obtain ⟨a, b, ha, hb, hab⟩ := hxy
      exact ⟨a, b, ha.trans ((σ.quotientMap_eq_iff x x').mpr hx),
        hb.trans ((σ.quotientMap_eq_iff y y').mpr hy), hab⟩
    · rintro ⟨a, b⟩ hab
      exact ⟨a, a, rfl, (σ.quotientMap_eq_iff a b).mpr hab, α.toSetoid.refl' a⟩
    · intro hle
      apply hα
      apply Congruence.le_iff.mpr
      intro a b hab
      exact @hle (a, b) ⟨a, b, rfl, rfl, hab⟩
  obtain ⟨x, hx, heqx⟩ := q.property
  obtain ⟨y, hy, heqy⟩ := r.property
  have hxy : (x, y) ∈ leastExtension σ := hB ⟨hx, hy⟩
  obtain ⟨a, b, ha, hb, hab⟩ := Set.mem_sInter.mp hxy R hR
  exact ⟨a, b, ha.trans heqx, hb.trans heqy, hab⟩

/-- If `σ` divides `B` and `α` is not contained in `σ`, every finite tuple
in the image of `B` admits representatives in a single ambient `α`-class. -/
theorem simultaneousRepresentatives [Finite A] {w : S.Symbol}
    {σ α : Congruence M} {B : Set A}
    (hdiv : Divides w σ B) (hα : ¬ α ≤ σ)
    {n : ℕ} (q : Fin n → quotientImage σ B) :
    ∃ c : A, ∃ a : Fin n → A, ∀ i, σ.quotientMap (a i) = (q i).val ∧ α c (a i) := by
  classical
  obtain ⟨hamb, _, hBsq, hB, hnt, hba, hc⟩ := hdiv
  let U := quotientImage σ B
  let N := quotientImageAlgebra σ hB
  let : Nontrivial U := hnt
  let q₀ : U := Classical.choice inferInstance
  have hN : IsStrongAmbient N w := hamb.quotientImage σ hB
  let P {k : ℕ} (p : Fin k → U) : Prop :=
    ∃ c : A, ∃ a : Fin k → A, ∀ i, σ.quotientMap (a i) = (p i).val ∧ α c (a i)
  have hall (k : ℕ) : ∀ p : Fin (k + 1) → U, P p := by
    induction k with
    | zero =>
      intro p
      obtain ⟨a, _, ha⟩ := (p 0).property
      exact ⟨a, fun _ => a, fun i => by
        rw [Fin.eq_zero i]
        exact ⟨ha, α.toSetoid.refl' a⟩⟩
    | succ k ih =>
      let L := Algebra.pi (fun _ : Fin (k + 1) => N)
      let R : Set ((Fin (k + 1) → U) × U) := {z | P (Fin.cons z.2 z.1)}
      have hR : IsCompatibleRelation L N R := by
        intro f z hz
        choose c a ha using hz
        refine ⟨M.op f c, fun i => M.op f (fun j => a j i), fun i => ⟨?_, ?_⟩⟩
        · rw [σ.quotientMap.map_op]
          refine (congrArg (σ.quotientAlgebra.op f) (funext fun j => (ha j i).1)).trans ?_
          refine Fin.cases ?_ (fun i' => ?_) i
          · simp only [Fin.cons_zero]
            rfl
          · simp only [Fin.cons_succ]
            rfl
        · exact α.compatible f c (fun j => a j i) (fun j => (ha j i).2)
      have hconst (v r : U) : ((fun _ => v), r) ∈ R := by
        obtain ⟨a, b, ha, hb, hab⟩ := quotientImage_pair_representatives hBsq hα v r
        refine ⟨a, Fin.cons b (fun _ => a), fun i => ?_⟩
        refine Fin.cases ?_ (fun i' => ?_) i
        · simpa only [Fin.cons_zero] using And.intro hb hab
        · simpa only [Fin.cons_succ] using And.intro ha (α.toSetoid.refl' a)
      have hleft (p : Fin (k + 1) → U) : ∃ r : U, (p, r) ∈ R := by
        obtain ⟨c, a, ha⟩ := ih p
        refine ⟨p 0, c, Fin.cons (a 0) a, fun i => ?_⟩
        refine Fin.cases ?_ (fun i' => ?_) i
        · simpa only [Fin.cons_zero] using ha 0
        · simpa only [Fin.cons_succ] using ha i'
      have hsub : IsSubdirect R :=
        (isSubdirect_iff R).mpr ⟨hleft, fun r => ⟨fun _ => q₀, hconst q₀ r⟩⟩
      -- The constant left tuple at q₀ is adjacent to every right vertex.
      have hlinked : IsLinked R := by
        change (bipartiteGraph R).Connected
        apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
        have hedge (p : Fin (k + 1) → U) (r : U) (hr : (p, r) ∈ R) :
            (bipartiteGraph R).Reachable (.inl p) (.inr r) :=
          SimpleGraph.Adj.reachable hr
        refine ⟨.inl (fun _ => q₀), fun v => ?_⟩
        cases v with
        | inr r => exact hedge _ r (hconst q₀ r)
        | inl p =>
          obtain ⟨r, hr⟩ := hleft p
          exact (hedge _ r (hconst q₀ r)).trans (hedge p r hr).symm
      have hfree := noProperBinaryAbsorber_and_noProperCenter_pi
        (fun _ : Fin (k + 1) => N) w (fun _ f => (hN.1 f).2) (fun _ => hN.2) (fun _ => ⟨hba, hc⟩)
      have hcols := linked_fullColumns
        (M := L) (N := N) (fun f p => funext fun i => (hN.1 f).2 (p i)) (fun f => (hN.1 f).2)
        (isSpecialWNU_pi (fun _ : Fin (k + 1) => N.op w) hN.2.1.1 (fun _ => hN.2))
        hN.2 hfree.1 hfree.2 hR hsub hlinked
      have heq := hc _ hcols.2.2 hcols.1
      intro p
      have hfull : p 0 ∈ {r : U | ∀ t, (t, r) ∈ R} := heq ▸ Set.mem_univ (p 0)
      have hp : P (Fin.cons (p 0) (Fin.tail p)) := hfull (Fin.tail p)
      rwa [Fin.cons_self_tail] at hp
  cases n with
  | zero =>
    obtain ⟨a, _, _⟩ := q₀.property
    exact ⟨a, Fin.elim0, fun i => Fin.elim0 i⟩
  | succ k => exact hall k q

end TopicsUA.CSP.Strong
