import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.TraceQuotient
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.MinimalTransport
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.Traces
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.CongruenceCorrespondence
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EvaluationNaturality
import Batteries.Tactic.OpenPrivate

/-! The polynomial algebra of a trace modulo the lower congruence of its prime pair. -/

universe s u

namespace TopicsUA.Tame

open UniversalAlgebra

section

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

/-- The ambient congruence restricted to the induced polynomial algebra on `N`. -/
def traceCongruence (α : Congruence M) (N : Set A) : Congruence (inducedAlgebra M N) :=
  TraceQuotientSpec.traceCongruenceValue α N

/-- The carrier of the trace algebra modulo the restricted congruence. -/
abbrev TraceQuotient (α : Congruence M) (N : Set A) : Type u :=
  Quotient (traceCongruence α N).toSetoid

/-- The induced polynomial algebra on `N` modulo the restriction of `α`. -/
def traceQuotientAlgebra (α : Congruence M) (N : Set A) :
    Algebra (inducedSignature M N) (TraceQuotient α N) :=
  (traceCongruence α N).quotientAlgebra

private theorem quotient_map_eval (θ : Congruence M) {n m : Nat}
    (t : Term S (Fin n ⊕ Fin m)) (params : Fin m → A) (x : Fin n → A) :
    θ.quotientMap (t.eval M (Sum.elim x params)) =
      t.eval θ.quotientAlgebra
        (Sum.elim (fun i => θ.quotientMap (x i)) (fun j => θ.quotientMap (params j))) := by
  rw [θ.quotientMap.map_eval]
  apply congrArg (fun assignment => t.eval θ.quotientAlgebra assignment)
  funext z
  cases z <;> rfl

private theorem quotient_polynomial_iff (θ : Congruence M) {n : Nat}
    (g : (Fin n → Quotient θ.toSetoid) → Quotient θ.toSetoid) :
    IsPolynomial θ.quotientAlgebra g ↔
      ∃ f : (Fin n → A) → A, IsPolynomial M f ∧
        ∀ x, θ.quotientMap (f x) = g (fun i => θ.quotientMap (x i)) := by
  constructor
  · rintro ⟨m, t, params, heval⟩
    choose reps hreps using fun j => θ.quotientMap_surjective (params j)
    refine ⟨fun x => t.eval M (Sum.elim x reps), ⟨m, t, reps, fun _ => rfl⟩, fun x => ?_⟩
    rw [heval, ← funext hreps]
    exact quotient_map_eval θ t reps x
  · rintro ⟨f, ⟨m, t, params, heval⟩, hcomm⟩
    refine ⟨m, t, fun j => θ.quotientMap (params j), fun y => ?_⟩
    choose x hx using fun i => θ.quotientMap_surjective (y i)
    rw [← funext hx, ← quotient_map_eval, ← heval, hcomm]

/-- A quotient operation is polynomial exactly when it is induced by a local polynomial. -/
theorem trace_quotient_polynomial_iff (α : Congruence M) (N : Set A) {n : Nat}
    (g : (Fin n → TraceQuotient α N) → TraceQuotient α N) :
    IsPolynomial (traceQuotientAlgebra α N) g ↔
      ∃ f : (Fin n → N) → N, IsLocalPolynomial M N f ∧
        ∀ x : Fin n → N,
          (traceCongruence α N).quotientMap (f x) =
            g (fun i => (traceCongruence α N).quotientMap (x i)) := by
  rw [traceQuotientAlgebra, quotient_polynomial_iff]
  exact exists_congr fun f => and_congr_left' (induced_polynomial_iff M N f)

variable {α β : Congruence M} {U N : Set A}

/-- The quotient has at least two elements because the trace meets two distinct classes. -/
theorem IsTrace.trace_quotient_nontrivial (hN : IsTrace α β U N) :
    Nontrivial (TraceQuotient α N) := by
  obtain ⟨a, ha, b, hb, _, hsep⟩ := hN.exists_pair
  let θ := traceCongruence α N
  refine ⟨⟨θ.quotientMap ⟨a, ha⟩, θ.quotientMap ⟨b, hb⟩, fun h => ?_⟩⟩
  exact hsep ((θ.quotientMap_eq_iff _ _).mp h)

private theorem mem_trace_iff (hN : IsTrace α β U N) (a : N) (b : A) :
    b ∈ N ↔ b ∈ U ∧ β a.val b :=
  Set.ext_iff.mp (hN.eq_class a.property) b

end

open private IsUnaryPolynomial.map_rel from
  MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.PrincipalChains
open private generated_with_pair_eq from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.MinimalRetractions
open private unary_polynomial_comp from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.UnaryChains

variable {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A]
  {M : Algebra S A} {α β : Congruence M} {U N : Set A}

/-- A nonconstant unary polynomial of the quotient permutes it. -/
theorem IsTrace.trace_quotient_unary_polynomial_bijective
    (h : IsPrimeInterval α β) (hU : IsMinimalSet α β U) (hN : IsTrace α β U N)
    (g : TraceQuotient α N → TraceQuotient α N)
    (hg : IsUnaryPolynomial (traceQuotientAlgebra α N) g)
    (hnc : ∃ x y, g x ≠ g y) : Function.Bijective g := by
  let θ := traceCongruence α N
  obtain ⟨F, ⟨p, hp, hpF⟩, hF⟩ :=
    (trace_quotient_polynomial_iff α N (fun x : Fin 1 → TraceQuotient α N => g (x 0))).mp
      ((isPolynomial_unary_iff _ g).mpr hg)
  let f (x : N) : N := F (fun _ => x)
  let p₁ (x : A) : A := p (fun _ => x)
  have hcomm (x : N) : θ.quotientMap (f x) = g (θ.quotientMap x) := hF (fun _ => x)
  have hf (x : N) : (f x).val = p₁ x.val := hpF (fun _ => x)
  have hp₁ : IsUnaryPolynomial M p₁ := by
    apply (isPolynomial_unary_iff M p₁).mp
    have heq (x : Fin 1 → A) : p₁ (x 0) = p x :=
      congrArg p (funext fun i => congrArg x (Subsingleton.elim 0 i))
    rw [funext heq]
    exact hp
  obtain ⟨x, y, hxy⟩ := hnc
  obtain ⟨a, rfl⟩ := θ.quotientMap_surjective x
  obtain ⟨b, rfl⟩ := θ.quotientMap_surjective y
  have ha := (mem_trace_iff hN a a.val).mp a.property
  have hb := (mem_trace_iff hN a b.val).mp b.property
  have hsep : ¬ α (p₁ a.val) (p₁ b.val) := by
    intro hab
    rw [← hf a, ← hf b] at hab
    exact hxy ((hcomm a).symm.trans (((θ.quotientMap_eq_iff _ _).mpr hab).trans (hcomm b)))
  obtain ⟨_, e, r, he⟩ := hU.exists_polynomial_inverse h hp₁ ha.1 hb.1 hb.2 hsep
  have hInto (z : N) : z.val ∈ U := ((mem_trace_iff hN a z.val).mp z.property).1
  have hInjective : Function.Injective f := by
    intro z w hzw
    apply Subtype.ext
    have heq : e ⟨z.val, hInto z⟩ = e ⟨w.val, hInto w⟩ := by
      apply Subtype.ext
      rw [he.2.2.1 ⟨z.val, hInto z⟩, he.2.2.1 ⟨w.val, hInto w⟩]
      exact (hf z).symm.trans ((congrArg Subtype.val hzw).trans (hf w))
    exact congrArg (fun w : U => w.val) (e.injective heq)
  have hSurjective : Function.Surjective g := by
    intro y
    obtain ⟨b, rfl⟩ := θ.quotientMap_surjective y
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp hInjective b
    exact ⟨θ.quotientMap a, (hcomm a).symm.trans (congrArg θ.quotientMap ha)⟩
  exact ⟨Finite.injective_iff_surjective.mpr hSurjective, hSurjective⟩

/-- A congruence on the induced trace algebra containing the lower restriction is
total as soon as it relates a pair outside the lower congruence. -/
private theorem trace_congruence_eq_top
    (h : IsPrimeInterval α β) (hU : IsMinimalSet α β U) (hN : IsTrace α β U N)
    (ξ : Congruence (inducedAlgebra M N)) (hα : traceCongruence α N ≤ ξ)
    {u v : N} (huv : ξ u v) (hnot : ¬ α u.val v.val) : ξ = ⊤ := by
  have huvβ := ((mem_trace_iff hN u v.val).mp v.property).2
  obtain ⟨e, he, heRange, _, heFix⟩ := hU.exists_idempotent_polynomial h
  have heMem (x : A) : e x ∈ U := heRange ▸ Set.mem_range_self x
  apply top_unique
  intro x y _
  let R (a b : A) := a = u.val ∧ b = v.val
  let edge (a b : A) := α a b ∨
    ∃ c d, R c d ∧ ∃ p : A → A, IsUnaryPolynomial M p ∧ a = p c ∧ b = p d
  have hyβ := ((mem_trace_iff hN x y.val).mp y.property).2
  have hgen : Congruence.generated M (fun a b => α a b ∨ R a b) x.val y.val := by
    rw [show Congruence.generated M (fun a b => α a b ∨ R a b) = β from
      generated_with_pair_eq h huvβ hnot]
    exact hyβ
  have hchain : Relation.ReflTransGen (Relation.SymmGen edge) x.val y.val :=
    (generated_union_iff_unary_polynomial_chain M R α x.val y.val).mp hgen
  let project (a : A) (ha : β x.val a) : N :=
    ⟨e a, (mem_trace_iff hN x (e a)).mpr
      ⟨heMem a, (heFix x.val ((mem_trace_iff hN x x.val).mp x.property).1) ▸
        IsUnaryPolynomial.map_rel he β ha⟩⟩
  have project_fix (z : N) (hz : β x.val z.val) : project z.val hz = z :=
    Subtype.ext (heFix z.val ((mem_trace_iff hN x z.val).mp z.property).1)
  have edge_beta (a b : A) (hab : edge a b) : β a b := by
    rcases hab with hab | ⟨c, d, ⟨rfl, rfl⟩, p, hp, rfl, rfl⟩
    · exact Congruence.le_iff.mp h.1.le hab
    · exact IsUnaryPolynomial.map_rel hp β huvβ
  have edge_project (a b : A) (hab : edge a b) (ha : β x.val a) (hb : β x.val b) :
      ξ (project a ha) (project b hb) := by
    rcases hab with hab | ⟨c, d, ⟨rfl, rfl⟩, p, hp, rfl, rfl⟩
    · exact Congruence.le_iff.mp hα (IsUnaryPolynomial.map_rel he α hab)
    · let f (z : N) : N :=
        project (p z.val) (β.toSetoid.trans' ha
          (IsUnaryPolynomial.map_rel hp β ((mem_trace_iff hN u z.val).mp z.property).2))
      have hf : IsUnaryPolynomial (inducedAlgebra M N) f := by
        apply (isPolynomial_unary_iff _ f).mp
        apply (induced_polynomial_iff M N _).mpr
        exact ⟨fun w => e (p (w 0)),
          (isPolynomial_unary_iff M _).mpr (unary_polynomial_comp he hp), fun _ => rfl⟩
      exact IsUnaryPolynomial.map_rel hf ξ huv
  have chain_project (z : A)
      (hz : Relation.ReflTransGen (Relation.SymmGen edge) x.val z) :
      ∀ hzβ : β x.val z, ξ x (project z hzβ) := by
    induction hz with
    | refl =>
      intro hxβ
      rw [project_fix x hxβ]
    | @tail a b _ hab ih =>
      intro hb
      have habβ : β a b :=
        hab.elim (edge_beta a b) (fun hba => β.toSetoid.symm' (edge_beta b a hba))
      have ha := β.toSetoid.trans' hb (β.toSetoid.symm' habβ)
      exact ξ.toSetoid.trans' (ih ha)
        (hab.elim (fun hab => edge_project a b hab ha hb)
          (fun hba => ξ.toSetoid.symm' (edge_project b a hba hb ha)))
  simpa only [project_fix y hyβ] using chain_project y.val hchain hyβ

/-- The trace quotient is simple: it is nontrivial and its congruences are
exactly equality and the total relation. -/
theorem IsTrace.trace_quotient_simple
    (h : IsPrimeInterval α β) (hU : IsMinimalSet α β U) (hN : IsTrace α β U N) :
    letI : Nontrivial (TraceQuotient α N) := hN.trace_quotient_nontrivial
    (traceQuotientAlgebra α N).IsSimple := by
  classical
  refine ⟨hN.trace_quotient_nontrivial, fun ψ => ?_⟩
  by_cases hψ : ψ = ⊥
  · exact Or.inl hψ
  right
  have hpair : ∃ x y, ψ x y ∧ x ≠ y := by
    by_contra! hpair
    apply hψ
    apply le_antisymm _ bot_le
    intro x y hxy
    exact (Congruence.bot_rel_iff x y).mpr (hpair x y hxy)
  let θ := traceCongruence α N
  let ξ := (θ.quotientOrderIso ψ).val
  obtain ⟨x, y, hxy, hne⟩ := hpair
  obtain ⟨u, rfl⟩ := θ.quotientMap_surjective x
  obtain ⟨v, rfl⟩ := θ.quotientMap_surjective y
  have hξ : ξ = ⊤ :=
    trace_congruence_eq_top h hU hN ξ (θ.quotientOrderIso ψ).property
      (show ξ u v from hxy) (fun hab => hne ((θ.quotientMap_eq_iff u v).mpr hab))
  apply top_unique
  intro x y _
  obtain ⟨a, rfl⟩ := θ.quotientMap_surjective x
  obtain ⟨b, rfl⟩ := θ.quotientMap_surjective y
  change ξ a b
  rw [hξ]
  exact Congruence.top_rel a b

end TopicsUA.Tame
