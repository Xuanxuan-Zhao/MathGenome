import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.VarietyTypes
import Batteries.Tactic.OpenPrivate

/-! A Taylor term excludes unary type on every prime interval of a finite member. -/

universe s u w

namespace TopicsUA.Tame

open UniversalAlgebra
open private IsUnaryPolynomial.map_rel from
  MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.PrincipalChains

private theorem exists_trace_taylor_polynomial
    {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {M : Algebra S A}
    {α β : Congruence M} {U N : Set A} {n : Nat} {t : Term S (Fin n)}
    (ht : IsTaylorTerm M t) (h : IsPrimeInterval α β)
    (hU : IsMinimalSet α β U) (hN : IsTrace α β U N) :
    ∃ g : (Fin n → TraceQuotient α N) → TraceQuotient α N,
      IsPolynomial (traceQuotientAlgebra α N) g ∧ IsTaylorOperation g := by
  have hTaylor := (isTaylorTerm_iff_eval M t).mp ht
  have hDiag (b : A) : t.eval M (fun _ => b) = b := hTaylor.1.2 b
  obtain ⟨e, he, hRange, _, hFix⟩ := hU.exists_idempotent_polynomial h
  obtain ⟨a, ha, hClass⟩ := hN.1
  have hMem (z : A) : z ∈ N ↔ z ∈ U ∧ β a z := Set.ext_iff.mp hClass z
  let p (x : Fin n → A) := e (t.eval M x)
  have hInto (x : Fin n → N) : p (fun i => (x i).val) ∈ N := by
    have hRelated : β (t.eval M (fun _ => a)) (t.eval M (fun i => (x i).val)) :=
      β.eval_rel t _ _ (fun i => ((hMem _).mp (x i).property).2)
    rw [hDiag a] at hRelated
    have heRelated := IsUnaryPolynomial.map_rel he β hRelated
    rw [hFix a ha] at heRelated
    exact (hMem _).mpr ⟨hRange ▸ Set.mem_range_self _, heRelated⟩
  let f (x : Fin n → N) : N := ⟨p (fun i => (x i).val), hInto x⟩
  have hTerm : IsPolynomial M (fun x => t.eval M x) := by
    refine ⟨0, t.rename Sum.inl, Fin.elim0, fun x => ?_⟩
    rw [Term.eval_rename]
    rfl
  have hPoly : IsPolynomial M p :=
    ((isPolynomial_unary_iff M e).mpr he).comp (g := fun _ x => t.eval M x)
      (fun _ => hTerm)
  -- The restriction is a basic operation of the induced algebra and hence descends.
  let σ : (inducedSignature M N).Symbol := ⟨n, ⟨f, p, hPoly, fun _ => rfl⟩⟩
  let θ := traceCongruence α N
  let g : (Fin n → TraceQuotient α N) → TraceQuotient α N :=
    (traceQuotientAlgebra α N).op σ
  have hComm (x : Fin n → N) :
      θ.quotientMap (f x) = g (fun i => θ.quotientMap (x i)) :=
    θ.quotientMap.map_op σ x
  refine ⟨g, IsPolynomial.op _ σ, ⟨hTaylor.1.1, ?_⟩, ?_⟩
  · intro q
    obtain ⟨x, rfl⟩ := θ.quotientMap_surjective q
    rw [← hComm (fun _ => x)]
    apply congrArg θ.quotientMap
    apply Subtype.ext
    change e (t.eval M (fun _ => x.val)) = x.val
    rw [hDiag x.val, hFix x.val ((hMem _).mp x.property).1]
  · intro i
    obtain ⟨left, right, hne, hIdentity⟩ := hTaylor.2 i
    refine ⟨left, right, hne, fun assignment => ?_⟩
    choose x hx using fun b => θ.quotientMap_surjective (assignment b)
    rw [← funext hx]
    change g (fun j => θ.quotientMap (x (left j))) =
      g (fun j => θ.quotientMap (x (right j)))
    rw [← hComm (fun j => x (left j)), ← hComm (fun j => x (right j))]
    apply congrArg θ.quotientMap
    apply Subtype.ext
    exact congrArg e (hIdentity (fun b => (x b).val))

private theorem not_hasPolynomialType1_of_taylorPolynomial
    {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    {n : Nat} {g : (Fin n → A) → A} (hg : IsPolynomial M g)
    (ht : IsTaylorOperation g) : ¬ HasPolynomialType1 M := by
  intro h
  obtain ⟨_, hNontrivial, G, hClone⟩ := (hasPolynomialType1_iff M).mp h
  obtain ⟨x, y, hxy⟩ := hNontrivial.exists_pair_ne
  rcases (hClone n g).mp hg with ⟨c, hc⟩ | ⟨i, π, _, hπ⟩
  · apply hxy
    calc
      x = g (fun _ => x) := (ht.1.2 x).symm
      _ = c := hc _
      _ = g (fun _ => y) := (hc _).symm
      _ = y := ht.1.2 y
  · have hFix (a : A) : π a = a := (hπ (fun _ => a)).symm.trans (ht.1.2 a)
    have hProj (v : Fin n → A) : g v = v i := (hπ v).trans (hFix (v i))
    obtain ⟨left, right, hne, hIdentity⟩ := ht.2 i
    let assignment (b : Bool) := if b = left i then x else y
    have hEq := hIdentity assignment
    rw [hProj, hProj] at hEq
    exact hxy (by simpa [assignment, Function.comp_apply, hne.symm] using hEq)

/-- A locally finite variety with a Taylor term omits type 1. -/
theorem omitsTypeOne_of_hasTaylorTerm {S : Signature.{s}} (V : SetAlgClass.{s, w} S)
    (_hV : V.IsVariety) (_hFinite : V.IsLocallyFinite) (ht : HasTaylorTerm V) :
    OmitsTypeOne V := by
  intro hOne
  obtain ⟨B, hB, hFinite, α, β, h, hType⟩ := (mem_varietyTypeSet_iff V 0).mp hOne
  let _ : Finite B.Carrier := hFinite
  let _ : Nonempty B.Carrier := B.nonempty
  obtain ⟨U, N, hU, hN, hType⟩ := hType
  obtain ⟨_, t, ht⟩ := ht
  obtain ⟨_, hg, hTaylor⟩ := exists_trace_taylor_polynomial (ht.isTaylorTerm hB) h hU hN
  exact not_hasPolynomialType1_of_taylorPolynomial hg hTaylor hType

end TopicsUA.Tame
