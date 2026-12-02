import Mathlib.Data.Nat.Find
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Centers

/-! A minimum-arity relation witnessing failure of polynomial completeness. -/

namespace TopicsUA.CSP

open UniversalAlgebra Tame

universe s u v

/-- An operation preserves a relation when coordinatewise application stays in the relation. -/
def preservesRelation {A : Type u} {ι : Type v} {k : Nat}
    (f : (Fin k → A) → A) (R : Set (ι → A)) : Prop :=
  ∀ rows : Fin k → ι → A, (∀ j, rows j ∈ R) →
    (fun i => f (fun j => rows j i)) ∈ R

/-- Restrict the tuples of a relation to the coordinates selected by an embedding. -/
def coordinateProjection {A : Type u} {r n : Nat}
    (e : Fin r ↪ Fin n) (R : Set (Fin n → A)) : Set (Fin r → A) :=
  (fun x => x ∘ e) '' R

variable {S : Signature.{s}} {A : Type u} {k n : Nat}

/-- Tables of `k`-ary polynomials on the inputs selected by `e`. -/
private def polynomialTables (M : Algebra S A) (e : Fin n ↪ (Fin k → A)) :
    Set (Fin n → A) :=
  Set.range (fun f : {f : (Fin k → A) → A // IsPolynomial M f} => f.val ∘ e)

private theorem preserves_polynomialTables {M : Algebra S A} {e : Fin n ↪ (Fin k → A)}
    {l : Nat} {f : (Fin l → A) → A} (hf : IsPolynomial M f) :
    preservesRelation f (polynomialTables M e) := by
  intro rows hrows
  choose g hg using fun j => Set.mem_range.mp (hrows j)
  refine ⟨⟨fun x => f (fun j => (g j).val x), IsPolynomial.comp hf (fun j => (g j).property)⟩, ?_⟩
  funext i
  exact congrArg f (funext fun j => congrFun (hg j) i)

private theorem coordinateProjection_polynomialTables (M : Algebra S A)
    {r : Nat} (d : Fin r ↪ Fin n) (e : Fin n ↪ (Fin k → A)) :
    coordinateProjection d (polynomialTables M e) = polynomialTables M (d.trans e) :=
  (Set.range_comp (fun x : Fin n → A => x ∘ d)
    (fun f : {f : (Fin k → A) → A // IsPolynomial M f} => f.val ∘ e)).symm

/-- A finite idempotent one-operation algebra that is not polynomially complete admits
a proper polynomial-invariant relation with all proper projections full and with an
operation that fails to preserve it. -/
theorem existsPolynomialObstruction [Finite A] {m : Nat} (w : (Fin m → A) → A)
    (_hm : 3 ≤ m) (_hw : IsIdempotentOperation w)
    (hpc : ¬ IsPolynomiallyComplete (oneOperationAlgebra w)) :
    ∃ (n : Nat) (R : Set (Fin n → A)),
      2 ≤ n ∧ R.Nonempty ∧ R ≠ Set.univ ∧ preservesRelation w R ∧
      (∀ (k : Nat), 0 < k → ∀ f : (Fin k → A) → A,
        IsPolynomial (oneOperationAlgebra w) f → preservesRelation f R) ∧
      (∀ a : A, (fun _ => a) ∈ R) ∧
      (∀ (r : Nat), r < n → ∀ e : Fin r ↪ Fin n, coordinateProjection e R = Set.univ) ∧
      (∃ (k : Nat) (f : (Fin k → A) → A), 0 < k ∧ ¬ preservesRelation f R) := by
  classical
  let M := oneOperationAlgebra w
  have hmissing : ∃ (k : Nat) (f : (Fin k → A) → A), 0 < k ∧ ¬ IsPolynomial M f := by
    by_contra hnone
    apply hpc
    intro k hk f
    exact Classical.byContradiction fun hf => hnone ⟨k, f, hk, hf⟩
  obtain ⟨k, missing, hk, hmissing⟩ := hmissing
  let properArity (n : Nat) :=
    ∃ e : Fin n ↪ (Fin k → A), polynomialTables M e ≠ Set.univ
  have hex : ∃ n, properArity n := by
    obtain ⟨N, ⟨enumerate⟩⟩ := Finite.exists_equiv_fin (Fin k → A)
    let e := enumerate.symm.toEmbedding
    refine ⟨N, e, ?_⟩
    intro hfull
    have hmem : missing ∘ e ∈ polynomialTables M e := by
      rw [hfull]
      exact Set.mem_univ _
    obtain ⟨g, hg⟩ := hmem
    have heq : g.val = missing := by
      funext x
      simpa [e] using congrFun hg (enumerate x)
    exact hmissing (heq ▸ g.property)
  let n := Nat.find hex
  have hn : properArity n := Nat.find_spec hex
  obtain ⟨e, hproper⟩ := hn
  let R := polynomialTables M e
  let projections (i : Fin k) (j : Fin n) : A := e j i
  have hprojections (i : Fin k) : projections i ∈ R :=
    ⟨⟨fun x => x i, IsPolynomial.proj M i⟩, rfl⟩
  have hne : R.Nonempty := ⟨projections ⟨0, hk⟩, hprojections ⟨0, hk⟩⟩
  have hconst (a : A) : (fun _ => a) ∈ R :=
    ⟨⟨fun _ => a, IsPolynomial.const M a⟩, rfl⟩
  have hn₂ : 2 ≤ n := by
    by_contra hlt
    have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    apply hproper
    apply Set.eq_univ_of_forall
    intro y
    by_cases hi : Nonempty (Fin n)
    · obtain ⟨i⟩ := hi
      have hy : (fun _ => y i) = y := funext fun j => congrArg y (Subsingleton.elim i j)
      exact hy ▸ hconst (y i)
    · obtain ⟨t, ht⟩ := hne
      have ht' : t = y := funext fun i => (hi ⟨i⟩).elim
      exact ht' ▸ ht
  refine ⟨n, R, hn₂, hne, hproper, ?_, ?_, hconst, ?_, ?_⟩
  · exact preserves_polynomialTables (IsPolynomial.op M ())
  · exact fun _ _ _ hf => preserves_polynomialTables hf
  · intro r hr d
    change coordinateProjection d (polynomialTables M e) = Set.univ
    rw [coordinateProjection_polynomialTables]
    by_contra hproper'
    exact Nat.find_min hex hr ⟨d.trans e, hproper'⟩
  · have htuple : ∃ y, y ∉ R := by
      by_contra! hall
      exact hproper (Set.eq_univ_of_forall hall)
    obtain ⟨y, hy⟩ := htuple
    -- The embedded inputs are distinct, so the missing tuple extends to an operation.
    let f := Function.extend e y missing
    refine ⟨k, f, hk, fun hf => hy ?_⟩
    have htable : (fun j => f (fun i => projections i j)) = y :=
      funext fun j => e.injective.extend_apply y missing j
    exact htable ▸ hf projections hprojections

end TopicsUA.CSP
