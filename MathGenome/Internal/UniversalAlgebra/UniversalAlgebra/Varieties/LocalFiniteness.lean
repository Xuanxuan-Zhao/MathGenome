import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.LocalFiniteness
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.GeneratedSubuniverseValues
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.GroupModuleSignatures
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Preservation
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.Operators
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Group.ULift
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma

universe s u v w i j b c

namespace UniversalAlgebra

/-- An algebra is finitely generated if some finite subset generates the entire carrier. -/
def Algebra.FinitelyGenerated {S : Signature.{s}} {A : Type u} (M : Algebra S A) : Prop :=
  ∃ U : Set A, U.Finite ∧ generatedSubuniverse M U = Set.univ

/-- A class is locally finite if each of its finitely generated members is finite. -/
def AlgClass.IsLocallyFinite {S : Signature.{s}} (K : AlgClass.{s, u} S) : Prop :=
  ∀ A ∈ K, A.val.algebra.FinitelyGenerated → Finite A.val.Carrier

/-- The group models in the signature of multiplication, inverse, and unit. -/
def groupClass : AlgClass.{s, u} groupSignature.{s} :=
  fun A => ∃ G : Group A.val.Carrier,
    A.val.algebra = @groupAlgebra.{s, u} A.val.Carrier G

/-- Local finiteness for classes of algebras on the original set carriers. -/
def SetAlgClass.IsLocallyFinite {S : Signature.{s}} (K : SetAlgClass.{s, w} S) : Prop :=
  ∀ A, K A → A.algebra.FinitelyGenerated → Finite A.Carrier

/-- The coded models whose operations are those of a group on their carrier. -/
def setGroupClass : SetAlgClass.{s, w} groupSignature.{s} :=
  fun A => ∃ G : Group A.Carrier,
    A.algebra = @groupAlgebra.{s, w} A.Carrier G

open private generatedSubuniverse_eq_eval_range from MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.GeneratedSubuniverseValues

private theorem finite_of_satisfiesIdentities {S : Signature.{s}} {I : Type i} [Finite I]
    {C : I → Type v} (K : ∀ k, Algebra S (C k)) (hK : ∀ k, Finite (C k))
    {A : Type u} (M : Algebra S A) (hgen : M.FinitelyGenerated)
    (hM : ∀ {X : Type u} (p q : Term S X),
      (∀ k, (K k).SatisfiesIdentity p q) → M.SatisfiesIdentity p q) : Finite A := by
  obtain ⟨U, hU, hgen⟩ := hgen
  have : Finite U := hU
  let J := Σ k : I, U → C k
  let record (t : Term S U) : ∀ k : J, C k.1 :=
    fun k => t.eval (K k.1) k.2
  let evaluate := Term.eval M (fun x : U => (x : A))
  have heval : Function.Surjective evaluate := by
    apply Set.range_eq_univ.mp
    rw [← generatedSubuniverse_eq_eval_range]
    exact hgen
  have agrees (p q : Term S U) (h : record p = record q) : evaluate p = evaluate q := by
    exact hM p q (fun k v => congrFun h ⟨k, v⟩) Subtype.val
  -- The range of record represents the evaluation-kernel quotient, even when J is empty.
  let toAlgebra (w : Set.range record) : A := evaluate (Classical.choose w.property)
  apply Finite.of_surjective toAlgebra
  intro a
  obtain ⟨t, ht⟩ := heval a
  let w : Set.range record := ⟨record t, ⟨t, rfl⟩⟩
  exact ⟨w, (agrees _ t (Classical.choose_spec w.property)).trans ht⟩

private theorem satisfiesIdentity_of_hsp {S : Signature.{s}} {X : Type u}
    {p q : Term S X} {J : Type j} {D : J → Type v} {A : Type u} {B : Type b} {C : Type c}
    {M : Algebra S A} {N : Algebra S B} {P : Algebra S C}
    (L : ∀ k, Algebra S (D k)) (productIso : AlgIso (Algebra.pi L) P)
    (e : Embedding N P) (f : Hom N M) (hf : Function.Surjective f)
    (hL : ∀ k, (L k).SatisfiesIdentity p q) : M.SatisfiesIdentity p q :=
  Algebra.satisfiesIdentity_of_surjective f hf <|
    Algebra.satisfiesIdentity_of_embedding e <|
      (Algebra.satisfiesIdentity_iff_of_iso productIso).mp (Algebra.satisfiesIdentity_pi L hL)

/-- The typed HSP of a finite family of finite algebras is locally finite. -/
theorem AlgClass.hsp_isLocallyFinite {S : Signature.{s}} {I : Type i} [Finite I]
    (K : I → NonemptyAlg.{s, u} S) (hK : ∀ k, Finite (K k).val.Carrier) :
    (AlgClass.HSP (Set.range K)).IsLocallyFinite := by
  rintro A ⟨B, ⟨C, ⟨J, L, hL, ⟨productIso⟩⟩, ⟨e⟩⟩, f, hf⟩ hgen
  apply finite_of_satisfiesIdentities (fun k => (K k).val.algebra) hK A.val.algebra hgen
  intro X p q h
  apply satisfiesIdentity_of_hsp (fun k => (L k).val.algebra) productIso e f hf
  intro k
  obtain ⟨l, hl⟩ := hL k
  rw [← hl]
  exact h l

/-- Every finitely generated member of the original coded HSP is finite. -/
theorem SetAlgClass.hsp_isLocallyFinite {S : Signature.{s}} [Small.{w} S.Symbol]
    {I : Type i} [Finite I] (K : I → SetAlg.{s, w} S) (hK : ∀ k, Finite (K k).Carrier) :
    (SetAlgClass.HSP (fun A => A ∈ Set.range K)).IsLocallyFinite := by
  rintro A ⟨B, ⟨C, ⟨J, L, hL, ⟨productIso⟩⟩, ⟨e⟩⟩, f, hf⟩ hgen
  apply finite_of_satisfiesIdentities (fun k => (K k).algebra) hK A.algebra hgen
  intro X p q h
  apply satisfiesIdentity_of_hsp (fun k => (L k).algebra) productIso e f hf
  intro k
  obtain ⟨l, hl⟩ := hL k
  rw [← hl]
  exact h l

private theorem groupAlgebra_singleton_generates {G : Type u} [Group G] (g : G)
    (hg : ∀ a : G, ∃ n : ℤ, g ^ n = a) :
    generatedSubuniverse (groupAlgebra.{s, u} G) {g} = Set.univ := by
  let U := generatedSubuniverse (groupAlgebra.{s, u} G) {g}
  have hU : IsSubuniverse (groupAlgebra.{s, u} G) U := generatedSubuniverse_isSubuniverse _ _
  let H : Subgroup G :=
    { carrier := U
      mul_mem' := fun {a b} ha hb =>
        hU ⟨.mul⟩ (Fin.cons a (Fin.cons b Fin.elim0))
          (fun j => Fin.cases ha (fun k => Fin.cases hb (fun l => l.elim0) k) j)
      one_mem' := hU ⟨.one⟩ Fin.elim0 (fun j => j.elim0)
      inv_mem' := fun {a} ha =>
        hU ⟨.inv⟩ (Fin.cons a Fin.elim0) (fun j => Fin.cases ha (fun k => k.elim0) j) }
  have hgH : g ∈ H := subset_generatedSubuniverse _ _ (Set.mem_singleton g)
  apply Set.eq_univ_of_forall
  intro a
  obtain ⟨n, rfl⟩ := hg a
  exact H.zpow_mem hgH n

private theorem intCyclicPowers (a : Multiplicative ℤ) :
    ∃ n : ℤ, Multiplicative.ofAdd (1 : ℤ) ^ n = a := by
  refine ⟨a.toAdd, Multiplicative.toAdd.injective ?_⟩
  rw [toAdd_zpow, toAdd_ofAdd, Int.zsmul_eq_mul, Int.mul_one]

/-- The infinite cyclic group is a finitely generated group with infinite carrier. -/
theorem groupClass_not_isLocallyFinite : ¬ (groupClass.{s, u}).IsLocallyFinite := by
  intro h
  let G := ULift.{u} (Multiplicative ℤ)
  let g : G := ULift.up (Multiplicative.ofAdd 1)
  let A : NonemptyAlg.{s, u} groupSignature.{s} :=
    ⟨⟨G, groupAlgebra G⟩, ⟨g⟩⟩
  have hgen : A.val.algebra.FinitelyGenerated := by
    refine ⟨{g}, Set.finite_singleton g, groupAlgebra_singleton_generates g ?_⟩
    intro a
    obtain ⟨n, hn⟩ := intCyclicPowers a.down
    exact ⟨n, ULift.ext hn⟩
  have : Finite G := h A ⟨inferInstance, rfl⟩ hgen
  have : Finite ℤ := Finite.of_injective
    (fun n => (ULift.up (Multiplicative.ofAdd n) : G))
    (fun _ _ hab => congrArg (fun a : G => a.down.toAdd) hab)
  exact not_finite ℤ

/-- In any set model the transported multiplicative integers give the cyclic counterexample. -/
theorem exists_setInfiniteCyclicGroup :
    ∃ (A : SetAlg.{s, w} groupSignature.{s})
      (e : AlgIso (groupAlgebra.{s, 0} (Multiplicative ℤ)) A.algebra),
      setGroupClass A ∧
        generatedSubuniverse A.algebra {e (Multiplicative.ofAdd (1 : ℤ))} = Set.univ ∧
        Infinite A.Carrier := by
  let M := groupAlgebra.{s, 0} (Multiplicative ℤ)
  let A : SetAlg.{s, w} groupSignature.{s} := SetAlg.ofAlgebra M inferInstance
  let e : AlgIso M A.algebra := SetAlg.ofAlgebraIso.{s, w, 0} M inferInstance
  let back := e.toEquiv.symm
  let group : Group A.Carrier := back.group
  have hgroup : A.algebra = groupAlgebra A.Carrier := by
    apply congrArg Algebra.mk
    funext σ t
    rcases σ with ⟨σ⟩
    cases σ <;> rfl
  refine ⟨A, e, ⟨group, hgroup⟩, ?_, ?_⟩
  · refine (congrArg (fun N => generatedSubuniverse N {e.toEquiv (Multiplicative.ofAdd 1)})
      hgroup).trans ?_
    apply groupAlgebra_singleton_generates
    intro a
    obtain ⟨n, hn⟩ := intCyclicPowers (back a)
    refine ⟨n, back.injective ?_⟩
    change back.mulEquiv (e (Multiplicative.ofAdd (1 : ℤ)) ^ n) = back a
    rw [map_zpow]
    exact ((congrArg (fun x : Multiplicative ℤ => x ^ n)
      (e.toEquiv.symm_apply_apply (Multiplicative.ofAdd (1 : ℤ)))).trans hn)
  · have : Infinite (Multiplicative ℤ) := Infinite.of_injective _ Multiplicative.ofAdd.injective
    exact Infinite.of_injective e e.toEquiv.injective

/-- The variety of coded groups is not locally finite. -/
theorem setGroupClass_not_isLocallyFinite : ¬ (setGroupClass.{s, w}).IsLocallyFinite := by
  intro h
  obtain ⟨A, e, hA, hgen, hInf⟩ := exists_setInfiniteCyclicGroup.{s, w}
  have : Finite A.Carrier :=
    h A hA ⟨_, Set.finite_singleton (e (Multiplicative.ofAdd (1 : ℤ))), hgen⟩
  exact not_finite A.Carrier

end UniversalAlgebra
