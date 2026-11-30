import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.QuasivarietyTheorem
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.QuotientFactorization
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.RelativeFreeKernel
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.DiagramUltraproduct
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.FiniteDiagram
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.Operators
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.QuasiIdentityPreservation

universe s w u v

namespace UniversalAlgebra

variable {S : Signature.{s}}

/-- Transport an ultraproduct along a bijection of indices, carrying the filter
and the factors along the same bijection. -/
private noncomputable def ultraproductReindexIso {I : Type u} {J : Type v}
    {C : I → Type w} (M : ∀ i, Algebra S (C i)) (U : Ultrafilter I) (e : I ≃ J) :
    AlgIso (Algebra.ultraproduct M U)
      (Algebra.ultraproduct (fun j => M (e.symm j)) (U.map e)) := by
  let N (j : J) := M (e.symm j)
  let V := U.map e
  let reindex := Equiv.piCongrLeft' C e
  let r : Hom (Algebra.pi M) (Algebra.pi N) := ⟨reindex, fun _ _ => rfl⟩
  let p := Algebra.ultraproductProjection M U
  let q := Algebra.ultraproductProjection N V
  have agree (x y : ∀ i, C i) : q (r x) = q (r y) ↔ p x = p y := by
    change Algebra.ultraproductProjection N (U.map e) (r x) =
      Algebra.ultraproductProjection N (U.map e) (r y) ↔
        Algebra.ultraproductProjection M U x = Algebra.ultraproductProjection M U y
    rw [Algebra.ultraproductProjection_eq_iff, Algebra.ultraproductProjection_eq_iff,
      Ultrafilter.mem_map]
    change {i | x (e.symm (e i)) = y (e.symm (e i))} ∈ U ↔ {i | x i = y i} ∈ U
    have h : {i | x (e.symm (e i)) = y (e.symm (e i))} = {i | x i = y i} :=
      Set.ext fun i => Iff.of_eq (congrArg (fun j => x j = y j) (e.symm_apply_apply i))
    rw [h]
  let f : Hom (Algebra.ultraproduct M U) (Algebra.ultraproduct N V) :=
    (Algebra.ultraproductCongruence M U).quotientLift (q.comp r) (fun x y h =>
      (agree x y).2 ((Algebra.ultraproductProjection_eq_iff M U x y).2 h))
  apply f.toAlgIso
  constructor
  · intro a b h
    obtain ⟨x, rfl⟩ := Algebra.ultraproductProjection_surjective M U a
    obtain ⟨y, rfl⟩ := Algebra.ultraproductProjection_surjective M U b
    exact (agree x y).1 h
  · intro b
    obtain ⟨y, rfl⟩ := Algebra.ultraproductProjection_surjective N V b
    obtain ⟨x, hx⟩ := reindex.surjective y
    exact ⟨p x, congrArg (fun t => q t) hx⟩

namespace SetAlgClass

open private satisfiesQuasiIdentity_of_injective from MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.QuasiIdentityPreservation

/-- All contextual quasi-identities valid in the original class. -/
def quasiIdentitiesValidIn (K : SetAlgClass.{s, w} S) : Set (QuasiIdentity S) :=
  {q | ∀ A, K A → A.algebra.SatisfiesQuasiIdentity q}

/-- The valid axioms of an internal signature admit a set representative. -/
theorem quasiIdentitiesValidIn_small [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S) :
    Small.{w} ↥(quasiIdentitiesValidIn K) := by
  let equation (n : ℕ) := Term S (Fin n) × Term S (Fin n)
  let termSmall (n : ℕ) : Small.{w} (Term S (Fin n)) :=
    Term.small_of_small_symbols_and_variables S (Fin n) inferInstance inferInstance
  let Code := Σ n : ℕ, Σ m : ℕ, (Fin m → equation n) × equation n
  let encode (q : QuasiIdentity S) : Code :=
    ⟨q.contextSize, q.premiseCount, q.premises, q.conclusion⟩
  let decode : Code → QuasiIdentity S := fun ⟨n, m, p, q⟩ => ⟨n, m, p, q⟩
  have leftInverse : Function.LeftInverse decode encode := fun _ => rfl
  let : Small.{w} (QuasiIdentity S) := small_of_injective leftInverse.injective
  infer_instance

/-- Closure under isomorphisms, nonempty subalgebras, set-indexed products and
set-indexed ultraproducts. -/
def IsQuasivarietyClosed (K : SetAlgClass.{s, w} S) : Prop :=
  K.ClosedUnderIsomorphisms ∧ K.ClosedUnderSubalgebras ∧ K.ClosedUnderProducts ∧
    (∀ (I : ZFSet.{w}) (B : ↥I → SetAlg.{s, w} S) (U : Ultrafilter ↥I)
      (A : SetAlg.{s, w} S), (∀ i, K (B i)) →
      AlgIso (Algebra.ultraproduct (fun i => (B i).algebra) U) A.algebra → K A)

private theorem models_closed (E : Set (QuasiIdentity S)) :
    IsQuasivarietyClosed (quasiIdentityModels E : SetAlgClass.{s, w} S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro A ⟨B, hB, ⟨e⟩⟩ q hq
    exact (e.satisfiesQuasiIdentity_iff q).mp (hB q hq)
  · rintro A ⟨B, hB, ⟨⟨f, hf⟩⟩⟩ q hq
    exact satisfiesQuasiIdentity_of_injective f hf (hB q hq)
  · rintro A ⟨I, B, hB, ⟨e⟩⟩ q hq
    let factors (i : I) : NonemptyAlg.{s, w} S :=
      ⟨⟨(B i).Carrier, (B i).algebra⟩, (B i).nonempty⟩
    exact (e.satisfiesQuasiIdentity_iff q).mp
      (NonemptyAlg.satisfiesQuasiIdentity_pi factors (fun i => hB i q hq))
  · intro I B U A hB e q hq
    let factors (i : ↥I) : NonemptyAlg.{s, w} S :=
      ⟨⟨(B i).Carrier, (B i).algebra⟩, (B i).nonempty⟩
    exact (e.satisfiesQuasiIdentity_iff q).mp
      (NonemptyAlg.satisfiesQuasiIdentity_ultraproduct factors U (fun i => hB i q hq))

/-- A class with the four closure properties is axiomatized by its valid
quasi-identities. The product of separating targets is empty for a singleton. -/
theorem models_quasiIdentitiesValidIn_eq [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S)
    (hK : IsQuasivarietyClosed K) : quasiIdentityModels (quasiIdentitiesValidIn K) = K := by
  classical
  obtain ⟨_, hSub, hProduct, hUltra⟩ := hK
  funext A
  apply propext
  constructor
  · intro hA
    let M : NonemptyAlg.{s, w} S := ⟨⟨A.Carrier, A.algebra⟩, A.nonempty⟩
    let Pairs := {p : A.Carrier × A.Carrier // p.1 ≠ p.2}
    have separates (i : Pairs) :
        ∃ B : SetAlg.{s, w} S, K B ∧
          ∃ f : Hom A.algebra B.algebra, f i.val.1 ≠ f i.val.2 := by
      obtain ⟨I, _, F, U, _, B, hF, _, _, ⟨iso⟩, f, hf⟩ :=
        exists_set_ultraproduct_hom_separating M K i.val.1 i.val.2 i.property
          (fun d => exists_finiteDiagram_witness K M (fun q hq => hA q hq)
            i.val.1 i.val.2 i.property (d.val : Set _) d.val.finite_toSet d.property)
      let e := SetAlgebraSpec.elementsEquiv I
      let reindex := ultraproductReindexIso (fun j => (F j).algebra) U e
      have hB : K B := by
        apply hUltra I (F ∘ e.symm) (U.map e) B (fun j => hF (e.symm j))
        exact (iso.toHom.comp reindex.symm.toHom).toAlgIso
          (iso.toEquiv.bijective.comp reindex.toEquiv.symm.bijective)
      exact ⟨B, hB, f, hf⟩
    choose B hB f hf using separates
    let product := Algebra.pi (fun i => (B i).algebra)
    have nonemptyProduct : Nonempty (∀ i, (B i).Carrier) :=
      ⟨fun i => Classical.choice (B i).nonempty⟩
    let C : SetAlg.{s, w} S := SetAlg.ofAlgebra product nonemptyProduct
    let iso : AlgIso product C.algebra := SetAlg.ofAlgebraIso product nonemptyProduct
    have hC : K C := hProduct (mem_P_of_small_family B hB iso)
    have injective : Function.Injective (Hom.piLift f) :=
      (Hom.piLift_injective_iff f).2 fun a b hab => ⟨⟨(a, b), hab⟩, hf _⟩
    exact hSub ⟨C, hC, ⟨iso.toHom.comp (Hom.piLift f), iso.toEquiv.injective.comp injective⟩⟩
  · intro hA q hq
    exact hq A hA

/-- A class of nonempty set-algebras over an internal finitary signature is a
quasivariety exactly when it has the four closure properties. -/
theorem isQuasivariety_iff_closed [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S) :
    IsQuasivariety K ↔ IsQuasivarietyClosed K := by
  constructor
  · rintro ⟨E, rfl⟩
    exact models_closed E
  · intro hK
    exact ⟨quasiIdentitiesValidIn K, (models_quasiIdentitiesValidIn_eq K hK).symm⟩

end SetAlgClass
end UniversalAlgebra
