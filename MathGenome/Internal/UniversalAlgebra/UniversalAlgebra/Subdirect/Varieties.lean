import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.Representation
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.Operators
import Batteries.Tactic.OpenPrivate

universe s w

namespace UniversalAlgebra.SetAlgClass

variable {sig : Signature.{s}}

open private productIso from MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.QuotientCoordinates

/-- The subdirectly irreducible members of the original class.
Subdirect irreducibility includes nontriviality. -/
def subdirectlyIrreducible (V : SetAlgClass.{s, w} sig) : SetAlgClass.{s, w} sig :=
  fun A => V A ∧ @Algebra.IsSubdirectlyIrreducible sig A.Carrier A.nonempty A.algebra

private theorem isp_subset_of_isVariety {K W : SetAlgClass.{s, w} sig}
    (hW : W.IsVariety) (hKW : Set.Subset K W) : Set.Subset (I (S (P K))) W := by
  intro A hA
  obtain ⟨B, ⟨C, ⟨J, F, hF, eC⟩, f⟩, eA⟩ := hA
  have hC : W C := hW.2.2.2 ⟨J, F, fun j => hKW (hF j), eC⟩
  have hB : W B := hW.2.2.1 ⟨C, hC, f⟩
  exact hW.1 ⟨B, hB, eA⟩

/-- A variety is obtained from its subdirectly irreducible members by
taking products, nonempty subalgebras, and isomorphic copies. -/
theorem eq_isp_subdirectlyIrreducible (V : SetAlgClass.{s, w} sig) (hV : V.IsVariety) :
    V = I (S (P V.subdirectlyIrreducible)) := by
  apply Set.Subset.antisymm
  · intro A hA
    let : Nonempty A.Carrier := A.nonempty
    obtain ⟨J, θ, hθ, hEmbed, _, _, _⟩ := A.algebra.exists_subdirect_representation
    let hQ (j : J) : Nonempty (Quotient (θ j).toSetoid) := (θ j).quotient_nonempty A.nonempty
    let B (j : J) : SetAlg.{s, w} sig := SetAlg.ofAlgebra (θ j).quotientAlgebra (hQ j)
    let e (j : J) : AlgIso (θ j).quotientAlgebra (B j).algebra :=
      SetAlg.ofAlgebraIso (θ j).quotientAlgebra (hQ j)
    have hB (j : J) : V.subdirectlyIrreducible (B j) := by
      let : Nonempty (Quotient (θ j).toSetoid) := hQ j
      let : Nonempty (B j).Carrier := (B j).nonempty
      exact ⟨hV.2.1 ⟨A, hA, (e j).toHom.comp (θ j).quotientMap,
        (e j).toEquiv.surjective.comp (θ j).quotientMap_surjective⟩,
        ((e j).isSubdirectlyIrreducible_iff).mp (hθ j)⟩
    let M := Algebra.pi (fun j => (B j).algebra)
    let hM : Nonempty (∀ j, (B j).Carrier) := ⟨fun j => Classical.choice (B j).nonempty⟩
    let C : SetAlg.{s, w} sig := SetAlg.ofAlgebra M hM
    let d : AlgIso M C.algebra := SetAlg.ofAlgebraIso M hM
    have hC : P V.subdirectlyIrreducible C := mem_P_of_small_family B hB d
    let E := productIso e
    let f := d.toHom.comp (E.toHom.comp (Congruence.quotientProductMap θ))
    have hf : Function.Injective f :=
      d.toEquiv.injective.comp (E.toEquiv.injective.comp hEmbed.1)
    exact ⟨A, ⟨C, hC, ⟨⟨f, hf⟩⟩⟩, ⟨⟨Equiv.refl _, fun _ _ => rfl⟩⟩⟩
  · exact isp_subset_of_isVariety hV (fun _ hA => hA.1)

/-- The subdirectly irreducible members generate their variety. -/
theorem isLeast_variety_containing_subdirectlyIrreducible
    (V : SetAlgClass.{s, w} sig) (hV : V.IsVariety) :
    IsLeast {W : SetAlgClass.{s, w} sig |
      W.IsVariety ∧ Set.Subset V.subdirectlyIrreducible W} V := by
  refine ⟨⟨hV, fun _ hA => hA.1⟩, ?_⟩
  intro W hW
  exact (V.eq_isp_subdirectlyIrreducible hV).le.trans (isp_subset_of_isVariety hW.1 hW.2)

/-- Two varieties are equal if their subdirectly irreducible members agree. -/
theorem eq_of_same_subdirectlyIrreducible {V W : SetAlgClass.{s, w} sig}
    (hV : V.IsVariety) (hW : W.IsVariety)
    (h : V.subdirectlyIrreducible = W.subdirectlyIrreducible) : V = W := by
  rw [V.eq_isp_subdirectlyIrreducible hV, W.eq_isp_subdirectlyIrreducible hW, h]

/-- Having no subdirectly irreducible members characterizes the trivial variety. -/
theorem subdirectlyIrreducible_eq_empty_iff (V : SetAlgClass.{s, w} sig) (hV : V.IsVariety) :
    V.subdirectlyIrreducible = (∅ : Set (SetAlg.{s, w} sig)) ↔
      V = {A | Subsingleton A.Carrier} := by
  constructor
  · intro h
    apply Set.ext
    intro A
    change V A ↔ Subsingleton A.Carrier
    constructor
    · intro hA
      have hISP : I (S (P V.subdirectlyIrreducible)) A :=
        (V.eq_isp_subdirectlyIrreducible hV).le A hA
      obtain ⟨B, ⟨C, ⟨J, F, hF, ⟨eC⟩⟩, ⟨f⟩⟩, ⟨eA⟩⟩ := hISP
      let : IsEmpty J := ⟨fun j => by
        have hj := hF j
        rw [h] at hj
        exact hj⟩
      have hprod := (Algebra.pi_empty_carrier (fun j => (F j).Carrier)).2
      have hinj := eC.toEquiv.symm.injective.comp (f.property.comp eA.toEquiv.symm.injective)
      exact ⟨fun a b => hinj (hprod.elim _ _)⟩
    · intro hA
      let J := PEmpty.{w + 1}
      let F : J → SetAlg.{s, w} sig := fun j => isEmptyElim j
      let : Subsingleton A.Carrier := hA
      obtain ⟨hn, hs⟩ := Algebra.pi_empty_carrier (fun j => (F j).Carrier)
      let : Subsingleton (∀ j, (F j).Carrier) := hs
      let e : (∀ j, (F j).Carrier) ≃ A.Carrier :=
        equivOfSubsingletonOfSubsingleton (fun _ => Classical.choice A.nonempty)
          (fun _ => Classical.choice hn)
      exact hV.2.2.2 ⟨J, F, fun j => isEmptyElim j,
        ⟨⟨e, fun _ _ => Subsingleton.elim _ _⟩⟩⟩
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro A hA
    have hMem : V A := hA.1
    rw [h] at hMem
    have hSingleton : Subsingleton A.Carrier := hMem
    obtain ⟨a, b, hab⟩ := hA.2.1.exists_pair_ne
    exact hab (hSingleton.elim a b)

end UniversalAlgebra.SetAlgClass
