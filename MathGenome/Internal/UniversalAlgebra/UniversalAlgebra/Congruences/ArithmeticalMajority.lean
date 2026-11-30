import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.ArithmeticalMajority
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.Permutability
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.RelativeFreeInClass

universe s w

namespace UniversalAlgebra.SetAlgClass

/-- Distributivity and permutability on the free algebra on three generators
provide a single term satisfying all three majority identities in the variety. -/
theorem IsArithmetical.hasMajorityTerm {S : Signature.{s}} [Small.{w} S.Symbol]
    (K : SetAlgClass.{s, w} S) (hK : K.IsVariety) (hArith : K.IsArithmetical) :
    K.HasMajorityTerm := by
  let _ : Small.{w} (Term S (Fin 3)) :=
    Term.small_of_small_symbols_and_variables S (Fin 3) inferInstance inferInstance
  have hX : Nonempty (Term S (Fin 3)) := ⟨Term.var 0⟩
  let F := SetRelativeFree.bundled K (Fin 3) hX
  have hF : K F := (SetRelativeFree.free_in_class K hX hK.1 hK.2.2.1 hK.2.2.2).1
  let e := SetRelativeFree.bundledIso K (Fin 3) hX
  have permutable := e.congruencePermutable_iff.mpr (hArith.1 F hF)
  have distributive := e.congruenceDistributive_iff.mpr (hArith.2 F hF)

  let g (i : Fin 3) : SetRelativeFree K (Fin 3) := SetRelativeFree.generator K i
  let θ (i j : Fin 3) : Congruence (SetRelativeFree.algebra K (Fin 3)) :=
    Congruence.generated (SetRelativeFree.algebra K (Fin 3)) (fun a b => a = g i ∧ b = g j)
  have edge (i j : Fin 3) : θ i j (g i) (g j) :=
    Congruence.rel_le_generated _ _ ⟨rfl, rfl⟩
  let α := θ 0 2
  let β := θ 0 1
  let γ := θ 1 2
  have hjoin : (β ⊔ γ) (g 0) (g 2) := by
    apply (Congruence.sup_rel_iff β γ _ _).2
    exact .tail (.single (Or.inl (edge 0 1))) (Or.inr (edge 1 2))
  have hmeetJoin : ((α ⊓ β) ⊔ (α ⊓ γ)) (g 0) (g 2) := by
    rw [← distributive α β γ]
    exact (Congruence.inf_rel_iff α (β ⊔ γ) _ _).2 ⟨edge 0 2, hjoin⟩
  have hcomp := (Congruence.permutes_iff_comp_eq_sup (α ⊓ β) (α ⊓ γ)).mp
    (permutable (α ⊓ β) (α ⊓ γ))
  obtain ⟨m, hleft, hright⟩ := (congrFun₂ hcomp (g 0) (g 2)).mpr hmeetJoin
  obtain ⟨t, rfl⟩ := SetRelativeFree.quotientMap_surjective K (Fin 3) m
  have hleft := (Congruence.inf_rel_iff α β _ _).mp hleft
  have hright := (Congruence.inf_rel_iff α γ _ _).mp hright

  refine ⟨t, ?_⟩
  intro A hA
  -- An assignment identifying two names kills the congruence they generate.
  have evaluate (v : Fin 3 → A.Carrier) (i j k : Fin 3) (hij : v i = v j)
      (hkt : θ i j (g k) (SetRelativeFree.quotientMap K (Fin 3) t)) :
      t.eval A.algebra v = v k := by
    let f := SetRelativeFree.extension K A hA v
    have hg (l : Fin 3) : f (g l) = v l :=
      SetRelativeFree.extension_generator K A hA v l
    have hle : θ i j ≤ f.ker := (Congruence.generated_le_iff _ _ _).2 (by
      rintro _ _ ⟨rfl, rfl⟩
      exact (Hom.ker_iff f _ _).2 ((hg i).trans (hij.trans (hg j).symm)))
    have himage := (Hom.ker_iff f _ _).1 (Congruence.le_iff.mp hle hkt)
    have hterm : f (SetRelativeFree.quotientMap K (Fin 3) t) = t.eval A.algebra v :=
      DFunLike.congr_fun (SetRelativeFree.extension_comp_quotientMap K A hA v) t
    exact hterm.symm.trans (himage.symm.trans (hg k))
  exact ⟨fun a b => evaluate ![a, a, b] 0 1 0 rfl hleft.2,
    fun a b => evaluate ![a, b, a] 0 2 0 rfl hleft.1,
    fun a b => evaluate ![b, a, a] 1 2 2 rfl (γ.toSetoid.symm' hright.2)⟩

end UniversalAlgebra.SetAlgClass
