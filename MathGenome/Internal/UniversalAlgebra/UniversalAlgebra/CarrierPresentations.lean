import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Presentations
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.RelativeFreeInClass

universe u

namespace UniversalAlgebra.Presentation

/-- An algebra in the class is presented on its entire carrier by the kernel of
evaluation at the identity assignment. -/
theorem on_carrier {S : Signature.{u}} (K : AlgClass.{u, u} S)
    (hIso : K.ClosedUnderIsomorphisms) (hSub : K.ClosedUnderSubalgebras)
    (hProd : K.ClosedUnderProducts) (hImage : K.ClosedUnderHomomorphicImages)
    (A : NonemptyAlg.{u, u} S) (hA : A ∈ K) :
    let h := RelativeFree.extension K A hA (id : A.val.Carrier → A.val.Carrier)
    let θ := h.ker
    let q := θ.quotientMap
    let Q : NonemptyAlg.{u, u} S :=
      ⟨⟨Quotient θ.toSetoid, θ.quotientAlgebra⟩,
        (A.property.map (RelativeFree.generator K)).map q⟩
    Q ∈ K ∧ ∃ e : AlgIso Q.val.algebra A.val.algebra,
      (∀ t, e (q t) = h t) ∧ (∀ a, e (q (RelativeFree.generator K a)) = a) := by
  have hTerm : Nonempty (Term S A.val.Carrier) := A.property.map Term.var
  let F := RelativeFree.bundled K A.val.Carrier hTerm
  obtain ⟨hF, free⟩ := RelativeFree.free_in_class K hTerm hIso hSub hProd
  let h := RelativeFree.extension K A hA (id : A.val.Carrier → A.val.Carrier)
  have generates :
      generatedSubuniverse A.val.algebra (Set.range (id : A.val.Carrier → A.val.Carrier)) =
        Set.univ :=
    Set.eq_univ_of_forall fun a => subset_generatedSubuniverse _ _ ⟨a, rfl⟩
  have hEq : h = free.extension hA id :=
    (Classical.choose_spec (free A hA id)).2 h (RelativeFree.extension_generator K A hA id)
  have hSurj : Function.Surjective h := by
    rw [hEq]
    exact extension_surjective (F := F) free hA id generates
  refine ⟨hImage ?_, ⟨h.quotientKerIsoOfSurjective hSurj,
    h.quotientKerIsoOfSurjective_apply hSurj, ?_⟩⟩
  · exact ⟨F, hF, h.ker.quotientMap, h.ker.quotientMap_surjective⟩
  · intro a
    exact (h.quotientKerIsoOfSurjective_apply hSurj (RelativeFree.generator K a)).trans
      (RelativeFree.extension_generator K A hA id a)

end UniversalAlgebra.Presentation

universe s w

namespace UniversalAlgebra.SetPresentation

/-- The kernel of the identity assignment on the entire carrier gives a
presentation in the original class. -/
theorem on_carrier {S : Signature.{s}} [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S)
    (hK : K.IsVariety) (A : SetAlg.{s, w} S) (hA : K A) :
    let h := SetRelativeFree.extension K A hA (id : A.Carrier → A.Carrier)
    let θ := h.ker
    let q := θ.quotientMap
    ∃ (Q : SetAlg.{s, w} S) (eQ : AlgIso θ.quotientAlgebra Q.algebra),
      K Q ∧ ∃ e : AlgIso Q.algebra A.algebra,
        (∀ t, e (eQ (q t)) = h t) ∧
          (∀ a, e (eQ (q (SetRelativeFree.generator K a))) = a) := by
  obtain ⟨hIso, hImage, hSub, hProd⟩ := hK
  letI : Small.{w} (Term S A.Carrier) :=
    Term.small_of_small_symbols_and_variables S A.Carrier inferInstance inferInstance
  have hTerm : Nonempty (Term S A.Carrier) := A.nonempty.map Term.var
  let F := SetRelativeFree.bundled K A.Carrier hTerm
  let eF := SetRelativeFree.bundledIso K A.Carrier hTerm
  have hF : K F := (SetRelativeFree.free_in_class K hTerm hIso hSub hProd).1
  let h := SetRelativeFree.extension K A hA (id : A.Carrier → A.Carrier)
  have hOnGenerators (a : A.Carrier) : h (SetRelativeFree.generator K a) = a :=
    SetRelativeFree.extension_generator K A hA id a
  have hSurj : Function.Surjective h := fun a => ⟨SetRelativeFree.generator K a, hOnGenerators a⟩
  letI : Small.{w} (SetRelativeFree K A.Carrier) :=
    small_of_surjective (SetRelativeFree.quotientMap_surjective K A.Carrier)
  letI : Small.{w} (Quotient h.ker.toSetoid) := small_quotient h.ker.toSetoid
  have hQuotient : Nonempty (Quotient h.ker.toSetoid) :=
    (A.nonempty.map (SetRelativeFree.generator K)).map h.ker.quotientMap
  let Q := SetAlg.ofAlgebra h.ker.quotientAlgebra hQuotient
  let eQ := SetAlg.ofAlgebraIso h.ker.quotientAlgebra hQuotient
  let projection : Hom F.algebra Q.algebra :=
    eQ.toHom.comp (h.ker.quotientMap.comp eF.symm.toHom)
  have hProjection : Function.Surjective projection :=
    eQ.toEquiv.surjective.comp (h.ker.quotientMap_surjective.comp eF.toEquiv.symm.surjective)
  let kernelIso := h.quotientKerIsoOfSurjective hSurj
  let e := (kernelIso.toHom.comp eQ.symm.toHom).toAlgIso
    (kernelIso.toEquiv.bijective.comp eQ.toEquiv.symm.bijective)
  have hOnClasses (t : SetRelativeFree K A.Carrier) : e (eQ (h.ker.quotientMap t)) = h t := by
    change kernelIso (eQ.toEquiv.symm (eQ.toEquiv (h.ker.quotientMap t))) = h t
    rw [Equiv.symm_apply_apply]
    exact h.quotientKerIsoOfSurjective_apply hSurj t
  exact ⟨Q, eQ, hImage ⟨F, hF, projection, hProjection⟩, e, hOnClasses,
    fun a => (hOnClasses (SetRelativeFree.generator K a)).trans (hOnGenerators a)⟩

end UniversalAlgebra.SetPresentation
