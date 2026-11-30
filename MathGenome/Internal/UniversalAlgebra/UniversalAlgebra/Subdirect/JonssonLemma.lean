import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.JonssonLemma
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.CoordinateUltrafilter
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.FiniteUltraproducts
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.IrreducibleQuotients
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.Operators

universe s u v w

namespace UniversalAlgebra

private theorem exists_surjective_hom_from_range
    {S : Signature.{s}} {X : Type u} {Y : Type v} {Z : Type w}
    {M : Algebra S X} {N : Algebra S Y} {P : Algebra S Z}
    (f : Hom M N) (g : Hom M P) (hg : Function.Surjective g) (hker : f.ker ≤ g.ker) :
    ∃ h : Hom f.rangeAlgebra P, Function.Surjective h := by
  let lift := f.ker.quotientLift g hker
  have hlift : Function.Surjective lift := by
    intro z
    obtain ⟨x, rfl⟩ := hg z
    exact ⟨f.ker.quotientMap x, rfl⟩
  let e := f.quotientKerIsoRange.symm
  exact ⟨lift.comp e.toHom, hlift.comp e.toEquiv.surjective⟩

namespace SetAlgClass

open Filter

variable {S : Signature.{s}}

/-- A nontrivial subdirectly irreducible member of a congruence-distributive
generated variety is a homomorphic image of a subalgebra of an ultraproduct
of members of the generating class. -/
theorem jonsson_lemma (K : SetAlgClass.{s, w} S) (hDistrib : (HSP K).CongruenceDistributive)
    (A : SetAlg.{s, w} S) (hA : HSP K A)
    (hIrred : @Algebra.IsSubdirectlyIrreducible S A.Carrier A.nonempty A.algebra) :
    ∃ (J : ZFSet.{w}) (_ : Nonempty (↥J)) (F : ↥J → SetAlg.{s, w} S) (_ : ∀ i, K (F i))
      (U : Ultrafilter (↥J)) (B : Subalgebra (Algebra.ultraproduct (fun i => (F i).algebra) U)),
      ∃ f : Hom (IsSubuniverse.algebra B.val.property) A.algebra, Function.Surjective f := by
  obtain ⟨D, hD, g, hg⟩ := hA
  have hMember : HSP K D := ⟨D, hD, Hom.id D.algebra, fun d => ⟨d, rfl⟩⟩
  obtain ⟨P, hP, ⟨j⟩⟩ := hD
  obtain ⟨J, F, hF, ⟨e⟩⟩ := (mem_P_iff_exists_set_family K P).mp hP
  let M (i : ↥J) := (F i).algebra
  let jProd := e.symm.toHom.comp j.val
  have hj : Function.Injective jProd := e.symm.toEquiv.injective.comp j.property
  let : Nonempty D.Carrier := D.nonempty
  let B := jProd.rangeSubalgebra
  let : Nonempty B.val.val := B.toNonemptyAlg.property
  let eDB : AlgIso D.algebra (IsSubuniverse.algebra B.val.property) := jProd.toRange.toAlgIso
    ⟨fun _ _ hab => hj (congrArg Subtype.val hab), jProd.toRange_surjective⟩
  have hBDistrib := eDB.congruenceDistributive_iff.mp (hDistrib D hMember)
  let h := g.comp eDB.symm.toHom
  have hh : Function.Surjective h := hg.comp eDB.symm.toEquiv.surjective
  obtain ⟨a, b, hab⟩ := hIrred.1.exists_pair_ne
  have hJ : Nonempty (↥J) := by
    by_contra hEmpty
    let : IsEmpty (↥J) := not_nonempty_iff.mp hEmpty
    let : Subsingleton (∀ i : ↥J, (F i).Carrier) :=
      (Algebra.pi_empty_carrier (fun i => (F i).Carrier)).2
    let : Subsingleton D.Carrier := hj.subsingleton
    exact hab (hg.subsingleton.elim a b)
  obtain ⟨x, rfl⟩ := hh a
  obtain ⟨y, rfl⟩ := hh b
  have hProper : h.ker < ⊤ :=
    lt_top_iff_ne_top.mpr fun hTop => hab ((h.ker_iff x y).mp (hTop ▸ Congruence.top_rel x y))
  let : Nonempty A.Carrier := A.nonempty
  let : Nonempty (Quotient h.ker.toSetoid) := h.ker.quotient_nonempty inferInstance
  have hMeet : h.ker.IsCompletelyMeetIrreducible :=
    (h.ker.quotient_isSubdirectlyIrreducible_iff hProper).mp
      ((h.quotientKerIsoOfSurjective hh).isSubdirectlyIrreducible_iff.mpr hIrred)
  let : Nonempty (↥J) := hJ
  let (i : ↥J) : Nonempty (F i).Carrier := (F i).nonempty
  obtain ⟨U, hU⟩ := Subalgebra.exists_coordinateUltrafilter M B hBDistrib h.ker hProper hMeet
  let q := (Algebra.ultraproductProjection M U).comp (IsSubuniverse.inclusion B.val.property)
  have hker : q.ker ≤ h.ker := by
    intro c d hcd
    let L : Set (↥J) := {i | c.val i = d.val i}
    have hL : L ∈ U := (Algebra.ultraproductProjection_eq_iff M U c.val d.val).mp hcd
    exact hU L hL ((Subalgebra.coordinateKernel_iff M B L c d).mpr fun _ hi => hi)
  obtain ⟨f, hf⟩ := exists_surjective_hom_from_range q h hh hker
  exact ⟨J, hJ, F, hF, U, q.rangeSubalgebra, f, hf⟩

/-- Over a finite class of finite algebras, the target is a homomorphic image
of a subalgebra of one of its original members. -/
theorem jonsson_lemma_finite (K : SetAlgClass.{s, w} S)
    (hDistrib : (HSP K).CongruenceDistributive) (hK : Set.Finite K)
    (hFinite : ∀ C, K C → Finite C.Carrier)
    (A : SetAlg.{s, w} S) (hA : HSP K A)
    (hIrred : @Algebra.IsSubdirectlyIrreducible S A.Carrier A.nonempty A.algebra) :
    ∃ C, K C ∧ ∃ B : Subalgebra C.algebra,
      ∃ f : Hom (IsSubuniverse.algebra B.val.property) A.algebra, Function.Surjective f := by
  obtain ⟨J, hJ, F, hF, U, B, g, hg⟩ := jonsson_lemma K hDistrib A hA hIrred
  let : Nonempty (↥J) := hJ
  -- Select a cell using equality of the original coded factors.
  obtain ⟨C, hC, hCell⟩ := (U.eventually_exists_mem_iff (P := fun C i => F i = C) hK).mp
    (Eventually.of_forall fun i => ⟨F i, hF i, rfl⟩)
  let bundle (D : SetAlg.{s, w} S) : NonemptyAlg.{s, w} S :=
    ⟨⟨D.Carrier, D.algebra⟩, D.nonempty⟩
  have hBundleFinite : ∀ D ∈ bundle '' K, Finite D.val.Carrier := by
    rintro _ ⟨D, hD, rfl⟩
    exact hFinite D hD
  obtain ⟨D, _, _, hUnique, ⟨e⟩⟩ :=
    NonemptyAlg.exists_unique_ultraproduct_factor U (bundle ∘ F) (bundle '' K)
      (hK.image bundle) hBundleFinite (fun i => ⟨F i, hF i, rfl⟩)
  have hBundleCell : {i | (bundle ∘ F) i = bundle C} ∈ U :=
    hCell.mono fun _ hi => congrArg bundle hi
  have hCD : bundle C = D := hUnique (bundle C) ⟨C, hC, rfl⟩ hBundleCell
  have eC : AlgIso (Algebra.ultraproduct (fun i => (F i).algebra) U) C.algebra := by
    rw [← hCD] at e
    exact e
  let f := eC.toHom.comp (IsSubuniverse.inclusion B.val.property)
  have hf : Function.Injective f := eC.toEquiv.injective.comp Subtype.val_injective
  have hker : f.ker ≤ g.ker := by
    intro x y hxy
    exact (g.ker_iff x y).mpr (congrArg g (hf ((f.ker_iff x y).mp hxy)))
  let : Nonempty B.val.val := B.toNonemptyAlg.property
  obtain ⟨h, hh⟩ := exists_surjective_hom_from_range f g hg hker
  exact ⟨C, hC, f.rangeSubalgebra, h, hh⟩

/-- With an empty generating class the witnessing product is empty, so every
member of the generated variety has a singleton carrier. -/
theorem hsp_empty_subsingleton (A : SetAlg.{s, w} S) (hA : HSP (fun _ => False) A) :
    Subsingleton A.Carrier := by
  obtain ⟨D, ⟨P, ⟨I, F, hF, ⟨e⟩⟩, ⟨j⟩⟩, g, hg⟩ := hA
  let : IsEmpty I := ⟨hF⟩
  let : Subsingleton (∀ i, (F i).Carrier) := (Algebra.pi_empty_carrier (fun i => (F i).Carrier)).2
  let : Subsingleton D.Carrier := (e.symm.toEquiv.injective.comp j.property).subsingleton
  exact hg.subsingleton

end SetAlgClass
end UniversalAlgebra
