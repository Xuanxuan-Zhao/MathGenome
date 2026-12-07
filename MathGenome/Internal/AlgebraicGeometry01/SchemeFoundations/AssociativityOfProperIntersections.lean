import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AssociativityOfProperIntersections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.RingTheory.Flat.CategoryTheory
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.SupportedEulerPairing
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.IsolatedTorSupport

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open scoped AlgebraicGeometry BigOperators TensorProduct

universe u

namespace SchemeFoundations.AssociativityOfProperIntersections

open SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ProperIntersectionTorCycle
open Specs.SchemeFoundations.AssociativityOfProperIntersections
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport.Specs (Tor)

noncomputable section

variable {P : Scheme.{u}}

private theorem pointDim_le_of_mem_closure {x y : P} (h : x ∈ closure ({y} : Set P)) :
    pointDim x ≤ pointDim y :=
  (IsEmbedding.inclusion
    (closure_minimal (Set.singleton_subset_iff.mpr h) isClosed_closure)).isInducing.topologicalKrullDim_le

private theorem genericPointsIn_subset (S : Set P) : genericPointsIn S ⊆ S := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

private theorem exists_generic_specializing {S : Set P} (hS : IsClosed S)
    {x : P} (hx : x ∈ S) :
    ∃ η ∈ genericPointsIn S, x ∈ closure ({η} : Set P) := by
  let : QuasiSober S := hS.isClosedEmbedding_subtypeVal.quasiSober
  let xS : S := ⟨x, hx⟩
  let C : irreducibleComponents S :=
    ⟨irreducibleComponent xS, irreducibleComponent_mem_irreducibleComponents xS⟩
  let η := genericPoints.ofComponent C
  refine ⟨η.1.1, ⟨η.1, η.2, rfl⟩, ?_⟩
  have hxC : xS ∈ closure ({η.1} : Set S) :=
    (genericPoints.isGenericPoint_ofComponent C).symm ▸ mem_irreducibleComponent
  have hm := image_closure_subset_closure_image (f := (Subtype.val : S → P))
    continuous_subtype_val (s := {η.1}) ⟨xS, hxC, rfl⟩
  simpa only [Set.image_singleton] using hm

private theorem properIn_iff_pointwise {S : Set P} {d : ℤ} (hS : IsClosed S) :
    ProperIn S d ↔ ∀ x ∈ S, pointDim x ≤ dimBound d := by
  constructor
  · intro h x hx
    obtain ⟨η, hη, hxη⟩ := exists_generic_specializing hS hx
    exact (pointDim_le_of_mem_closure hxη).trans (h η hη)
  · intro h x hx
    exact h x (genericPointsIn_subset S hx)

private theorem properIn_mono {S T : Set P} {d : ℤ} (hT : IsClosed T)
    (hST : S ⊆ T) (h : ProperIn T d) : ProperIn S d :=
  fun x hx ↦ (properIn_iff_pointwise hT).mp h x (hST (genericPointsIn_subset S hx))

private def closedIrreducibleOrderIso {X : Type*} [TopologicalSpace X]
    (C : IrreducibleCloseds X) : IrreducibleCloseds (C : Set X) ≃o Set.Iic C := by
  let f : ↥(C : Set X) → X := Subtype.val
  have hf := C.isClosed.isClosedEmbedding_subtypeVal
  let image (T : IrreducibleCloseds (C : Set X)) : IrreducibleCloseds X :=
    ⟨f '' T, T.isIrreducible.image f continuous_subtype_val.continuousOn,
      hf.isClosedMap _ T.isClosed⟩
  have hRange (T : Set.Iic C) : (T.1 : Set X) ⊆ Set.range f := by
    rw [show Set.range f = (C : Set X) from Subtype.range_coe]
    exact T.2
  refine
    { toFun := fun T ↦ ⟨image T, fun _ hx ↦ by
        obtain ⟨x, _, rfl⟩ := hx
        exact x.2⟩
      invFun := fun T ↦ ⟨f ⁻¹' T.1,
        isIrreducible_iff_irreducibleSpace.mpr
          ((hf.isEmbedding.homeomorphOfSubsetRange (hRange T)).irreducibleSpace_iff.mpr
            (Subtype.irreducibleSpace T.1.isIrreducible)),
        T.1.isClosed.preimage continuous_subtype_val⟩
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }
  · intro T
    apply SetLike.coe_injective
    exact Set.preimage_image_eq _ Subtype.val_injective
  · intro T
    apply Subtype.ext
    apply SetLike.coe_injective
    exact Set.image_preimage_eq_of_subset (hRange T)
  · intro A B
    exact Set.image_subset_image_iff Subtype.val_injective

private theorem dim_closed_irreducible {X : Type*} [TopologicalSpace X]
    (C : IrreducibleCloseds X) :
    topologicalKrullDim (C : Set X) = ((Order.height C : ℕ∞) : WithBot ℕ∞) := by
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (closedIrreducibleOrderIso C),
    ← Order.height_eq_krullDim_Iic]

private theorem properIn_iff_dim {S : Set P} {d : ℤ} (hS : IsClosed S) :
    ProperIn S d ↔ topologicalKrullDim S ≤ dimBound d := by
  constructor
  · intro hp
    have hp' := (properIn_iff_pointwise hS).mp hp
    let : QuasiSober S := hS.isClosedEmbedding_subtypeVal.quasiSober
    rw [topologicalKrullDim, Order.krullDim_eq_iSup_height]
    apply iSup_le
    intro C
    let η : S := C.isIrreducible.genericPoint
    have hη : IsGenericPoint η (C : Set S) :=
      C.isIrreducible.isGenericPoint_genericPoint C.isClosed
    have himage : closure ({η.1} : Set P) = Subtype.val '' (C : Set S) := by
      exact (hη.image continuous_subtype_val).def.trans
        ((hS.isClosedEmbedding_subtypeVal.isClosedMap _ C.isClosed).closure_eq)
    have he := IsEmbedding.subtypeVal.homeomorphImage (C : Set S)
    rw [← dim_closed_irreducible, he.isHomeomorph.topologicalKrullDim_eq he, ← himage]
    exact hp' η.1 η.2
  · intro h
    refine (properIn_iff_pointwise hS).mpr fun x hx ↦ ?_
    have hm : closure ({x} : Set P) ⊆ S :=
      closure_minimal (Set.singleton_subset_iff.mpr hx) hS
    exact (IsEmbedding.inclusion hm).isInducing.topologicalKrullDim_le.trans h

private theorem pointDim_lt_of_mem_closure_of_ne {x y : P}
    (h : x ∈ closure ({y} : Set P)) (hne : x ≠ y) (hfin : pointDim y < ⊤) :
    pointDim x < pointDim y := by
  let C (z : P) : IrreducibleCloseds P :=
    ⟨closure ({z} : Set P), isIrreducible_singleton.closure, isClosed_closure⟩
  have hd (z : P) : pointDim z = ((Order.height (C z) : ℕ∞) : WithBot ℕ∞) :=
    dim_closed_irreducible (C z)
  have hlt : C x < C y := by
    apply lt_of_le_of_ne (closure_minimal (Set.singleton_subset_iff.mpr h) isClosed_closure)
    intro e
    exact hne (isGenericPoint_closure.eq
      (e.symm ▸ isGenericPoint_closure))
  rw [hd] at hfin
  rw [hd, hd]
  have hfin' : Order.height (C y) < ⊤ := WithBot.coe_lt_coe.mp hfin
  exact WithBot.coe_lt_coe.mpr
    (Order.height_strictMono hlt ((Order.height_mono hlt.le).trans_lt hfin'))

private theorem generic_of_top_point {d : ℤ} {S : Set P} (hS : IsClosed S)
    (hdim : topologicalKrullDim S ≤ dimBound d) (x : CyclePoint P d) (hx : x.1 ∈ S) :
    x.1 ∈ genericPointsIn S := by
  obtain ⟨η, hη, hxη⟩ := exists_generic_specializing hS hx
  have hle := (properIn_iff_dim hS).mpr hdim η hη
  have hxd : dimBound d = pointDim x.1 := by
    rw [dimBound, ite_eq_left x.2.1, x.2.2]
  have hf : pointDim x.1 < ⊤ := by
    rw [x.2.2]
    exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
  rw [hxd] at hle
  by_cases e : x.1 = η
  · exact e ▸ hη
  · exact False.elim ((not_lt_of_ge hle) (pointDim_lt_of_mem_closure_of_ne hxη e (hle.trans_lt hf)))

/-- At a point of the prescribed top dimension, the stalk length gives the
coefficient even outside the support, where both sides are zero. -/
theorem moduleCycle_at_top [IsNoetherian P] {d : ℤ} (F : P.Modules)
    (hF : IsCoherent F) (hd : topologicalKrullDim (moduleSupport F) ≤ dimBound d)
    (x : CyclePoint P d) :
    IsFiniteLength (P.presheaf.stalk x.1) (ModuleStalk F x.1) ∧
      moduleCycle d F x = (Module.length (P.presheaf.stalk x.1) (ModuleStalk F x.1)).toNat := by
  classical
  have hc := SchemeFoundations.ChowCycleGroups.moduleCycleCoefficient d F x hF hd
  by_cases hx : x.1 ∈ moduleSupport F
  · have hg := generic_of_top_point
      (SchemeFoundations.ChowCycleGroups.moduleSupportClosed F hF) hd x hx
    exact ⟨SchemeFoundations.ChowCycleGroups.genericStalkLength F x.1 hF hg,
      hc.trans (ite_eq_left hg)⟩
  · have hg : x.1 ∉ genericPointsIn (moduleSupport F) :=
      fun h ↦ hx (genericPointsIn_subset _ h)
    have hzero : Subsingleton (ModuleStalk F x.1) := not_nontrivial_iff_subsingleton.mp hx
    exact ⟨Module.length_ne_top_iff.mp (Module.length_eq_zero.trans_ne ENat.zero_ne_top),
      hc.trans (by rw [ite_eq_right hg, Module.length_eq_zero, ENat.toNat_zero, Nat.cast_zero])⟩

private theorem cycleSupport_closed {r : ℤ} (a : Cycles P r) : IsClosed (cycleSupport a) :=
  isClosed_biUnion_finset fun _ _ ↦ isClosed_closure

private theorem closure_subset_cycleSupport {r : ℤ} (a : Cycles P r)
    {x : CyclePoint P r} (hx : x ∈ a.support) : closure ({x.1} : Set P) ⊆ cycleSupport a :=
  fun _ hz ↦ Set.mem_iUnion₂.mpr ⟨x, hx, hz⟩

private theorem range_reducedClosureι (x : P) :
    Set.range (reducedClosureι x) = closure ({x} : Set P) := by
  exact (Scheme.IdealSheafData.range_subschemeι (reducedClosureIdeal x)).trans
    (Scheme.IdealSheafData.coe_support_vanishingIdeal _)

set_option backward.isDefEq.respectTransparency false in
private def closedModuleStalkEquiv {Z : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i]
    (z : Z) :
    letI : Algebra (P.presheaf.stalk (i z)) (Z.presheaf.stalk z) := (i.stalkMap z).hom.toAlgebra
    ModuleStalk (closedModule i) (i z) ≃ₗ[P.presheaf.stalk (i z)] Z.presheaf.stalk z := by
  let R := P.presheaf.stalk (i z)
  let S := Z.presheaf.stalk z
  letI : Algebra R S := (i.stalkMap z).hom.toAlgebra
  let A := forget₂ CommRingCat RingCat ⋙ forget₂ RingCat Ab
  let B := (Opens.map i.base).op ⋙ Z.presheaf
  let e := preservesColimitIso A ((OpenNhds.inclusion (i z)).op ⋙ B)
  let g := Z.presheaf.stalkPushforward CommRingCat i.base z
  haveI : IsIso g := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    _ i.isClosedEmbedding.isInducing Z.presheaf z
  let φIso : (closedModule i).presheaf.stalk (i z) ≅ A.obj S :=
    e.symm ≪≫ A.mapIso (asIso g)
  let φ₀ := ((forget Ab).mapIso φIso).toEquiv
  let φ : ModuleStalk (closedModule i) (i z) ≃+ S :=
    ⟨φ₀, by
      intro a b
      let f : (ModuleStalk (closedModule i) (i z) : Type u) →+ (S : Type u) := φIso.hom.hom
      exact f.map_add a b⟩
  refine { toAddEquiv := φ, map_smul' := ?_ }
  have hφ (U : P.Opens) (hU : i z ∈ U) (m : Γ(closedModule i, U)) :
      φ ((closedModule i).presheaf.germ U (i z) hU m) =
        Z.presheaf.germ (i ⁻¹ᵁ U) z hU m := by
    change (A.map g)
      (e.inv (colimit.ι (((OpenNhds.inclusion (i z)).op ⋙ B) ⋙ A) (op ⟨U, hU⟩) m)) = _
    rw [← ConcreteCategory.comp_apply, ι_preservesColimitIso_inv]
    exact Z.presheaf.stalkPushforward_germ_apply CommRingCat i.base U z hU m
  intro r m
  obtain ⟨U, hU, a, rfl⟩ := P.presheaf.exists_germ_eq r
  obtain ⟨V, hV, b, rfl⟩ := (closedModule i).presheaf.exists_germ_eq m
  let W := U ⊓ V
  have hW : i z ∈ W := ⟨hU, hV⟩
  rw [← P.presheaf.germ_res_apply (homOfLE (inf_le_left : W ≤ U)) _ hW,
      ← (closedModule i).presheaf.germ_res_apply (homOfLE (inf_le_right : W ≤ V)) _ hW]
  let a' : Γ(P, W) := P.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op a
  let b' : Γ(closedModule i, W) := (closedModule i).presheaf.map
    (homOfLE (inf_le_right : W ≤ V)).op b
  have hsmul := (closedModule i).val.germ_smul (i z) W hW a' b'
  change (closedModule i).presheaf.germ W (i z) hW (a' • b') =
    P.presheaf.germ W (i z) hW a' • (closedModule i).presheaf.germ W (i z) hW b' at hsmul
  change φ (P.presheaf.germ W (i z) hW a' • (closedModule i).presheaf.germ W (i z) hW b') =
    P.presheaf.germ W (i z) hW a' • φ ((closedModule i).presheaf.germ W (i z) hW b')
  rw [← hsmul, hφ, hφ]
  let b'' : Γ(Z, i ⁻¹ᵁ W) := b'
  change Z.presheaf.germ (i ⁻¹ᵁ W) z hW (i.app W a' * b'') =
    (i.stalkMap z) (P.presheaf.germ W (i z) hW a') * Z.presheaf.germ (i ⁻¹ᵁ W) z hW b''
  rw [map_mul, Scheme.Hom.germ_stalkMap_apply]

private theorem reducedClosure_moduleSupport [IsLocallyNoetherian P] (x : P) :
    moduleSupport (closedModule (reducedClosureι x)) = closure ({x} : Set P) :=
  (SchemeFoundations.ChowCycleGroups.closedModuleSupport (reducedClosureι x)).trans
    (range_reducedClosureι x)

private theorem reducedClosure_moduleSupport_dim [IsLocallyNoetherian P] {r : ℤ}
    (x : CyclePoint P r) :
    topologicalKrullDim (moduleSupport (closedModule (reducedClosureι x.1))) ≤ dimBound r := by
  rw [reducedClosure_moduleSupport]
  change pointDim x.1 ≤ dimBound r
  rw [dimBound, ite_eq_left x.2.1, x.2.2]

/-- The structure sheaf of a reduced integral closure gives the cycle
generator, with coefficient one over the ambient local ring. -/
theorem moduleCycle_reducedClosure [IsNoetherian P] {r : ℤ} (x : CyclePoint P r) :
    moduleCycle r (closedModule (reducedClosureι x.1)) = Finsupp.single x 1 := by
  classical
  let Z := reducedClosure x.1
  let i : Z ⟶ P := reducedClosureι x.1
  have : IsIntegral Z := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral x.1
  have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (reducedClosureι x.1))
  let F := closedModule i
  have hF : IsCoherent F := SchemeFoundations.ChowCycleGroups.closedModuleCoherent i
  have hd : topologicalKrullDim (moduleSupport F) ≤ dimBound r :=
    reducedClosure_moduleSupport_dim x
  let η := genericPoint Z
  have hx : i η = x.1 := by
    have hi : IsGenericPoint (i η) (closure ({x.1} : Set P)) := by
      have h := (genericPoint_spec Z).image i.continuous
      rwa [Set.image_univ, range_reducedClosureι x.1, closure_closure] at h
    exact hi.eq isGenericPoint_closure
  have hlength : Module.length (P.presheaf.stalk (i η)) (ModuleStalk F (i η)) = 1 := by
    let : Field (Z.presheaf.stalk η) := inferInstanceAs (Field Z.functionField)
    let : Algebra (P.presheaf.stalk (i η)) (Z.presheaf.stalk η) := (i.stalkMap η).hom.toAlgebra
    rw [(closedModuleStalkEquiv i η).length_eq]
    exact (Module.length_eq_of_surjective (R := Z.presheaf.stalk η) (M := Z.presheaf.stalk η)
      (i.stalkMap_surjective η)).trans (Module.length_eq_one _ _)
  ext y
  rw [(moduleCycle_at_top F hF hd y).2]
  by_cases hy : y = x
  · subst y
    rw [Finsupp.single_eq_same, ← hx, hlength]
    rfl
  · rw [Finsupp.single_eq_of_ne hy]
    have hn : y.1 ≠ x.1 := fun h ↦ hy (Subtype.ext h)
    have hfin : pointDim x.1 < ⊤ := by
      rw [x.2.2]
      exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
    have hs : y.1 ∉ moduleSupport F := by
      rw [reducedClosure_moduleSupport]
      intro hy'
      have hlt := pointDim_lt_of_mem_closure_of_ne hy' hn hfin
      rw [y.2.2, x.2.2] at hlt
      exact (lt_irrefl _) hlt
    let : Subsingleton (ModuleStalk F y.1) := not_nontrivial_iff_subsingleton.mp hs
    rw [Module.length_eq_zero, ENat.toNat_zero, Nat.cast_zero]

/-- The support of the Tor cycle product is contained in the intersection of
the supports of the input cycles. This holds for the underlying cycle formula
even before imposing the properness bounds. -/
theorem cycleSupport_cycleProduct_subset [IsNoetherian P] (n : ℕ) {r s : ℤ}
    (a : Cycles P r) (b : Cycles P s) :
    cycleSupport (cycleProduct n a b) ⊆ cycleSupport a ∩ cycleSupport b := by
  classical
  rintro z hz
  obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
  have hmem : x.1 ∈ cycleSupport a ∩ cycleSupport b := by
    by_contra h
    refine (Finsupp.mem_support_iff.mp hx) ?_
    simp only [cycleProduct, Finsupp.sum, Finset.sum_apply', Finsupp.smul_apply]
    apply Finset.sum_eq_zero
    intro y hy
    apply Finset.sum_eq_zero
    intro w hw
    have hgen : x.1 ∉ genericPointsIn
        (IntersectionSupport (reducedClosureι y.1) (reducedClosureι w.1)) := by
      intro hgen
      have hm := genericPointsIn_subset _ hgen
      change x.1 ∈ Set.range (reducedClosureι y.1) ∩ Set.range (reducedClosureι w.1) at hm
      rw [range_reducedClosureι, range_reducedClosureι] at hm
      exact h ⟨closure_subset_cycleSupport a hy hm.1, closure_subset_cycleSupport b hw hm.2⟩
    have hz' : intersectionCycle (r + s - n) (reducedClosureι y.1) (reducedClosureι w.1) x = 0 :=
      ite_eq_right hgen
    rw [hz', smul_zero]
  exact closure_minimal (Set.singleton_subset_iff.mpr hmem)
    ((cycleSupport_closed a).inter (cycleSupport_closed b)) hzx

private theorem nestedProperness [IsNoetherian P] (n : ℕ) {r s t : ℤ}
    (a : Cycles P r) (b : Cycles P s) (c : Cycles P t)
    (h : ProperIn (cycleSupport a ∩ cycleSupport b ∩ cycleSupport c) (r + s - n + t - n)) :
    CyclesMeetProperly n (cycleProduct n a b) c ∧
      CyclesMeetProperly n a (cycleProduct n b c) := by
  have hclosed := ((cycleSupport_closed a).inter (cycleSupport_closed b)).inter
    (cycleSupport_closed c)
  constructor
  · intro x hx y hy
    refine properIn_mono hclosed (fun z hz ↦ ?_) h
    exact ⟨cycleSupport_cycleProduct_subset n a b
      (closure_subset_cycleSupport _ hx hz.1), closure_subset_cycleSupport c hy hz.2⟩
  · intro x hx y hy
    have e : r + (s + t - n) - n = r + s - n + t - n := by ring
    rw [e]
    refine properIn_mono hclosed (fun z hz ↦ ?_) h
    have hz' := cycleSupport_cycleProduct_subset n b c
      (closure_subset_cycleSupport _ hy hz.2)
    exact ⟨⟨closure_subset_cycleSupport a hx hz.1, hz'.1⟩, hz'.2⟩

private theorem eq_zero_of_cycleSupport_subset_empty {r : ℤ} {a : Cycles P r}
    (h : cycleSupport a ⊆ ∅) : a = 0 := by
  classical
  ext x
  change a x = 0
  by_contra hx
  exact h (closure_subset_cycleSupport a (Finsupp.mem_support_iff.mpr hx)
    (subset_closure (Set.mem_singleton x.1)))

private theorem nested_eq_zero_of_disjoint [IsNoetherian P] (n : ℕ) {r s t : ℤ}
    (a : Cycles P r) (b : Cycles P s) (c : Cycles P t)
    (h : cycleSupport a ∩ cycleSupport b ∩ cycleSupport c = ∅) :
    cycleProduct n (cycleProduct n a b) c = 0 ∧
      cycleProduct n a (cycleProduct n b c) = 0 := by
  constructor
  · apply eq_zero_of_cycleSupport_subset_empty
    rw [← h]
    intro z hz
    have hz' := cycleSupport_cycleProduct_subset n _ _ hz
    exact ⟨cycleSupport_cycleProduct_subset n a b hz'.1, hz'.2⟩
  · apply eq_zero_of_cycleSupport_subset_empty
    rw [← h]
    intro z hz
    have hz' := cycleSupport_cycleProduct_subset n _ _ hz
    have hz'' := cycleSupport_cycleProduct_subset n b c hz'.2
    exact ⟨⟨hz'.1, hz''.1⟩, hz''.2⟩

private def coeff {r : ℤ} (x : P) : Cycles P r →+ ℤ where
  toFun a := toCycle a x
  map_zero' := by
    by_cases h : HasDimension (pointDim x) r
    · rw [toCycle_apply_of_dim _ ⟨x, h⟩]
      rfl
    · exact toCycle_apply_of_not_dim _ _ h
  map_add' a b := by
    by_cases h : HasDimension (pointDim x) r
    · rw [toCycle_apply_of_dim _ ⟨x, h⟩, toCycle_apply_of_dim a ⟨x, h⟩,
        toCycle_apply_of_dim b ⟨x, h⟩]
      rfl
    · simp only [toCycle_apply_of_not_dim _ _ h, add_zero]

private def cycleProductLeft [IsNoetherian P] (addLeft : cycleProductAddLeftType.{u})
    (n : ℕ) {r s : ℤ} (b : Cycles P s) : Cycles P r →+ Cycles P (r + s - n) where
  toFun a := cycleProduct n a b
  map_zero' := by simp [cycleProduct]
  map_add' a a' := addLeft n a a' b

private def cycleProductRight [IsNoetherian P] (addRight : cycleProductAddRightType.{u})
    (n : ℕ) {r s : ℤ} (a : Cycles P r) : Cycles P s →+ Cycles P (r + s - n) where
  toFun b := cycleProduct n a b
  map_zero' := by simp [cycleProduct]
  map_add' b b' := addRight n a b b'

private theorem addHom_eq_on_cycle {r : ℤ} {M : Type*} [AddCommGroup M]
    (f g : Cycles P r →+ M) (a : Cycles P r)
    (h : ∀ v ∈ a.support, f (Finsupp.single v 1) = g (Finsupp.single v 1)) :
    f a = g a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  conv_rhs => rw [← Finsupp.sum_single a]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [← Finsupp.smul_single_one v (a v), map_zsmul, map_zsmul, h v hv]

/-- Bilinearity reduces the equality of the two associations to triples of
generators from the actual supports of the three cycles. -/
theorem associativity_of_generators (addLeft : cycleProductAddLeftType.{u})
    (addRight : cycleProductAddRightType.{u}) [IsNoetherian P] (n : ℕ) {r s t : ℤ}
    (a : Cycles P r) (b : Cycles P s) (c : Cycles P t)
    (h : ∀ v ∈ a.support, ∀ w ∈ b.support, ∀ y ∈ c.support,
      toCycle (cycleProduct n (cycleProduct n (Finsupp.single v 1) (Finsupp.single w 1))
        (Finsupp.single y 1)) =
      toCycle (cycleProduct n (Finsupp.single v 1)
        (cycleProduct n (Finsupp.single w 1) (Finsupp.single y 1)))) :
    toCycle (cycleProduct n (cycleProduct n a b) c) =
      toCycle (cycleProduct n a (cycleProduct n b c)) := by
  ext x
  refine addHom_eq_on_cycle ((coeff x).comp
    ((cycleProductLeft addLeft n c).comp (cycleProductLeft addLeft n b)))
    ((coeff x).comp (cycleProductLeft addLeft n (cycleProduct n b c))) a fun v hv ↦ ?_
  let av : Cycles P r := Finsupp.single v 1
  refine addHom_eq_on_cycle ((coeff x).comp
    ((cycleProductLeft addLeft n c).comp (cycleProductRight addRight n av)))
    ((coeff x).comp ((cycleProductRight addRight n av).comp
      (cycleProductLeft addLeft n c))) b fun w hw ↦ ?_
  let bw : Cycles P s := Finsupp.single w 1
  refine addHom_eq_on_cycle ((coeff x).comp (cycleProductRight addRight n (cycleProduct n av bw)))
    ((coeff x).comp ((cycleProductRight addRight n av).comp
      (cycleProductRight addRight n bw))) c fun y hy ↦ ?_
  exact congrArg (fun z : AlgebraicCycle P ℤ ↦ z x) (h v hv w hw y hy)

private theorem dimension_le_of_subset {S T : Set P} (h : S ⊆ T) :
    topologicalKrullDim S ≤ topologicalKrullDim T :=
  (IsEmbedding.inclusion h).isInducing.topologicalKrullDim_le


/-- Transport ordinary Tor by linear isomorphisms in either coefficient. -/
def tor_congr {R : Type u} [CommRing R] {M M' N N' : ModuleCat.{u} R}
    (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N') (n : ℕ) :
    Tor M N n ≃ₗ[R] Tor M' N' n := by
  let J := P103.Specs.Ch11.TorBalance.commRightFunctor R
  let E := (P103.Ch11.ExtTorDefinitions.theory R).torMaps n
  let em := J.mapIso e₁.toModuleIso
  let en := e₂.toModuleIso
  let P := P103.Ch11.ExtTorDefinitions.resolutionFamily Rᵐᵒᵖ (J.obj M)
  let Q := P103.Ch11.ExtTorDefinitions.resolutionFamily Rᵐᵒᵖ (J.obj M')
  let f := P103.Ch11.ExtTorDefinitions.torMapLinear R n em.hom en.hom
  let g := P103.Ch11.ExtTorDefinitions.torMapLinear R n em.inv en.inv
  have h₁ := E.comp P Q P em.hom em.inv en.hom en.inv
  have h₂ := E.comp Q P Q em.inv em.hom en.inv en.hom
  rw [Iso.hom_inv_id, Iso.hom_inv_id, E.id] at h₁
  rw [Iso.inv_hom_id, Iso.inv_hom_id, E.id] at h₂
  have hl : Function.LeftInverse g f := fun x ↦ (LinearMap.congr_fun h₁ x).symm
  have hr : Function.RightInverse g f := fun x ↦ (LinearMap.congr_fun h₂ x).symm
  exact LinearEquiv.ofBijective f ⟨hl.injective, hr.surjective⟩

/-- The two-stage Tor stalk, using the module structure of the inner Tor. -/
abbrev iteratedTor {R : Type u} [CommRing R] (M N L : ModuleCat.{u} R)
    (i j : ℕ) :=
  Tor (ModuleCat.of R (Tor M N i)) L j

/-- The alternating length sum for an association of three modules. -/
def iteratedTorEuler {R : Type u} [CommRing R] (n : ℕ) (M N L : ModuleCat.{u} R) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    ((-1 : ℤ) ^ i * (-1 : ℤ) ^ j) * (Module.length R (iteratedTor M N L i j)).toNat

/-- Applying the two-factor coherent product formula twice computes one
association as the alternating sum of the top cycles of the iterated Tor
sheaves. The outer Tor stalks have finite length at every point of its grade. -/
theorem coherent_nested_expansion
    (product : coherentProductType.{u}) (tor : coherentTorType.{u})
    (addLeft : cycleProductAddLeftType.{u})
    {k : Type u} [Field k] [IsAlgClosed k] [IsIntegral P] [IsNoetherian P]
    (p : P ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [IsSeparated p]
    (n : ℕ) (hn : topologicalKrullDim P = (n : WithBot ℕ∞))
    (F G H : P.Modules) (r s t : ℤ)
    (hF : IsCoherent F) (hG : IsCoherent G) (hH : IsCoherent H)
    (hdF : topologicalKrullDim (moduleSupport F) ≤ dimBound r)
    (hdG : topologicalKrullDim (moduleSupport G) ≤ dimBound s)
    (hdH : topologicalKrullDim (moduleSupport H) ≤ dimBound t)
    (hdFG : topologicalKrullDim ↥(moduleSupport F ∩ moduleSupport G) ≤ dimBound (r + s - n))
    (hdFGH : topologicalKrullDim ↥(moduleSupport F ∩ moduleSupport G ∩ moduleSupport H) ≤
      dimBound (r + s - n + t - n)) :
    ∀ x : CyclePoint P (r + s - n + t - n),
      (∀ i j, IsFiniteLength (P.presheaf.stalk x.1)
        (iteratedTor (stalkModule F x.1) (stalkModule G x.1) (stalkModule H x.1) i j)) ∧
      (cycleProduct n (cycleProduct n (moduleCycle r F) (moduleCycle s G))
        (moduleCycle t H)) x =
        iteratedTorEuler n (stalkModule F x.1) (stalkModule G x.1) (stalkModule H x.1) := by
  classical
  choose T hT hsuppT using fun i ↦ tor F G i hF hG
  choose S hS hsuppS using fun i j ↦ tor (T i) H j (hT i).1 hH
  have hbound (i) : topologicalKrullDim (moduleSupport (T i)) ≤ dimBound (r + s - n) :=
    (dimension_le_of_subset (hsuppT i)).trans hdFG
  have hbound' (i) :
      topologicalKrullDim ↥(moduleSupport (T i) ∩ moduleSupport H) ≤
        dimBound (r + s - n + t - n) :=
    (dimension_le_of_subset (show moduleSupport (T i) ∩ moduleSupport H ⊆
      moduleSupport F ∩ moduleSupport G ∩ moduleSupport H from
        fun _ hz ↦ ⟨hsuppT i hz.1, hz.2⟩)).trans hdFGH
  have hbound'' (i j) :
      topologicalKrullDim (moduleSupport (S i j)) ≤ dimBound (r + s - n + t - n) :=
    (dimension_le_of_subset (hsuppS i j)).trans (hbound' i)
  have hinner := (product p n hn F G r s hF hG hdF hdG hdFG T hT).2
  have houter (i) := (product p n hn (T i) H (r + s - n) t
    (hT i).1 hH (hbound i) hdH (hbound' i) (S i) (hS i)).2
  intro x
  have hlength (i j) := moduleCycle_at_top (S i j) (hS i j).1 (hbound'' i j) x
  have hiso (i j) :=
    (((hS i j).2.2 x.1).some.trans
      (tor_congr (M := stalkModule (T i) x.1)
        (M' := ModuleCat.of (P.presheaf.stalk x.1) (stalkTor F G x.1 i))
        (N := stalkModule H x.1) (N' := stalkModule H x.1)
        ((hT i).2.2 x.1).some (LinearEquiv.refl _ _) j)).length_eq
  constructor
  · intro i j
    exact Module.length_ne_top_iff.mp
      (hiso i j ▸ Module.length_ne_top_iff.mpr (hlength i j).1)
  · rw [hinner, iteratedTorEuler]
    let L : Cycles P (r + s - n) →+ Cycles P (r + s - n + t - n) :=
      cycleProductLeft addLeft n (moduleCycle t H)
    change (L (∑ i ∈ Finset.range (n + 1), ((-1 : ℤ) ^ i) •
      moduleCycle (r + s - n) (T i))) x = _
    rw [map_sum]
    simp only [map_zsmul, Finset.sum_apply', Finsupp.smul_apply, zsmul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : L (moduleCycle (r + s - n) (T i)) =
        ∑ j ∈ Finset.range (n + 1), ((-1 : ℤ) ^ j) •
          moduleCycle (r + s - n + t - n) (S i j) := houter i
    rw [heq, Finset.sum_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finsupp.smul_apply, zsmul_eq_mul, (hlength i j).2, hiso i j, mul_assoc, Int.cast_id]

section TensorComplex

open CommutativeAlgebraNotes.Intersection (tensorTotal)
open CommutativeAlgebraNotes.Intersection.SupportedEulerPairing.Specs (Complex homologyLengthEuler)
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport (tor_finite torZeroEquiv isolated_tensor_iff tensor_support tor_support)

variable {R : Type u} [CommRing R]

/-- The two totalizations have the same homology-length Euler sum by the
associator of the tensor product of chain complexes. -/
theorem tensor_total_euler_associative (F G H : Complex R) :
    homologyLengthEuler (tensorTotal (tensorTotal F G) H) =
      homologyLengthEuler (tensorTotal F (tensorTotal G H)) := by
  let e := HomologicalComplex.associator F G H
  unfold homologyLengthEuler
  congr 1
  funext i
  exact congrArg (fun m : ℕ∞ ↦ (i.negOnePow : ℤ) * (m.toNat : ℤ))
    (((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.down ℤ) i).mapIso e).toLinearEquiv.length_eq)

/-- Finite length of the degree-zero iterated Tor already detects isolated
triple support. This uses the degree-zero tensor identifications over the
actual coefficient ring. -/
theorem isolated_support_of_iterated_tor_zero [IsNoetherianRing R] [IsLocalRing R]
    (M N L : ModuleCat.{u} R) [Module.Finite R M] [Module.Finite R N] [Module.Finite R L]
    (h : IsFiniteLength R (Tor (ModuleCat.of R (Tor M N 0)) L 0)) :
    Module.support R M ∩ Module.support R N ∩ Module.support R L ⊆
      {IsLocalRing.closedPoint R} := by
  let : Module.Finite R (Tor M N 0) := tor_finite M N 0
  have h' : IsFiniteLength R ((Tor M N 0) ⊗[R] L) :=
    Module.length_ne_top_iff.mp ((torZeroEquiv (ModuleCat.of R (Tor M N 0)) L).length_eq ▸
      Module.length_ne_top_iff.mpr h)
  have hsup := (isolated_tensor_iff (ModuleCat.of R (Tor M N 0)) L).mp h'
  rw [← tensor_support M N, ← (torZeroEquiv M N).support_eq]
  exact hsup

private def tensorTotalSwap {R : Type u} [CommRing R] (F G : Complex R) :
    tensorTotal F G ≅ tensorTotal G F := by
  let c := ComplexShape.down ℤ
  let T := MonoidalCategory.curriedTensor (ModuleCat.{u} R)
  let e := BraidedCategory.curriedBraidingNatIso (ModuleCat.{u} R)
  let X := ((T.mapBifunctorHomologicalComplex c c).obj F).obj G
  let Y := ((T.flip.mapBifunctorHomologicalComplex c c).obj F).obj G
  let iso : X ≅ Y :=
    HomologicalComplex.Hom.isoOfComponents (fun i ↦
      HomologicalComplex.Hom.isoOfComponents (fun j ↦ (e.app (F.X i)).app (G.X j))
        (fun j j' _ ↦ ((e.app (F.X i)).hom.naturality (G.d j j')).symm))
      (fun i i' _ ↦ by
        ext j : 1
        exact (congrArg (fun f ↦ NatTrans.app f (G.X j))
          (e.hom.naturality (F.d i i'))).symm)
  exact HomologicalComplex₂.total.mapIso iso c ≪≫
    HomologicalComplex.mapBifunctorFlipIso G F T c

private theorem homologyLengthEuler_eq_of_iso {R : Type u} [CommRing R]
    {F G : Complex R} (e : F ≅ G) : homologyLengthEuler F = homologyLengthEuler G := by
  unfold homologyLengthEuler
  congr 1
  funext i
  exact congrArg (fun m : ℕ∞ ↦ (i.negOnePow : ℤ) * (m.toNat : ℤ))
    (((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.down ℤ) i).mapIso e).toLinearEquiv.length_eq)

/-- A cyclic permutation preserves the Euler sum of the threefold total
complex, using the signed flip of the two homological gradings. -/
theorem tensor_total_euler_cyclic {R : Type u} [CommRing R] (F G H : Complex R) :
    homologyLengthEuler (tensorTotal (tensorTotal F G) H) =
      homologyLengthEuler (tensorTotal (tensorTotal G H) F) :=
  (tensor_total_euler_associative F G H).trans
    (homologyLengthEuler_eq_of_iso (tensorTotalSwap F (tensorTotal G H)))

/-- A lower-bounded tensor product with an acyclic lower-bounded
complex stays acyclic when the other factor has flat terms. -/
theorem tensor_total_acyclic_of_flat_left {R : Type u} [CommRing R]
    (F G : Complex R) (a b : ℤ)
    (hF : ∀ i < a, IsZero (F.X i)) (hG : ∀ j < b, IsZero (G.X j))
    (flatF : ∀ i, Module.Flat R (F.X i)) (acyclicG : G.Acyclic) :
    (tensorTotal F G).Acyclic := by
  let c := ComplexShape.down ℤ
  let T := MonoidalCategory.curriedTensor (ModuleCat.{u} R)
  let K := ((T.mapBifunctorHomologicalComplex c c).obj F).obj G
  have hs : P103.Specs.Ch10.TotalComplexAssembly.SupportedQuadrant K a b := by
    intro i j h
    apply ModuleCat.isZero_iff_subsingleton.mp
    change IsZero ((T.obj (F.X i)).obj (G.X j))
    rcases h with hi | hj
    · exact ((T.flip).obj (G.X j)).map_isZero (hF i hi)
    · exact (T.obj (F.X i)).map_isZero (hG j hj)
  have ha : P103.Specs.Ch10.TotalComplexAssembly.ColumnsAcyclic K := by
    intro i
    apply (P103.Ch11.TorBalance.acyclic_iff_exactAt _).mpr
    intro j
    apply (HomologicalComplex.exactAt_iff _ _).mpr
    let : Module.Flat R (F.X i) := flatF i
    exact Module.Flat.lTensor_shortComplex_exact (F.X i) (G.sc j) (acyclicG j)
  exact (P103.Ch11.TorBalance.acyclic_iff_exactAt _).mp
    (P103.Ch10.TotalComplexAssembly.chain_acyclic_of_columns_or_rows K a b hs (.inl ha))

open private tensorRightComponents shortComplexOfExactComponents shortExactOfExactComponents
  tensorBounded homologyLengthEuler_additive
  from MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.SupportedEulerPairing

open CommutativeAlgebraNotes.Intersection (Bounded)

private theorem finiteLength_of_exact_middle {R : Type u} [CommRing R]
    {A B C : ModuleCat.{u} R} {f : A ⟶ B} {g : B ⟶ C} {w : f ≫ g = 0}
    (he : (ShortComplex.mk f g w).Exact)
    (hA : IsFiniteLength R A) (hC : IsFiniteLength R C) : IsFiniteLength R B := by
  have hfg := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp he
  have hi : IsFiniteLength R (LinearMap.range f.hom) :=
    hA.of_surjective (f := f.hom.rangeRestrict)
      (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict _))
  have hj : IsFiniteLength R (LinearMap.range g.hom) :=
    hC.of_injective (f := (LinearMap.range g.hom).subtype) Subtype.val_injective
  have hl := Module.length_eq_add_of_exact (LinearMap.ker g.hom).subtype
    (LinearMap.ker g.hom).mkQ Subtype.val_injective (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ _)
  rw [g.hom.quotKerEquivRange.length_eq, ← hfg] at hl
  apply Module.length_ne_top_iff.mp
  rw [hl, ne_eq, ENat.add_eq_top]
  exact not_or.mpr ⟨Module.length_ne_top_iff.mpr hi, Module.length_ne_top_iff.mpr hj⟩

/-- In the length Euler sum, tensoring by a bounded flat complex respects
degreewise short exact sequences of bounded complexes when the homology of
the two outer totals has finite length. -/
theorem tensor_total_euler_add_right {R : Type u} [CommRing R]
    (F : Complex R) (S : ShortComplex (Complex R))
    (hF : Bounded F) (h₁ : Bounded S.X₁) (h₂ : Bounded S.X₂) (h₃ : Bounded S.X₃)
    (flatF : ∀ i, Module.Flat R (F.X i)) (h : S.ShortExact)
    (hl₁ : ∀ i, IsFiniteLength R ((tensorTotal F S.X₁).homology i))
    (hl₃ : ∀ i, IsFiniteLength R ((tensorTotal F S.X₃).homology i)) :
    (∀ i, IsFiniteLength R ((tensorTotal F S.X₂).homology i)) ∧
    homologyLengthEuler (tensorTotal F S.X₂) =
      homologyLengthEuler (tensorTotal F S.X₁) + homologyLengthEuler (tensorTotal F S.X₃) := by
  let hcomp := tensorRightComponents F S h flatF
  let D := shortComplexOfExactComponents _ _ hcomp
  have he : D.ShortExact := shortExactOfExactComponents _ _ hcomp
  have hf (i) : IsFiniteLength R (D.X₂.homology i) :=
    finiteLength_of_exact_middle (he.homology_exact₂ i) (hl₁ i) (hl₃ i)
  exact ⟨hf, homologyLengthEuler_additive D he (tensorBounded _ _ hF h₁)
    (tensorBounded _ _ hF h₂) (tensorBounded _ _ hF h₃) hl₁ hf hl₃⟩

open CommutativeAlgebraNotes.Intersection.SupportedEulerPairing.Specs (BoundedFiniteFree)
open P103.Specs.Ch10.Comparison (LeftResolution)
open P103.Specs.Ch10.Complexes (extendNonnegativeChain nonnegativeChainEmbedding)

open private leftResolutionOfEquiv
  from MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler

/-- The ordinary resolution API with the same bounds on all of the terms
of the extended chain complex. -/
theorem exists_bounded_free_left_resolution {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ Q : LeftResolution R M, BoundedFiniteFree (extendNonnegativeChain Q.complex) := by
  let d := (IsLocalRing.maximalIdeal R).spanFinrank
  suffices ∃ (P : ProjectiveResolution M),
      (∀ i, Module.Finite R (P.complex.X i)) ∧
      (∀ i, Module.Free R (P.complex.X i)) ∧
      (∀ i : ℕ, d < i → Subsingleton (P.complex.X i)) by
    obtain ⟨P, hfinite, hfree, hzero⟩ := this
    let Q := leftResolutionOfEquiv M M P (LinearEquiv.refl R M)
    let K := extendNonnegativeChain Q.complex
    have hneg (i : ℤ) (hi : i < 0) : IsZero (K.X i) :=
      Q.complex.isZero_extend_X nonnegativeChainEmbedding i (fun j hj ↦ by
        change (j : ℤ) = i at hj
        omega)
    have hpos (i : ℕ) : K.X (i : ℤ) ≃ₗ[R] P.complex.X i :=
      (Q.complex.extendXIso nonnegativeChainEmbedding (i := i) rfl).toLinearEquiv
    refine ⟨Q, ⟨0, (d : ℤ), fun i hi ↦ ?_⟩, ?_, ?_⟩
    · rcases hi with hi | hi
      · exact hneg i hi
      · have h : (i.toNat : ℤ) = i := Int.toNat_of_nonneg (by omega)
        rw [← h]
        have : Subsingleton (P.complex.X i.toNat) := hzero i.toNat (by omega)
        exact ModuleCat.isZero_iff_subsingleton.mpr ((hpos _).injective.subsingleton)
    · intro i
      by_cases hi : 0 ≤ i
      · rw [← Int.toNat_of_nonneg hi]
        have := hfree i.toNat
        exact Module.Free.of_equiv (hpos i.toNat).symm
      · have := ModuleCat.isZero_iff_subsingleton.mp (hneg i (lt_of_not_ge hi))
        infer_instance
    · intro i
      by_cases hi : 0 ≤ i
      · rw [← Int.toNat_of_nonneg hi]
        have := hfinite i.toNat
        exact Module.Finite.equiv (hpos i.toNat).symm
      · have := ModuleCat.isZero_iff_subsingleton.mp (hneg i (lt_of_not_ge hi))
        infer_instance
  cases subsingleton_or_nontrivial M with
  | inl hM =>
    let : Subsingleton M := hM
    have : Module.Free R M := Module.Free.of_subsingleton R M
    have : Module.Projective R M := Module.Projective.of_free
    have : Projective M := M.projective_of_categoryTheory_projective
    let P := ProjectiveResolution.self M
    have hzero (i : ℕ) (hi : i ≠ 0) : Subsingleton (P.complex.X i) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 M i hi)
    have hs (i : ℕ) : Subsingleton (P.complex.X i) := by
      cases i with
      | zero => exact ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.down ℕ) 0 M 0 rfl).toLinearEquiv).injective.subsingleton
      | succ i => exact hzero (i + 1) (Nat.succ_ne_zero _)
    exact ⟨P, fun i ↦ by have := hs i; infer_instance,
      fun i ↦ by have := hs i; infer_instance, fun i _ ↦ hs i⟩
  | inr hM =>
    let : Nontrivial M := hM
    obtain ⟨e, he⟩ := AdvCommAlg.Depth.exists_depth_eq_nat M
    obtain ⟨P, hfinite, hfree, hzero⟩ :=
      AdvCommAlg.CohenMacaulay.regularLocal_exists_finiteFreeResolution R M d e
        (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm he
    exact ⟨P, hfinite, hfree, fun i hi ↦ hzero i ((Nat.sub_le d e).trans_lt hi)⟩

open CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler
  (cutoffEuler tor_vanishes_above ringKrullDim_eq_regularLocalDimension)

private def tailEmbedding (i : ℤ) : (ComplexShape.down ℕ).Embedding (ComplexShape.down ℤ) :=
  (ComplexShape.embeddingUpIntGE i).op

private instance (i : ℤ) : (tailEmbedding i).IsTruncLE := by
  change ((ComplexShape.embeddingUpIntGE i).op).IsTruncLE
  infer_instance

private theorem tailEmbedding_mem_range {i j : ℤ} :
    (∃ m : ℕ, (tailEmbedding i).f m = j) ↔ i ≤ j := by
  constructor
  · rintro ⟨m, hm⟩
    change i + (m : ℤ) = j at hm
    omega
  · intro h
    refine ⟨(j - i).toNat, ?_⟩
    change i + ((j - i).toNat : ℤ) = j
    omega

/-- The quotient by the good tail beginning just after degree `i`
retains the homology at `i` and is exact everywhere else, provided the
original complex is exact below `i`. -/
theorem good_tail_quotient_homology {R : Type u} [CommRing R]
    (C : Complex R) (i : ℤ) (h : ∀ j < i, C.ExactAt j) :
    let S := C.shortComplexTruncLE (tailEmbedding (i + 1))
    Nonempty (C.homology i ≅ S.X₃.homology i) ∧ ∀ j ≠ i, S.X₃.ExactAt j := by
  let e := tailEmbedding (i + 1)
  let S := C.shortComplexTruncLE e
  have hq (j : ℤ) (hj : j < i + 1) : QuasiIsoAt S.g j :=
    C.quasiIsoAt_shortComplexTruncLE_g e j
      (fun m hm ↦ (not_le_of_gt hj) (tailEmbedding_mem_range.mp ⟨m, hm⟩))
  have := hq i (by omega)
  refine ⟨⟨isoOfQuasiIsoAt S.g i⟩, ?_⟩
  intro j hj
  by_cases hj' : j < i + 1
  · let := hq j hj'
    have hC : S.X₂.ExactAt j := by simpa [S] using h j (by omega)
    exact (exactAt_iff_of_quasiIsoAt S.g j).mp hC
  · obtain ⟨m, rfl⟩ := tailEmbedding_mem_range.mpr (le_of_not_gt hj')
    exact (C.shortComplexTruncLE_X₃_isSupportedOutside e).exactAt m

/-- Tensoring on the left by a lower-bounded flat complex preserves
an epimorphic quasi-isomorphism in a lower-bounded short exact sequence. -/
theorem tensor_total_quasiIso_of_epi_quasiIso {R : Type u} [CommRing R]
    (F : Complex R) (S : ShortComplex (Complex R)) (a b : ℤ)
    (hF : ∀ i < a, IsZero (F.X i)) (h₁ : ∀ i < b, IsZero (S.X₁.X i))
    (flatF : ∀ i, Module.Flat R (F.X i)) (hs : S.ShortExact) (hq : QuasiIso S.g) :
    QuasiIso (HomologicalComplex.tensorHom (𝟙 F) S.g) := by
  let hcomp := tensorRightComponents F S hs flatF
  let D := shortComplexOfExactComponents _ _ hcomp
  have he : D.ShortExact := shortExactOfExactComponents _ _ hcomp
  have ha : D.X₁.Acyclic :=
    tensor_total_acyclic_of_flat_left F S.X₁ a b hF h₁ flatF (hs.acyclic_X₁ hq)
  rw [quasiIso_iff]
  intro i
  change QuasiIsoAt D.g i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hm : Mono (HomologicalComplex.homologyMap D.g i) :=
    (he.homology_exact₂ i).mono_g ((ha i).isZero_homology.eq_of_src _ _)
  have hp : Epi (HomologicalComplex.homologyMap D.g i) :=
    (he.homology_exact₃ i (i - 1) (by change i - 1 + 1 = i; omega)).epi_f
      ((ha (i - 1)).isZero_homology.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

private def headEmbedding (i : ℤ) : (ComplexShape.up ℕ).Embedding (ComplexShape.down ℤ) :=
  (ComplexShape.embeddingUpIntLE i).op

private instance (i : ℤ) : (headEmbedding i).IsTruncGE := by
  change ((ComplexShape.embeddingUpIntLE i).op).IsTruncGE
  infer_instance

private theorem headEmbedding_not_mem_range {i j : ℤ} :
    (∀ m : ℕ, (headEmbedding i).f m ≠ j) ↔ i < j :=
  ComplexShape.notMem_range_embeddingUpIntLE_iff i j

private def isoSingleOfStrictSupport {R : Type u} [CommRing R] (C : Complex R) (i : ℤ)
    (h : ∀ j ≠ i, IsZero (C.X j)) :
    C ≅ (HomologicalComplex.single (ModuleCat.{u} R) (.down ℤ) i).obj (C.X i) := by
  classical
  let D := (HomologicalComplex.single (ModuleCat.{u} R) (.down ℤ) i).obj (C.X i)
  let e (j : ℤ) : C.X j ≅ D.X j :=
    if hji : j = i then
      (eqToIso (congrArg C.X hji)) ≪≫
        (HomologicalComplex.singleObjXIsoOfEq (.down ℤ) i (C.X i) j hji).symm
    else
      (h j hji).isoZero ≪≫
        (HomologicalComplex.isZero_single_obj_X (.down ℤ) i (C.X i) j hji).isoZero.symm
  refine HomologicalComplex.Hom.isoOfComponents e fun j k hjk ↦ ?_
  by_cases hj : j = i
  · have hk : k ≠ i := by
      change k + 1 = j at hjk
      omega
    exact (HomologicalComplex.isZero_single_obj_X (.down ℤ) i (C.X i) k hk).eq_of_tgt _ _
  · exact (h j hj).eq_of_src _ _

/-- A complex with no terms below `i` and with homology concentrated at `i`
admits an epimorphic quasi-isomorphism to a complex supported in degree `i`. -/
theorem single_homology_epi_quasiIso {R : Type u} [CommRing R] (C : Complex R) (i : ℤ)
    (h₁ : ∀ j < i, IsZero (C.X j)) (h₂ : ∀ j > i, C.ExactAt j) :
    ∃ f : C ⟶ (HomologicalComplex.single (ModuleCat.{u} R) (.down ℤ) i).obj (C.homology i),
      Epi f ∧ QuasiIso f := by
  let e := headEmbedding i
  let D := C.truncGE e
  have hz (j : ℤ) (hji : j ≠ i) : IsZero (D.X j) := by
    by_cases h : i < j
    · exact D.isZero_X_of_isStrictlySupported e j (headEmbedding_not_mem_range.mpr h)
    · let m := (i - j).toNat
      have hm : e.f m = j := by
        change i - (m : ℤ) = j
        dsimp [m]
        omega
      have hmpos : 0 < m := by dsimp [m]; omega
      have hmb : ¬ e.BoundaryGE m :=
        e.not_boundaryGE_next (j := m - 1) (by change m - 1 + 1 = m; omega)
      exact (h₁ j (by omega)).of_iso (C.truncGEXIso e hm hmb)
  have hq : QuasiIso (C.πTruncGE e) := by
    refine (C.quasiIso_πTruncGE_iff_isSupported e).mpr ⟨fun j hj ↦ ?_⟩
    exact h₂ j (headEmbedding_not_mem_range.mp hj)
  let T := HomologicalComplex.single (ModuleCat.{u} R) (.down ℤ) i
  let e₁ := isoSingleOfStrictSupport D i hz
  let e₂ := ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.down ℤ) i).mapIso e₁) ≪≫
    HomologicalComplex.singleObjHomologySelfIso (.down ℤ) i (D.X i)
  let e₃ := T.mapIso (e₂.symm ≪≫ (isoOfQuasiIsoAt (C.πTruncGE e) i).symm)
  refine ⟨C.πTruncGE e ≫ e₁.hom ≫ e₃.hom, inferInstance, inferInstance⟩

/-- The successive good truncation quotient admits a quasi-isomorphism
onto the original homology in the cutoff degree. -/
theorem good_tail_quotient_epi_quasiIso {R : Type u} [CommRing R] (C : Complex R) (i : ℤ)
    (h : ∀ j < i, IsZero (C.X j)) :
    let S := C.shortComplexTruncLE (tailEmbedding (i + 1))
    ∃ f : S.X₃ ⟶ (HomologicalComplex.single (ModuleCat.{u} R) (.down ℤ) i).obj (C.homology i),
      Epi f ∧ QuasiIso f := by
  let e := tailEmbedding (i + 1)
  let S := C.shortComplexTruncLE e
  have hs := C.shortComplexTruncLE_shortExact e
  obtain ⟨⟨eH⟩, hq⟩ :=
    good_tail_quotient_homology C i (fun j hj ↦ (HomologicalComplex.exactAt_iff _ _).mpr
      (ShortComplex.exact_of_isZero_X₂ _ (h j hj)))
  have hl (j : ℤ) (hj : j < i) : IsZero (S.X₃.X j) := by
    have := ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hs j).epi_g
    exact IsZero.of_epi (S.g.f j) (h j hj)
  obtain ⟨f, hf, hqf⟩ := single_homology_epi_quasiIso S.X₃ i hl
    (fun j hj ↦ hq j (ne_of_gt hj))
  let T := HomologicalComplex.single (ModuleCat.{u} R) (.down ℤ) i
  exact ⟨f ≫ (T.mapIso eH.symm).hom, inferInstance, inferInstance⟩

/-- Left tensoring by a lower-bounded flat complex preserves an epimorphic
quasi-isomorphism with lower-bounded source. -/
theorem tensor_total_quasiIso_of_epi {R : Type u} [CommRing R]
    (F : Complex R) {C D : Complex R} (f : C ⟶ D) [Epi f] [QuasiIso f]
    (a b : ℤ) (hF : ∀ i < a, IsZero (F.X i)) (hC : ∀ i < b, IsZero (C.X i))
    (flatF : ∀ i, Module.Flat R (F.X i)) :
    QuasiIso (HomologicalComplex.tensorHom (𝟙 F) f) := by
  let S := ShortComplex.kernelSequence f
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact f)
    (show Mono (kernel.ι f) from inferInstance) (show Epi f from inferInstance)
  have hz (i : ℤ) (hi : i < b) : IsZero (S.X₁.X i) := by
    have := ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS i).mono_f
    exact IsZero.of_mono (S.f.f i) (hC i hi)
  exact tensor_total_quasiIso_of_epi_quasiIso F S a b hF hz flatF hS (show QuasiIso f from inferInstance)

private abbrev singleComplex {R : Type u} [CommRing R] (i : ℤ) (M : ModuleCat.{u} R) :
    Complex R := (HomologicalComplex.single (ModuleCat.{u} R) (.down ℤ) i).obj M

private def singleTensorHomologyIso {R : Type u} [CommRing R] (F : Complex R) (i : ℤ)
    {M N : ModuleCat.{u} R} (e : M ≅ N) :
    tensorTotal F (singleComplex i M) ≅ tensorTotal F (singleComplex i N) :=
  (MonoidalCategory.tensorLeft F).mapIso
    ((HomologicalComplex.single (ModuleCat.{u} R) (.down ℤ) i).mapIso e)

private theorem tensor_total_isZero_right {R : Type u} [CommRing R]
    (F C : Complex R) (hC : IsZero C) : IsZero (tensorTotal F C) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  have hz := (HomologicalComplex.eval (ModuleCat.{u} R) (.down ℤ) q).map_isZero hC
  exact ((MonoidalCategory.tensorLeft (F.X p)).map_isZero hz).eq_of_src _ _

/-- The Euler sum of the tensor total is the sum of the Euler sums of
the homology layers. The layer in degree `j` is placed in degree `j`
before tensoring. -/
theorem tensor_total_euler_eq_sum_layers {R : Type u} [CommRing R]
    (F : Complex R) (hF : Bounded F) (flatF : ∀ i, Module.Flat R (F.X i))
    (k : ℕ) (b : ℤ) (C : Complex R)
    (hC : ∀ j, j < b ∨ b + k ≤ j → IsZero (C.X j))
    (hfin : ∀ j i, IsFiniteLength R ((tensorTotal F (singleComplex j (C.homology j))).homology i)) :
    (∀ i, IsFiniteLength R ((tensorTotal F C).homology i)) ∧
    homologyLengthEuler (tensorTotal F C) =
      ∑ j ∈ Finset.range k,
        homologyLengthEuler (tensorTotal F (singleComplex (b + j) (C.homology (b + j)))) := by
  induction k generalizing C b with
  | zero =>
    have hzero : IsZero C := by
      apply (IsZero.iff_id_eq_zero _).mpr
      ext i : 1
      exact (hC i (by omega)).eq_of_src _ _
    have hT := tensor_total_isZero_right F C hzero
    have hz (i : ℤ) : Subsingleton ((tensorTotal F C).homology i) :=
      ModuleCat.isZero_iff_subsingleton.mp
        ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.down ℤ) i).map_isZero hT)
    refine ⟨fun i ↦ by have := hz i; exact .of_subsingleton, ?_⟩
    unfold homologyLengthEuler
    simp only [Finset.range_zero, Finset.sum_empty]
    have hz' : (fun i : ℤ ↦ (i.negOnePow : ℤ) *
        ((Module.length R ((tensorTotal F C).homology i)).toNat : ℤ)) = 0 := by
      funext i
      have := hz i
      simp
    rw [hz']
    exact finsum_zero
  | succ k ih =>
    let e := tailEmbedding (b + 1)
    let S := C.shortComplexTruncLE e
    have hs : S.ShortExact := C.shortComplexTruncLE_shortExact e
    have hd (i : ℤ) := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hs i
    have hb₁ (i : ℤ) (hi : i < b + 1 ∨ (b + 1) + k ≤ i) : IsZero (S.X₁.X i) := by
      rcases hi with hi | hi
      · exact (C.truncLE e).isZero_X_of_isStrictlySupported e i
          (fun m hm ↦ (not_le_of_gt hi) (tailEmbedding_mem_range.mp ⟨m, hm⟩))
      · have := (hd i).mono_f
        exact IsZero.of_mono (S.f.f i) (hC i (.inr (by omega)))
    have hb₃ (i : ℤ) (hi : i < b ∨ b + (k + 1 : ℕ) ≤ i) : IsZero (S.X₃.X i) := by
      have := (hd i).epi_g
      exact IsZero.of_epi (S.g.f i) (hC i hi)
    have iso₁ (j : ℤ) (hj : b + 1 ≤ j) : S.X₁.homology j ≅ C.homology j := by
      have hex := tailEmbedding_mem_range.mpr hj
      let m := hex.choose
      have hm : e.f m = j := hex.choose_spec
      have : QuasiIsoAt S.f j := C.quasiIsoAt_ιTruncLE e hm
      exact isoOfQuasiIsoAt S.f j
    have hf₁ (j i : ℤ) :
        IsFiniteLength R ((tensorTotal F (singleComplex j (S.X₁.homology j))).homology i) := by
      by_cases h : b + 1 ≤ j
      · let iso := singleTensorHomologyIso F j (iso₁ j h).symm
        exact (((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.down ℤ) i).mapIso
          iso).toLinearEquiv).isFiniteLength (hfin j i)
      · have hs₀ : IsZero ((S.X₁.sc j).X₂) := hb₁ j (.inl (lt_of_not_ge h))
        have hz : IsZero (S.X₁.homology j) := ((HomologicalComplex.exactAt_iff S.X₁ j).mpr
          (ShortComplex.exact_of_isZero_X₂ _ hs₀)).isZero_homology
        have hz' := tensor_total_isZero_right F _
          ((HomologicalComplex.single (ModuleCat.{u} R) (.down ℤ) j).map_isZero hz)
        have : Subsingleton ((tensorTotal F (singleComplex j (S.X₁.homology j))).homology i) :=
          ModuleCat.isZero_iff_subsingleton.mp
            ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.down ℤ) i).map_isZero hz')
        exact .of_subsingleton
    obtain ⟨hfleft, hleft⟩ := ih (b + 1) S.X₁ hb₁ hf₁
    obtain ⟨f, hf, hq⟩ := good_tail_quotient_epi_quasiIso C b (fun j hj ↦ hC j (.inl hj))
    obtain ⟨a, z, hFb⟩ := hF
    have htf : QuasiIso (HomologicalComplex.tensorHom (𝟙 F) f) :=
      tensor_total_quasiIso_of_epi F f a b (fun j hj ↦ hFb j (.inl hj))
        (fun j hj ↦ hb₃ j (.inl hj)) flatF
    have hfright (j) : IsFiniteLength R ((tensorTotal F S.X₃).homology j) :=
      (isoOfQuasiIsoAt (HomologicalComplex.tensorHom (𝟙 F) f) j).toLinearEquiv.symm.isFiniteLength
        (hfin b j)
    have hright : homologyLengthEuler (tensorTotal F S.X₃) =
        homologyLengthEuler (tensorTotal F (singleComplex b (C.homology b))) := by
      unfold homologyLengthEuler
      congr 1
      funext j
      exact congrArg (fun m : ℕ∞ ↦ (j.negOnePow : ℤ) * (m.toNat : ℤ))
        ((isoOfQuasiIsoAt (HomologicalComplex.tensorHom (𝟙 F) f) j).toLinearEquiv.length_eq)
    obtain ⟨hfmid, hmid⟩ := tensor_total_euler_add_right F S ⟨a, z, hFb⟩
      ⟨b + 1, b + k, fun j hj ↦ hb₁ j (by omega)⟩
      ⟨b, b + k + 1, fun j hj ↦ hC j (by omega)⟩
      ⟨b, b + k + 1, fun j hj ↦ hb₃ j (by omega)⟩ flatF hs hfleft hfright
    refine ⟨hfmid, ?_⟩
    change homologyLengthEuler (tensorTotal F C) = _ at hmid
    rw [hmid, hleft, hright, Finset.sum_range_succ', Nat.cast_zero, add_zero]
    refine congrArg (fun m : ℤ ↦ m +
      homologyLengthEuler (tensorTotal F (singleComplex b (C.homology b)))) ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : b + 1 + (j : ℤ) = b + ((j + 1 : ℕ) : ℤ) := by omega
    simp only [← hj]
    exact homologyLengthEuler_eq_of_iso
      (singleTensorHomologyIso F _ (iso₁ _ (by omega)))

private def singleTensorSummandIso {R : Type u} [CommRing R] (F : Complex R)
    (i j : ℤ) (M : ModuleCat.{u} R) :
    (MonoidalCategory.tensorLeft (F.X (j - i))).obj ((singleComplex i M).X i) ≅
      (tensorTotal F (singleComplex i M)).X j := by
  classical
  let S := singleComplex i M
  let T := MonoidalCategory.curriedTensor (ModuleCat.{u} R)
  let c := ComplexShape.down ℤ
  let h : c.π c c (j - i, i) = j := by change j - i + i = j; omega
  let U := (T.obj (F.X (j - i))).obj (S.X i)
  let f := HomologicalComplex.ιMapBifunctor F S T c (j - i) i j h
  let g (p q : ℤ) (hpq : c.π c c (p, q) = j) : (T.obj (F.X p)).obj (S.X q) ⟶ U :=
    if hq : q = i then eqToHom (by
      subst q
      change p + i = j at hpq
      have hp : p = j - i := by omega
      subst p
      rfl)
    else 0
  refine ⟨f, HomologicalComplex.mapBifunctorDesc g, ?_, ?_⟩
  · dsimp [f]
    rw [HomologicalComplex.ι_mapBifunctorDesc]
    simp [g]
    rfl
  · apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q hpq
    rw [HomologicalComplex.ι_mapBifunctorDesc_assoc, Category.comp_id]
    by_cases hq : q = i
    · subst q
      have hp : p = j - i := by change p + i = j at hpq; omega
      subst p
      simp [g, f]
      change 𝟙 U ≫ f = f
      simp
    · exact ((T.obj (F.X p)).map_isZero
        (HomologicalComplex.isZero_single_obj_X c i M q hq)).eq_of_src _ _

private def translateChainEmbedding (i : ℤ) : (ComplexShape.down ℤ).Embedding (.down ℤ) :=
  ComplexShape.embeddingDown'Add 1 i

private instance (i : ℤ) : (translateChainEmbedding i).IsRelIff := by
  change (ComplexShape.embeddingDown'Add (1 : ℤ) i).IsRelIff
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Tensoring in one degree translates the coefficient complex by that
degree. In this orientation the tensor sign on its differential is one. -/
private def tensor_total_single_iso {R : Type u} [CommRing R] (F : Complex R)
    (i : ℤ) (M : ModuleCat.{u} R) :
    (((MonoidalCategory.tensorRight M).mapHomologicalComplex (.down ℤ)).obj F).extend
        (translateChainEmbedding i) ≅ tensorTotal F (singleComplex i M) := by
  let c := ComplexShape.down ℤ
  let S := singleComplex i M
  let T := MonoidalCategory.curriedTensor (ModuleCat.{u} R)
  let K := ((MonoidalCategory.tensorRight M).mapHomologicalComplex c).obj F
  let e := translateChainEmbedding i
  have hn (j : ℤ) : e.f (j - i) = j := by change j - i + i = j; omega
  let hK (j : ℤ) :=
    (K.extendXIso e (hn j)) ≪≫
      (MonoidalCategory.tensorLeft (F.X (j - i))).mapIso
        (HomologicalComplex.singleObjXSelf c i M).symm
  refine HomologicalComplex.Hom.isoOfComponents (fun j ↦ hK j ≪≫
    singleTensorSummandIso F i j M) fun j k hjk ↦ ?_
  have hp (n : ℤ) : c.π c c (n - i, i) = n := by change n - i + i = n; omega
  have hjk' : c.Rel (j - i) (k - i) := by change k - i + 1 = j - i; change k + 1 = j at hjk; omega
  have h₂ : HomologicalComplex.mapBifunctor.d₂ F S T c (j - i) i k = 0 := by
    have hrel : c.Rel i (i - 1) := by change i - 1 + 1 = i; omega
    have hk : c.π c c (j - i, i - 1) = k := by
      change j - i + (i - 1) = k
      change k + 1 = j at hjk
      omega
    rw [HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ _ hrel _ hk]
    simp [S]
  dsimp only [Iso.trans_hom, hK, singleTensorSummandIso]
  rw [K.extend_d_eq e (hn j) (hn k)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂, h₂, add_zero,
    HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ hjk' _ _ (hp k)]
  have hsign : c.ε₁ c c (j - i, i) = 1 := rfl
  rw [hsign, one_smul]
  have hd : K.d (j - i) (k - i) = (T.map (F.d (j - i) (k - i))).app M := rfl
  have hs (n : ℤ) : ((MonoidalCategory.tensorLeft (F.X (n - i))).mapIso
      (HomologicalComplex.singleObjXSelf c i M).symm).hom =
      (T.obj (F.X (n - i))).map (HomologicalComplex.singleObjXSelf c i M).inv := rfl
  rw [hd, hs j, hs k]
  have hcomm := (T.map (F.d (j - i) (k - i))).naturality
    (HomologicalComplex.singleObjXSelf c i M).inv
  simpa only [Category.assoc, S, T, c] using congrArg (fun f ↦
    (K.extendXIso e (hn j)).hom ≫ f ≫ HomologicalComplex.ιMapBifunctor F S T c
      (k - i) i k (hp k)) hcomm


/-- Homology of the tensor with a module placed in one degree computes
the homology of the coefficient complex in the corresponding degree. -/
def tensor_total_single_homology {R : Type u} [CommRing R] (F : Complex R)
    (i j : ℤ) (M : ModuleCat.{u} R) :
    (tensorTotal F (singleComplex i M)).homology j ≅
      (((MonoidalCategory.tensorRight M).mapHomologicalComplex (.down ℤ)).obj F).homology (j - i) :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.down ℤ) j).mapIso
    (tensor_total_single_iso F i M).symm) ≪≫
  HomologicalComplex.extendHomologyIso _ (translateChainEmbedding i)
    (show (translateChainEmbedding i).f (j - i) = j from by change j - i + i = j; omega)

open private explicitHomologyEquiv coefficientRestrictionIso extendedTermZero resolutionProjective
  tensorResolutionHomology nonnegativeTensor
  from MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.SupportedEulerPairing

open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport (torRightEquiv tor_finite_length)

private def tensor_single_tor_equiv {R : Type u} [CommRing R]
    (L M : ModuleCat.{u} R) (Q : LeftResolution R L)
    (hQ : ∀ j, Module.Free R ((extendNonnegativeChain Q.complex).X j))
    (i : ℤ) (j : ℕ) :
    (tensorTotal (extendNonnegativeChain Q.complex) (singleComplex i M)).homology (i + j) ≃ₗ[R]
      Tor M L j := by
  let F := extendNonnegativeChain Q.complex
  let c := ComplexShape.down ℤ
  let K := ((MonoidalCategory.tensorLeft M).mapHomologicalComplex c).obj F
  let s := tensor_total_single_homology F i (i + j) M
  let b := ((BraidedCategory.curriedBraidingNatIso (ModuleCat.{u} R)).app M).symm
  let e := (NatIso.mapHomologicalComplex b c).app F
  have hj : i + (j : ℤ) - i = j := by omega
  let z := (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) c (j : ℤ)).mapIso e
  have hK : P103.Specs.Ch10.Complexes.SupportedIn K (Set.Ici 0) := by
    intro k hk
    exact ModuleCat.isZero_iff_subsingleton.mp
      ((MonoidalCategory.tensorLeft M).map_isZero (extendedTermZero Q.complex k (by simpa using hk)))
  let r := P103.Ch11.TorBalance.restrictionHomologyEquiv K hK j
  let g := coefficientRestrictionIso M L Q
  let m := LinearEquiv.ofBijective _ (P103.Ch11.TorBalance.quasiIsomorphism_of_iso_any g j)
  exact (s ≪≫ eqToIso (congrArg (fun k ↦
    (((MonoidalCategory.tensorRight M).mapHomologicalComplex c).obj F).homology k) hj) ≪≫ z).toLinearEquiv.trans
      ((explicitHomologyEquiv K (j : ℤ)).trans (r.symm.trans (m.trans
        (torRightEquiv M L Q (resolutionProjective Q hQ) j).symm)))

private theorem tensor_single_homology_zero_below {R : Type u} [CommRing R]
    (L M : ModuleCat.{u} R) (Q : LeftResolution R L) (i k : ℤ) (h : k < i) :
    IsZero ((tensorTotal (extendNonnegativeChain Q.complex) (singleComplex i M)).homology k) := by
  let F := extendNonnegativeChain Q.complex
  let V := ((MonoidalCategory.tensorRight M).mapHomologicalComplex (.down ℤ)).obj F
  have hz : IsZero (V.X (k - i)) := (MonoidalCategory.tensorRight M).map_isZero
    (extendedTermZero Q.complex (k - i) (by omega))
  have he : V.ExactAt (k - i) :=
    (HomologicalComplex.exactAt_iff _ _).mpr (ShortComplex.exact_of_isZero_X₂ _ hz)
  exact he.isZero_homology.of_iso (tensor_total_single_homology F i k M)

private theorem tensor_single_euler {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (L M : ModuleCat.{u} R) [Module.Finite R L] [Module.Finite R M]
    (Q : LeftResolution R L) (hQ : ∀ j, Module.Free R ((extendNonnegativeChain Q.complex).X j))
    (i : ℤ) (n : ℕ) (hn : (IsLocalRing.maximalIdeal R).spanFinrank ≤ n)
    (hs : Module.support R M ∩ Module.support R L ⊆ {IsLocalRing.closedPoint R}) :
    (∀ j, IsFiniteLength R ((tensorTotal (extendNonnegativeChain Q.complex)
      (singleComplex i M)).homology j)) ∧
    homologyLengthEuler (tensorTotal (extendNonnegativeChain Q.complex) (singleComplex i M)) =
      (i.negOnePow : ℤ) * cutoffEuler M L n := by
  classical
  let K := tensorTotal (extendNonnegativeChain Q.complex) (singleComplex i M)
  have hlen (j : ℕ) : Module.length R (K.homology (i + j)) = Module.length R (Tor M L j) :=
    (tensor_single_tor_equiv L M Q hQ i j).length_eq
  have hzero (k : ℤ) (hk : k < i) : Module.length R (K.homology k) = 0 :=
    Module.length_eq_zero_iff.mpr
      (ModuleCat.isZero_iff_subsingleton.mp (tensor_single_homology_zero_below L M Q i k hk))
  have hvan (j : ℕ) (hj : n < j) : Subsingleton (Tor M L j) :=
    tor_vanishes_above M L _ (ringKrullDim_eq_regularLocalDimension R) j (hn.trans_lt hj)
  constructor
  · intro k
    apply Module.length_ne_top_iff.mp
    by_cases hk : k < i
    · rw [hzero k hk]
      exact ENat.zero_ne_top
    · have he : k = i + ((k - i).toNat : ℤ) := by omega
      change Module.length R (K.homology k) ≠ ⊤
      rw [he, hlen]
      exact Module.length_ne_top_iff.mpr (tor_finite_length M L hs _)
  · let f (k : ℤ) := (k.negOnePow : ℤ) * ((Module.length R (K.homology k)).toNat : ℤ)
    let e : ℤ ≃ ℤ := Equiv.addLeft i
    let s : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
    have hsupport : Function.support (fun j ↦ f (e j)) ⊆
        ↑((Finset.range (n + 1)).map s) := by
      intro j hj
      by_cases h : j < 0
      · have hi : e j < i := by change i + j < i; omega
        exfalso
        exact hj (by simp [f, hzero _ hi])
      · have hEq : j = (j.toNat : ℤ) := by omega
        suffices ht : j.toNat < n + 1 by
          exact Finset.mem_map.mpr ⟨j.toNat, Finset.mem_range.mpr ht, hEq.symm⟩
        by_contra hn'
        have hv := hvan j.toNat (by omega)
        exfalso
        exact hj (by
          change (e j).negOnePow.val * ((Module.length R (K.homology (e j))).toNat : ℤ) = 0
          change ((i + j).negOnePow : ℤ) * ((Module.length R (K.homology (i + j))).toNat : ℤ) = 0
          rw [hEq, hlen, Module.length_eq_zero]
          simp)
    change (∑ᶠ j, f j) = _
    rw [← finsum_comp_equiv (f := f) e, finsum_eq_sum_of_support_subset _ hsupport, Finset.sum_map]
    unfold cutoffEuler CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.Specs.cutoffEuler
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change ((i + (j : ℤ)).negOnePow : ℤ) * ((Module.length R (K.homology (i + j))).toNat : ℤ) = _
    rw [hlen, Int.negOnePow_add, Units.val_mul, Int.coe_negOnePow_natCast]
    exact mul_assoc _ _ _

private theorem left_iterated_euler_eq_total {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (M N L : ModuleCat.{u} R) [Module.Finite R M] [Module.Finite R N] [Module.Finite R L]
    (P : LeftResolution R M) (Q : LeftResolution R N) (T : LeftResolution R L)
    (hP : BoundedFiniteFree (extendNonnegativeChain P.complex))
    (hQ : BoundedFiniteFree (extendNonnegativeChain Q.complex))
    (hT : BoundedFiniteFree (extendNonnegativeChain T.complex))
    (n : ℕ) (hn : (IsLocalRing.maximalIdeal R).spanFinrank ≤ n)
    (h : Module.support R M ∩ Module.support R N ∩ Module.support R L ⊆
      {IsLocalRing.closedPoint R}) :
    homologyLengthEuler (tensorTotal (extendNonnegativeChain T.complex)
      (tensorTotal (extendNonnegativeChain P.complex) (extendNonnegativeChain Q.complex))) =
        iteratedTorEuler n M N L := by
  classical
  let C := tensorTotal (extendNonnegativeChain P.complex) (extendNonnegativeChain Q.complex)
  let F := extendNonnegativeChain T.complex
  have hneg := nonnegativeTensor (extendNonnegativeChain P.complex)
    (extendNonnegativeChain Q.complex) (extendedTermZero P.complex) (extendedTermZero Q.complex)
  have eh (j : ℕ) : C.homology (j : ℤ) ≃ₗ[R] Tor M N j :=
    (tensorResolutionHomology M N P Q hQ.2.1 j).some
  have ehneg (j : ℤ) (hj : j < 0) : Subsingleton (C.homology j) := by
    apply ModuleCat.isZero_iff_subsingleton.mp
    exact ((HomologicalComplex.exactAt_iff C j).mpr
      (ShortComplex.exact_of_isZero_X₂ _ (hneg j hj))).isZero_homology
  have hfinite (j : ℤ) : Module.Finite R (C.homology j) := by
    by_cases hj : 0 ≤ j
    · have := tor_finite M N j.toNat
      rw [← Int.toNat_of_nonneg hj]
      exact Module.Finite.equiv (eh j.toNat).symm
    · have := ehneg j (lt_of_not_ge hj)
      infer_instance
  have hisol (j : ℤ) : Module.support R (C.homology j) ∩ Module.support R L ⊆
      {IsLocalRing.closedPoint R} := by
    by_cases hj : 0 ≤ j
    · rw [← Int.toNat_of_nonneg hj, (eh j.toNat).support_eq]
      exact (Set.inter_subset_inter_left _ (tor_support M N j.toNat)).trans h
    · have := ehneg j (lt_of_not_ge hj)
      rw [Module.support_eq_empty, Set.empty_inter]
      exact Set.empty_subset _
  have hsingle (j : ℤ) :=
    @tensor_single_euler R _ _ L (C.homology j) _ (hfinite j) T hT.2.1 j n hn (hisol j)
  obtain ⟨a, b, hC⟩ := tensorBounded _ _ hP.1 hQ.1
  let k := max n b.toNat + 1
  have hk : n + 1 ≤ k := Nat.succ_le_succ (le_max_left _ _)
  have hcb (j : ℤ) (hj : j < 0 ∨ (k : ℤ) ≤ j) : IsZero (C.X j) := by
    rcases hj with hj | hj
    · exact hneg j hj
    · have hb : b.toNat ≤ max n b.toNat := le_max_right _ _
      exact hC j (.inr (by dsimp [k] at hj; omega))
  have flatF (j : ℤ) : Module.Flat R (F.X j) := by
    have := hT.2.1 j
    infer_instance
  have ht := (tensor_total_euler_eq_sum_layers F hT.1 flatF k 0 C
    (fun j hj ↦ hcb j (by simpa using hj))
    (fun j i ↦ (hsingle j).1 i)).2
  simp only [zero_add] at ht
  change homologyLengthEuler (tensorTotal F C) = _
  rw [ht, iteratedTorEuler]
  have hstep (j : ℕ) :
      homologyLengthEuler (tensorTotal F (singleComplex (j : ℤ) (C.homology (j : ℤ)))) =
      ∑ i ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ j * (-1 : ℤ) ^ i) * (Module.length R (iteratedTor M N L j i)).toNat := by
    rw [(hsingle (j : ℤ)).2, Int.coe_negOnePow_natCast]
    unfold cutoffEuler CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.Specs.cutoffEuler
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have htransport := (tor_congr (M := C.homology (j : ℤ))
      (M' := ModuleCat.of R (Tor M N j)) (N := L) (N' := L)
        (eh j) (LinearEquiv.refl _ _) i).length_eq
    change (-1 : ℤ)^j * ((-1 : ℤ)^i *
      (Module.length R (Tor (C.homology (j : ℤ)) L i)).toNat) = _
    rw [htransport, mul_assoc]
  simp only [hstep]
  symm
  apply Finset.sum_subset (Finset.range_mono hk)
  intro j _ hj
  have hj' : n < j := by simpa [Finset.mem_range, Nat.lt_succ_iff, not_le] using hj
  have : Subsingleton (Tor M N j) :=
    tor_vanishes_above M N _ (ringKrullDim_eq_regularLocalDimension R) j (hn.trans_lt hj')
  apply Finset.sum_eq_zero
  intro i _
  have hu : Module.support R (iteratedTor M N L j i) ⊆ Module.support R (Tor M N j) :=
    (tor_support (ModuleCat.of R (Tor M N j)) L i).trans Set.inter_subset_left
  rw [show Module.support R (Tor M N j) = ∅ from Module.support_eq_empty] at hu
  have : Subsingleton (iteratedTor M N L j i) :=
    Module.support_eq_empty_iff.mp (Set.subset_empty_iff.mp hu)
  simp


end TensorComplex

private theorem finite_closedModule_stalk {Z : Scheme.{u}} [IsLocallyNoetherian P]
    (i : Z ⟶ P) [IsClosedImmersion i] (x : P) :
    Module.Finite (P.presheaf.stalk x) (stalkModule (closedModule i) x) := by
  by_cases h : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := h
    let R := P.presheaf.stalk (i z)
    let S := Z.presheaf.stalk z
    let : Algebra R S := (i.stalkMap z).hom.toAlgebra
    have : Module.Finite R S :=
      Module.Finite.of_surjective (Algebra.linearMap R S) (i.stalkMap_surjective z)
    exact Module.Finite.of_surjective (closedModuleStalkEquiv i z).symm.toLinearMap
      (closedModuleStalkEquiv i z).symm.surjective
  · have hn : x ∉ moduleSupport (closedModule i) :=
      (SchemeFoundations.ChowCycleGroups.closedModuleSupport i).symm ▸ h
    have : Subsingleton (stalkModule (closedModule i) x) :=
      not_nontrivial_iff_subsingleton.mp hn
    infer_instance

/-- The local homological identity needed after extracting the two nested
Tor expansions. The cutoff may exceed the embedding dimension. -/
private def LocalEulerAssociativity : Prop :=
  ∀ {R : Type u} [CommRing R] [IsRegularLocalRing R] (n : ℕ)
    (M N L : ModuleCat.{u} R) [Module.Finite R M] [Module.Finite R N] [Module.Finite R L],
    (IsLocalRing.maximalIdeal R).spanFinrank ≤ n →
    Module.support R M ∩ Module.support R N ∩ Module.support R L ⊆
      {IsLocalRing.closedPoint R} →
    iteratedTorEuler n M N L = iteratedTorEuler n N L M

/-- The geometric reduction to the Euler-length identity over a regular
local ring. -/
private theorem associativity_of_local_euler
    (product : coherentProductType.{u}) (tor : coherentTorType.{u})
    (addLeft : cycleProductAddLeftType.{u}) (addRight : cycleProductAddRightType.{u})
    (symm : cycleProductSymmType.{u}) (smoothStalk : smoothStalksType.{u})
    (localEuler : LocalEulerAssociativity.{u}) :
    associativityType.{u} := by
  intro k _ _ P _ p _ _ _ n hn r s t a b c hab _ hbc habc
  let : IsNoetherian P := SchemeFoundations.ChowCycleGroups.finiteTypeNoetherian p
  change CyclesMeetProperly n (cycleProduct n a b) c ∧
    CyclesMeetProperly n a (cycleProduct n b c) ∧
    toCycle (cycleProduct n (cycleProduct n a b) c) =
      toCycle (cycleProduct n a (cycleProduct n b c)) ∧ _
  obtain ⟨hl, hr⟩ := nestedProperness n a b c habc
  refine ⟨hl, hr, ?_, nested_eq_zero_of_disjoint n a b c⟩
  refine associativity_of_generators addLeft addRight n a b c ?_
  intro v hv w hw y hy
  let U := closedModule (reducedClosureι v.1)
  let V := closedModule (reducedClosureι w.1)
  let W := closedModule (reducedClosureι y.1)
  have hU : IsCoherent U := SchemeFoundations.ChowCycleGroups.closedModuleCoherent _
  have hV : IsCoherent V := SchemeFoundations.ChowCycleGroups.closedModuleCoherent _
  have hW : IsCoherent W := SchemeFoundations.ChowCycleGroups.closedModuleCoherent _
  have hsU := reducedClosure_moduleSupport (P := P) v.1
  have hsV := reducedClosure_moduleSupport (P := P) w.1
  have hsW := reducedClosure_moduleSupport (P := P) y.1
  have hdUV : topologicalKrullDim ↥(moduleSupport U ∩ moduleSupport V) ≤ dimBound (r + s - n) := by
    change topologicalKrullDim ↥(moduleSupport (closedModule (reducedClosureι v.1)) ∩
      moduleSupport (closedModule (reducedClosureι w.1))) ≤ _
    rw [hsU, hsV]
    exact (properIn_iff_dim (isClosed_closure.inter isClosed_closure)).mp (hab v hv w hw)
  have hdVW : topologicalKrullDim ↥(moduleSupport V ∩ moduleSupport W) ≤ dimBound (s + t - n) := by
    change topologicalKrullDim ↥(moduleSupport (closedModule (reducedClosureι w.1)) ∩
      moduleSupport (closedModule (reducedClosureι y.1))) ≤ _
    rw [hsV, hsW]
    exact (properIn_iff_dim (isClosed_closure.inter isClosed_closure)).mp (hbc w hw y hy)
  have hdUVW : topologicalKrullDim ↥(moduleSupport U ∩ moduleSupport V ∩ moduleSupport W) ≤
      dimBound (r + s - n + t - n) := by
    apply le_trans (dimension_le_of_subset (T := cycleSupport a ∩ cycleSupport b ∩ cycleSupport c) ?_)
      ((properIn_iff_dim (((cycleSupport_closed a).inter (cycleSupport_closed b)).inter
        (cycleSupport_closed c))).mp habc)
    intro z hz
    exact ⟨⟨closure_subset_cycleSupport a hv (hsU ▸ hz.1.1),
      closure_subset_cycleSupport b hw (hsV ▸ hz.1.2)⟩,
      closure_subset_cycleSupport c hy (hsW ▸ hz.2)⟩
  have he : s + t - (n : ℤ) + r - n = r + s - n + t - n := by ring
  have hdVWU : topologicalKrullDim ↥(moduleSupport V ∩ moduleSupport W ∩ moduleSupport U) ≤
      dimBound (s + t - n + r - n) := by
    rw [he]
    exact (dimension_le_of_subset (T := moduleSupport U ∩ moduleSupport V ∩ moduleSupport W)
      (fun _ hz ↦ ⟨⟨hz.2, hz.1.1⟩, hz.1.2⟩)).trans hdUVW
  ext z
  rw [symm n (Finsupp.single v 1) (cycleProduct n (Finsupp.single w 1) (Finsupp.single y 1)) z]
  by_cases hz : HasDimension (pointDim z) (r + s - n + t - n)
  · have hz' : HasDimension (pointDim z) (s + t - n + r - n) := he.symm ▸ hz
    rw [toCycle_apply_of_dim _ ⟨z, hz⟩, toCycle_apply_of_dim _ ⟨z, hz'⟩]
    obtain ⟨hfinite, hleft⟩ := coherent_nested_expansion product tor addLeft p n hn U V W r s t
      hU hV hW (reducedClosure_moduleSupport_dim v) (reducedClosure_moduleSupport_dim w)
      (reducedClosure_moduleSupport_dim y) hdUV hdUVW ⟨z, hz⟩
    obtain ⟨_, hright⟩ := coherent_nested_expansion product tor addLeft p n hn V W U s t r
      hV hW hU (reducedClosure_moduleSupport_dim w) (reducedClosure_moduleSupport_dim y)
      (reducedClosure_moduleSupport_dim v) hdVW hdVWU ⟨z, hz'⟩
    rw [moduleCycle_reducedClosure v, moduleCycle_reducedClosure w, moduleCycle_reducedClosure y]
      at hleft hright
    rw [hleft, hright]
    let R := P.presheaf.stalk z
    have : IsRegularLocalRing R := smoothStalk p z
    have : Module.Finite R (stalkModule U z) := finite_closedModule_stalk (reducedClosureι v.1) z
    have : Module.Finite R (stalkModule V z) := finite_closedModule_stalk (reducedClosureι w.1) z
    have : Module.Finite R (stalkModule W z) := finite_closedModule_stalk (reducedClosureι y.1) z
    have hsup := isolated_support_of_iterated_tor_zero
      (stalkModule U z) (stalkModule V z) (stalkModule W z) (hfinite 0 0)
    obtain ⟨d, h, e, hd, hh, _, hsum⟩ :=
      SchemeFoundations.IntegralSchemeDimension.stalk_dimension k P p z
    have hdn : d = n := by exact_mod_cast hd.symm.trans hn
    have hle : (IsLocalRing.maximalIdeal R).spanFinrank ≤ n := by
      have hcast : ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) =
          (h : WithBot ℕ∞) := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).trans hh
      have hh' : (IsLocalRing.maximalIdeal R).spanFinrank = h := by exact_mod_cast hcast
      omega
    exact localEuler n (stalkModule U z) (stalkModule V z) (stalkModule W z) hle hsup
  · have hz' : ¬ HasDimension (pointDim z) (s + t - n + r - n) := he.symm ▸ hz
    rw [toCycle_apply_of_not_dim _ _ hz, toCycle_apply_of_not_dim _ _ hz']

open CommutativeAlgebraNotes.Intersection (tensorTotal)
open P103.Specs.Ch10.Complexes (extendNonnegativeChain)

private theorem local_euler_associativity : LocalEulerAssociativity.{u} := by
  intro R _ _ n M N L _ _ _ hn h
  obtain ⟨P, hP⟩ := exists_bounded_free_left_resolution M
  obtain ⟨Q, hQ⟩ := exists_bounded_free_left_resolution N
  obtain ⟨T, hT⟩ := exists_bounded_free_left_resolution L
  have h' : Module.support R N ∩ Module.support R L ∩ Module.support R M ⊆
      {IsLocalRing.closedPoint R} := fun _ hx ↦ h ⟨⟨hx.2, hx.1.1⟩, hx.1.2⟩
  rw [← left_iterated_euler_eq_total M N L P Q T hP hQ hT n hn h,
      ← left_iterated_euler_eq_total N L M Q T P hQ hT hP n hn h']
  exact (tensor_total_euler_associative _ _ _).symm.trans
    (tensor_total_euler_cyclic _ _ _ |>.trans
      (tensor_total_euler_associative _ _ _))

/-- Associativity of the frozen proper cycle product, conditional on the
two-factor Tor cycle results. -/
theorem associativity_conditional (product : coherentProductType.{u})
    (tor : coherentTorType.{u}) (addLeft : cycleProductAddLeftType.{u})
    (addRight : cycleProductAddRightType.{u}) (symm : cycleProductSymmType.{u})
    (smoothStalk : smoothStalksType.{u}) : associativityType.{u} :=
  associativity_of_local_euler product tor addLeft addRight symm smoothStalk local_euler_associativity

end
end SchemeFoundations.AssociativityOfProperIntersections

universe v8_closure_143f494912464887_u0
theorem _root_.«SchemeFoundations».«AssociativityOfProperIntersections».«associativity» : _root_.«Specs».«SchemeFoundations».«AssociativityOfProperIntersections».«associativityType».{v8_closure_143f494912464887_u0} :=
  @_root_.«SchemeFoundations».«AssociativityOfProperIntersections».«associativity_conditional».{v8_closure_143f494912464887_u0} (@_root_.«SchemeFoundations».«ProperIntersectionTorCycle».«coherentProduct».{v8_closure_143f494912464887_u0}) (@_root_.«SchemeFoundations».«ProperIntersectionTorCycle».«coherentTor».{v8_closure_143f494912464887_u0}) (@_root_.«SchemeFoundations».«ProperIntersectionTorCycle».«cycleProductAddLeft».{v8_closure_143f494912464887_u0}) (@_root_.«SchemeFoundations».«ProperIntersectionTorCycle».«cycleProductAddRight».{v8_closure_143f494912464887_u0}) (@_root_.«SchemeFoundations».«ProperIntersectionTorCycle».«cycleProductSymm».{v8_closure_143f494912464887_u0}) (@_root_.«SchemeFoundations».«ProperIntersectionTorCycle».«smoothStalks».{v8_closure_143f494912464887_u0})
