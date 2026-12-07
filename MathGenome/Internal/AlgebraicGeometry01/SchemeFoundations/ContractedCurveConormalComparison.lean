import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ContractedCurveConormalComparison
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ContractedCurveCartierDegree
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierConormalFrameTransport
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NilpotentCartierThickeningLayers
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.Flat.Localization

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierConormalFrameTransport
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ContractedCurveCartierDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

noncomputable section

universe u

namespace SchemeFoundations.ContractedCurveConormalComparison

open Specs.SchemeFoundations.ContractedCurveConormalComparison
open Specs.SchemeFoundations.ContractingLinearSystem
open Specs.SchemeFoundations.NilpotentCartierThickeningLayers (thickening thickeningι)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (twist)
open Specs.SchemeFoundations.RelativeProjectiveSpace (projectiveSpace)
open DivisorSpecs (associatedModule)

theorem representedEffectiveDivisor_eq_conditional
    (h : Specs.SchemeFoundations.ContractedCurveCartierDegree.representedEffectiveDivisor_eqType.{u}) :
    representedEffectiveDivisor_eqType.{u} :=
  h

theorem selfIntersection_restrictionDegree_conditional
    (h : Specs.SchemeFoundations.ContractedCurveCartierDegree.selfIntersection_restrictionDegreeType.{u}) :
    selfIntersection_restrictionDegreeType.{u} :=
  h

theorem flatPullbackCartierEquations_conditional
    (h : Specs.SchemeFoundations.CartierConormalFrameTransport.flatPullbackCartierEquationsType.{u}) :
    flatPullbackCartierEquationsType.{u} :=
  h

set_option backward.isDefEq.respectTransparency false in
/-- A rational closed point is a closed immersion. -/
private theorem rationalPoint_isClosedImmersion {k : Type u} [Field k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of k)) (y : Spec (.of k) ⟶ Y)
    (hy : y ≫ q = 𝟙 _) (hc : IsClosed ({y (closedPoint k)} : Set Y)) :
    IsClosedImmersion y := by
  let r := Y.descResidueField (Scheme.stalkClosedPointTo y)
  have hs : Function.Surjective r.hom := by
    have hs' (f : Spec (.of k) ⟶ Spec (.of k)) (h : f = 𝟙 _) :
        Function.Surjective (Scheme.stalkClosedPointTo f).hom := by
      subst f
      let : IsIso (Scheme.stalkClosedPointTo (𝟙 (Spec (.of k)))) := by
        let c : Spec (CommRingCat.of k) := closedPoint k
        change IsIso ((𝟙 (Spec (.of k)) : Spec (.of k) ⟶ Spec (.of k)).stalkMap c ≫
          (stalkClosedPointIso (.of k)).hom)
        rw [Scheme.Hom.stalkMap_id]
        exact (inferInstance : IsIso (𝟙 _ ≫ (stalkClosedPointIso (.of k)).hom))
      exact (ConcreteCategory.bijective_of_isIso (Scheme.stalkClosedPointTo (𝟙 _))).2
    intro a
    obtain ⟨b, hb⟩ := hs' (y ≫ q) hy a
    refine ⟨Y.residue _ (q.stalkMap _ b), ?_⟩
    rw [← CommRingCat.comp_apply]
    change (Y.residue _ ≫ Y.descResidueField (Scheme.stalkClosedPointTo y)) _ = _
    rw [Scheme.residue_descResidueField]
    have he := Scheme.stalkClosedPointTo_comp y q
    exact (congrArg (fun f : (Spec (.of k)).presheaf.stalk ((y ≫ q) (closedPoint k)) ⟶
      CommRingCat.of k => f b) he).symm.trans hb
  let : IsIso r := (RingEquiv.ofBijective r.hom ⟨r.hom.injective, hs⟩).toCommRingCatIso.isIso_hom
  rw [IsClosedImmersion.iff_isPreimmersion]
  constructor
  · rw [← Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k Y y]
    have : IsIso (Spec.map r) := by
      change IsIso (Scheme.Spec.map r.op)
      infer_instance
    infer_instance
  · convert hc using 1
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      have : c = closedPoint k := Subsingleton.elim _ _
      simp [this]
    · intro hx
      exact ⟨closedPoint k, (Set.mem_singleton_iff.mp hx).symm⟩

/-- When a closed immersion from a reduced scheme has the support of an ideal,
its defining ideal is the radical of that ideal. -/
private theorem radical_eq_ker_of_support {X E : Scheme.{u}} (I : X.IdealSheafData)
    (i : E ⟶ X) [IsClosedImmersion i] [IsReduced E]
    (h : (I.support : Set X) = Set.range i) :
    I.radical = i.ker := by
  have hs : I.support = i.ker.support := by
    ext1
    rw [Scheme.Hom.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq, h]
  rw [← Scheme.IdealSheafData.vanishingIdeal_support, hs,
    Scheme.IdealSheafData.vanishingIdeal_support]
  ext U : 2
  rw [Scheme.IdealSheafData.radical_ideal, Scheme.Hom.ker_apply]
  exact ((RingHom.ker_isRadical_iff_reduced_of_surjective
    (i.app_surjective U U.2)).mpr inferInstance).radical

/-- The ideal of a reduced contracted curve is the radical of the scheme-theoretic fibre. -/
private theorem contractionFiber_radical {k : Type u} [Field k] {X E Y : Scheme.{u}}
    (i : E ⟶ X) [IsClosedImmersion i] [IsReduced E]
    (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y) (y : Spec (.of k) ⟶ Y)
    (h : IsContractionPoint i q g y) :
    (y.ker.comap g).radical = i.ker := by
  let : IsClosedImmersion y := rationalPoint_isClosedImmersion q y h.over h.closed
  apply radical_eq_ker_of_support _ i
  have hr : Set.range y = {y (closedPoint k)} := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      have : c = closedPoint k := Subsingleton.elim _ _
      simp [this]
    · intro hx
      exact ⟨closedPoint k, (Set.mem_singleton_iff.mp hx).symm⟩
  rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
    Scheme.Hom.support_ker, y.isClosedEmbedding.isClosed_range.closure_eq, hr, h.fiber]

set_option backward.isDefEq.respectTransparency false in
/-- The contracted curve itself survives passage to the spectrum of the local ring. -/
private theorem localCurve {k : Type u} [Field k] {X E Y : Scheme.{u}}
    (i : E ⟶ X) [IsClosedImmersion i] [IsReduced E]
    (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y) (y : Spec (.of k) ⟶ Y)
    (h : IsContractionPoint i q g y) :
    let z := y (closedPoint k)
    ∃ j : E ⟶ localModel g z,
      IsClosedImmersion j ∧ j ≫ pullback.fst g (Y.fromSpecStalk z) = i ∧
      j.ker = curveIdeal i g z := by
  let z := y (closedPoint k)
  let S := Spec (Y.presheaf.stalk z)
  let a := pullback.fst g (Y.fromSpecStalk z)
  let yA : Spec (.of k) ⟶ S := Spec.map (Scheme.stalkClosedPointTo y)
  let : IsClosedImmersion y := rationalPoint_isClosedImmersion q y h.over h.closed
  have hle : y.ker ≤ (i ≫ g).ker := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.le_map_iff_comap_le,
      ← contractionFiber_radical i q g y h]
    exact Scheme.IdealSheafData.le_radical _
  let l := IsClosedImmersion.lift y (i ≫ g) hle
  have he : i ≫ g = (l ≫ yA) ≫ Y.fromSpecStalk z := by
    rw [Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk, IsClosedImmersion.lift_fac]
  let j := pullback.lift i (l ≫ yA) he
  have hj : j ≫ a = i := pullback.lift_fst _ _ _
  have ha : Mono a := by
    change Mono (pullback.fst g (Y.fromSpecStalk z))
    infer_instance
  have pb : IsPullback j (𝟙 E) a i :=
    IsPullback.of_vert_isIso_mono ⟨by simpa using hj⟩
  have hje : j = pb.isoPullback.hom ≫ pullback.fst a i := pb.isoPullback_hom_fst.symm
  refine ⟨j, ?_, hj, ?_⟩
  · rw [hje]
    infer_instance
  · rw [hje, Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]

/-- Recover the specific closed subscheme from its first thickening, over the ambient scheme. -/
private theorem firstThickeningIso {W E : Scheme.{u}} (J : W.IdealSheafData)
    (j : E ⟶ W) [IsClosedImmersion j] (hj : j.ker = J) :
    ∃ e : E ≅ thickening J 1, e.hom ≫ thickeningι J 1 = j := by
  let i := thickeningι J 1
  have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (J ^ 1).subschemeι)
  have heq : i.ker = j.ker := by
    change (J ^ 1).subschemeι.ker = j.ker
    rw [Scheme.IdealSheafData.ker_subschemeι, pow_one, hj]
  let a := IsClosedImmersion.lift i j heq.le
  have ha : a ≫ i = j := IsClosedImmersion.lift_fac _ _ _
  have : IsIso a := IsClosedImmersion.isIso_of_ker_eq j i a ha heq.symm
  exact ⟨asIso a, ha⟩

theorem contractedCurve_firstThickeningOver_conditional :
    contractedCurve_firstThickeningOverType.{u} := by
  intro k _ X E Y i _ _ q g y hy
  obtain ⟨j, hjc, hjp, hj⟩ := localCurve i q g y hy
  let : IsClosedImmersion j := hjc
  obtain ⟨e, he⟩ := firstThickeningIso (curveIdeal i g (y (closedPoint k))) j hj
  exact ⟨e, by rw [← Category.assoc, he, hjp]⟩

private theorem flat_fromSpecStalk {X : Scheme.{u}} (z : X) : Flat (X.fromSpecStalk z) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hz, _⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show z ∈ (⊤ : X.Opens) from trivial) (⊤ : X.Opens).2
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hz]
  delta IsAffineOpen.fromSpecStalk
  let f := X.presheaf.germ U z hz
  have hf : Flat (Spec.map f) := (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (by
    let : Algebra Γ(X, U) (X.presheaf.stalk z) := f.hom.toAlgebra
    let := hU.isLocalization_stalk ⟨z, hz⟩
    exact IsLocalization.flat _ (hU.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl)
  let : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
  have hg : Flat hU.fromSpec := HasRingHomProperty.of_isOpenImmersion (P := @Flat)
    (f := hU.fromSpec) RingHom.Flat.containsIdentities
  exact @Flat.comp _ _ _ (Spec.map f) hU.fromSpec hf hg

set_option backward.isDefEq.respectTransparency false in
private theorem transport_to_thickening {k : Type u} [Field k] {X E T : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (i : E ⟶ X) (b : T ⟶ X)
    (eP : Over.mk (i ≫ p) ≅ projectiveSpace (Spec (.of k)) 1)
    (first : E ≅ T) (hfirst : first.hom ≫ b = i) (N : X.Modules)
    (c : (Scheme.Modules.pullback i).obj N ≅
      (Scheme.Modules.pullback eP.hom.left).obj (twist (.of k) 1 1)) :
    ∃ j : Over.mk (b ≫ p) ≅ projectiveSpace (Spec (.of k)) 1,
      Nonempty ((Scheme.Modules.pullback b).obj N ≅
        (Scheme.Modules.pullback j.hom.left).obj (twist (.of k) 1 1)) := by
  have hb : first.inv ≫ i = b :=
    (congrArg (fun v ↦ first.inv ≫ v) hfirst).symm.trans (first.inv_hom_id_assoc b)
  let o : Over.mk (b ≫ p) ≅ Over.mk (i ≫ p) :=
    Over.isoMk first.symm ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) hb))
  let j := o ≪≫ eP
  let F := Scheme.Modules.pullback first.inv
  let prep : F.obj ((Scheme.Modules.pullback i).obj N) ≅
      (Scheme.Modules.pullback b).obj N :=
    (Scheme.Modules.pullbackComp first.inv i).app N ≪≫ (Scheme.Modules.pullbackCongr hb).app N
  exact ⟨j, ⟨prep.symm ≪≫ F.mapIso c ≪≫
    (Scheme.Modules.pullbackComp first.inv eP.hom.left).app _⟩⟩

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
theorem contractedCurve_conormalTwist_conditional
    (flatEquations :
      Specs.SchemeFoundations.CartierConormalFrameTransport.flatPullbackCartierEquationsType.{u})
    (inverseConormal :
      Specs.SchemeFoundations.CartierConormalFrameTransport.inverseCartier_conormalIsoType.{u})
    (pullbackDual : Specs.SchemeFoundations.CartierConormalFrameTransport.pullback_cartier_dualType.{u})
    (inverseOnCurve :
      Specs.SchemeFoundations.ContractedCurveCartierDegree.inverseCartier_on_curveType.{u}) :
    contractedCurve_conormalTwistType.{u} := by
  intro k _ _ X E Y _ _ p _ hp hn i _ hE hself q g y _ _ _ hq hg _ hy
  obtain ⟨eP⟩ := hE
  obtain ⟨hIntegral, hI, D, hD, ⟨twistIso⟩⟩ := inverseOnCurve p hp hn i eP hself
  let : IsIntegral E := hIntegral
  let z := y (closedPoint k)
  let W := localModel g z
  let a := localToSurface g z
  let J := curveIdeal i g z
  let b := thickeningι J 1 ≫ a
  let : Flat (Y.fromSpecStalk z) := flat_fromSpecStalk z
  let : Flat a := inferInstanceAs (Flat (pullback.fst g (Y.fromSpecStalk z)))
  have hJ := (flatEquations a i.ker hI).1
  let : IsProper q := ProjectiveMorphismCalculus.isProper_of_classicallyProjective q hq
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  let : IsProper g := hg
  let : IsLocallyNoetherian W :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd g (Y.fromSpecStalk z))
  obtain ⟨L, e, hL, hframes⟩ := SchemeFoundations.NilpotentCartierThickeningLayers.conormalLine J hJ
  obtain ⟨c, hc⟩ := inverseConormal a hD e hframes
  have hComparison : IsCartierFrameComparison a i.ker D e c := hc
  obtain ⟨du⟩ := pullbackDual b D
  obtain ⟨first, hfirst⟩ := contractedCurve_firstThickeningOver_conditional i q g y hy
  have hfirst' : first.hom ≫ b = i := hfirst
  obtain ⟨j, ⟨twistOnThickening⟩⟩ := transport_to_thickening p i b eP first hfirst' _ twistIso
  exact ⟨hJ, hI, D, hD, L, e, hL, hframes, ⟨c.symm ≪≫ du⟩, ⟨c, hComparison⟩,
    j, ⟨c.symm ≪≫ twistOnThickening⟩⟩

end SchemeFoundations.ContractedCurveConormalComparison

universe v8_closure_e609d4489cba0910_u0
theorem _root_.«SchemeFoundations».«ContractedCurveConormalComparison».«contractedCurve_conormalTwist» : _root_.«Specs».«SchemeFoundations».«ContractedCurveConormalComparison».«contractedCurve_conormalTwistType».{v8_closure_e609d4489cba0910_u0} :=
  @_root_.«SchemeFoundations».«ContractedCurveConormalComparison».«contractedCurve_conormalTwist_conditional».{v8_closure_e609d4489cba0910_u0} (@_root_.«SchemeFoundations».«CartierConormalFrameTransport».«flatPullbackCartierEquations».{v8_closure_e609d4489cba0910_u0}) (@_root_.«SchemeFoundations».«CartierConormalFrameTransport».«inverseCartier_conormalIso».{v8_closure_e609d4489cba0910_u0}) (@_root_.«SchemeFoundations».«CartierConormalFrameTransport».«pullback_cartier_dual».{v8_closure_e609d4489cba0910_u0}) (@_root_.«SchemeFoundations».«ContractedCurveCartierDegree».«inverseCartier_on_curve».{v8_closure_e609d4489cba0910_u0})
theorem _root_.«SchemeFoundations».«ContractedCurveConormalComparison».«contractedCurve_firstThickeningOver» : _root_.«Specs».«SchemeFoundations».«ContractedCurveConormalComparison».«contractedCurve_firstThickeningOverType».{v8_closure_e609d4489cba0910_u0} :=
  @_root_.«SchemeFoundations».«ContractedCurveConormalComparison».«contractedCurve_firstThickeningOver_conditional».{v8_closure_e609d4489cba0910_u0}
theorem _root_.«SchemeFoundations».«ContractedCurveConormalComparison».«flatPullbackCartierEquations» : _root_.«Specs».«SchemeFoundations».«ContractedCurveConormalComparison».«flatPullbackCartierEquationsType».{v8_closure_e609d4489cba0910_u0} :=
  @_root_.«SchemeFoundations».«ContractedCurveConormalComparison».«flatPullbackCartierEquations_conditional».{v8_closure_e609d4489cba0910_u0} (@_root_.«SchemeFoundations».«CartierConormalFrameTransport».«flatPullbackCartierEquations».{v8_closure_e609d4489cba0910_u0})
theorem _root_.«SchemeFoundations».«ContractedCurveConormalComparison».«representedEffectiveDivisor_eq» : _root_.«Specs».«SchemeFoundations».«ContractedCurveConormalComparison».«representedEffectiveDivisor_eqType».{v8_closure_e609d4489cba0910_u0} :=
  @_root_.«SchemeFoundations».«ContractedCurveConormalComparison».«representedEffectiveDivisor_eq_conditional».{v8_closure_e609d4489cba0910_u0} (@_root_.«SchemeFoundations».«ContractedCurveCartierDegree».«representedEffectiveDivisor_eq».{v8_closure_e609d4489cba0910_u0})
theorem _root_.«SchemeFoundations».«ContractedCurveConormalComparison».«selfIntersection_restrictionDegree» : _root_.«Specs».«SchemeFoundations».«ContractedCurveConormalComparison».«selfIntersection_restrictionDegreeType».{v8_closure_e609d4489cba0910_u0} :=
  @_root_.«SchemeFoundations».«ContractedCurveConormalComparison».«selfIntersection_restrictionDegree_conditional».{v8_closure_e609d4489cba0910_u0} (@_root_.«SchemeFoundations».«ContractedCurveCartierDegree».«selfIntersection_restrictionDegree».{v8_closure_e609d4489cba0910_u0})
