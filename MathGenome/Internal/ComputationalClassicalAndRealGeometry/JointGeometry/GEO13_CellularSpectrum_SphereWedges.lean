import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CellularSpectrum_SphereWedges
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_Suspension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableChains
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.WedgeHomology
import Batteries.Tactic.OpenPrivate

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open JointGeometry.Spectra.Specs
open scoped unitInterval

universe u v

namespace JointGeometry.CellularSpectrum.SphereWedges

open private wedgeSpaceDesc wedgeSpaceProjection wedgeSpaceProjection_of
  wedgeSpaceProjection_of_ne from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges

private abbrev p202Family {J : Type u} (X : J → BasedSpace.{u}) :
    J → P202Specs.WedgeHomology.BasedSpace.{u} := fun i => ⟨(X i).space, (X i).point⟩

/-- Compare the two quotient presentations, including the extra point used for an empty family. -/
private def wedgeHomeomorph {J : Type u} (X : J → BasedSpace.{u}) :
    wedgeSpace X ≃ₜ P202Specs.WedgeHomology.Wedge (p202Family X) := by
  exact (by
    refine
      { toFun := Quot.lift (Quotient.mk (P202Specs.WedgeHomology.wedgeSetoid (p202Family X))) ?_
        invFun := Quotient.lift (Quot.mk (wedgeRel X)) ?_
        left_inv := ?_
        right_inv := ?_
        continuous_toFun := ?_
        continuous_invFun := ?_ }
    · rintro _ _ ⟨i, rfl, rfl⟩
      exact Quotient.sound (Or.inr ⟨rfl, trivial⟩)
    · intro a b h
      have base (p : P202Specs.WedgeHomology.Presentation (p202Family X))
          (hp : P202Specs.WedgeHomology.IsBase (p202Family X) p) :
          Quot.mk (wedgeRel X) p = (wedgeSpace X).point := by
        rcases p with ⟨⟨⟩⟩ | ⟨i, x⟩
        · rfl
        · exact Quot.sound ⟨i, congrArg (fun z : X i => (Sum.inr (Sigma.mk i z) : PUnit ⊕ (Σ j, X j))) hp, rfl⟩
      rcases h with h | ⟨ha, hb⟩
      · exact congrArg _ h
      · exact (base a ha).trans (base b hb).symm
    · exact fun a => Quot.inductionOn a (fun _ => rfl)
    · exact fun a => Quotient.inductionOn a (fun _ => rfl)
    · exact continuous_quot_lift _ continuous_quotient_mk'
    · exact continuous_quot_lift _ continuous_quot_mk)

private def finiteWedgeInclusion {J : Type u} (X : J → BasedSpace.{u}) (F : Finset J) :
    BasedMap (wedgeSpace (fun i : F => X i.val)) (wedgeSpace X) :=
  wedgeSpaceDesc fun i => wedgeInclusion X i.val

private def finiteWedgeRetraction {J : Type u} (X : J → BasedSpace.{u}) (F : Finset J) :
    BasedMap (wedgeSpace X) (wedgeSpace (fun i : F => X i.val)) := by
  classical
  exact wedgeSpaceDesc fun i => if hi : i ∈ F then
    wedgeInclusion (fun j : F => X j.val) ⟨i, hi⟩ else BasedMap.const _ _

private theorem finiteWedgeRetraction_on_summand {J : Type u} (X : J → BasedSpace.{u})
    (F : Finset J) {i : J} (hi : i ∈ F) (x : X i) :
    finiteWedgeRetraction X F (wedgeInclusion X i x) =
      wedgeInclusion (fun j : F => X j.val) ⟨i, hi⟩ x := by
  classical
  change (if h : i ∈ F then wedgeInclusion (fun j : F => X j.val) ⟨i, h⟩ else
    BasedMap.const (X i) (wedgeSpace (fun j : F => X j.val))) x = _
  rw [dite_eq_left hi]

private theorem finiteWedgeRetraction_inclusion {J : Type u} (X : J → BasedSpace.{u})
    (F : Finset J) (x : wedgeSpace (fun i : F => X i.val)) :
    finiteWedgeRetraction X F (finiteWedgeInclusion X F x) = x := by
  classical
  refine Quot.inductionOn x ?_
  rintro (_ | ⟨i, x⟩)
  · rfl
  · change finiteWedgeRetraction X F (wedgeInclusion X i.val x) =
      wedgeInclusion (fun j : F => X j.val) i x
    exact finiteWedgeRetraction_on_summand X F i.property x

/-- A compact part of the wedge is fixed by the projection onto some finite subwedge
followed by its inclusion. The same finite set can contain the supports of several chains. -/
private theorem finiteWedge_fixes_compact {J : Type u} (X : J → BasedSpace.{u})
    (hX : ∀ i, T1Space (X i)) (K : Set (wedgeSpace X)) (hK : IsCompact K) :
    ∃ F : Finset J, ∀ z ∈ K,
      finiteWedgeInclusion X F (finiteWedgeRetraction X F z) = z := by
  classical
  let H := JointGeometry.StableWedges.compact_wedge_finite_summands X hX K hK
  refine ⟨H.toFinset, ?_⟩
  intro z
  refine Quot.inductionOn z ?_
  rintro (_ | ⟨i, x⟩) hz
  · rfl
  · change wedgeInclusion X i x ∈ K at hz
    change finiteWedgeInclusion X H.toFinset
      (finiteWedgeRetraction X H.toFinset (wedgeInclusion X i x)) = wedgeInclusion X i x
    by_cases hx : x = (X i).point
    · rw [hx, (wedgeInclusion X i).point_eq, (finiteWedgeRetraction X _).point_eq,
        (finiteWedgeInclusion X _).point_eq]
    · have hi : i ∈ H.toFinset := H.mem_toFinset.mpr ⟨x, hx, hz⟩
      rw [finiteWedgeRetraction_on_summand X _ hi]
      rfl


open P202Specs.SingularChains
open JointGeometry.CellularSpectrum.Suspension.Specs (basedArrow homologyMapOf)
open Opposite
open scoped Simplicial

variable (R : Type v) [CommRing R]

private theorem finiteWedge_fixes_chain {J : Type u} (X : J → BasedSpace.{u})
    (hX : ∀ i, T1Space (X i)) (n : ℕ)
    (c : Chains R (wedgeSpace X).space n) :
    ∃ F : Finset J,
      (chainMap R R (basedArrow (finiteWedgeInclusion X F))).f n
        ((chainMap R R (basedArrow (finiteWedgeRetraction X F))).f n c) = c := by
  classical
  let A : BasedSpace.{u} := wedgeSpace X
  let K : Set A := ⋃ s ∈ c.support, Set.range (simplexEquiv A.space n s)
  have hK : IsCompact K :=
    c.support.isCompact_biUnion fun s _ => isCompact_range (simplexEquiv A.space n s).continuous
  obtain ⟨F, hF⟩ := finiteWedge_fixes_compact X hX K hK
  refine ⟨F, ?_⟩
  let p := basedArrow (finiteWedgeRetraction X F)
  let i := basedArrow (finiteWedgeInclusion X F)
  change ((chainMap R R p).f n ≫ (chainMap R R i).f n) c = c
  rw [← HomologicalComplex.comp_f, ← Functor.map_comp]
  conv_rhs => rw [← Finsupp.sum_single c]
  change Finsupp.lmapDomain R R ((TopCat.toSSet.map (p ≫ i)).app (op ⦋n⦌)) c = _
  conv_lhs => rw [← Finsupp.sum_single c]
  unfold Finsupp.sum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  congr 1
  apply (simplexEquiv A.space n).injective
  rw [P202.SingularChains.simplexEquiv_postcomp]
  ext a
  exact hF _ (Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hs, ⟨a, rfl⟩⟩⟩)

private theorem finiteWedge_fixes_reduced_chain {J : Type u} (X : J → BasedSpace.{u})
    (hX : ∀ i, T1Space (X i)) (n : ℕ)
    (c : (reducedComplex R R (wedgeSpace X).space).X (n : ℤ)) :
    ∃ F : Finset J,
      ((reducedFunctor R R).map (basedArrow (finiteWedgeInclusion X F))).f (n : ℤ)
        (((reducedFunctor R R).map (basedArrow (finiteWedgeRetraction X F))).f (n : ℤ) c) = c := by
  let e := reducedNonnegativeIso R R (wedgeSpace X).space n
  obtain ⟨F, hF⟩ := finiteWedge_fixes_chain R X hX n (e.hom c)
  refine ⟨F, e.toLinearEquiv.injective ?_⟩
  let p := basedArrow (finiteWedgeRetraction X F)
  let i := basedArrow (finiteWedgeInclusion X F)
  have hi := P202.GoodPairQuotient.reduced_map_degree R i n
  have hp := P202.GoodPairQuotient.reduced_map_degree R p n
  change ( ((reducedFunctor R R).map p).f (n : ℤ) ≫
    ((reducedFunctor R R).map i).f (n : ℤ) ≫ e.hom) c = e.hom c
  rw [hi]
  rw (config := {transparency := .default}) [← Category.assoc, hp, Category.assoc]
  exact hF

/-- Every ordinary reduced homology class of the weak wedge comes from an actual
finite subwedge. The retraction sends its representative to a cycle. -/
private theorem finiteWedge_fixes_homology {J : Type u} (X : J → BasedSpace.{u})
    (hX : ∀ i, T1Space (X i)) (n : ℕ)
    (x : reducedHomology R R (wedgeSpace X).space (n : ℤ)) :
    ∃ F : Finset J,
      homologyMapOf R (finiteWedgeInclusion X F) (n : ℤ)
        (homologyMapOf R (finiteWedgeRetraction X F) (n : ℤ) x) = x := by
  let C := reducedComplex R R (wedgeSpace X).space
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ (n : ℤ))).mp inferInstance x
  obtain ⟨F, hF⟩ := finiteWedge_fixes_reduced_chain R X hX n (C.iCycles _ z)
  refine ⟨F, ?_⟩
  let f := (reducedFunctor R R).map (basedArrow (finiteWedgeRetraction X F))
  let g := (reducedFunctor R R).map (basedArrow (finiteWedgeInclusion X F))
  change (C.homologyπ _ ≫ homologyMap f _ ≫ homologyMap g _) z = C.homologyπ _ z
  rw (config := {transparency := .default}) [homologyπ_naturality_assoc, homologyπ_naturality]
  change (C.homologyπ _) (cyclesMap g _ (cyclesMap f _ z)) = _
  congr 1
  apply (ModuleCat.mono_iff_injective (C.iCycles (n : ℤ))).mp inferInstance
  change (cyclesMap f _ ≫ cyclesMap g _ ≫ C.iCycles _) z = C.iCycles _ z
  rw (config := {transparency := .default}) [cyclesMap_i, ← Category.assoc, cyclesMap_i, Category.assoc]
  exact hF


open scoped DirectSum

private def wedgeHomologySum {J : Type u} (X : J → BasedSpace.{u}) (d : ℤ) :
    (⨁ i, reducedHomology R R (X i).space d) →ₗ[R]
      reducedHomology R R (wedgeSpace X).space d := by
  classical
  exact DirectSum.toModule R J _ fun i => (homologyMapOf R (wedgeInclusion X i) d).hom

private lemma homologyMapOf_comp {X Y Z : BasedSpace.{u}}
    (f : BasedMap X Y) (g : BasedMap Y Z) (d : ℤ) :
    homologyMapOf R (g.comp f) d = homologyMapOf R f d ≫ homologyMapOf R g d :=
  (reducedHomologyFunctor R R d).map_comp (basedArrow f) (basedArrow g)

private lemma homologyMapOf_const {X Y : BasedSpace.{u}} (d : ℤ) :
    homologyMapOf R (BasedMap.const X Y) d = 0 := by
  let P := P202Specs.SingularDegreeZero.point.{u}
  let f : X.space ⟶ P := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  let g : P ⟶ Y.space := TopCat.ofHom ⟨fun _ => Y.point, continuous_const⟩
  change (reducedHomologyFunctor R R d).map (f ≫ g) = 0
  rw [Functor.map_comp]
  have h := P202.SingularDegreeZero.pointReduced R R d
  rw [h.eq_of_tgt ((reducedHomologyFunctor R R d).map f) 0, zero_comp]

private theorem wedgeHomologySum_injective {J : Type u} (X : J → BasedSpace.{u}) (d : ℤ) :
    Function.Injective (wedgeHomologySum R X d) := by
  classical
  let M : J → Type (max u v) := fun i => reducedHomology R R (X i).space d
  have coord (i : J) : (homologyMapOf R (wedgeSpaceProjection X i) d).hom.comp
      (wedgeHomologySum R X d) = DirectSum.component R J M i := by
    apply DirectSum.linearMap_ext
    intro j
    apply LinearMap.ext
    intro x
    change (homologyMapOf R (wedgeSpaceProjection X i) d)
      (DirectSum.toModule R J _ (fun k => (homologyMapOf R (wedgeInclusion X k) d).hom)
        (DirectSum.lof R J M j x)) = DirectSum.component R J M i (DirectSum.lof R J M j x)
    rw (config := {transparency := .default}) [DirectSum.toModule_lof]
    change (homologyMapOf R (wedgeInclusion X j) d ≫
      homologyMapOf R (wedgeSpaceProjection X i) d) x = _
    rw (config := {transparency := .default}) [← homologyMapOf_comp, DirectSum.component.of]
    split_ifs with h
    · subst j
      have he : (wedgeSpaceProjection X i).comp (wedgeInclusion X i) = BasedMap.id (X i) :=
        BasedMap.ext (wedgeSpaceProjection_of X i)
      rw [he]
      exact congrArg (fun a : reducedHomology R R (X i).space d ⟶ reducedHomology R R (X i).space d => a x) ((reducedHomologyFunctor R R d).map_id (X i).space)
    · have he : (wedgeSpaceProjection X i).comp (wedgeInclusion X j) = BasedMap.const (X j) (X i) :=
        BasedMap.ext (wedgeSpaceProjection_of_ne X h)
      rw [he, homologyMapOf_const]
      rfl
  intro a b hab
  apply DirectSum.ext_component R
  intro i
  exact congrArg (fun x => x a) (coord i).symm |>.trans
    ((congrArg (homologyMapOf R (wedgeSpaceProjection X i) d) hab).trans
      (congrArg (fun x => x b) (coord i)))

private theorem goodWedge_of_goodBasepoint (X : BasedSpace.{u})
    (h : JointGeometry.CellularSpectrum.Suspension.Specs.HasGoodBasepoint X) :
    P202Specs.WedgeHomology.Good ⟨X.space, X.point⟩ := by
  obtain ⟨⟨P, ne, closed, W, op, sub, H, hz, ho, hf⟩, e⟩ := h
  dsimp at e
  subst P
  exact ⟨closed, W, op, sub, H.comp ⟨Prod.swap, continuous_swap⟩,
    hz, ho, fun x t hx => hf t x hx⟩

set_option maxHeartbeats 1000000 in
private theorem wedgeHomologySum_surjective {J : Type u} (X : J → BasedSpace.{u})
    (hX : ∀ i, T1Space (X i)) (hgood : ∀ i, P202Specs.WedgeHomology.Good (p202Family X i))
    (n : ℕ) : Function.Surjective (wedgeHomologySum R X (n : ℤ)) := by
  classical
  intro x
  obtain ⟨F, hF⟩ := finiteWedge_fixes_homology R X hX n x
  let Y : F → BasedSpace.{u} := fun i => X i.val
  let e := (reducedHomologyFunctor R R (n : ℤ)).mapIso (TopCat.isoOfHomeo (X := (wedgeSpace Y).space)
    (Y := TopCat.of (P202Specs.WedgeHomology.Wedge (p202Family Y))) (wedgeHomeomorph Y))
  let y := homologyMapOf R (finiteWedgeRetraction X F) (n : ℤ) x
  obtain ⟨z, hz⟩ :=
    (P202.WedgeHomology.goodWedgeHomology R R F (p202Family Y) (fun i => hgood i.val) n).2
      (e.hom y)
  let j : (⨁ i : F, reducedHomology R R (Y i).space (n : ℤ)) →ₗ[R]
      (⨁ i : J, reducedHomology R R (X i).space (n : ℤ)) :=
    DirectSum.toModule R F _ fun i =>
      DirectSum.lof R J (fun k => ↥(reducedHomology R R (X k).space (n : ℤ))) i.val
  refine ⟨j z, ?_⟩
  let g := homologyMapOf R (finiteWedgeInclusion X F) (n : ℤ)
  have hcomp : (wedgeHomologySum R X (n : ℤ)).comp j =
      g.hom.comp (e.inv.hom.comp (P202Specs.WedgeHomology.inclusionSum (p202Family Y) R R n)) := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro a
    simp only [LinearMap.comp_apply]
    let M : F → Type (max u v) := fun k => reducedHomology R R (Y k).space (n : ℤ)
    have hj : j (DirectSum.lof R F M i a) =
        DirectSum.lof R J (fun k => ↥(reducedHomology R R (X k).space (n : ℤ))) i.val a :=
      DirectSum.toModule_lof (R := R) (φ := fun k : F =>
        DirectSum.lof R J (fun j => ↥(reducedHomology R R (X j).space (n : ℤ))) k.val) i a
    change wedgeHomologySum R X _ (j (DirectSum.lof R F M i a)) =
      g (e.inv (P202Specs.WedgeHomology.inclusionSum (p202Family Y) R R n
        (DirectSum.lof R F M i a)))
    rw [hj]
    have hleft := DirectSum.toModule_lof (R := R)
      (φ := fun k => (homologyMapOf R (wedgeInclusion X k) (n : ℤ)).hom) i.val a
    have hright := DirectSum.toModule_lof (R := R)
      (φ := fun k : F => ((reducedHomologyFunctor R R (n : ℤ)).map
        (P202Specs.WedgeHomology.inclusion (p202Family Y) k)).hom) i a
    rw (config := {transparency := .default}) [show wedgeHomologySum R X _ _ = _ from hleft,
      show P202Specs.WedgeHomology.inclusionSum (p202Family Y) R R n _ = _ from hright]
    let A := reducedHomologyFunctor R R (n : ℤ)
    let b : (Y i).space ⟶ (wedgeSpace Y).space := basedArrow (wedgeInclusion Y i)
    let c : (wedgeSpace Y).space ⟶ (wedgeSpace X).space := basedArrow (finiteWedgeInclusion X F)
    let E := TopCat.isoOfHomeo (X := (wedgeSpace Y).space)
      (Y := TopCat.of (P202Specs.WedgeHomology.Wedge (p202Family Y))) (wedgeHomeomorph Y)
    change A.map (b ≫ c) a = (A.map (b ≫ E.hom) ≫ A.map E.inv ≫ A.map c) a
    have hs : A.map (b ≫ c) = A.map (b ≫ E.hom) ≫ A.map E.inv ≫ A.map c := by
      simp only [Functor.map_comp, Category.assoc]
      rw [← A.map_comp_assoc E.hom E.inv, E.hom_inv_id, A.map_id, Category.id_comp]
    exact congrArg (fun z : A.obj (Y i).space ⟶ A.obj (wedgeSpace X).space => z a) hs
  change ((wedgeHomologySum R X (n : ℤ)).comp j) z = x
  rw [hcomp]
  change g (e.inv (P202Specs.WedgeHomology.inclusionSum (p202Family Y) R R n z)) = x
  rw [hz, Iso.hom_inv_id_apply]
  exact hF

/-- The canonical sum of homology maps is an equivalence for the weak wedge of
any family of T1 based spaces with good basepoints. -/
private def weakWedgeHomologyIso {J : Type u} (X : J → BasedSpace.{u})
    (hX : ∀ i, T1Space (X i)) (hgood : ∀ i, P202Specs.WedgeHomology.Good (p202Family X i))
    (n : ℕ) :
    (⨁ i, reducedHomology R R (X i).space (n : ℤ)) ≃ₗ[R]
      reducedHomology R R (wedgeSpace X).space (n : ℤ) :=
  LinearEquiv.ofBijective (wedgeHomologySum R X (n : ℤ))
    ⟨wedgeHomologySum_injective R X (n : ℤ), wedgeHomologySum_surjective R X hX hgood n⟩


open JointGeometry.StableChains (stageHomologyIso)
open private signIso from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableChains
open JointGeometry.StableChains.Specs (chainsDiagram chainsDiagramMap stageChains stageTransition)

private def stageCyclesIso (E : Spectrum.{u}) (n : ℕ) (q : ℤ) :
    ((chainsDiagram R E).obj n).cycles q ≅ (stageChains R E n).cycles (q + n) := by
  exact (by
    -- Use the same three short complex isomorphisms as the homology chart.
    let C := stageChains R E n
    let a := q + 1
    let b := q - 1
    have ha : (ComplexShape.down ℤ).prev (q + n) = a + n :=
      (ComplexShape.down ℤ).prev_eq' (show (ComplexShape.down ℤ).Rel (a+n) (q+n) from
        show (q+n) + 1 = a+n by dsimp [a]; omega)
    have hb : (ComplexShape.down ℤ).next (q + n) = b + n :=
      (ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel (q+n) (b+n) from
        show (b+n) + 1 = q+n by dsimp [b]; omega)
    have hp : (ComplexShape.down ℤ).prev q = a :=
      (ComplexShape.down ℤ).prev_eq' (show (ComplexShape.down ℤ).Rel a q from rfl)
    have hn : (ComplexShape.down ℤ).next q = b :=
      (ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel q b from
        show b + 1 = q by dsimp [b]; omega)
    exact (((chainsDiagram R E).obj n).cyclesIsoSc' a q b hp hn) ≪≫
      ShortComplex.cyclesMapIso
        (ShortComplex.isoMk (signIso R n (C.X (a+n)))
          (Iso.refl (C.X (q+n)))
          (signIso R n (C.X (b+n))) (by
            change (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • 𝟙 (C.X (a+n))) ≫ C.d (a+n) (q+n) =
              (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • C.d (a+n) (q+n)) ≫ 𝟙 _
            rw [Preadditive.zsmul_comp, Category.id_comp, Category.comp_id])
          (by
            change 𝟙 _ ≫ C.d (q+n) (b+n) =
              (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • C.d (q+n) (b+n)) ≫
                (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • 𝟙 (C.X (b+n)))
            rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
              ← mul_smul, ← Units.val_mul, Int.units_mul_self, Category.comp_id]
            simp)) ≪≫ (C.cyclesIsoSc' (a+n) (q+n) (b+n) ha hb).symm)

@[reassoc]
private lemma stageCyclesIso_i (E : Spectrum.{u}) (n : ℕ) (q : ℤ) :
    (stageCyclesIso R E n q).hom ≫ (stageChains R E n).iCycles (q + n) =
      ((chainsDiagram R E).obj n).iCycles q := by
  simp [stageCyclesIso, ShortComplex.cyclesMapIso]
  exact Category.comp_id _

@[reassoc]
private lemma stageCyclesIso_π (E : Spectrum.{u}) (n : ℕ) (q : ℤ) :
    ((chainsDiagram R E).obj n).homologyπ q ≫ (stageHomologyIso R E n q).hom =
      (stageCyclesIso R E n q).hom ≫ (stageChains R E n).homologyπ (q + n) := by
  simp [stageHomologyIso, stageCyclesIso, ShortComplex.cyclesMapIso, ShortComplex.homologyMapIso]

set_option maxHeartbeats 500000 in
/-- The regrading chart is natural for the actual spectrum map. -/
private theorem stageHomologyIso_natural {E F : Spectrum.{u}} (f : E ⟶ F)
    (n : ℕ) (q : ℤ) :
    homologyMap ((chainsDiagramMap R f).app n) q ≫ (stageHomologyIso R F n q).hom =
      (stageHomologyIso R E n q).hom ≫ homologyMapOf R (f.level n) (q + n) := by
  let C := (chainsDiagram R E).obj n
  let D := (chainsDiagram R F).obj n
  let m : C ⟶ D := (chainsDiagramMap R f).app n
  let g : stageChains R E n ⟶ stageChains R F n :=
    (reducedFunctor R R).map (basedArrow (f.level n))
  change homologyMap m q ≫ (stageHomologyIso R F n q).hom =
    (stageHomologyIso R E n q).hom ≫ homologyMap g (q+n)
  have hc : cyclesMap m q ≫ (stageCyclesIso R F n q).hom =
      (stageCyclesIso R E n q).hom ≫ cyclesMap g (q+n) := by
    apply (cancel_mono ((stageChains R F n).iCycles (q+n))).mp
    rw [Category.assoc, stageCyclesIso_i]
    rw [cyclesMap_i m q, Category.assoc, cyclesMap_i g (q+n), stageCyclesIso_i_assoc]
    rfl
  apply (cancel_epi (C.homologyπ q)).mp
  rw [homologyπ_naturality_assoc m q]
  rw (config := {transparency := .default}) [stageCyclesIso_π R F n q,
    stageCyclesIso_π_assoc R E n q, homologyπ_naturality g (q+n),
    ← Category.assoc, hc, Category.assoc]


open JointGeometry.CellularSpectrum.Suspension.Specs (Realizes cwSuspensionIso prism stageComparison)
open JointGeometry.Homology.Specs (reducedH)
open JointGeometry.StableExact.Specs (sphereSpectrum)
open private sphereStageCW sphereStageCW_space from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

private lemma stageCWSuspension (h : cwSuspensionIso.{u,v}) (X : BasedSpace.{u})
    (hX : ∃ B : BasedCW.{u}, B.toBasedSpace = X) (d : ℤ) :
    ∃ s : reducedH R X.space d ≅ reducedH R (suspension X).space (d+1), Realizes R s.hom := by
  obtain ⟨B, rfl⟩ := hX
  exact h R B d

private theorem sphereStageHomology (h : cwSuspensionIso.{u,v}) (j : ℕ) (d : ℤ) :
    Nonempty (reducedH R (sphereSpectrum.{u}.stage j).space d ≅
      reducedH R (sphereSpectrum.{u}.stage 0).space (d-j)) := by
  induction j generalizing d with
  | zero =>
    simpa using (show Nonempty (_ ≅ _) from ⟨Iso.refl
      (reducedH R (sphereSpectrum.{u}.stage 0).space d)⟩)
  | succ j ih =>
    let X := sphereSpectrum.{u}.stage j
    obtain ⟨s, _⟩ := stageCWSuspension R h X ⟨sphereStageCW j, sphereStageCW_space j⟩ (d-1)
    obtain ⟨t⟩ := ih (d-1)
    have ha : d-1+1 = d := by omega
    have hb : d-1-(j : ℤ) = d-((j+1 : ℕ) : ℤ) := by omega
    exact ⟨eqToIso (congrArg (reducedH R (suspension X).space) ha.symm) ≪≫
      s.symm ≪≫ t ≪≫ eqToIso (congrArg (reducedH R (sphereSpectrum.{u}.stage 0).space) hb)⟩

private def zeroSphereHomeo :
    (sphereSpectrum.{u}.stage 0).space ≃ₜ P202Specs.SingularDegreeZero.zeroSphere.{u} :=
  { toEquiv := (Equiv.ulift.trans (finTwoEquiv.symm)).trans Equiv.ulift.symm
    continuous_toFun := by
      letI : DiscreteTopology (sphereSpectrum.{u}.stage 0) :=
        inferInstanceAs (DiscreteTopology (ULift.{u} Bool))
      exact continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

private lemma zeroSphereHomology (d : ℤ) :
    (d = 0 → Nonempty (R ≃ₗ[R] reducedH R (sphereSpectrum.{u}.stage 0).space d)) ∧
    (d ≠ 0 → IsZero (reducedH R (sphereSpectrum.{u}.stage 0).space d)) := by
  let e := (reducedHomologyFunctor R R d).mapIso (TopCat.isoOfHomeo zeroSphereHomeo.{u})
  constructor
  · rintro rfl
    obtain ⟨s⟩ := P202.SingularDegreeZero.sphereReducedZero R R
    exact ⟨s.symm.trans e.symm.toLinearEquiv⟩
  · intro hd
    exact e.isZero_iff.mpr (P202.SingularDegreeZero.sphereReducedOther R R d hd)


private abbrev stageDiagram (E : Spectrum.{u}) (q : ℤ) :=
  chainsDiagram R E ⋙ HomologicalComplex.homologyFunctor _ _ q

private theorem eventualIso_of_steps {C : Type*} [Category C] (D : ℕ ⥤ C) (b : ℕ)
    (h : ∀ n, b ≤ n → IsIso (D.map (homOfLE (Nat.le_succ n)))) :
    D.IsEventuallyConstantFrom b := by
  intro n f
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
  have he : ∀ m, IsIso (D.map (homOfLE (Nat.le_add_right b m))) := by
    intro m
    induction m with
    | zero =>
      rw [show (homOfLE (Nat.le_add_right b 0) : b ⟶ b) = 𝟙 b from Subsingleton.elim _ _,
        D.map_id]
      infer_instance
    | succ m ih =>
      rw [← homOfLE_comp (Nat.le_add_right b m) (Nat.le_succ (b+m)), D.map_comp]
      letI := ih
      let := h (b+m) (Nat.le_add_right _ _)
      infer_instance
  exact he m

private theorem colimit_zero_of_tail {C : Type*} [Category C] (D : ℕ ⥤ C)
    [HasColimit D] (b : ℕ) (h : ∀ n, b ≤ n → IsZero (D.obj n)) :
    IsZero (colimit D) := by
  have hi (n : ℕ) (hn : b ≤ n) : IsIso (D.map (homOfLE (Nat.le_succ n))) := by
    exact (h n hn).isIso (h (n+1) (by omega)) _
  have : IsIso (colimit.ι D b) :=
    (eventualIso_of_steps D b hi).isIso_ι_of_isColimit (colimit.isColimit D)
  exact (h b le_rfl).of_iso (asIso (colimit.ι D b)).symm

private lemma homologyπ_transport {C : ChainComplex (ModuleCat.{max u v} R) ℤ}
    {a b : ℤ} (e : a = b) (x : C.cycles a) (y : C.cycles b)
    (h : eqToHom (congrArg C.X e) (C.iCycles a x) = C.iCycles b y) :
    eqToHom (congrArg (fun i => C.homology i) e) (C.homologyπ a x) = C.homologyπ b y := by
  subst b
  simp only [eqToHom_refl, ModuleCat.id_apply] at h ⊢
  rw [(ModuleCat.mono_iff_injective (C.iCycles a)).mp inferInstance h]

set_option maxHeartbeats 1000000 in
private theorem stageHomologyIso_transition (comparison : stageComparison.{u,v})
    (E : Spectrum.{u}) (n : ℕ) (q : ℤ)
    (s : reducedH R (E.stage n).space (q + n) ⟶
      reducedH R (suspension (E.stage n)).space ((q + n) + 1))
    (hs : Realizes R s) :
    homologyMap (stageTransition R E n) q ≫ (stageHomologyIso R E (n+1) q).hom ≫
      eqToHom (congrArg (fun i => (stageChains R E (n+1)).homology i)
        (show q + ((n+1 : ℕ) : ℤ) = (q+n)+1 by omega)) =
      (stageHomologyIso R E n q).hom ≫ s ≫ homologyMapOf R (E.structureMap n) ((q+n)+1) := by
  let C := stageChains R E n
  let T := stageChains R E (n+1)
  let S := reducedComplex R R (suspension (E.stage n)).space
  let f : S ⟶ T := (reducedFunctor R R).map (basedArrow (E.structureMap n))
  let d := q + n
  let t : (chainsDiagram R E).obj n ⟶ (chainsDiagram R E).obj (n+1) :=
    stageTransition R E n
  have e : q + ((n+1 : ℕ) : ℤ) = d+1 := by dsimp [d]; omega
  apply (cancel_epi (((chainsDiagram R E).obj n).homologyπ q)).mp
  rw (config := {transparency := .default}) [homologyπ_naturality_assoc t q]
  rw (config := {transparency := .default}) [stageCyclesIso_π_assoc R E (n+1) q,
    stageCyclesIso_π_assoc R E n q]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let x := (stageCyclesIso R E n q).hom z
  let a := C.iCycles d x
  have ha : C.d d (d-1) a = 0 := by
    rw (config := {transparency := .default}) [← ConcreteCategory.comp_apply]
    exact congrArg (fun k : C.cycles d ⟶ C.X (d-1) => k x)
      (C.iCycles_d d (d-1))
  have hx : C.cyclesMk a (d-1) (by simp) ha = x := by
    apply (ModuleCat.mono_iff_injective (C.iCycles d)).mp inferInstance
    exact C.i_cyclesMk a (d-1) (by simp) ha
  obtain ⟨hw, hclass⟩ := hs a ha
  change s (C.homologyπ d (C.cyclesMk a (d-1) (by simp) ha)) =
    S.homologyπ (d+1) (S.cyclesMk _ d (by simp) hw) at hclass
  rw [hx] at hclass
  let w := S.cyclesMk (prism R (BasedMap.id (suspension (E.stage n))) d a) d (by simp) hw
  let y := (stageCyclesIso R E (n+1) q).hom (cyclesMap t q z)
  change eqToHom (congrArg (fun i => T.homology i) e) (T.homologyπ _ y) =
    homologyMap f (d+1) (s (C.homologyπ d x))
  rw [hclass]
  change _ = (S.homologyπ (d+1) ≫ homologyMap f (d+1)) w
  rw [homologyπ_naturality]
  apply homologyπ_transport R e
  have hy : T.iCycles _ y = t.f q a := by
    change ((cyclesMap t q) ≫ (stageCyclesIso R E (n+1) q).hom ≫ T.iCycles _) z =
      (((stageCyclesIso R E n q).hom ≫ C.iCycles d) ≫ t.f q) z
    rw (config := {transparency := .default}) [stageCyclesIso_i, stageCyclesIso_i, cyclesMap_i]
    rfl
  rw [hy]
  have hp := comparison R E n q s hs
  have hpi := congrArg (fun k : C.X d ⟶ T.X (d+1) => k a) hp
  change f.f (d+1) (prism R (BasedMap.id (suspension (E.stage n))) d a) =
    eqToHom (congrArg T.X e) (t.f q a) at hpi
  rw [← hpi]
  change f.f (d+1) _ = (cyclesMap f (d+1) ≫ T.iCycles (d+1)) w
  rw (config := {transparency := .default}) [cyclesMap_i]
  have hw' : S.iCycles (d+1) w = prism R (BasedMap.id (suspension (E.stage n))) d a :=
    S.i_cyclesMk (i := d+1) _ d (by simp) hw
  exact congrArg (f.f (d+1)) hw'.symm


private theorem structureMap_heq (E : Spectrum.{u}) {n m : ℕ} (h : n = m) :
    HEq (E.structureMap n) (E.structureMap m) := by
  subst m
  rfl

private theorem forwardShift_stage (E : Spectrum.{u}) (a n : ℕ) :
    (forwardShift^[a] E).stage n = E.stage (a + n) := by
  induction a generalizing n with
  | zero => simp only [Function.iterate_zero, id_eq, Nat.zero_add]
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    change (forwardShift^[a] E).stage (n+1) = _
    rw [ih, Nat.succ_add, Nat.add_succ]

private theorem forwardShift_structure (E : Spectrum.{u}) (a n : ℕ) :
    HEq ((forwardShift^[a] E).structureMap n) (E.structureMap (a+n)) := by
  induction a generalizing n with
  | zero => exact structureMap_heq E (Nat.zero_add n).symm
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    change HEq ((forwardShift^[a] E).structureMap (n+1)) _
    have h : a + (n+1) = a+1+n := by omega
    exact (ih (n+1)).trans (structureMap_heq E h)

private theorem backwardShift_stage (E : Spectrum.{u}) (a n : ℕ) :
    (backwardShift^[a] E).stage (a + n) = E.stage n := by
  induction a with
  | zero => simp only [Function.iterate_zero, id_eq, Nat.zero_add]
  | succ a ih =>
    rw [Function.iterate_succ_apply', Nat.succ_add]
    exact ih

private theorem backwardShift_structure (E : Spectrum.{u}) (a n : ℕ) :
    HEq ((backwardShift^[a] E).structureMap (a+n)) (E.structureMap n) := by
  induction a with
  | zero => exact structureMap_heq E (Nat.zero_add n)
  | succ a ih =>
    rw [Function.iterate_succ_apply', Nat.succ_add]
    exact ih

private theorem shiftedSphere_tail (k : ℤ) (n : ℕ) (hk : 0 ≤ (n : ℤ) + k) :
    let E := shift k sphereSpectrum.{u}
    ∃ j : ℕ, (j : ℤ) = n+k ∧ E.stage n = sphereSpectrum.{u}.stage j ∧
      E.stage (n+1) = sphereSpectrum.{u}.stage (j+1) ∧
      HEq (E.structureMap n) (sphereSpectrum.{u}.structureMap j) := by
  cases k with
  | ofNat a =>
    refine ⟨a+n, by change (↑(a+n) : ℤ) = ↑n + ↑a; omega, forwardShift_stage _ a n, ?_, forwardShift_structure _ a n⟩
    exact forwardShift_stage _ a (n+1)
  | negSucc a =>
    have h : n = (a+1) + (n-(a+1)) := by omega
    let j := n-(a+1)
    have hn : n = (a+1)+j := h
    refine ⟨j, by dsimp [j]; omega, ?_, ?_, ?_⟩
    · change (backwardShift^[a+1] sphereSpectrum).stage n = sphereSpectrum.stage j
      exact (congrArg ((backwardShift^[a+1] sphereSpectrum).stage) hn).trans
        (backwardShift_stage _ (a+1) j)
    · change (backwardShift^[a+1] sphereSpectrum).stage (n+1) = sphereSpectrum.stage (j+1)
      have ht : n+1 = (a+1)+(j+1) := by omega
      exact (congrArg ((backwardShift^[a+1] sphereSpectrum).stage) ht).trans
        (backwardShift_stage _ (a+1) (j+1))
    · change HEq ((backwardShift^[a+1] sphereSpectrum).structureMap n) _
      exact (structureMap_heq (backwardShift^[a+1] sphereSpectrum) hn).trans
        (backwardShift_structure _ (a+1) j)

private abbrev stageDiagramMap {E F : Spectrum.{u}} (f : E ⟶ F) (q : ℤ) :
    stageDiagram R E q ⟶ stageDiagram R F q :=
  Functor.whiskerRight (chainsDiagramMap R f) _

private lemma stageDiagram_step (E : Spectrum.{u}) (q : ℤ) (n : ℕ) :
    (stageDiagram R E q).map (homOfLE (Nat.le_succ n)) =
      homologyMap (stageTransition R E n) q := by
  change homologyMap ((Functor.ofSequence (stageTransition R E)).map _) q = _
  rw (config := {transparency := .default}) [Functor.ofSequence_map_homOfLE_succ]

private abbrev wedgeOf (J : Type u) (E : Spectrum.{u}) := wedge (fun _ : J => E)

private def stageWedgeCoordinates (J : Type u) (E : Spectrum.{u}) (q : ℤ) (n d : ℕ)
    (hd : q + n = (d : ℤ)) (hX : T1Space (E.stage n))
    (hgood : P202Specs.WedgeHomology.Good ⟨(E.stage n).space, (E.stage n).point⟩)
    (s : R ≃ₗ[R] (stageDiagram R E q).obj n) :
    (J →₀ R) ≃ₗ[R] (stageDiagram R (wedgeOf J E) q).obj n := by
  classical
  let X := fun _ : J => E.stage n
  let a := stageHomologyIso R E n q ≪≫ eqToIso (congrArg (reducedH R (E.stage n).space) hd)
  let b := stageHomologyIso R (wedgeOf J E) n q ≪≫
    eqToIso (congrArg (reducedH R ((wedgeOf J E).stage n).space) hd)
  exact (finsuppLEquivDirectSum R R J).trans
    ((DirectSum.congrLinearEquiv fun _ : J => s.trans a.toLinearEquiv).trans
      ((weakWedgeHomologyIso R X (fun _ => hX) (fun _ => hgood) d).trans b.symm.toLinearEquiv))

set_option maxHeartbeats 500000 in
private theorem stageWedgeCoordinates_single (J : Type u) (E : Spectrum.{u}) (q : ℤ) (n d : ℕ)
    (hd : q + n = (d : ℤ)) (hX : T1Space (E.stage n))
    (hgood : P202Specs.WedgeHomology.Good ⟨(E.stage n).space, (E.stage n).point⟩)
    (s : R ≃ₗ[R] (stageDiagram R E q).obj n) (i : J) (m : R) :
    stageWedgeCoordinates R J E q n d hd hX hgood s (Finsupp.single i m) =
      (stageDiagramMap R (wedgeSummand (fun _ : J => E) i) q).app n (s m) := by
  classical
  have transport (d' : ℤ) (h : q+n = d') :
      homologyMapOf R (wedgeInclusion (fun _ : J => E.stage n) i) (q+n) ≫
        eqToHom (congrArg (reducedH R ((wedgeOf J E).stage n).space) h) =
      eqToHom (congrArg (reducedH R (E.stage n).space) h) ≫
        homologyMapOf R (wedgeInclusion (fun _ : J => E.stage n) i) d' := by
    subst d'
    simp
  let f := wedgeSummand (fun _ : J => E) i
  let a := stageHomologyIso R E n q
  let b := stageHomologyIso R (wedgeOf J E) n q
  let ea := eqToIso (congrArg (reducedH R (E.stage n).space) hd)
  let eb := eqToIso (congrArg (reducedH R ((wedgeOf J E).stage n).space) hd)
  let g := homologyMapOf R (wedgeInclusion (fun _ : J => E.stage n) i) (d : ℤ)
  have left : stageWedgeCoordinates R J E q n d hd hX hgood s (Finsupp.single i m) =
      (b ≪≫ eb).inv (g ((a ≪≫ ea).hom (s m))) := by
    simp only [stageWedgeCoordinates, LinearEquiv.trans_apply, finsuppLEquivDirectSum_single,
      DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof, weakWedgeHomologyIso,
      LinearEquiv.ofBijective_apply]
    change (b ≪≫ eb).inv
      (wedgeHomologySum R _ _ (DirectSum.lof R J _ i ((a ≪≫ ea).hom (s m)))) = _
    congr 1
    exact DirectSum.toModule_lof (R := R)
      (φ := fun i => (homologyMapOf R (wedgeInclusion (fun _ : J => E.stage n) i) d).hom) i _
  apply (b ≪≫ eb).toLinearEquiv.injective
  rw [left, Iso.toLinearEquiv_apply, Iso.inv_hom_id_apply]
  change (a.hom ≫ ea.hom ≫ g) (s m) =
    ((stageDiagramMap R f q).app n ≫ b.hom ≫ eb.hom) (s m)
  have square : (stageDiagramMap R f q).app n ≫ b.hom ≫ eb.hom = a.hom ≫ ea.hom ≫ g := by
    rw [← Category.assoc]
    change (homologyMap ((chainsDiagramMap R f).app n) q ≫ b.hom) ≫ eb.hom = _
    rw (config := {transparency := .default}) [stageHomologyIso_natural R f n q, Category.assoc]
    exact congrArg (a.hom ≫ ·) (transport (d : ℤ) hd)
  exact congrArg (fun l : (stageDiagram R E q).obj n ⟶ _ => l (s m)) square.symm


private theorem shiftedSphere_stageCW (k : ℤ) (n : ℕ) (hn : 0 ≤ (n : ℤ) + k) :
    ∃ B : BasedCW.{u}, B.toBasedSpace = (shift k sphereSpectrum.{u}).stage n := by
  obtain ⟨j, _, hj, _, _⟩ := shiftedSphere_tail.{u} k n hn
  exact ⟨sphereStageCW j, (sphereStageCW_space j).trans hj.symm⟩

private theorem shiftedSphere_stageHomology (h : cwSuspensionIso.{u,v})
    (k q : ℤ) (n : ℕ) (hn : 0 ≤ (n : ℤ) + k) :
    Nonempty ((stageDiagram R (shift k sphereSpectrum.{u}) q).obj n ≅
      reducedH R (sphereSpectrum.{u}.stage 0).space (q-k)) := by
  let E := shift k sphereSpectrum.{u}
  obtain ⟨j, hj, he, _, _⟩ := shiftedSphere_tail.{u} k n hn
  obtain ⟨s⟩ := sphereStageHomology R h j (q+n)
  have e : q + n - j = q-k := by omega
  exact ⟨stageHomologyIso R E n q ≪≫ eqToIso (congrArg (fun X : BasedSpace.{u} =>
    reducedH R X.space (q+n)) he) ≪≫ s ≪≫
      eqToIso (congrArg (reducedH R (sphereSpectrum.{u}.stage 0).space) e)⟩

private theorem homologyMapOf_heq {X Y Z : BasedSpace.{u}} {f : BasedMap X Y}
    (hx : X = Z) (hy : Y = Z) (hf : HEq f (BasedMap.id Z)) (d : ℤ) :
    IsIso (homologyMapOf R f d) := by
  subst X Y
  have he := eq_of_heq hf
  subst f
  change IsIso ((reducedHomologyFunctor R R d).map (𝟙 Z.space))
  infer_instance

private theorem shiftedSphere_steps (hs : cwSuspensionIso.{u,v}) (hc : stageComparison.{u,v})
    (k q : ℤ) (n : ℕ) (hn : 0 ≤ (n : ℤ) + k) :
    IsIso ((stageDiagram R (shift k sphereSpectrum.{u}) q).map (homOfLE (Nat.le_succ n))) := by
  let E := shift k sphereSpectrum.{u}
  obtain ⟨s, hrs⟩ := stageCWSuspension R hs (E.stage n) (shiftedSphere_stageCW k n hn) (q+n)
  obtain ⟨j, _, hX, hY, hmap⟩ := shiftedSphere_tail.{u} k n hn
  have hi : IsIso (homologyMapOf R (E.structureMap n) ((q+n)+1)) :=
    homologyMapOf_heq R (congrArg suspension hX) hY hmap _
  have he := stageHomologyIso_transition R hc E n q s.hom hrs
  let a := stageHomologyIso R E n q
  let b := stageHomologyIso R E (n+1) q
  let c := eqToIso (congrArg (fun d => (stageChains R E (n+1)).homology d)
    (show q + ((n+1 : ℕ) : ℤ) = (q+n)+1 by omega))
  have he' : homologyMap (stageTransition R E n) q =
      a.hom ≫ s.hom ≫ homologyMapOf R (E.structureMap n) ((q+n)+1) ≫ c.inv ≫ b.inv := by
    apply (cancel_mono (b.hom ≫ c.hom)).mp
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    exact he
  rw [stageDiagram_step, he']
  infer_instance

private theorem wedgeStage_zero (J : Type u) (E : Spectrum.{u}) (q : ℤ) (n d : ℕ)
    (hd : q + n = (d : ℤ)) (hX : T1Space (E.stage n))
    (hg : P202Specs.WedgeHomology.Good ⟨(E.stage n).space, (E.stage n).point⟩)
    (hz : IsZero ((stageDiagram R E q).obj n)) :
    IsZero ((stageDiagram R (wedgeOf J E) q).obj n) := by
  let a := stageHomologyIso R E n q ≪≫ eqToIso (congrArg (reducedH R (E.stage n).space) hd)
  let b := stageHomologyIso R (wedgeOf J E) n q ≪≫
    eqToIso (congrArg (reducedH R ((wedgeOf J E).stage n).space) hd)
  letI : Subsingleton (reducedHomology R R (E.stage n).space (d : ℤ)) :=
    ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso a.symm)
  let e := weakWedgeHomologyIso R (fun _ : J => E.stage n) (fun _ => hX) (fun _ => hg) d
  have hsum : Subsingleton (⨁ _ : J, reducedHomology R R (E.stage n).space (d : ℤ)) := by
    classical
    refine ⟨fun x y => ?_⟩
    apply DirectSum.ext_component R
    intro i
    exact Subsingleton.elim _ _
  letI : Subsingleton (reducedH R ((wedgeOf J E).stage n).space (d : ℤ)) :=
    @Function.Injective.subsingleton _ _ e.symm e.symm.injective hsum
  exact (ModuleCat.isZero_of_subsingleton _).of_iso b

set_option maxHeartbeats 500000 in
private theorem wedgeStage_step (J : Type u) (E : Spectrum.{u}) (q : ℤ) (n d d' : ℕ)
    (hd : q + n = (d : ℤ)) (hd' : q + ((n+1 : ℕ) : ℤ) = (d' : ℤ))
    (hX : T1Space (E.stage n)) (hX' : T1Space (E.stage (n+1)))
    (hg : P202Specs.WedgeHomology.Good ⟨(E.stage n).space, (E.stage n).point⟩)
    (hg' : P202Specs.WedgeHomology.Good ⟨(E.stage (n+1)).space, (E.stage (n+1)).point⟩)
    (s : R ≃ₗ[R] (stageDiagram R E q).obj n)
    (hi : IsIso ((stageDiagram R E q).map (homOfLE (Nat.le_succ n)))) :
    IsIso ((stageDiagram R (wedgeOf J E) q).map (homOfLE (Nat.le_succ n))) := by
  let t := homOfLE (Nat.le_succ n)
  let D := stageDiagram R E q
  let G := stageDiagram R (wedgeOf J E) q
  let s' := s.trans (asIso (D.map t)).toLinearEquiv
  let a := stageWedgeCoordinates R J E q n d hd hX hg s
  let b := stageWedgeCoordinates R J E q (n+1) d' hd' hX' hg' s'
  have h : (G.map t).hom.comp a.toLinearMap = b.toLinearMap := by
    classical
    apply Finsupp.lhom_ext
    intro i m
    change G.map t (a (Finsupp.single i m)) = b (Finsupp.single i m)
    rw [show a (Finsupp.single i m) = _ from stageWedgeCoordinates_single R J E q n d hd hX hg s i m,
      show b (Finsupp.single i m) = _ from
        stageWedgeCoordinates_single R J E q (n+1) d' hd' hX' hg' s' i m]
    let f := stageDiagramMap R (wedgeSummand (fun _ : J => E) i) q
    exact congrArg (fun z : D.obj n ⟶ G.obj (n+1) => z (s m)) (f.naturality t).symm
  have he : G.map t = (a.symm.trans b).toModuleIso.hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    have hz := congrArg (fun l : (J →₀ R) →ₗ[R] G.obj (n+1) => l (a.symm z)) h
    change G.map t (a (a.symm z)) = b (a.symm z) at hz
    rw [a.apply_symm_apply] at hz
    exact hz
  change IsIso (G.map t)
  rw [he]
  infer_instance


open JointGeometry.StableChains.Specs (homology)
open JointGeometry.CellularSpectrum.Specs (inducedHomology)

private lemma sphereTailGood (k : ℤ) (n : ℕ) (hn : 0 ≤ (n : ℤ) + k) :
    let X := (shift k sphereSpectrum.{u}).stage n
    T1Space X ∧ P202Specs.WedgeHomology.Good ⟨X.space, X.point⟩ := by
  dsimp only
  obtain ⟨B, hB⟩ := shiftedSphere_stageCW.{u} k n hn
  rw [← hB]
  letI := B.hausdorff
  exact ⟨inferInstance, goodWedge_of_goodBasepoint _ (Suspension.cwGoodBasepoint B)⟩

private lemma shiftedSphereStageZero (k q : ℤ) (hq : q ≠ k) (n : ℕ)
    (hn : 0 ≤ (n : ℤ) + k) :
    IsZero ((stageDiagram R (shift k sphereSpectrum.{u}) q).obj n) := by
  obtain ⟨e⟩ := shiftedSphere_stageHomology R Suspension.cwSuspensionIso k q n hn
  exact (zeroSphereHomology R (q-k)).2 (by omega) |>.of_iso e

theorem sphereHomologyVanishing : Specs.sphereHomologyVanishing.{u,v} := by
  intro R _ k q hq
  let b := (-k).toNat
  apply colimit_zero_of_tail (stageDiagram R (shift k sphereSpectrum.{u}) q) b
  intro n hn
  exact shiftedSphereStageZero R k q hq n (by dsimp [b] at hn; omega)

private lemma shiftedSphereStageGenerator (k : ℤ) (n : ℕ) (hn : 0 ≤ (n : ℤ) + k) :
    Nonempty (R ≃ₗ[R] (stageDiagram R (shift k sphereSpectrum.{u}) k).obj n) := by
  obtain ⟨e⟩ := shiftedSphere_stageHomology R Suspension.cwSuspensionIso k k n hn
  obtain ⟨s⟩ := (zeroSphereHomology R (k-k)).1 (sub_self k)
  exact ⟨s.trans e.symm.toLinearEquiv⟩

private theorem shiftedWedgeVanishing (J : Type u) (k q : ℤ) (hq : q ≠ k) :
    IsZero (homology R (wedgeOf J (shift k sphereSpectrum.{u})) q) := by
  let E := shift k sphereSpectrum.{u}
  let b := (-k).toNat + (-q).toNat
  apply colimit_zero_of_tail (stageDiagram R (wedgeOf J E) q) b
  intro n hn
  have hk : 0 ≤ (n : ℤ) + k := by dsimp [b] at hn; omega
  have hd : q + n = (q+n).toNat := by dsimp [b] at hn; omega
  obtain ⟨hX, hg⟩ := sphereTailGood.{u} k n hk
  exact wedgeStage_zero R J E q n _ hd hX hg (shiftedSphereStageZero R k q hq n hk)

set_option maxHeartbeats 750000 in
theorem sphereWedgeHomology : Specs.sphereWedgeHomology.{u,v} := by
  intro R _ J k
  let E := shift k sphereSpectrum.{u}
  let W := wedgeOf J E
  change (∀ q : ℤ, q ≠ k → IsZero (homology R W q)) ∧ _
  refine ⟨fun q hq => shiftedWedgeVanishing R J k q hq, ?_⟩
  let b := (-k).toNat
  let D := stageDiagram R E k
  let G := stageDiagram R W k
  have hk (n : ℕ) (hn : b ≤ n) : 0 ≤ (n : ℤ) + k := by dsimp [b] at hn; omega
  have hd (n : ℕ) (hn : b ≤ n) : k + n = (k+n).toNat := by have := hk n hn; omega
  have hD (n : ℕ) (hn : b ≤ n) : IsIso (D.map (homOfLE (Nat.le_succ n))) :=
    shiftedSphere_steps R Suspension.cwSuspensionIso Suspension.stageComparison k k n (hk n hn)
  have hG (n : ℕ) (hn : b ≤ n) : IsIso (G.map (homOfLE (Nat.le_succ n))) := by
    obtain ⟨s⟩ := shiftedSphereStageGenerator R k n (hk n hn)
    have hn' : b ≤ n+1 := by omega
    obtain ⟨hX, hg⟩ := sphereTailGood.{u} k n (hk n hn)
    obtain ⟨hX', hg'⟩ := sphereTailGood.{u} k (n+1) (hk (n+1) hn')
    exact wedgeStage_step R J E k n _ _ (hd n hn) (hd (n+1) hn') hX hX' hg hg' s (hD n hn)
  letI : IsIso (colimit.ι D b) := (eventualIso_of_steps D b hD).isIso_ι_of_isColimit (colimit.isColimit D)
  letI : IsIso (colimit.ι G b) := (eventualIso_of_steps G b hG).isIso_ι_of_isColimit (colimit.isColimit G)
  obtain ⟨s⟩ := shiftedSphereStageGenerator R k b (hk b le_rfl)
  obtain ⟨hX, hg⟩ := sphereTailGood.{u} k b (hk b le_rfl)
  let a := stageWedgeCoordinates R J E k b _ (hd b le_rfl) hX hg s
  let eD := (asIso (colimit.ι D b)).toLinearEquiv
  let eG := (asIso (colimit.ι G b)).toLinearEquiv
  refine ⟨s.trans eD, (a.trans eG).symm, ?_⟩
  intro i m
  apply (a.trans eG).injective
  rw (config := {transparency := .default}) [LinearEquiv.apply_symm_apply]
  change inducedHomology R (wedgeSummand (fun _ : J => E) i) k (colimit.ι D b (s m)) =
    colimit.ι G b (a (Finsupp.single i m))
  rw [show a (Finsupp.single i m) = _ from
    stageWedgeCoordinates_single R J E k b _ (hd b le_rfl) hX hg s i m]
  let f := stageDiagramMap R (wedgeSummand (fun _ : J => E) i) k
  exact congrArg (fun g : D.obj b ⟶ colimit G => g (s m)) (ι_colimMap f b)

end JointGeometry.CellularSpectrum.SphereWedges
