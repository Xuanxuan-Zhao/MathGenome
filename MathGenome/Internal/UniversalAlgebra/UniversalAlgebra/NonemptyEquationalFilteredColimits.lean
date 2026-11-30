import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.NonemptyEquationalFilteredColimits
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FilteredColimitsOfEquationalAlgebras
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FilteredSetRepresentatives
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Preservation
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.NonemptyEquationalModels

universe s u v w z b a t i

namespace UniversalAlgebra.NonemptyEquationalModel

open CategoryTheory CategoryTheory.Limits

variable {S : Signature.{s}} {E : Set (ContextualIdentity S)}
variable {J : Type v} [Category.{w} J] [IsFiltered J]

private theorem carrier_nonempty {D : J ⥤ NonemptyEquationalModel.{s, u} S E}
    (c : Cocone (D ⋙ forget S E)) : Nonempty c.pt := by
  obtain ⟨j⟩ : Nonempty J := IsFiltered.nonempty
  obtain ⟨x⟩ := (D.obj j).property
  exact ⟨c.ι.app j x⟩

/-- The carrier operations are uniquely determined by evaluating on tuples at a stage,
and they satisfy the fixed equations. -/
theorem unique_algebra_on_carrier :
    NonemptyEquationalFilteredColimitSpec.UniqueAlgebraOnCarrier.{s, u, v, w} := by
  intro S E J _ _ D c hc
  change J ⥤ NonemptyEquationalModel.{s, u} S E at D
  let K : J ⥤ EquationalSetAlgebra.{s, u} S E := D ⋙ inclusion S E
  exact ⟨carrier_nonempty c,
    EquationalSetAlgebra.unique_algebra_on_carrier (D := K) c hc⟩

/-- The full inclusion lifts any cocone, since a leg from a nonempty stage provides
an element of its vertex. Full faithfulness then reflects the colimit property. -/
@[instance_reducible]
private noncomputable def inclusionCreatesFilteredColimitsOfShape :
    CreatesColimitsOfShape J (inclusion.{s, u} S E) where
  CreatesColimit {K} := createsColimitOfReflectsIso fun c hc => by
    have hpt : Nonempty c.pt.Carrier := by
      obtain ⟨j⟩ : Nonempty J := IsFiltered.nonempty
      obtain ⟨x⟩ := (K.obj j).property
      exact ⟨c.ι.app j x⟩
    let lifted : Cocone K :=
      { pt := ⟨c.pt, hpt⟩
        ι :=
          { app := fun j => c.ι.app j
            naturality := fun _ _ f => c.ι.naturality f } }
    let i : (inclusion S E).mapCocone lifted ≅ c := Cocone.ext (Iso.refl c.pt)
    exact ⟨⟨lifted, i⟩, isColimitOfReflects (inclusion S E) (hc.ofIsoColimit i.symm)⟩

/-- Forgetting a nonempty model creates every filtered colimit on its carrier. -/
noncomputable instance createsFilteredColimitsOfShape :
    CreatesColimitsOfShape J (forget.{s, u} S E) := by
  letI := inclusionCreatesFilteredColimitsOfShape (S := S) (E := E) (J := J)
  exact inferInstanceAs (CreatesColimitsOfShape J (inclusion S E ⋙ EquationalSetAlgebra.forget S E))

theorem creates_filtered_colimits :
    NonemptyEquationalFilteredColimitSpec.CreatesFilteredColimits.{s, u, v, w} := by
  intro S E J _ _
  exact ⟨createsFilteredColimitsOfShape⟩

/-- Nonempty models admit all filtered colimits small in the carrier universe. -/
instance hasFilteredColimitsOfShape [Small.{u} J] :
    HasColimitsOfShape J (NonemptyEquationalModel.{s, u} S E) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (forget S E)

theorem has_filtered_colimits :
    NonemptyEquationalFilteredColimitSpec.HasFilteredColimits.{s, u, v, w} := by
  intro S E J _ _ _
  exact hasFilteredColimitsOfShape

/-- These colimits are preserved by the carrier functor. -/
theorem forgetPreservesFilteredColimitsOfShape :
    NonemptyEquationalFilteredColimitSpec.PreservesFilteredColimits.{s, u, v, w} := by
  intro S E J _ _ _
  exact inferInstanceAs (PreservesColimitsOfShape J (forget S E))

section CrossUniverse

open NonemptyEquationalFilteredColimitSpec
  (AlgebraLegs carrierDiagram homCongrValue liftIsoValue)
open FilteredSetRepresentatives (tuple_lift tuple_lift_eq_iff)

/-- Lift models and conjugate their maps by the carrier equivalences. -/
abbrev liftFunctor (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    NonemptyEquationalModel.{s, u} S E ⥤ NonemptyEquationalModel.{s, max u t} S E :=
  NonemptyEquationalFilteredColimitSpec.liftFunctorValue.{s, u, t} S E

/-- The diagram of actual hom sets from a model whose carrier may have another size. -/
abbrev homDiagram (D : J ⥤ NonemptyEquationalModel.{s, u} S E)
    (A : NonemptyEquationalModel.{s, a} S E) : J ⥤ Type (max a u) :=
  NonemptyEquationalFilteredColimitSpec.homDiagramValue D A

/-- The cocone obtained by postcomposition with the original colimit legs. -/
abbrev homCocone (D : J ⥤ NonemptyEquationalModel.{s, u} S E)
    (A : NonemptyEquationalModel.{s, a} S E)
    (c : (carrierDiagram D).CoconeTypes.{z}) (M : Algebra S c.pt) (hM : AlgebraLegs D c M) :=
  NonemptyEquationalFilteredColimitSpec.homCoconeValue D A c M hM

variable {D : J ⥤ NonemptyEquationalModel.{s, u} S E}
variable {c : (carrierDiagram D).CoconeTypes.{z}}

omit [IsFiltered J] in
private def enlargedCarrierCocone (c : (carrierDiagram D).CoconeTypes.{z}) :
    ((D ⋙ liftFunctor.{s, u, max z t} S E) ⋙ forget S E).CoconeTypes.{max u z t} :=
  (c.postcomp (ULift.up : c.pt → ULift.{max u t} c.pt)).precompose
    (fun _ x => x.down) (by intros; rfl)

omit [IsFiltered J] in
private theorem enlargedCarrierCocone_isColimit (hc : c.IsColimit) :
    (enlargedCarrierCocone.{s, u, v, w, z, t} c).IsColimit := by
  have h := hc.of_equiv
    (c' := c.postcomp (ULift.up : c.pt → ULift.{max u t} c.pt))
    Equiv.ulift.symm (fun _ _ => rfl)
  exact h.precompose
    (G := (D ⋙ liftFunctor.{s, u, max z t} S E) ⋙ forget S E)
    (fun _ => Equiv.ulift) (by intros; rfl)

private noncomputable def enlargedCarrierIsColimit (hc : c.IsColimit) :
    IsColimit (Functor.coconeTypesEquiv _ (enlargedCarrierCocone.{s, u, v, w, z, t} c)) :=
  ((enlargedCarrierCocone c).isColimit_iff.mp (enlargedCarrierCocone_isColimit hc)).some

/-- A finite tuple in the independently sized carrier point lifts to an original stage. -/
theorem carrier_tuple_lift (hc : c.IsColimit) {I : Type i} [Finite I] (x : I → c.pt) :
    ∃ (j : J) (y : I → (D.obj j).Carrier), ∀ k, c.ι j (y k) = x k := by
  let h := enlargedCarrierIsColimit.{s, u, v, w, z, 0} hc
  obtain ⟨j, a, ha⟩ := tuple_lift h (fun k => (ULift.up (x k) : ULift.{u} c.pt))
  refine ⟨j, fun k => (a k).down, fun k => ?_⟩
  exact congrArg ULift.down (ha k)

/-- Equality of two finite tuples in the carrier point is witnessed by
a single pair of transitions between the original stages. -/
theorem carrier_tuple_lift_eq_iff (hc : c.IsColimit) {I : Type i} [Finite I]
    {j k : J} (x : I → (D.obj j).Carrier) (y : I → (D.obj k).Carrier) :
    (∀ p, c.ι j (x p) = c.ι k (y p)) ↔
      ∃ (l : J) (f : j ⟶ l) (g : k ⟶ l), ∀ p, D.map f (x p) = D.map g (y p) := by
  constructor
  · intro he
    let h := enlargedCarrierIsColimit.{s, u, v, w, z, 0} hc
    obtain ⟨l, f, g, hfg⟩ := (tuple_lift_eq_iff h
      (fun p => ULift.up (x p)) (fun p => ULift.up (y p))).mp
      (fun p => congrArg ULift.up (he p))
    exact ⟨l, f, g, fun p => congrArg ULift.down (hfg p)⟩
  · rintro ⟨l, f, g, hfg⟩ p
    exact (c.ι_naturality_apply f (x p)).symm.trans
      ((congrArg (c.ι l) (hfg p)).trans (c.ι_naturality_apply g (y p)))

/-- An independently sized carrier colimit carries the unique model operations
for which the original cocone legs are homomorphisms. -/
theorem colimit_of_carrier_cocone :
    NonemptyEquationalFilteredColimitSpec.CrossUniverseCreation.{s, u, v, w, z} := by
  intro S E J _ _ D c hc
  change J ⥤ NonemptyEquationalModel.{s, u} S E at D
  obtain ⟨j⟩ : Nonempty J := IsFiltered.nonempty
  obtain ⟨x⟩ := (D.obj j).property
  let K := D ⋙ liftFunctor.{s, u, z} S E
  let lc : Cocone (K ⋙ forget S E) :=
    Functor.coconeTypesEquiv _ (enlargedCarrierCocone.{s, u, v, w, z, 0} c)
  obtain ⟨_, P, hP, hPE, _⟩ := unique_algebra_on_carrier (D := K) lc
    (enlargedCarrierIsColimit.{s, u, v, w, z, 0} hc)
  let M : Algebra S c.pt := ⟨fun σ a => (P.op σ (fun k => ULift.up (a k))).down⟩
  have hM : AlgebraLegs D c M := fun j σ a =>
    congrArg ULift.down (hP j σ (fun p => ULift.up (a p)))
  let e : AlgIso M P := ⟨Equiv.ulift.symm, fun _ _ => rfl⟩
  have hME : M.SatisfiesIdentities E := fun eq he =>
    (Algebra.satisfiesIdentity_iff_of_iso e).mpr (hPE eq he)
  refine ⟨⟨c.ι j x⟩, M, hM, hME, ?_⟩
  intro N hN
  cases N with
  | mk op =>
    congr
    funext σ y
    obtain ⟨k, a, ha⟩ := carrier_tuple_lift hc y
    rw [← funext ha]
    exact (hN k σ a).symm.trans (hM k σ a)

/-- The quotient carrier, with the quotient maps as legs, admits the colimit algebra. -/
theorem actual_colimit : NonemptyEquationalFilteredColimitSpec.ActualColimit.{s, u, v, w} := by
  intro S E J _ _ D
  exact colimit_of_carrier_cocone D _ (carrierDiagram D).isColimit_coconeTypes

/-- A compatible cocone of original homomorphisms factors uniquely through the
colimit by an operation-preserving map, at any target level. -/
theorem factors_through_carrier_colimit :
    NonemptyEquationalFilteredColimitSpec.CrossUniverseFactorization.{s, u, v, w, z, b} := by
  intro S E J _ _ D c hc M hM B f hf
  change J ⥤ NonemptyEquationalModel.{s, u} S E at D
  let c' : (carrierDiagram D).CoconeTypes.{b} :=
    { pt := B.val.val.Carrier
      ι := fun j => f j
      ι_naturality := fun g => funext (hf g) }
  let h : Hom M B.val.val.algebra :=
    { toFun := hc.desc c'
      map_op' := fun σ x => by
        obtain ⟨j, a, ha⟩ := carrier_tuple_lift hc x
        rw [← funext ha, ← hM j σ a]
        calc
          _ = f j ((D.obj j).algebra.op σ a) := hc.fac_apply c' j _
          _ = B.val.val.algebra.op σ (fun k => f j (a k)) := Hom.map_op (f j) σ a
          _ = _ := congrArg (B.val.val.algebra.op σ)
            (funext fun k => (hc.fac_apply c' j (a k)).symm) }
  refine ⟨h, fun j x => hc.fac_apply c' j x, ?_⟩
  intro g hg
  apply DFunLike.coe_injective
  exact hc.funext (fun j => funext fun x => (hg j x).trans (hc.fac_apply c' j x).symm)

/-- The ordinary ambient category has the required shape of filtered colimits. -/
theorem has_ambient_filtered_colimits :
    HasColimitsOfShape J (NonemptyEquationalModel.{s, max v w t} S E) := by
  let : Small.{max v w t} J := small_max.{max w t, v} J
  infer_instance

/-- The ordinary colimit of the enlarged stages agrees with the original colimit,
and its legs are the original legs under the carrier equivalence. -/
theorem ordinary_carrier_transport :
    NonemptyEquationalFilteredColimitSpec.OrdinaryCarrierTransport.{s, u, v, w, z, t} := by
  intro S E J _ _ D c hc M hM K _
  change J ⥤ NonemptyEquationalModel.{s, u} S E at D
  change J ⥤ NonemptyEquationalModel.{s, max s u v w z t} S E at K
  obtain ⟨hN, P, _, hPE, hUnique⟩ := colimit_of_carrier_cocone D c hc
  have hME : M.SatisfiesIdentities E := hUnique M hM ▸ hPE
  let B : NonemptyEquationalModel.{s, z} S E := ofAlgebra M hN hME
  let eB := liftIsoValue.{s, z, max s u v w t} B
  let L : Cocone K :=
    { pt := NonemptyEquationalModelSpec.liftValue.{s, z, max s u v w t} B
      ι :=
        { app := fun j => homCongrValue (liftIsoValue.{s, u, max s v w z t} (D.obj j))
              eB ⟨c.ι j, hM j⟩
          naturality := by
            intro i j g
            apply Hom.ext
            intro x
            exact congrArg ULift.up (c.ι_naturality_apply g x.down) } }
  let hLCarrier : IsColimit ((forget S E).mapCocone L) :=
    enlargedCarrierIsColimit.{s, u, v, w, z, max s v w t} hc
  let hL : IsColimit L := isColimitOfReflects (forget S E) hLCarrier
  let q := hL.coconePointUniqueUpToIso (colimit.isColimit K)
  let e : AlgIso M (colimit K).val.val.algebra :=
    { toEquiv := eB.toEquiv.trans (((forget S E).mapIso q).toEquiv)
      map_op' := (Hom.comp (show Hom L.pt.val.val.algebra (colimit K).val.val.algebra from q.hom)
        (HomomorphismSpec.isoHomValue eB)).map_op' }
  refine ⟨e, fun j x => ?_⟩
  exact ConcreteCategory.congr_hom
    (hL.comp_coconePointUniqueUpToIso_hom (colimit.isColimit K) j) (ULift.up x)

/-- Under the natural hom-set equivalences the original comparison commutes
with the ordinary comparison, on every representative and hence on the quotient. -/
theorem ordinary_hom_transport :
    NonemptyEquationalFilteredColimitSpec.OrdinaryHomTransport.{s, u, v, w, z, a, t} := by
  intro S E J _ _ D A c M hM K A' G H eStage _ _ e he
  change J ⥤ NonemptyEquationalModel.{s, u} S E at D
  change J ⥤ NonemptyEquationalModel.{s, max s u a v w z t} S E at K
  change NonemptyEquationalModel.{s, max s u a v w z t} S E ⥤ Type (max s u a v w z t) at G
  have hn : ∀ {i j} (g : i ⟶ j) (f : H.obj i),
      eStage j (H.map g f) = (K ⋙ G).map g (eStage i f) := by
    intro i j g f
    change @Eq (Hom A'.val.val.algebra (K.obj j).algebra) _ _
    apply Hom.ext
    intro x
    rfl
  have hn' {i j} (g : i ⟶ j) :
      (eStage j) ∘ (H.map g) = ((K ⋙ G).map g) ∘ (eStage i) := funext (hn g)
  let dc := (K ⋙ G).coconeTypesEquiv.symm (colimit.cocone (K ⋙ G))
  have hdc : dc.IsColimit :=
    (Types.isColimit_iff_coconeTypesIsColimit _).mp ⟨colimit.isColimit (K ⋙ G)⟩
  let q := (hdc.precompose (G := H) eStage hn').equiv
  have hq (j : J) (f : H.obj j) :
      q (H.ιColimitType j f) = colimit.ι (K ⋙ G) j (eStage j f) := rfl
  let eTarget := homCongrValue (liftIsoValue.{s, a, max s u a v w z t} A) e
  let cmp := H.descColimitType (homCocone D A c M hM)
  have hcmp (x : H.ColimitType) : eTarget (cmp x) = colimit.post K G (q x) := by
    obtain ⟨j, f, rfl⟩ := H.ιColimitType_jointly_surjective x
    rw [hq]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (colimit.ι_post K G j) (eStage j f)).symm
    change @Eq (Hom A'.val.val.algebra (colimit K).algebra) _ _
    apply Hom.ext
    intro x
    exact he j _
  refine ⟨hn, ⟨q, hq, hcmp⟩, ?_⟩
  have hb : Function.Bijective cmp ↔ Function.Bijective (colimit.post K G) := by
    calc
      Function.Bijective cmp ↔ Function.Bijective (eTarget ∘ cmp) :=
        (eTarget.bijective.of_comp_iff' cmp).symm
      _ ↔ Function.Bijective ((colimit.post K G) ∘ q) :=
        Iff.of_eq (congrArg Function.Bijective (funext hcmp))
      _ ↔ Function.Bijective (colimit.post K G) :=
        Function.Bijective.of_comp_iff _ q.bijective
  constructor
  · intro hc
    let : IsIso (colimit.post K G) := (isIso_iff_bijective _).mpr (hb.mp hc.bijective)
    exact preservesColimit_of_isIso_post G K
  · intro hp
    let : PreservesColimit K G := hp
    exact ⟨hb.mpr ((isIso_iff_bijective _).mp inferInstance)⟩

end CrossUniverse

end UniversalAlgebra.NonemptyEquationalModel
