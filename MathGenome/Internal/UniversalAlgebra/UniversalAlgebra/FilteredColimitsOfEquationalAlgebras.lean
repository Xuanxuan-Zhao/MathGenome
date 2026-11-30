import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FilteredColimitsOfEquationalAlgebras
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EquationalSetAlgebra
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EvaluationNaturality
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FilteredSetRepresentatives

universe s u v w

namespace UniversalAlgebra

open CategoryTheory CategoryTheory.Limits
open FilteredSetRepresentatives (tuple_lift tuple_lift_eq_iff)

namespace EquationalSetAlgebra

variable {S : Signature.{s}} {E : Set (ContextualIdentity S)}
variable {J : Type v} [Category.{w} J] [IsFiltered J]
variable {D : J ⥤ EquationalSetAlgebra.{s, u} S E}
variable {c : Cocone (D ⋙ forget S E)}

omit [IsFiltered J] in
private theorem carrier_leg_map {i j : J} (f : i ⟶ j) (x : D.obj i) :
    c.ι.app j (D.map f x) = c.ι.app i x :=
  ConcreteCategory.congr_hom (c.w f) x

private theorem stage_operation_eq (hc : IsColimit c) (σ : S.Symbol) {i j : J}
    (a : Fin (S.arity σ) → D.obj i) (b : Fin (S.arity σ) → D.obj j)
    (h : ∀ p, c.ι.app i (a p) = c.ι.app j (b p)) :
    c.ι.app i ((D.obj i).algebra.op σ a) = c.ι.app j ((D.obj j).algebra.op σ b) := by
  obtain ⟨k, f, g, hfg⟩ := (tuple_lift_eq_iff hc a b).mp h
  calc
    c.ι.app i ((D.obj i).algebra.op σ a) =
        c.ι.app k (D.map f ((D.obj i).algebra.op σ a)) := (carrier_leg_map f _).symm
    _ = c.ι.app k ((D.obj k).algebra.op σ (fun p => D.map f (a p))) :=
      congrArg (c.ι.app k) (Hom.map_op (D.map f) σ a)
    _ = c.ι.app k ((D.obj k).algebra.op σ (fun p => D.map g (b p))) :=
      congrArg (fun x => c.ι.app k ((D.obj k).algebra.op σ x)) (funext hfg)
    _ = c.ι.app k (D.map g ((D.obj j).algebra.op σ b)) :=
      congrArg (c.ι.app k) (Hom.map_op (D.map g) σ b).symm
    _ = c.ι.app j ((D.obj j).algebra.op σ b) := carrier_leg_map g _

/-- Calculate an operation at a stage containing a lift of its input tuple. -/
private noncomputable def colimitAlgebra (hc : IsColimit c) : Algebra S c.pt where
  op σ x :=
    let j := (tuple_lift hc x).choose
    let a := (tuple_lift hc x).choose_spec.choose
    c.ι.app j ((D.obj j).algebra.op σ a)

private theorem colimit_operation (hc : IsColimit c) (σ : S.Symbol) {j : J}
    (a : Fin (S.arity σ) → D.obj j) :
    c.ι.app j ((D.obj j).algebra.op σ a) =
      (colimitAlgebra hc).op σ (fun p => c.ι.app j (a p)) := by
  let x : Fin (S.arity σ) → c.pt := fun p => c.ι.app j (a p)
  exact stage_operation_eq hc σ a (tuple_lift hc x).choose_spec.choose
    (fun p => ((tuple_lift hc x).choose_spec.choose_spec p).symm)

private def colimitLeg (hc : IsColimit c) (j : J) :
    Hom (D.obj j).algebra (colimitAlgebra hc) where
  toFun := fun x => c.ι.app j x
  map_op' := fun σ a => colimit_operation hc σ a

private theorem colimitAlgebra_satisfies (hc : IsColimit c) :
    (colimitAlgebra hc).SatisfiesIdentities E := by
  intro e he x
  obtain ⟨j, a, ha⟩ := tuple_lift hc x
  let f := colimitLeg hc j
  have hx : f ∘ a = x := funext ha
  calc
    _ = f (Term.eval (D.obj j).algebra a e.2.1) := (hx ▸ f.map_eval a e.2.1).symm
    _ = f (Term.eval (D.obj j).algebra a e.2.2) := congrArg f ((D.obj j).satisfies e he a)
    _ = _ := hx ▸ f.map_eval a e.2.2

/-- Any colimiting carrier cocone admits exactly one interpretation for which the
legs are homomorphisms. That interpretation satisfies all the contextual equations. -/
theorem unique_algebra_on_carrier :
    FilteredEquationalColimitSpec.UniqueAlgebraOnCarrier.{s, u, v, w} := by
  intro S E J _ _ D c hc
  refine ⟨colimitAlgebra hc, fun j σ a => colimit_operation hc σ a,
    colimitAlgebra_satisfies hc, ?_⟩
  intro N hN
  cases N with
  | mk op =>
    congr
    funext σ x
    obtain ⟨j, a, ha⟩ := tuple_lift hc x
    rw [← funext ha]
    exact (hN j σ a).symm.trans (colimit_operation hc σ a)

private noncomputable def colimitCocone (hc : IsColimit c) : Cocone D where
  pt := ofAlgebra (colimitAlgebra hc) (colimitAlgebra_satisfies hc)
  ι :=
    { app := colimitLeg hc
      naturality := fun _ _ f => Hom.ext fun x => carrier_leg_map (c := c) f x }

omit [IsFiltered J] in
private theorem carrier_desc_apply (hc : IsColimit c) (t : Cocone D) (j : J) (x : D.obj j) :
    hc.desc ((forget S E).mapCocone t) (c.ι.app j x) = t.ι.app j x :=
  ConcreteCategory.congr_hom (hc.fac ((forget S E).mapCocone t) j) x

private noncomputable def colimitDesc (hc : IsColimit c) (t : Cocone D) :
    (colimitCocone hc).pt ⟶ t.pt where
  toFun := fun x => hc.desc ((forget S E).mapCocone t) x
  map_op' σ x := by
    obtain ⟨j, a, ha⟩ := tuple_lift hc x
    change Fin (S.arity σ) → (D.obj j).Carrier at a
    have hx : (fun p => c.ι.app j (a p)) = x := funext ha
    subst x
    change hc.desc ((forget S E).mapCocone t)
        ((colimitAlgebra hc).op σ (fun p => c.ι.app j (a p))) =
      t.pt.algebra.op σ (fun p => hc.desc ((forget S E).mapCocone t) (c.ι.app j (a p)))
    exact (congrArg (fun z : c.pt => hc.desc ((forget S E).mapCocone t) z)
      (colimit_operation hc σ a).symm).trans <|
      (carrier_desc_apply hc t j _).trans <|
      (Hom.map_op (t.ι.app j) σ a).trans <|
      congrArg (t.pt.algebra.op σ) (funext fun p => (carrier_desc_apply hc t j (a p)).symm)

private noncomputable def colimitCoconeIsColimit (hc : IsColimit c) :
    IsColimit (colimitCocone hc) where
  desc := colimitDesc hc
  fac t j := Hom.ext fun x => carrier_desc_apply hc t j x
  uniq t f hf := by
    apply (forget S E).map_injective
    exact hc.uniq ((forget S E).mapCocone t) ((forget S E).map f)
      (fun j => congrArg ((forget S E).map) (hf j))

/-- The forgetful functor creates the colimit of every filtered diagram. -/
noncomputable instance createsFilteredColimitsOfShape :
    CreatesColimitsOfShape J (forget.{s, u} S E) where
  CreatesColimit := createsColimitOfReflectsIso fun c hc =>
    { liftedCocone := colimitCocone hc
      validLift := Cocone.ext (Iso.refl c.pt)
      makesColimit := colimitCoconeIsColimit hc }

theorem creates_filtered_colimits :
    FilteredEquationalColimitSpec.CreatesFilteredColimits.{s, u, v, w} := by
  intro S E J _ _
  exact ⟨createsFilteredColimitsOfShape⟩

/-- Equational Set-algebras admit colimits of small filtered diagrams. -/
instance hasFilteredColimitsOfShape [Small.{u} J] :
    HasColimitsOfShape J (EquationalSetAlgebra.{s, u} S E) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (forget S E)

/-- The carrier functor preserves colimits of small filtered diagrams. -/
theorem forgetPreservesFilteredColimitsOfShape [Small.{u} J] :
    PreservesColimitsOfShape J (forget.{s, u} S E) :=
  inferInstance

end EquationalSetAlgebra

/-- Small filtered colimits of sets commute with all finite limits. -/
theorem filtered_colimits_of_types_commute_finite_limits
    {J : Type v} [Category.{w} J] [IsFiltered J] [Small.{u} J] :
    PreservesFiniteLimits (colim : (J ⥤ Type u) ⥤ Type u) :=
  filtered_colim_preservesFiniteLimits_of_types

end UniversalAlgebra
