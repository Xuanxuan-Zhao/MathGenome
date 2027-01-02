import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RelativeK

noncomputable section
namespace IndexGeometry.TOP05.RelativeK

abbrev Family.{u} := @RelativeKSpec.Family.{u}
abbrev single.{u} := @RelativeKSpec.single.{u}
abbrev whitney.{u} := @RelativeKSpec.whitney.{u}
abbrev Presented.{u} := @RelativeKSpec.Presented.{u}
abbrev Along.{u} := @RelativeKSpec.Along.{u}
abbrev Identification.{u} := @RelativeKSpec.Identification.{u}
abbrev inc.{u} := @RelativeKSpec.inc.{u}
abbrev Triple.{u} := @RelativeKSpec.Triple.{u}
abbrev directSum.{u} := @RelativeKSpec.directSum.{u}
abbrev neutral.{u} := @RelativeKSpec.neutral.{u}
abbrev IsRestriction.{u} := @RelativeKSpec.IsRestriction.{u}
abbrev endpoint.{u} := @RelativeKSpec.endpoint.{u}
abbrev Homotopic.{u} := @RelativeKSpec.Homotopic.{u}
abbrev Rel.{u} := @RelativeKSpec.Rel.{u}
abbrev tripleSetoid.{u} := @RelativeKSpec.tripleSetoid.{u}
abbrev Classes.{u} := @RelativeKSpec.Classes.{u}
abbrev mk.{u} := @RelativeKSpec.mk.{u}
abbrev add.{u} := @RelativeKSpec.add.{u}
abbrev relative.{u} := @RelativeKSpec.relative.{u}
abbrev negativeOne.{u} := @RelativeKSpec.negativeOne.{u}
abbrev ofBundles.{u} := @RelativeKSpec.ofBundles.{u}
abbrev OddFamily.{u} := @RelativeKSpec.OddFamily.{u}
abbrev operator.{u} := @RelativeKSpec.operator.{u}
abbrev InverseOn.{u} := @RelativeKSpec.InverseOn.{u}
abbrev block.{u} := @RelativeKSpec.block.{u}
abbrev ofOdd.{u} := @RelativeKSpec.ofOdd.{u}

variable {X : Type*} [TopologicalSpace X] {A : Set X}
  {E F : PlaneBundle ℂ X}

/-- On individual bundles the test formulation recovers ordinary continuity
on the subspace of the total space above A. -/
theorem along_iff_continuous
    (f : ∀ a : A, E.Fiber a.val → F.Fiber a.val) :
    Along (single E) (single F) (inc A) (inc A) f ↔
    Continuous (fun p : {p : E.Total // E.proj p ∈ A} =>
      F.point (E.proj p.val) (f ⟨_,p.property⟩ (E.vector p.val))) := by
  constructor
  · intro h
    have cp : Continuous E.proj := by
      apply continuous_sigma
      intro n
      exact continuous_subtype_val.comp
        (FiberBundle.continuous_proj (E.part n).F (E.part n).E)
    let b : C({p : E.Total // E.proj p ∈ A}, A) :=
      ⟨fun p => ⟨_,p.property⟩, (cp.comp continuous_subtype_val).subtype_mk _⟩
    apply h b (fun p => E.vector p.val)
    change Continuous (fun p : {p : E.Total // E.proj p ∈ A} =>
      E.point (E.proj p.val) (E.vector p.val))
    refine continuous_subtype_val.congr ?_
    rintro ⟨⟨n,⟨⟨x,e⟩,v⟩⟩,_⟩
    subst n
    rfl
  · intro h T _ b v hv
    change Continuous (fun t => E.point (b t).val (v t)) at hv
    exact h.comp (hv.subtype_mk (p := fun p => E.proj p ∈ A) (fun t => (b t).property))

theorem mk_directSum (a b : Triple A) :
    mk (directSum a b) = add (mk a) (mk b) := rfl

theorem mk_stabilize (a : Triple A) (D : Family X) (h : Presented D) :
    add (mk a) (mk (neutral A D h)) = mk a :=
  Quotient.sound (RelativeKSpec.Rel.symm (.stabilize a D h))

end IndexGeometry.TOP05.RelativeK
