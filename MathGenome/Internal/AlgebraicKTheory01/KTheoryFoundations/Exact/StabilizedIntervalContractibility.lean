import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizedIntervalContractibility
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.MarkedIntervals
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.IntervalNerve
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizationCategory
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenA

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v d w

noncomputable section

namespace KTheoryFoundations.StabilizedIntervals

open Specs.C07 Specs.MarkedIntervals Specs.StabilizedIntervals
open Specs.MarkedIntervals.Action.Stabilized

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
set_option backward.isDefEq.respectTransparency false

section Action

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {D : Type d} [Category.{w} D] {a : Action E D}
variable {X Y : a.Objects}

private abbrev withLeg (r : Slots.Rep (single X.denominator) (single Y.denominator))
    (k : a.add r.summand X.interval ⟶ Y.interval) : Rep a X Y :=
  ⟨r.summand, r.leg (), k⟩

private lemma map_withLeg (r : Slots.Rep (single X.denominator) (single Y.denominator))
    (k : a.add r.summand X.interval ⟶ Y.interval) :
    (denominatorFunctor a).map (represented (withLeg r k)) = Slots.arrow r := by
  apply congrArg Slots.arrow
  apply Slots.rep_mk_eq
  rintro ⟨⟩
  rfl

private lemma withLeg_injective (r : Slots.Rep (single X.denominator) (single Y.denominator)) :
    Function.Injective (fun k => represented (withLeg (a := a) r k)) := by
  intro k l h
  obtain ⟨e, hb, hl⟩ := (represented_eq_iff _ _).mp h
  have he : e = Iso.refl _ := by
    apply Iso.ext
    have hb' : biprod.map e.hom (𝟙 X.denominator) = 𝟙 _ :=
      (cancel_mono (r.leg ()).hom).mp (hb.trans (Category.id_comp _).symm)
    simpa using congrArg (fun k => biprod.inl ≫ k ≫ biprod.fst) hb'
  subst e
  simpa only [a.map_id, Category.id_comp] using hl.symm

/-- With the base representative fixed, every lift has a unique interval leg. -/
private lemma exists_leg (r : Slots.Rep (single X.denominator) (single Y.denominator))
    (h : X ⟶ Y) (hh : (denominatorFunctor a).map h = Slots.arrow r) :
    ∃ k, represented (withLeg r k) = h := by
  obtain ⟨s, hs⟩ := Quotient.exists_rep h
  have hs' : Slots.arrow s.baseRep = Slots.arrow r := by rwa [← hs] at hh
  obtain ⟨e, he⟩ := Slots.arrow_eq_iff.mp hs'
  refine ⟨a.map e.symm (𝟙 X.interval) ≫ s.leg, ?_⟩
  rw [← hs]
  symm
  apply (represented_eq_iff _ _).mpr
  refine ⟨e, he (), ?_⟩
  change a.map e (𝟙 X.interval) ≫ a.map e.symm (𝟙 X.interval) ≫ s.leg = s.leg
  rw [← Category.assoc, ← a.map_comp, Iso.self_symm_id, Category.id_comp, a.map_id, Category.id_comp]

private lemma lift_comp_withLeg {L : E} (f : Slots.Rep (single X.denominator) (single L))
    (r : Slots.Rep (single L) (single Y.denominator))
    (k : a.add r.summand (a.add f.summand X.interval) ⟶ Y.interval) :
    represented (liftRepresentative f) ≫ represented (withLeg (X := liftTarget f) r k) =
      represented (withLeg (Slots.compRep f r) ((a.assoc r.summand f.summand X.interval).hom ≫ k)) := by
  rw [represented_comp]
  apply congrArg represented
  simp only [compRep, liftRepresentative, withLeg, a.map_id, Category.id_comp]

/-- Adding the base summand to the interval gives a strongly cocartesian lift. -/
theorem chosenLift : Specs.StabilizedIntervals.ChosenLift.{u,v,d,w} := by
  intro E _ _ _ D _ a X L f
  refine { toIsHomLift := ?_, universal_property' := ?_ }
  · apply IsHomLift.of_fac' _ _ _ rfl rfl
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
      map_withLeg (X := X) (Y := liftTarget f) f (𝟙 (a.add f.summand X.interval))
  · intro Y g h hh
    refine Quotient.inductionOn (motive := fun g => (denominatorFunctor a).IsHomLift
      (Slots.arrow f ≫ g) h → ∃! χ : liftTarget f ⟶ Y,
        (denominatorFunctor a).IsHomLift g χ ∧ represented (liftRepresentative f) ≫ χ = h)
      g ?_ hh
    intro r hr
    have hbase : (denominatorFunctor a).map h = Slots.arrow (Slots.compRep f r) := by
      rw [← Slots.arrow_comp]
      exact (@IsHomLift.eq_of_isHomLift _ _ _ _ (denominatorFunctor a)
        X Y (Slots.arrow f ≫ Slots.arrow r) h hr).symm
    obtain ⟨l, hl⟩ := exists_leg (Slots.compRep f r) h hbase
    let e := a.assoc r.summand f.summand X.interval
    refine ⟨represented (withLeg (X := liftTarget f) r (e.inv ≫ l)), ⟨?_, ?_⟩, ?_⟩
    · apply IsHomLift.of_fac' _ _ _ rfl rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact map_withLeg (X := liftTarget f) (Y := Y) r (e.inv ≫ l)
    · rw [lift_comp_withLeg, e.hom_inv_id_assoc, hl]
    · rintro χ ⟨hχ, hc⟩
      have hbase' : (denominatorFunctor a).map χ = Slots.arrow r :=
        (IsHomLift.eq_of_isHomLift (denominatorFunctor a) _ χ).symm
      obtain ⟨k, hk⟩ := exists_leg r χ hbase'
      have hleg : e.hom ≫ k = l := by
        apply withLeg_injective (Slots.compRep f r)
        calc
          represented (withLeg (Slots.compRep f r) (e.hom ≫ k)) =
              represented (liftRepresentative f) ≫ represented (withLeg r k) :=
            (lift_comp_withLeg f r k).symm
          _ = h := by rw [hk, hc]
          _ = represented (withLeg (Slots.compRep f r) l) := hl.symm
      rw [← hk, ← hleg, e.inv_hom_id_assoc]

private abbrev baseIdentity (L : E) : Slots.Rep (single L) (single L) :=
  ⟨0, fun _ => leftUnit L⟩

private lemma baseIdentity_arrow (L : E) : Slots.arrow (baseIdentity L) = 𝟙 (single L) := by
  change _ = Slots.arrow (Slots.isoRep (X := single L) (Y := single L) (fun _ => Iso.refl L))
  apply congrArg Slots.arrow
  apply Slots.rep_mk_eq
  rintro ⟨⟩
  simp

/-- The interval category maps to the strict fiber using the zero summand. -/
def strictFiberFunctor (a : Action E D) (L : E) : D ⥤ (denominatorFunctor a).Fiber (single L) where
  obj I := ⟨⟨L, I⟩, rfl⟩
  map {I J} f := ⟨represented (withLeg (X := ⟨L, I⟩) (Y := ⟨L, J⟩)
    (baseIdentity L) ((a.unit I).hom ≫ f)), by
    apply IsHomLift.of_fac' _ _ _ rfl rfl
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id, baseIdentity_arrow] using
      map_withLeg (X := (⟨L, I⟩ : a.Objects)) (Y := ⟨L, J⟩) (baseIdentity L) ((a.unit I).hom ≫ f)⟩
  map_id I := by
    apply Subtype.ext
    change represented (withLeg (baseIdentity L) ((a.unit I).hom ≫ 𝟙 I)) =
      represented (idRep (⟨L, I⟩ : a.Objects))
    rw [Category.comp_id]
    rfl
  map_comp {I J K} f g := by
    apply Subtype.ext
    change represented (withLeg (X := (⟨L, I⟩ : a.Objects)) (Y := ⟨L, K⟩)
      (baseIdentity L) ((a.unit I).hom ≫ (f ≫ g))) =
      represented (compRep
        (withLeg (X := (⟨L, I⟩ : a.Objects)) (Y := ⟨L, J⟩) (baseIdentity L) ((a.unit I).hom ≫ f))
        (withLeg (X := (⟨L, J⟩ : a.Objects)) (Y := ⟨L, K⟩) (baseIdentity L) ((a.unit J).hom ≫ g)))
    symm
    apply (represented_eq_iff _ _).mpr
    refine ⟨rightUnit (0 : E), ?_, ?_⟩
    · change biprod.map (rightUnit (0 : E)).hom (𝟙 L) ≫ (leftUnit L).hom = _
      dsimp only [withLeg, compRep, Rep.baseRep, Slots.compRep, baseIdentity, Slots.isoRep]
      simp only [Iso.trans_hom, biprod.mapIso_hom, Iso.refl_hom, leftUnit_hom]
      have hu : (biprod.associator (0 : E) 0 L).hom ≫ biprod.map (𝟙 (0 : E)) biprod.snd =
          biprod.map biprod.fst (𝟙 L) := by
        apply biprod.hom_ext <;> simp
        exact (isZero_zero E).eq_of_tgt _ _
      rw [← Category.assoc, hu, rightUnit_hom]
    · change a.map (rightUnit (0 : E)) (𝟙 I) ≫ (a.unit I).hom ≫ f ≫ g =
        (a.assoc 0 0 I).hom ≫ a.map (Iso.refl 0) ((a.unit I).hom ≫ f) ≫ (a.unit J).hom ≫ g
      have hmap := a.map_comp (Iso.refl (0 : E)) (Iso.refl 0) (a.unit I).hom f
      rw [Iso.refl_trans] at hmap
      rw [hmap, Category.assoc, reassoc_of% (a.unit_natural f)]
      simp only [reassoc_of% (a.right_unit (0 : E) I)]

theorem strictFiber : StrictFiber.{u,v,d,w} := by
  intro E _ _ _ D _ a L
  let F := strictFiberFunctor a L
  have faithful : F.Faithful := by
    constructor
    intro I J f g h
    apply (cancel_epi (a.unit I).hom).mp
    apply withLeg_injective (a := a) (X := ⟨L, I⟩) (Y := ⟨L, J⟩) (baseIdentity L)
    exact congrArg Subtype.val h
  have full : F.Full := by
    constructor
    intro I J h
    have hh : (denominatorFunctor a).map h.val = Slots.arrow (baseIdentity L) :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ (denominatorFunctor a)
        ⟨L, I⟩ ⟨L, J⟩ _ h.val h.prop).symm.trans (baseIdentity_arrow L).symm
    obtain ⟨k, hk⟩ := exists_leg (baseIdentity L) h.val hh
    refine ⟨(a.unit I).inv ≫ k, Subtype.ext ?_⟩
    change represented (withLeg (baseIdentity L) ((a.unit I).hom ≫ (a.unit I).inv ≫ k)) = h.val
    rwa [Iso.hom_inv_id_assoc]
  have essSurj : F.EssSurj := by
    constructor
    intro Y
    refine ⟨Y.val.interval, ⟨eqToIso (Subtype.ext ?_)⟩⟩
    apply Action.Objects.ext
    · exact (congrArg (fun (L : Addition E) => L.obj ()) Y.property).symm
    · rfl
  let : F.IsEquivalence := { full := full, faithful := faithful, essSurj := essSurj }
  exact ⟨F.asEquivalence⟩

end Action

section Comma

variable {C B : Type u} [SmallCategory C] [SmallCategory B] (p : C ⥤ B) (b : B)

/-- Include the strict fiber as the comma objects with an identity base arrow. -/
private def fiberToComma : p.Fiber b ⥤ CostructuredArrow p b where
  obj X := CostructuredArrow.mk (eqToHom X.property)
  map {X Y} f := CostructuredArrow.homMk f.val (by
    let := f.property
    change p.map f.val ≫ eqToHom Y.property = eqToHom X.property
    simpa only [Category.comp_id] using (IsHomLift.commSq p (𝟙 b) f.val).w)
  map_id X := CostructuredArrow.hom_ext _ _ rfl
  map_comp f g := CostructuredArrow.hom_ext _ _ rfl

/-- Cocartesian transport gives the unit of the comparison with the strict fiber. -/
private theorem comma_transport
    (cocart : ∀ X : CostructuredArrow p b, ∃ (Y : C) (φ : X.left ⟶ Y),
      p.IsCocartesian X.hom φ) :
    ∃ R : CostructuredArrow p b ⥤ p.Fiber b, Nonempty (𝟭 _ ⟶ R ⋙ fiberToComma p b) := by
  classical
  choose target lift hlift using cocart
  let (X : CostructuredArrow p b) : p.IsCocartesian X.hom (lift X) := hlift X
  let toFiber (X : CostructuredArrow p b) : p.Fiber b :=
    ⟨target X, IsHomLift.codomain_eq p X.hom (lift X)⟩
  have lift_comm (X : CostructuredArrow p b) :
      p.map (lift X) ≫ eqToHom (toFiber X).property = X.hom := by
    simpa only [eqToHom_refl, Category.id_comp] using (IsHomLift.commSq p X.hom (lift X)).w
  let {X Y : CostructuredArrow p b} (f : X ⟶ Y) :
      p.IsHomLift X.hom (f.left ≫ lift Y) :=
    IsHomLift.of_commsq p _ _ rfl (toFiber Y).property (by
      rw [p.map_comp, Category.assoc, lift_comm, CostructuredArrow.w, eqToHom_refl, Category.id_comp])
  let liftMap {X Y : CostructuredArrow p b} (f : X ⟶ Y) : target X ⟶ target Y :=
    Functor.IsCocartesian.map p X.hom (lift X) (f.left ≫ lift Y)
  have fac {X Y : CostructuredArrow p b} (f : X ⟶ Y) :
      lift X ≫ liftMap f = f.left ≫ lift Y :=
    Functor.IsCocartesian.fac p X.hom (lift X) _
  let R : CostructuredArrow p b ⥤ p.Fiber b :=
    { obj := toFiber
      map f := ⟨liftMap f, by dsimp [liftMap]; infer_instance⟩
      map_id X := by
        apply Subtype.ext
        change liftMap (𝟙 X) = 𝟙 (target X)
        let : p.IsHomLift (𝟙 b) (𝟙 (target X)) := IsHomLift.id (toFiber X).property
        apply Functor.IsCocartesian.ext p X.hom (lift X)
        rw [fac, CostructuredArrow.id_left, Category.id_comp, Category.comp_id]
      map_comp {X Y Z} f g := by
        apply Subtype.ext
        change liftMap (f ≫ g) = liftMap f ≫ liftMap g
        let : p.IsHomLift (𝟙 b) (liftMap f) := by dsimp [liftMap]; infer_instance
        let : p.IsHomLift (𝟙 b) (liftMap g) := by dsimp [liftMap]; infer_instance
        apply Functor.IsCocartesian.ext p X.hom (lift X)
        rw [fac, ← Category.assoc, fac, Category.assoc, fac]
        exact Category.assoc _ _ _ }
  refine ⟨R, ⟨?_⟩⟩
  refine { app := fun X => CostructuredArrow.homMk (lift X) (lift_comm X), naturality := ?_ }
  intro X Y f
  apply CostructuredArrow.hom_ext
  exact (fac f).symm

end Comma

open TopologyModelSpec (classifyingSpace classifyingVertex)
open private contractible_of_factorization contractible_of_categoryEquivalence
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenA

section ExactCategory

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

private theorem markedContractible (A : ExactStructureData E) :
    ContractibleSpace (classifyingSpace.obj (Cat.of (Marked A))) := by
  apply contractible_of_categoryEquivalence (KTheoryFoundations.MarkedIntervals.forgetEquivalence A)
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, (intervalContractions A).2⟩

theorem commaContractible : CommaContractible.{u} := by
  intro E _ _ _ A b
  obtain ⟨L, rfl⟩ : ∃ L : E, b = single L := by
    refine ⟨b.obj (), ?_⟩
    ext i
    cases i
    rfl
  let P := denominatorFunctor (markedAction A)
  obtain ⟨R, ⟨η⟩⟩ := comma_transport P (single L) (fun X => by
    refine Quotient.inductionOn X.hom (motive := fun f =>
      ∃ (Y : StabilizedMarked A) (φ : X.left ⟶ Y), P.IsCocartesian f φ) ?_
    intro f
    let := chosenLift (a := markedAction A) (X := X.left) f
    exact ⟨liftTarget f, represented (liftRepresentative f), inferInstance⟩)
  obtain ⟨e⟩ := strictFiber (markedAction A) L
  exact contractible_of_factorization R (fiberToComma P (single L))
    (contractible_of_categoryEquivalence e.symm (markedContractible A))
    (Topology.classifyingNatTrans η)

private theorem stabilizedMarkedContractible (A : ExactStructureData E) :
    ContractibleSpace (classifyingSpace.obj (Cat.of (StabilizedMarked A))) := by
  obtain ⟨initial⟩ := Stabilization.initialZero (E := E)
  let : ContractibleSpace (classifyingSpace.obj (Cat.of (Addition E))) :=
    (contractible_iff_id_nullhomotopic _).2 ⟨_, Topology.classifyingInitialContraction initial⟩
  let f := (classifyingSpace.map (denominatorFunctor (markedAction A)).toCatHom).hom
  have hf := QuillenA.costructuredArrowCriterion (denominatorFunctor (markedAction A))
    (commaContractible A)
  obtain ⟨g, hl, hr⟩ := Topology.realizationWhitehead f hf
  exact (ContinuousMap.HomotopyEquiv.mk f g hl hr).contractibleSpace

private theorem contract_to {T : Type u} [TopologicalSpace T] [ContractibleSpace T] (t : T) :
    (ContinuousMap.id T).Homotopic (ContinuousMap.const T t) := by
  obtain ⟨z, h⟩ := id_nullhomotopic T
  have ht : (ContinuousMap.const T t).Homotopic (ContinuousMap.const T z) := by
    simpa only [ContinuousMap.comp_const, ContinuousMap.id_apply, ContinuousMap.const_apply] using
      h.comp (ContinuousMap.Homotopic.refl (ContinuousMap.const T t))
  exact h.trans ht.symm

/-- The marked stabilized interval category contracts to its all-zero vertex. -/
theorem markedContraction : MarkedContraction.{u} := by
  intro E _ _ _ A
  let := stabilizedMarkedContractible A
  exact contract_to (classifyingVertex (markedZero A))

/-- Forgetting the quotient markings gives the corresponding bare contraction. -/
theorem bareContraction : BareContraction.{u} := by
  intro E _ _ _ A
  let := contractible_of_categoryEquivalence
    (KTheoryFoundations.MarkedIntervals.stabilizedForgetEquivalence A).symm (stabilizedMarkedContractible A)
  exact contract_to (classifyingVertex (bareZero A))

end ExactCategory

end KTheoryFoundations.StabilizedIntervals
