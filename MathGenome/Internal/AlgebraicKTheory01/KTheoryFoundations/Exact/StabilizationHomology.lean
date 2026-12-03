import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizationHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizationCategory
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.MonoidCompletion
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenA
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.FilteredColumns
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialFamilyHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SpectralSequenceLocalization
import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import Mathlib.Topology.Homotopy.TopCat.ToSSet
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.Algebra.Homology.Embedding.RestrictionHomology

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Convexity
open scoped Simplicial ZeroObject

universe u

set_option backward.isDefEq.respectTransparency false

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07 TopologyModelSpec
open private realizationLift realizationLift_chart realizationChart realizationChart_zero
  realizationChart_map from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

private def difference (X : Fractions E) : Completion E :=
  MonoidCompletion.mk (isoClass (X.obj true)) (isoClass (X.obj false))

private theorem difference_arrow {X Y : Fractions E} (f : X ⟶ Y) :
    difference X = difference Y := by
  refine Quotient.inductionOn f fun (r : Slots.Rep X Y) => ?_
  have h (i : Bool) : isoClass (Y.obj i) =
      isoClass r.summand + isoClass (X.obj i) :=
    (isoClass_eq.mpr ⟨r.leg i⟩).symm.trans (isoClass_add _ _)
  unfold difference
  rw [h true, h false]
  exact MonoidCompletion.mk_eq_mk_iff.mpr ⟨0, by ac_rfl⟩

private def differenceOnSpace :
    classifyingSpace.obj (Cat.of (Fractions E)) → Completion E :=
  realizationLift (nerve (Fractions E)) (fun s _ => difference (s.obj 0))
    (fun a s _ => (difference_arrow (s.map (homOfLE (Fin.zero_le (a.toOrderHom 0))))).symm)

private theorem differenceOnSpace_chart {n : SimplexCategory}
    (s : ComposableArrows (Fractions E) n.len) (t : StdSimplex ℝ (Fin (n.len + 1))) :
    differenceOnSpace (realizationChart (X := nerve (Fractions E)) (n := n) s t) =
      difference (s.obj 0) :=
  realizationLift_chart _ _ _ _

private theorem differenceOnSpace_vertex (X : Fractions E) :
    differenceOnSpace (classifyingVertex X) = difference X := by
  have h := realizationChart_zero (X := nerve (Fractions E)) (nerveEquiv.symm X)
    (StdSimplex.single 0)
  exact (congrArg (differenceOnSpace (E := E)) h).symm.trans
    (differenceOnSpace_chart (nerveEquiv.symm X) (StdSimplex.single 0))

private def differenceOnComponents :
    PiZero (classifyingSpace.obj (Cat.of (Fractions E))) → Completion E := by
  letI : TopologicalSpace (Completion E) := ⊥
  letI : DiscreteTopology (Completion E) := ⟨rfl⟩
  have hc : Continuous (differenceOnSpace (E := E)) := by
    apply (Topology.realization_continuous_iff (nerve (Fractions E)) _).mpr
    intro n s
    have he : (differenceOnSpace ∘ simplexMap s) = fun _ => difference (s.obj 0) := by
      funext t
      exact differenceOnSpace_chart s t.down
    change Continuous (differenceOnSpace (E := E) ∘ simplexMap s)
    rw [he]
    exact continuous_const
  refine ZerothHomotopy.lift differenceOnSpace (fun x y γ => ?_)
  have hs := (isPreconnected_range (hc.comp γ.continuous)).subsingleton
  have hx : differenceOnSpace x ∈ Set.range (differenceOnSpace ∘ γ) := ⟨0, congrArg (differenceOnSpace (E := E)) γ.source⟩
  have hy : differenceOnSpace y ∈ Set.range (differenceOnSpace ∘ γ) := ⟨1, congrArg (differenceOnSpace (E := E)) γ.target⟩
  exact hs hx hy

private theorem differenceOnComponents_vertex (X : Fractions E) :
    differenceOnComponents (E := E) (component (E := E) X) = difference X :=
  differenceOnSpace_vertex X

private theorem vertexComponent_surjective :
    Function.Surjective (component (E := E)) := by
  intro c
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
  obtain ⟨n, s, t, rfl⟩ := Topology.exists_simplexMap_eq (nerve (Fractions E)) x
  let a : ⦋0⦌ ⟶ n := SimplexCategory.const _ _ 0
  let t₀ : StdSimplex ℝ (Fin (⦋0⦌.len + 1)) := StdSimplex.single 0
  let s₀ := (nerve (Fractions E)).map a.op s
  have h₀ : s₀ = nerveEquiv.symm (s.obj 0) := nerveEquiv.injective rfl
  refine ⟨s.obj 0, ?_⟩
  change ZerothHomotopy.mk (classifyingVertex (s.obj 0)) =
    ZerothHomotopy.mk (realizationChart (X := nerve (Fractions E)) s t.down)
  have hc : realizationChart s (t₀.map a) = classifyingVertex (s.obj 0) := by
    calc
      _ = realizationChart (X := nerve (Fractions E)) s₀ t₀ :=
        (realizationChart_map (X := nerve (Fractions E)) a s t₀).symm
      _ = realizationChart (X := nerve (Fractions E)) (nerveEquiv.symm (s.obj 0)) t₀ :=
        congrArg (fun z => realizationChart (X := nerve (Fractions E)) z t₀) h₀
      _ = _ := realizationChart_zero _ _
  rw [← hc]
  obtain ⟨γ⟩ := PathConnectedSpace.joined (t₀.map a) t.down
  exact ZerothHomotopy.sound (γ.map (realizationChart s).continuous)

private theorem component_eq_of_difference_eq {X Y : Fractions E}
    (h : difference X = difference Y) : component X = component Y := by
  obtain ⟨a, ha⟩ := MonoidCompletion.mk_eq_mk_iff.mp h
  obtain ⟨T, rfl⟩ := Quotient.mk_surjective a
  let A := T ⊞ Y.obj false
  let B := T ⊞ X.obj false
  let Z : Fractions E := pair (A ⊞ X.obj false) (A ⊞ X.obj true)
  let f : Slots.Rep X Z := ⟨A, fun i => by cases i <;> exact Iso.refl _⟩
  let e₀ : B ⊞ Y.obj false ≅ A ⊞ X.obj false :=
    biprod.associator _ _ _ ≪≫ biprod.mapIso (Iso.refl T) (biprod.braiding _ _) ≪≫
      (biprod.associator _ _ _).symm
  have h₁ : isoClass (B ⊞ Y.obj true) = isoClass (A ⊞ X.obj true) := by
    calc
      _ = isoClass (X.obj false) + isoClass (Y.obj true) + isoClass T := by
        simp only [B, isoClass_add]
        ac_rfl
      _ = isoClass (X.obj true) + isoClass (Y.obj false) + isoClass T := ha.symm
      _ = _ := by
        simp only [A, isoClass_add]
        ac_rfl
  obtain ⟨e₁⟩ := isoClass_eq.mp h₁
  let g : Slots.Rep Y Z := ⟨B, fun i => match i with
    | false => e₀
    | true => e₁⟩
  exact (ZerothHomotopy.sound (Topology.classifyingEdge (Slots.arrow f))).trans
    (ZerothHomotopy.sound (Topology.classifyingEdge (Slots.arrow g))).symm

private theorem differenceOnComponents_bijective :
    Function.Bijective (differenceOnComponents (E := E)) := by
  constructor
  · intro x y h
    obtain ⟨X, rfl⟩ := vertexComponent_surjective x
    obtain ⟨Y, rfl⟩ := vertexComponent_surjective y
    rw [differenceOnComponents_vertex, differenceOnComponents_vertex] at h
    exact component_eq_of_difference_eq h
  · intro z
    obtain ⟨a, b, rfl⟩ := MonoidCompletion.exists_mk z
    obtain ⟨P, rfl⟩ := Quotient.mk_surjective a
    obtain ⟨L, rfl⟩ := Quotient.mk_surjective b
    exact ⟨component (pair L P), differenceOnComponents_vertex _⟩

theorem componentCompletion : StabilizationHomologySpec.componentCompletion.{u} := by
  intro E _ _ _
  refine ⟨Equiv.ofBijective (differenceOnComponents (E := E)) (differenceOnComponents_bijective (E := E)),
    fun L P => differenceOnComponents_vertex (pair L P), ?_, ?_, vertexComponent_surjective⟩
  · intro X Y
    change differenceOnComponents (E := E) (component (sumObj X Y)) =
      differenceOnComponents (E := E) (component X) + differenceOnComponents (E := E) (component Y)
    simp only [differenceOnComponents_vertex, difference, sumObj, isoClass_add,
      MonoidCompletion.mk_add_mk]
  · intro P
    change differenceOnComponents (E := E)
      (ZerothHomotopy.mk ((classifyingSpace.map (inclusion (E := E)).toCatHom)
        (classifyingVertex (⟨P⟩ : Core E)))) = _
    exact (congrArg (fun z => differenceOnComponents (E := E) (ZerothHomotopy.mk z))
      (Topology.basedClassifyingMap (inclusion (E := E)) (⟨P⟩ : Core E)).point).trans
      ((differenceOnComponents_vertex (pair (0 : E) P)).trans
        (MonoidCompletion.of_eq_mk (isoClass P)).symm)

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07 SimplicialHomologySpec TopologyModelSpec AlgebraicTopology

theorem singularHomology_map_eq_of_homotopy
    {X Y : TopCat.{u}} {f g : X ⟶ Y} (h : TopCat.Homotopy f g)
    (A : ModuleCat.{u} ℤ) (n : ℕ) :
    ((singularHomology ℤ n).obj A).map f = ((singularHomology ℤ n).obj A).map g := by
  let F := (SimplicialObject.whiskering (Type u) (ModuleCat.{u} ℤ)).obj
    ((coefficientChains ℤ).obj A)
  let N := normalizedMooreComplex (ModuleCat.{u} ℤ)
  let K := alternatingFaceMapComplex (ModuleCat.{u} ℤ)
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n
  let a := F.map (TopCat.toSSet.map f)
  let b := F.map (TopCat.toSSet.map g)
  have hc : H.map (K.map a) = H.map (K.map b) :=
    (h.toSSet.toSimplicialObjectHomotopy.whiskerRight
      ((coefficientChains ℤ).obj A)).map_homology_eq n
  let i := Functor.whiskerRight (inclusionOfMooreComplex (ModuleCat.{u} ℤ)) H
  let e := (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
    (Y := F.obj (TopCat.toSSet.obj Y))).toHomologyIso n
  have hi : IsIso (i.app (F.obj (TopCat.toSSet.obj Y))) := by
    change IsIso e.hom
    infer_instance
  change H.map (N.map a) = H.map (N.map b)
  apply (cancel_mono (i.app (F.obj (TopCat.toSSet.obj Y)))).mp
  exact (i.naturality a).trans
    ((congrArg (i.app (F.obj (TopCat.toSSet.obj X)) ≫ ·) hc).trans (i.naturality b).symm)

theorem classifyingHomology_map_eq_of_natTrans {C D : Type u} [SmallCategory C] [SmallCategory D]
    {F G : C ⥤ D} (η : F ⟶ G) (A : ModuleCat.{u} ℤ) (n : ℕ) :
    (classifyingHomology A n).map F.toCatHom = (classifyingHomology A n).map G.toCatHom :=
  singularHomology_map_eq_of_homotopy (Topology.classifyingNatTrans η).some A n

/-- Translation in the numerator has translation in the denominator as its inverse on homology. -/
theorem fractionHomology_translation_isUnit
    {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ModuleCat.{u} ℤ) (n : ℕ) (T : E) :
    IsUnit (((classifyingHomology A n).map (secondTranslation T).toCatHom).hom :
      Module.End ℤ (FractionHomology (E := E) A n)) := by
  let H := classifyingHomology A n
  let s := H.map (secondTranslation T).toCatHom
  let t := H.map (firstTranslation T).toCatHom
  have h₁ : t ≫ s = 𝟙 _ := by
    have h := classifyingHomology_map_eq_of_natTrans (Stabilization.commonFirstSecond T) A n
    change H.map (𝟙 _) = H.map ((firstTranslation T).toCatHom ≫ (secondTranslation T).toCatHom) at h
    exact (H.map_comp _ _).symm.trans (h.symm.trans (H.map_id _))
  have h₂ : s ≫ t = 𝟙 _ := by
    have h := classifyingHomology_map_eq_of_natTrans (Stabilization.commonSecondFirst T) A n
    change H.map (𝟙 _) = H.map ((secondTranslation T).toCatHom ≫ (firstTranslation T).toCatHom) at h
    exact (H.map_comp _ _).symm.trans (h.symm.trans (H.map_id _))
  exact ⟨⟨s.hom, t.hom, congrArg ModuleCat.Hom.hom h₁, congrArg ModuleCat.Hom.hom h₂⟩, rfl⟩

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- Denominators are the monomials in the isomorphism classes of objects. -/
def objectDenominator {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    (T : E) : classDenominators E :=
  ⟨MonoidAlgebra.of ℤ (ClassMonoid E) (Multiplicative.ofAdd (isoClass T)), ⟨_, rfl⟩⟩

theorem objectDenominator_target
    {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    {L L' : Addition E} (f : Slots.Rep L L') :
    objectDenominator (L'.obj ()) = objectDenominator f.summand * objectDenominator (L.obj ()) := by
  have h : isoClass (L'.obj ()) = isoClass f.summand + isoClass (L.obj ()) :=
    (isoClass_eq.mpr ⟨f.leg ()⟩).symm.trans (isoClass_add _ _)
  apply Subtype.ext
  exact (congrArg (fun x => MonoidAlgebra.of ℤ (ClassMonoid E) (Multiplicative.ofAdd x)) h).trans
    (map_mul (MonoidAlgebra.of ℤ (ClassMonoid E)) _ _)

/-- Rescaling the two ends of a base arrow makes its localized transport the identity. -/
theorem rescale_localized_transport
    {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    {L L' : Addition E} (f : Slots.Rep L L')
    {M : Type u} [AddCommGroup M] [Module (ClassRing E) M]
    (y : LocalizedModule (classDenominators E) M) :
    LocalizedModule.divBy (objectDenominator (L'.obj ())) ((objectDenominator f.summand).val • y) =
    LocalizedModule.divBy (objectDenominator (L.obj ())) y := by
  induction y using LocalizedModule.induction_on with
  | _ x t =>
    rw [LocalizedModule.smul'_mk, LocalizedModule.divBy_apply, LocalizedModule.liftOn_mk,
      LocalizedModule.divBy_apply, LocalizedModule.liftOn_mk, objectDenominator_target f]
    rw [← Submonoid.smul_def, mul_comm (objectDenominator f.summand), ← mul_assoc]
    exact LocalizedModule.mk_cancel_common_right (t * objectDenominator (L.obj ()))
      (objectDenominator f.summand) x

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07

section CommaFiber

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D) (L : D)

/-- The strict fiber enters the comma category by the canonical equality arrow to L. -/
def fiberToComma : F.Fiber L ⥤ CostructuredArrow F L where
  obj x := CostructuredArrow.mk (eqToHom x.property)
  map {x y} f := CostructuredArrow.homMk f.val (by
    have := f.property
    change F.map f.val ≫ eqToHom y.property = eqToHom x.property
    rw [IsHomLift.fac' F (𝟙 L) f.val]
    simp)
  map_id _ := CostructuredArrow.hom_ext _ _ rfl
  map_comp _ _ := CostructuredArrow.hom_ext _ _ rfl

private theorem hasInitial_of_cocartesian (x : CostructuredArrow F L) {z : C}
    (a : x.left ⟶ z) [F.IsCocartesian x.hom a] :
    HasInitial (StructuredArrow x (fiberToComma F L)) := by
  let zi : F.Fiber L := ⟨z, IsHomLift.codomain_eq F x.hom a⟩
  let a' : x ⟶ (fiberToComma F L).obj zi := CostructuredArrow.homMk a (by
    change F.map a ≫ eqToHom zi.property = x.hom
    rw [IsHomLift.fac' F x.hom a]
    simp [zi])
  apply IsInitial.hasInitial (X := StructuredArrow.mk a')
  refine @IsInitial.ofUnique _ _ _ ?_
  intro y
  have hy : F.IsHomLift x.hom y.hom.left :=
    IsHomLift.of_commsq F x.hom y.hom.left rfl y.right.property (by
      exact (CostructuredArrow.w y.hom).trans (Category.id_comp _).symm)
  let b := Functor.IsCocartesian.map F x.hom a y.hom.left
  let bi : zi ⟶ y.right := ⟨b, inferInstance⟩
  have hb : a' ≫ (fiberToComma F L).map bi = y.hom := by
    apply CostructuredArrow.hom_ext
    exact Functor.IsCocartesian.fac F x.hom a y.hom.left
  refine ⟨⟨StructuredArrow.homMk bi hb⟩, fun k => ?_⟩
  apply StructuredArrow.hom_ext
  apply Subtype.ext
  change k.right.val = b
  have : F.IsHomLift (𝟙 L) k.right.val := k.right.property
  apply Functor.IsCocartesian.map_uniq F x.hom a y.hom.left
  exact congrArg (fun g => (CostructuredArrow.proj F L).map g) (StructuredArrow.w k)

/-- Cocartesian transport gives the left adjoint from the comma category to the strict fiber. -/
theorem fiberToComma_isRightAdjoint
    (h : ∀ (x : C) (l : D) (f : F.obj x ⟶ l),
      ∃ (z : C) (a : x ⟶ z), F.IsStronglyCocartesian f a) :
    (fiberToComma F L).IsRightAdjoint := by
  have (x : CostructuredArrow F L) : HasInitial (StructuredArrow x (fiberToComma F L)) := by
    obtain ⟨z, a, ha⟩ := h x.left L x.hom
    have := ha
    exact hasInitial_of_cocartesian F L x a
  exact isRightAdjointOfStructuredArrowInitials _

/-- The actual strict fiber-to-comma map is a homology isomorphism. -/
theorem fractionFiber_toComma_isIso
    {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ModuleCat.{u} ℤ) (n : ℕ) (L : Addition E) :
    IsIso ((classifyingHomology A n).map (fiberToComma denominator L).toCatHom) := by
  let J := fiberToComma denominator L
  have : J.IsRightAdjoint := fiberToComma_isRightAdjoint _ _ Stabilization.stronglyCofibered
  let R := Functor.leftAdjoint J
  let h := Adjunction.ofIsRightAdjoint J
  let H := classifyingHomology A n
  refine ⟨⟨H.map R.toCatHom, ?_, ?_⟩⟩
  · have hu := classifyingHomology_map_eq_of_natTrans h.counit A n
    change H.map (J.toCatHom ≫ R.toCatHom) = H.map (𝟙 _) at hu
    exact (H.map_comp _ _).symm.trans (hu.trans (H.map_id _))
  · have hu := classifyingHomology_map_eq_of_natTrans h.unit A n
    change H.map (𝟙 _) = H.map (R.toCatHom ≫ J.toCatHom) at hu
    exact (H.map_comp _ _).symm.trans (hu.symm.trans (H.map_id _))

end CommaFiber

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec TopologyBisimplicialSpec

section CommaRows

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- A total-category string with an arrow at its last object determines a comma string. -/
def commaString (F : C ⥤ D) {L : D} {q : ℕ}
    (t : ComposableArrows C q) (a : F.obj (t.obj (Fin.last q)) ⟶ L) :
    ComposableArrows (CostructuredArrow F L) q :=
  t.toCostructuredArrow F L
    (fun i => F.map (t.map (homOfLE (Fin.le_last i))) ≫ a)
    (fun g => by rw [← Functor.map_comp_assoc, ← t.map_comp]; rfl)

@[simp] theorem commaString_last (F : C ⥤ D) {L : D} {q : ℕ}
    (t : ComposableArrows C q) (a : F.obj (t.obj (Fin.last q)) ⟶ L) :
    ((commaString F t a).obj (Fin.last q)).hom = a := by
  change F.map (t.map (𝟙 _)) ≫ a = a
  simp

/-- A string of costructured arrows is recovered from its image in the total category
and its arrow at the last vertex. -/
def commaStringEquiv (F : C ⥤ D) (L : D) (q : ℕ) :
    ComposableArrows (CostructuredArrow F L) q ≃
      (Σ t : ComposableArrows C q, F.obj (t.obj (Fin.last q)) ⟶ L) where
  toFun s := ⟨s ⋙ CostructuredArrow.proj F L, (s.obj (Fin.last q)).hom⟩
  invFun x := commaString F x.1 x.2
  left_inv s := by
    have h (i : Fin (q + 1)) : (commaString F (s ⋙ CostructuredArrow.proj F L)
        (s.obj (Fin.last q)).hom).obj i = s.obj i :=
      (congrArg CostructuredArrow.mk (CostructuredArrow.w (s.map (homOfLE (Fin.le_last i))))).trans
        (CostructuredArrow.eq_mk (s.obj i)).symm
    apply ComposableArrows.ext h
    intro i hi
    apply CostructuredArrow.hom_ext
    simp only [CostructuredArrow.comp_left, CostructuredArrow.eqToHom_left]
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    rfl
  right_inv := by
    rintro ⟨t, a⟩
    exact congrArg (Sigma.mk t) (commaString_last F t a)

/-- The simplicial family of comma nerves over the strings in a fixed base degree. -/
abbrev commaRowFamily (F : C ⥤ D) (p : SimplexCategory) : SSet.{u} :=
  SimplicialFamilyHomologySpec.disjointUnion
    (fun s : ComposableArrows D p.len => nerve (CostructuredArrow F (s.obj 0)))

/-- The vertical simplicial set is the disjoint family of comma nerves, indexed
by the actual base strings. -/
def commaRowIso (F : C ⥤ D) (p : SimplexCategory) :
    commaRowFamily F p ≅ (rows.obj (commaBisimplicial F)).obj (op p) :=
  NatIso.ofComponents
    (fun q => Equiv.toIso
      { toFun := fun ⟨s, t⟩ => ⟨s, (commaStringEquiv F (s.obj 0) q.unop.len t)⟩
        invFun := fun ⟨s, t, a⟩ => ⟨s, (commaStringEquiv F (s.obj 0) q.unop.len).symm ⟨t, a⟩⟩
        left_inv := fun ⟨s, t⟩ => congrArg (Sigma.mk s) ((commaStringEquiv F _ _).symm_apply_apply t)
        right_inv := fun ⟨s, t, a⟩ => congrArg (Sigma.mk s) ((commaStringEquiv F _ _).apply_symm_apply ⟨t, a⟩) })
    (by
      intro q q' f
      ext ⟨s, t⟩
      change (⟨_, _, _⟩ : CommaSimplex F _ _) = ⟨_, _, _⟩
      congr 2
      change (t.obj (f.unop.toOrderHom (Fin.last q'.unop.len))).hom =
        F.map ((t.map (homOfLE _)).left) ≫ (t.obj (Fin.last q.unop.len)).hom ≫
          s.map (𝟙 _)
      erw [s.map_id, Category.comp_id]
      exact (CostructuredArrow.w (t.map (homOfLE _))).symm)

end CommaRows

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec TopologyModelSpec TopologyBisimplicialSpec

section CommaColumns

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- A base string with a joining arrow at its first object gives a string in the coslice. -/
def structuredString {d : D} {p : ℕ}
    (s : ComposableArrows D p) (a : d ⟶ s.obj 0) :
    ComposableArrows (StructuredArrow d (𝟭 D)) p :=
  s.toStructuredArrow d (𝟭 D)
    (fun i => a ≫ s.map (homOfLE (Fin.zero_le i)))
    (fun g => by
      change (a ≫ _) ≫ s.map g = _
      rw [Category.assoc, ← s.map_comp]
      rfl)

@[simp] theorem structuredString_first {d : D} {p : ℕ}
    (s : ComposableArrows D p) (a : d ⟶ s.obj 0) :
    ((structuredString s a).obj 0).hom = a := by
  change a ≫ s.map (𝟙 _) = a
  simp

/-- A string in a coslice is determined by its projected string and the arrow at zero. -/
def structuredStringEquiv (d : D) (p : ℕ) :
    ComposableArrows (StructuredArrow d (𝟭 D)) p ≃
      (Σ s : ComposableArrows D p, d ⟶ s.obj 0) where
  toFun t := ⟨t ⋙ StructuredArrow.proj d (𝟭 D), (t.obj 0).hom⟩
  invFun x := structuredString x.1 x.2
  left_inv t := by
    have h (i : Fin (p + 1)) : (structuredString
        (t ⋙ StructuredArrow.proj d (𝟭 D)) (t.obj 0).hom).obj i = t.obj i :=
      (congrArg StructuredArrow.mk (StructuredArrow.w (t.map (homOfLE (Fin.zero_le i))))).trans
        (StructuredArrow.eq_mk (t.obj i)).symm
    apply ComposableArrows.ext h
    intro i hi
    apply StructuredArrow.hom_ext
    simp only [StructuredArrow.comp_right, StructuredArrow.eqToHom_right, eqToHom_refl,
      Category.comp_id, Category.id_comp]
    rfl
  right_inv := by
    rintro ⟨s, a⟩
    exact congrArg (Sigma.mk s) (structuredString_first s a)

abbrev constantSSet (I : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj I

/-- The disjoint union of a family of nerves. -/
def nerveFamily {I : Type u} (B : I → Type u) [∀ i, SmallCategory (B i)] : SSet.{u} where
  obj q := Σ i, (nerve (B i)).obj q
  map f := ↾fun ⟨i, t⟩ => ⟨i, (nerve (B i)).map f t⟩
  map_id _ := by apply ConcreteCategory.hom_ext; rintro ⟨i, t⟩; rfl
  map_comp _ _ := by apply ConcreteCategory.hom_ext; rintro ⟨i, t⟩; rfl

abbrev nerveFamilyProjection {I : Type u} (B : I → Type u) [∀ i, SmallCategory (B i)] :
    nerveFamily B ⟶ constantSSet I where
  app _ := ↾Sigma.fst
  naturality _ _ _ := rfl

abbrev columnCategories (F : C ⥤ D) (q : SimplexCategory)
    (t : ComposableArrows C q.len) :=
  StructuredArrow (F.obj (t.obj (Fin.last q.len))) (𝟭 D)

/-- For fixed total string the horizontal simplicial set is the nerve of the coslice
under the image of its final object. -/
def commaColumnIso (F : C ⥤ D) (q : SimplexCategory) :
    nerveFamily (columnCategories F q) ≅
      (rows.obj (transpose.obj (commaBisimplicial F))).obj (op q) :=
  NatIso.ofComponents
    (fun p => Equiv.toIso
      { toFun := fun ⟨t, z⟩ =>
          let x := structuredStringEquiv (F.obj (t.obj _)) p.unop.len z
          ⟨x.1, t, x.2⟩
        invFun := fun ⟨s, t, a⟩ => ⟨t, (structuredStringEquiv _ _).symm ⟨s, a⟩⟩
        left_inv := fun ⟨t, z⟩ => congrArg (Sigma.mk t) ((structuredStringEquiv _ _).symm_apply_apply z)
        right_inv := fun ⟨s, t, a⟩ => congrArg (fun x => (⟨x.1, t, x.2⟩ : CommaSimplex F _ _))
          ((structuredStringEquiv _ _).apply_symm_apply ⟨s, a⟩) })
    (by
      intro p p' f
      ext ⟨t, z⟩
      change (⟨_, _, _⟩ : CommaSimplex F _ _) = ⟨_, _, _⟩
      congr 2
      change (z.obj (f.unop.toOrderHom 0)).hom =
        F.map (t.map (𝟙 _)) ≫ (z.obj 0).hom ≫ (z.map (homOfLE _)).right
      have h := StructuredArrow.w (z.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))
      exact h.symm.trans (by
        erw [t.map_id, F.map_id, Category.id_comp]
        rfl))

end CommaColumns

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec TopologyModelSpec TopologyBisimplicialSpec
open scoped MonoidalCategory
open private natTransSimplicialCylinder natTransSimplicialCylinder_zero
  natTransSimplicialCylinder_one from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
open private weak_of_retraction from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenA
open private weak_comp weak_iso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

section FamilyContraction

variable {I : Type u} (B : I → Type u) [∀ i, SmallCategory (B i)]
    (o : ∀ i, B i) (h : ∀ i, IsInitial (o i))

def nerveFamilySection : constantSSet I ⟶ nerveFamily B where
  app p := ↾fun i => ⟨i, (Functor.const (Fin (p.unop.len + 1))).obj (o i)⟩
  naturality _ _ _ := rfl

private def familyInitialNatTrans (i : I) :
    (Functor.const (B i)).obj (o i) ⟶ 𝟭 (B i) where
  app := (h i).to
  naturality _ _ _ := (h i).hom_ext _ _

private def nerveFamilyCylinder : nerveFamily B ⊗ Δ[1] ⟶ nerveFamily B where
  app p := ↾fun x => ⟨x.1.1, (natTransSimplicialCylinder (familyInitialNatTrans B o h x.1.1)).app p
    (x.1.2, x.2)⟩
  naturality p p' f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨i, t⟩, s⟩
    let H := natTransSimplicialCylinder (familyInitialNatTrans B o h i)
    let z : (nerve (B i) ⊗ Δ[1]).obj p := (t, s)
    exact congrArg (Sigma.mk i)
      (ConcreteCategory.congr_hom (CC := fun X : Type u => X) (H.naturality f) z)

private theorem nerveFamilyCylinder_zero :
    SSet.ι₀ ≫ nerveFamilyCylinder B o h = nerveFamilyProjection B ≫ nerveFamilySection B o := by
  apply NatTrans.ext
  funext p
  apply ConcreteCategory.hom_ext
  rintro ⟨i, t⟩
  exact congrArg (Sigma.mk i)
    (ConcreteCategory.congr_hom (CC := fun X : Type u => X)
      (congrArg (fun (m : nerve (B i) ⟶ nerve (B i)) => m.app p) (natTransSimplicialCylinder_zero (familyInitialNatTrans B o h i))) t)

private theorem nerveFamilyCylinder_one :
    SSet.ι₁ ≫ nerveFamilyCylinder B o h = 𝟙 (nerveFamily B) := by
  apply NatTrans.ext
  funext p
  apply ConcreteCategory.hom_ext
  rintro ⟨i, t⟩
  exact congrArg (Sigma.mk i)
    (ConcreteCategory.congr_hom (CC := fun X : Type u => X)
      (congrArg (fun (m : nerve (B i) ⟶ nerve (B i)) => m.app p) (natTransSimplicialCylinder_one (familyInitialNatTrans B o h i))) t)

include o h in
theorem nerveFamilyProjection_weak :
    IsWeakEquivalence (realization.map (nerveFamilyProjection B)).hom := by
  let r := nerveFamilyProjection B
  let s := nerveFamilySection B o
  have hs : s ≫ r = 𝟙 _ := rfl
  have he := Topology.simplicialCylinderHomotopy (nerveFamilyCylinder B o h)
    (nerveFamilyCylinder_zero B o h) (nerveFamilyCylinder_one B o h)
  change (realization.map (r ≫ s)).hom.Homotopic (realization.map (𝟙 _)).hom at he
  apply weak_of_retraction (s := (realization.map s).hom)
  · exact (congrArg TopCat.Hom.hom
      ((realization.map_comp s r).symm.trans ((congrArg realization.map hs).trans
        (realization.map_id _))))
  · rw [realization.map_comp r s, realization.map_id] at he
    exact he

end FamilyContraction

section CommaProjection

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

abbrev verticalNerve (C : Type u) [SmallCategory C] : BisimplicialSet.{u} :=
  CategoryTheory.Prod.snd _ _ ⋙ nerve C

def commaForget (F : C ⥤ D) : commaBisimplicial F ⟶ verticalNerve C where
  app _ := ↾fun x => x.2.1
  naturality _ _ _ := rfl

/-- Forgetting the base string and joining arrow induces a weak equivalence on the diagonal.
The horizontal fibers contract to the identity arrows of the images of the last vertices. -/
theorem commaProjection_weak (F : C ⥤ D) :
    IsWeakEquivalence (realization.map (commaProjection F)).hom := by
  suffices h : IsWeakEquivalence (bisimplicialRealization.map (commaForget F)).hom from h
  apply Topology.bisimplicialWeakEquivalence
  right
  intro q
  let e := commaColumnIso F q.unop
  let G := columnCategories F q.unop
  let o (t : ComposableArrows C q.unop.len) : G t := StructuredArrow.mk (𝟙 _)
  change IsWeakEquivalence (realization.map ((rows.map (transpose.map (commaForget F))).app q)).hom
  have h : e.hom ≫ (rows.map (transpose.map (commaForget F))).app q = nerveFamilyProjection G := rfl
  have hh := nerveFamilyProjection_weak G o (fun _ => StructuredArrow.mkIdInitial)
  rw [← h] at hh
  have hk := weak_comp (weak_iso e.symm) hh
  let f := (rows.map (transpose.map (commaForget F))).app q
  have he : e.inv ≫ (e.hom ≫ f) = f :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) e.inv_hom_id).trans (Category.id_comp _))
  change IsWeakEquivalence (realization.map (e.inv ≫ (e.hom ≫ f))).hom at hk
  exact Eq.mp (congrArg (fun a => IsWeakEquivalence (realization.map a).hom) he) hk

end CommaProjection

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec AlgebraicTopology HomologicalComplex₂
open CategoryTheory.Preadditive

section TotalHomotopy

local notation "↓ℕ" => ComplexShape.down ℕ

variable {B B' : CoefficientBicomplex.{u}} {f g : B ⟶ B'} (h : Homotopy f g)

private def totalHomotopyComponent (n m : ℕ) :
    (totalComplex B).X n ⟶ (totalComplex B').X m :=
  totalDesc B (fun p q _ =>
    (h.hom p (p + 1)).f q ≫ ιTotalOrZero B' ↓ℕ (p + 1) q m)

@[reassoc]
private theorem ι_totalHomotopyComponent (p q n m : ℕ) (hn : p + q = n) :
    ιTotal B ↓ℕ p q n hn ≫ totalHomotopyComponent h n m =
      (h.hom p (p + 1)).f q ≫ ιTotalOrZero B' ↓ℕ (p + 1) q m :=
  ι_totalDesc B _ _ _ hn

private theorem ιTotalOrZero_homotopyComponent (p q n m : ℕ) (hm : n + 1 = m) :
    ιTotalOrZero B ↓ℕ p q n ≫ totalHomotopyComponent h n m =
      (h.hom p (p + 1)).f q ≫ ιTotalOrZero B' ↓ℕ (p + 1) q m := by
  by_cases hn : p + q = n
  · rw [ιTotalOrZero_eq _ _ _ _ _ hn, ι_totalHomotopyComponent]
  · rw [ιTotalOrZero_eq_zero _ _ _ _ _ hn, zero_comp,
      ιTotalOrZero_eq_zero _ _ _ _ _ (show ¬ (p + 1 + q = m) by omega), comp_zero]

private theorem totalHomotopyComponent_zero (n m : ℕ) (hm : ¬ ↓ℕ.Rel m n) :
    totalHomotopyComponent h n m = 0 := by
  apply HomologicalComplex₂.total.hom_ext _
  intro p q hn
  have he : p + q = n := hn
  rw [ι_totalHomotopyComponent, comp_zero,
    ιTotalOrZero_eq_zero _ _ _ _ _ (show ¬ (p + 1 + q = m) by
      change ¬ n + 1 = m at hm
      omega), comp_zero]

private theorem next_nat_eq_sub_one (n : ℕ) : ↓ℕ.next n = n - 1 := by
  cases n with
  | zero => exact ChainComplex.next_nat_zero
  | succ n => exact ChainComplex.next_nat_succ n

private theorem horizontalTotalDifferential (B : CoefficientBicomplex.{u}) (p q k : ℕ) :
    d₁ B ↓ℕ p q k = (B.d p (p - 1)).f q ≫ ιTotalOrZero B ↓ℕ (p - 1) q k := by
  change (1 : ℤˣ) •
    ((B.d p (↓ℕ.next p)).f q ≫ ιTotalOrZero B ↓ℕ (↓ℕ.next p) q k) = _
  rw [one_smul]
  exact congrArg (fun i => (B.d p i).f q ≫ ιTotalOrZero B ↓ℕ i q k) (next_nat_eq_sub_one p)

private theorem verticalTotalDifferential (B : CoefficientBicomplex.{u}) (p q k : ℕ) :
    d₂ B ↓ℕ p q k = ((-1 : ℤ) ^ p) •
      ((B.X p).d q (q - 1) ≫ ιTotalOrZero B ↓ℕ p (q - 1) k) := by
  change ((-1 : ℤˣ) ^ p) •
    ((B.X p).d q (↓ℕ.next q) ≫ ιTotalOrZero B ↓ℕ p (↓ℕ.next q) k) = _
  rw [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  exact congrArg (fun j => ((-1 : ℤ) ^ p) •
    ((B.X p).d q j ≫ ιTotalOrZero B ↓ℕ p j k)) (next_nat_eq_sub_one q)

private theorem totalDifferential (B : CoefficientBicomplex.{u}) (n m : ℕ) :
    (totalComplex B).d n m = D₁ B ↓ℕ n m + D₂ B ↓ℕ n m := rfl

/-- Homotopies in the outer direction of a bicomplex totalize. The two
vertical terms cancel since the homotopy raises the column degree by one. -/
private def totalizeHorizontalHomotopy :
    Homotopy (HomologicalComplex₂.total.map f ↓ℕ) (HomologicalComplex₂.total.map g ↓ℕ) where
  hom := totalHomotopyComponent h
  zero := totalHomotopyComponent_zero h
  comm n := by
    apply HomologicalComplex₂.total.hom_ext _
    intro p q hn
    change p + q = n at hn
    subst n
    have hpq : p + 1 + q = p + q + 1 := by omega
    rw [dNext_nat, Homotopy.prevD_chainComplex]
    simp only [comp_add, ← Category.assoc, ιTotal_map, ι_totalHomotopyComponent,
      totalDifferential, ι_D₁, ι_D₂, add_comp]
    rw [ιTotalOrZero_eq _ _ _ _ _ hpq]
    simp only [Category.assoc, ι_D₁, ι_D₂]
    rw [horizontalTotalDifferential, verticalTotalDifferential,
      horizontalTotalDifferential, verticalTotalDifferential]
    have hhor : (B.d p (p - 1)).f q ≫
        ιTotalOrZero B ↓ℕ (p - 1) q (p + q - 1) ≫ totalHomotopyComponent h (p + q - 1) (p + q) =
        (B.d p (p - 1)).f q ≫ (h.hom (p - 1) p).f q ≫
          ιTotal B' ↓ℕ p q (p + q) rfl := by
      by_cases hp : p = 0
      · subst p
        simp
      · rw [ιTotalOrZero_homotopyComponent h _ _ _ _ (by omega)]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
        simp only [Nat.succ_sub_one]
        exact congrArg ((B.d (k + 1) k).f q ≫ (h.hom k (k + 1)).f q ≫ ·)
          (ιTotalOrZero_eq B' ↓ℕ (k + 1) q (k + 1 + q) rfl)
    have hvert : (((-1 : ℤ) ^ p) • ((B.X p).d q (q - 1) ≫
        ιTotalOrZero B ↓ℕ p (q - 1) (p + q - 1))) ≫ totalHomotopyComponent h (p + q - 1) (p + q) =
        ((-1 : ℤ) ^ p) • ((B.X p).d q (q - 1) ≫ (h.hom p (p + 1)).f (q - 1) ≫
          ιTotalOrZero B' ↓ℕ (p + 1) (q - 1) (p + q)) := by
      by_cases hq : q = 0
      · subst q
        simp
      · rw [zsmul_comp, Category.assoc, ιTotalOrZero_homotopyComponent h _ _ _ _ (by omega)]
    erw [Category.assoc, hhor, hvert]
    have hh := congrArg (fun z => z.f q ≫ ιTotal B' ↓ℕ p q (p + q) rfl) (h.comm p)
    simp only [dNext_nat, Homotopy.prevD_chainComplex, HomologicalComplex.add_f_apply,
      HomologicalComplex.comp_f, add_comp, Category.assoc] at hh
    rw [hh, Nat.add_sub_cancel]
    erw [ιTotalOrZero_eq B' ↓ℕ p q (p + q) rfl]
    rw [comp_zsmul, pow_succ, mul_neg, mul_one, neg_smul]
    rw [← (h.hom p (p + 1)).comm_assoc q (q - 1)]
    abel

private def totalizeHorizontalHomotopyEquiv (e : HomotopyEquiv B B') :
    HomotopyEquiv (totalComplex B) (totalComplex B') where
  hom := HomologicalComplex₂.total.map e.hom ↓ℕ
  inv := HomologicalComplex₂.total.map e.inv ↓ℕ
  homotopyHomInvId :=
    (Homotopy.ofEq (HomologicalComplex₂.total.map_comp e.hom e.inv ↓ℕ).symm).trans
      ((totalizeHorizontalHomotopy e.homotopyHomInvId).trans
        (Homotopy.ofEq (HomologicalComplex₂.total.map_id B ↓ℕ)))
  homotopyInvHomId :=
    (Homotopy.ofEq (HomologicalComplex₂.total.map_comp e.inv e.hom ↓ℕ).symm).trans
      ((totalizeHorizontalHomotopy e.homotopyInvHomId).trans
        (Homotopy.ofEq (HomologicalComplex₂.total.map_id B' ↓ℕ)))

open Specs.C07 SimplicialHomologySpec in
theorem normalizeComparison_isIso_homology
    {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    (A : CoefficientCategory.{u}) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (normalizeComparison (E := E) A) n) := by
  let e := DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
    (Y := fractionRows (E := E) A)
  exact (totalizeHorizontalHomotopyEquiv e).toHomologyIso n |>.isIso_hom

end TotalHomotopy

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07 TopologyModelSpec TopologyBisimplicialSpec
  SimplicialHomologySpec AlgebraicTopology

theorem realizedWeakEquivalence_homology_isIso {X Y : SSet.{u}}
    (f : X ⟶ Y) (hf : IsWeakEquivalence (realization.map f).hom)
    (A : ModuleCat.{u} ℤ) (n : ℕ) :
    IsIso (((singularHomology ℤ n).obj A).map (realization.map f)) := by
  let F := (singularHomology ℤ n).obj A
  obtain ⟨g, hx, hy⟩ := Topology.realizationWhitehead (realization.map f).hom hf
  let g' : realization.obj Y ⟶ realization.obj X := TopCat.ofHom g
  have h₁ : TopCat.Homotopy (realization.map f ≫ g') (𝟙 _) := hx.some
  have h₂ : TopCat.Homotopy (g' ≫ realization.map f) (𝟙 _) := hy.some
  refine ⟨⟨F.map g', ?_, ?_⟩⟩
  · exact (F.map_comp _ _).symm.trans
      ((singularHomology_map_eq_of_homotopy h₁ A n).trans (F.map_id _))
  · exact (F.map_comp _ _).symm.trans
      ((singularHomology_map_eq_of_homotopy h₂ A n).trans (F.map_id _))

private theorem realizationUnit_homology_isIso (A : ModuleCat.{u} ℤ) (n : ℕ)
    (hreal : realizationComparison.{u,0} ℤ) (X : SSet.{u}) :
    IsIso (((simplicialHomology ℤ n).obj A).map (sSetTopAdj.unit.app X)) :=
  (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((hreal A X).quasiIsoAt n)

theorem commaProjection_homology_isIso
    {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)
    (A : ModuleCat.{u} ℤ) (n : ℕ) (hreal : realizationComparison.{u,0} ℤ) :
    IsIso (((simplicialHomology ℤ n).obj A).map (commaProjection F)) := by
  let H := (simplicialHomology ℤ n).obj A
  let f := commaProjection F
  let η := Functor.whiskerRight sSetTopAdj.unit H
  have : IsIso (η.app (nerve C)) := realizationUnit_homology_isIso A n hreal (nerve C)
  have : IsIso (η.app (bisimplicialDiagonal.obj (commaBisimplicial F))) :=
    realizationUnit_homology_isIso A n hreal _
  have : IsIso (((singularHomology ℤ n).obj A).map (realization.map f)) :=
    realizedWeakEquivalence_homology_isIso f (commaProjection_weak F) A n
  have h := η.naturality f
  change H.map f ≫ η.app (nerve C) = η.app _ ≫ ((singularHomology ℤ n).obj A).map (realization.map f) at h
  have : IsIso (H.map f ≫ η.app (nerve C)) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_right (H.map f) (η.app (nerve C))

section Abutment

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

private theorem normalizeComparison_naturality (A : CoefficientCategory.{u}) (T : E) :
    ((totalNormalized ℤ).obj A).map (numeratorOnComma T) ≫ normalizeComparison (E := E) A =
      normalizeComparison A ≫ numeratorOnTotal A T :=
  (Functor.whiskerRight (inclusionOfMooreComplex CoefficientComplex.{u})
    (HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.down ℕ))).naturality
      (((SimplicialObject.whiskering _ _).obj ((normalizedChains ℤ).obj A)).map
        (rows.map (numeratorOnComma T)))

private theorem cancels_in_naturality_diagram {D : Type*} [Category* D]
    {X Y Z W : D} {a : X ⟶ Y} [Epi a] {b : X ⟶ Z} {c : Z ⟶ W} {e : Y ⟶ W}
    {x : X ⟶ X} {y : Y ⟶ Y} {z : Z ⟶ Z} {w : W ⟶ W}
    (ha : x ≫ a = a ≫ y) (hb : x ≫ b = b ≫ z) (hc : z ≫ c = c ≫ w)
    (he : a ≫ e = b ≫ c) : y ≫ e = e ≫ w := by
  apply (cancel_epi a).mp
  rw [← Category.assoc a, ← ha, Category.assoc, he, ← Category.assoc, hb,
    Category.assoc, hc, ← Category.assoc, ← he, Category.assoc]

private theorem maps_three_fold_composition {D D' : Type*} [Category* D] [Category* D']
    (F : D ⥤ D') {W X Y Z X' Y' : D} {a : W ⟶ X} {b : X ⟶ Y} {c : Y ⟶ Z}
    {a' : W ⟶ X'} {b' : X' ⟶ Y'} {c' : Y' ⟶ Z}
    (h : a ≫ b ≫ c = a' ≫ b' ≫ c') :
    F.map a ≫ F.map b ≫ F.map c = F.map a' ≫ F.map b' ≫ F.map c' := by
  simp only [← F.map_comp]
  exact congrArg F.map h

set_option maxHeartbeats 800000 in
/-- The normalization map and the projected diagonal identify the column-filtration
abutment, compatibly with translations on the actual topological homology. -/
theorem projectedAbutment_of_comparisons
    (A : CoefficientCategory.{u}) (n : ℕ) (hreal : realizationComparison.{u,0} ℤ)
    (c : totalHomology ℤ n ≅ simplicialHomology ℤ n ⋙
      (Functor.whiskeringLeft _ _ _).obj bisimplicialDiagonal.{u}) :
    ∃ identification : AbutmentIdentification (E := E) A n,
      identification.comparison = c := by
  let X := commaBisimplicial (denominator (E := E))
  let H := (simplicialHomology ℤ n).obj A
  let Hc := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n
  let ν := Hc.map (normalizeComparison (E := E) A)
  let δ := (c.app A).app X
  let π := commaProjection (denominator (E := E))
  let ι := sSetTopAdj.unit.app (nerve (Fractions E))
  have : IsIso ν := normalizeComparison_isIso_homology A n
  have : IsIso (H.map π) := commaProjection_homology_isIso denominator A n hreal
  have : IsIso (H.map ι) := realizationUnit_homology_isIso A n hreal _
  let e := (asIso ν).symm ≪≫ δ ≪≫ asIso (H.map π) ≪≫ asIso (H.map ι)
  have he : ν ≫ e.hom = δ.hom ≫ H.map π ≫ H.map ι :=
    IsIso.hom_inv_id_assoc ν _
  refine ⟨⟨c, e, he, ?_⟩, rfl⟩
  intro T
  let θ := numeratorOnComma T
  let s := nerveMap (secondTranslation T)
  let φ := Hc.map (numeratorOnTotal A T)
  have hν : Hc.map (((totalNormalized ℤ).obj A).map θ) ≫ ν = ν ≫ φ := by
    simp only [ν, φ, ← Functor.map_comp]
    exact congrArg Hc.map (normalizeComparison_naturality A T)
  have hδ : Hc.map (((totalNormalized ℤ).obj A).map θ) ≫ δ.hom =
      δ.hom ≫ H.map (bisimplicialDiagonal.map θ) :=
    (c.hom.app A).naturality θ
  let t := TopCat.toSSet.map (realization.map s)
  let θ' := bisimplicialDiagonal.map θ
  have hπ : θ' ≫ π = π ≫ s := rfl
  have hι : s ≫ ι = ι ≫ t := sSetTopAdj.unit.naturality s
  have hπi : θ' ≫ π ≫ ι = π ≫ ι ≫ t :=
    (Category.assoc θ' π ι).symm.trans
      ((congrArg (· ≫ ι) hπ).trans ((Category.assoc π s ι).trans (congrArg (π ≫ ·) hι)))
  have hh := (maps_three_fold_composition H hπi).trans (Category.assoc _ _ _).symm
  exact cancels_in_naturality_diagram hν hδ hh he

end Abutment

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07

section FiberTransport

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

/-- The core is included into the comma category over a fixed denominator. -/
abbrev coreToComma (L : E) : Core E ⥤ CostructuredArrow (denominator (E := E)) (single L) :=
  fiberFunctor L ⋙ fiberToComma denominator (single L)

/-- Postcomposing a joining arrow by a base arrow is compared with the chosen
cocartesian lift, which adjoins its summand in the numerator. -/
def coreTransport {L L' : E} (f : Slots.Rep (single L) (single L')) :
    coreToComma L ⋙ CostructuredArrow.map (Slots.arrow f) ⟶
      addCore f.summand ⋙ coreToComma L' where
  app P := CostructuredArrow.homMk (liftAt f P) (by
    change denominator.map (liftAt f P) ≫ 𝟙 (single L') = 𝟙 (single L) ≫ Slots.arrow f
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  naturality _ _ g := by
    apply CostructuredArrow.hom_ext
    exact Stabilization.transportOnArrows f g

/-- Under the core inclusions, the homology map on comma categories is
the map induced by direct sum with the representative's summand. -/
theorem coreTransport_homology {L L' : E} (f : Slots.Rep (single L) (single L'))
    (A : ModuleCat.{u} ℤ) (n : ℕ) :
    (classifyingHomology A n).map (coreToComma L).toCatHom ≫
        (classifyingHomology A n).map (CostructuredArrow.map (Slots.arrow f)).toCatHom =
      (classifyingHomology A n).map (addCore f.summand).toCatHom ≫
        (classifyingHomology A n).map (coreToComma L').toCatHom := by
  let H := classifyingHomology A n
  have h := classifyingHomology_map_eq_of_natTrans (coreTransport f) A n
  change H.map ((coreToComma L).toCatHom ≫ (CostructuredArrow.map (Slots.arrow f)).toCatHom) =
    H.map ((addCore f.summand).toCatHom ≫ (coreToComma L').toCatHom) at h
  exact (H.map_comp _ _).symm.trans (h.trans (H.map_comp _ _))

/-- The core-to-comma homology isomorphism is induced by the actual inclusion at L. -/
theorem coreToComma_homology_isIso (L : E) (A : ModuleCat.{u} ℤ) (n : ℕ) :
    IsIso ((classifyingHomology A n).map (coreToComma L).toCatHom) := by
  let H := classifyingHomology A n
  let e := Stabilization.fiber L
  let F := e.functor
  let G := e.inverse
  have hFG := classifyingHomology_map_eq_of_natTrans e.unitIso.inv A n
  have hGF := classifyingHomology_map_eq_of_natTrans e.counitIso.hom A n
  change H.map (F.toCatHom ≫ G.toCatHom) = H.map (𝟙 _) at hFG
  change H.map (G.toCatHom ≫ F.toCatHom) = H.map (𝟙 _) at hGF
  have : IsIso (H.map F.toCatHom) := ⟨⟨H.map G.toCatHom,
    (H.map_comp _ _).symm.trans (hFG.trans (H.map_id _)),
    (H.map_comp _ _).symm.trans (hGF.trans (H.map_id _))⟩⟩
  have := fractionFiber_toComma_isIso A n (single L)
  change IsIso (H.map (F.toCatHom ≫ (fiberToComma denominator (single L)).toCatHom))
  rw [H.map_comp]
  infer_instance

end FiberTransport

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07 Specs.C07.Slots

section TranslationCoherence

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

private def translationIso {F G : Fractions E ⥤ Fractions E}
    (e : ∀ X i, (F.obj X).obj i ≅ (G.obj X).obj i)
    (rF : ∀ {X Y : Fractions E}, Rep X Y → Rep (F.obj X) (F.obj Y))
    (rG : ∀ {X Y : Fractions E}, Rep X Y → Rep (G.obj X) (G.obj Y))
    (hF : ∀ {X Y} (r : Rep X Y), F.map (arrow r) = arrow (rF r))
    (hG : ∀ {X Y} (r : Rep X Y), G.map (arrow r) = arrow (rG r))
    (h : ∀ {X Y} (r : Rep X Y), Related
      ⟨(rF r).summand, fun i => (rF r).leg i ≪≫ e Y i⟩
      ⟨(rG r).summand, fun i => biprod.mapIso (Iso.refl _) (e X i) ≪≫ (rG r).leg i⟩) :
    F ≅ G :=
  NatIso.ofComponents (fun X => slotIso (e X)) (by
    intro X Y f
    refine Quotient.inductionOn f fun r => ?_
    change F.map (arrow r) ≫ isoArrow _ = isoArrow _ ≫ G.map (arrow r)
    rw [hF, hG, post_iso, pre_iso]
    exact arrow_eq_iff.mpr (h r))

/-- The action functor respects an isomorphism of translating summands. -/
def numeratorTranslationIso {T U : E} (e : T ≅ U) :
    secondTranslation T ≅ secondTranslation U := by
  refine translationIso (fun X i => match i with
      | false => Iso.refl _
      | true => biprod.mapIso e (Iso.refl (X.obj true)))
    (translateRep T id) (translateRep U id) (fun _ => rfl) (fun _ => rfl) ?_
  intro X Y r
  refine ⟨Iso.refl r.summand, fun i => ?_⟩
  cases i
  · simp [map_id_id, shiftLeg]
  · dsimp [shiftLeg, swapSummands, swapHom]
    repeat' apply biprod.hom_ext'
    all_goals simp [Category.assoc]

/-- Adding zero in the numerator induces the identity translation. -/
def numeratorTranslationZero : secondTranslation (0 : E) ≅ 𝟭 (Fractions E) := by
  refine translationIso (fun X i => match i with
      | false => Iso.refl _
      | true => leftUnit (X.obj true))
    (translateRep 0 id) (fun r => r) (fun _ => rfl) (fun _ => rfl) ?_
  intro X Y r
  refine ⟨Iso.refl r.summand, fun i => ?_⟩
  cases i
  · simp [map_id_id, shiftLeg]
  · dsimp [shiftLeg, swapSummands, swapHom]
    repeat' apply biprod.hom_ext'
    all_goals simp [Category.assoc]

/-- Successive numerator translations are identified by the associator in that slot. -/
def numeratorTranslationComp (T U : E) :
    secondTranslation U ⋙ secondTranslation T ≅ secondTranslation (T ⊞ U) := by
  refine translationIso (fun X i => match i with
      | false => Iso.refl _
      | true => (biprod.associator T U (X.obj true)).symm)
    (fun r => translateRep T id (translateRep U id r))
    (translateRep (T ⊞ U) id) (fun _ => rfl) (fun _ => rfl) ?_
  intro X Y r
  refine ⟨Iso.refl r.summand, fun i => ?_⟩
  cases i
  · simp [map_id_id, shiftLeg]
  · dsimp [shiftLeg, swapSummands, swapHom]
    repeat' apply biprod.hom_ext'
    all_goals (repeat' apply biprod.hom_ext)
    all_goals simp [Category.assoc, shifted]

private def coreTranslationIso {T U : E} (e : T ≅ U) : addCore T ≅ addCore U :=
  NatIso.ofComponents (fun P => Core.isoMk (biprod.mapIso e (Iso.refl P.of))) (by
    intro X Y f
    apply Core.hom_ext
    change biprod.map (𝟙 T) f.iso.hom ≫ biprod.map e.hom (𝟙 Y.of) =
      biprod.map e.hom (𝟙 X.of) ≫ biprod.map (𝟙 U) f.iso.hom
    simp)

private def coreTranslationZero : addCore (0 : E) ≅ 𝟭 (Core E) :=
  NatIso.ofComponents (fun P => Core.isoMk (leftUnit P.of)) (by
    intro X Y f
    apply Core.hom_ext
    change biprod.map (𝟙 (0 : E)) f.iso.hom ≫ biprod.snd = biprod.snd ≫ f.iso.hom
    simp)

private def coreTranslationComp (T U : E) :
    addCore U ⋙ addCore T ≅ addCore (T ⊞ U) :=
  NatIso.ofComponents (fun P => Core.isoMk (biprod.associator T U P.of).symm) (by
    intro X Y f
    apply Core.hom_ext
    change biprod.map (𝟙 T) (biprod.map (𝟙 U) f.iso.hom) ≫
      (biprod.associator T U Y.of).inv =
      (biprod.associator T U X.of).inv ≫ biprod.map (𝟙 (T ⊞ U)) f.iso.hom
    exact (biprod.associator_inv_natural (𝟙 T) (𝟙 U) f.iso.hom).trans
      (congrArg (fun j => (biprod.associator T U X.of).inv ≫ biprod.map j f.iso.hom)
        (map_id_id T U)))

private def translationOnClass {D : Type u} [SmallCategory D]
    (translation : E → D ⥤ D)
    (respectsIso : ∀ {T U : E}, (T ≅ U) → (translation T ≅ translation U))
    (A : ModuleCat.{u} ℤ) (n : ℕ) :
    IsoClasses E → Module.End ℤ ((classifyingHomology A n).obj (Cat.of D)) :=
  Quotient.lift (s := isoSetoid E)
    (fun T : E => ((classifyingHomology A n).map (translation T).toCatHom).hom)
    (fun _ _ ⟨e⟩ => congrArg ModuleCat.Hom.hom
      (classifyingHomology_map_eq_of_natTrans (respectsIso e).hom A n))

/-- Translation on the core descends to its class monoid action on homology. -/
def coreHomologyAction (A : ModuleCat.{u} ℤ) (n : ℕ) :
    ClassMonoid E →* Module.End ℤ (CoreHomology (E := E) A n) where
  toFun a := translationOnClass addCore (@coreTranslationIso E _ _ _) A n a.toAdd
  map_one' := by
    let H := classifyingHomology A n
    have h := classifyingHomology_map_eq_of_natTrans (coreTranslationZero (E := E)).hom A n
    change H.map (addCore (0 : E)).toCatHom = H.map (𝟙 _) at h
    exact congrArg ModuleCat.Hom.hom (h.trans (H.map_id _))
  map_mul' a b := by
    let H := classifyingHomology A n
    let eval := translationOnClass addCore (@coreTranslationIso E _ _ _) A n
    change eval (a.toAdd + b.toAdd) = eval a.toAdd * eval b.toAdd
    refine Quotient.inductionOn₂ a.toAdd b.toAdd fun T U => ?_
    have h := classifyingHomology_map_eq_of_natTrans (coreTranslationComp T U).hom A n
    change H.map ((addCore U).toCatHom ≫ (addCore T).toCatHom) =
      H.map (addCore (T ⊞ U)).toCatHom at h
    exact congrArg ModuleCat.Hom.hom (h.symm.trans (H.map_comp _ _))

/-- The second-slot action on stabilized homology is induced by the actual translation functors. -/
def fractionHomologyAction (A : ModuleCat.{u} ℤ) (n : ℕ) :
    ClassMonoid E →* Module.End ℤ (FractionHomology (E := E) A n) where
  toFun a := translationOnClass secondTranslation (@numeratorTranslationIso E _ _ _) A n a.toAdd
  map_one' := by
    let H := classifyingHomology A n
    have h := classifyingHomology_map_eq_of_natTrans (numeratorTranslationZero (E := E)).hom A n
    change H.map (secondTranslation (0 : E)).toCatHom = H.map (𝟙 _) at h
    exact congrArg ModuleCat.Hom.hom (h.trans (H.map_id _))
  map_mul' a b := by
    let H := classifyingHomology A n
    let eval := translationOnClass secondTranslation (@numeratorTranslationIso E _ _ _) A n
    change eval (a.toAdd + b.toAdd) = eval a.toAdd * eval b.toAdd
    refine Quotient.inductionOn₂ a.toAdd b.toAdd fun T U => ?_
    have h := classifyingHomology_map_eq_of_natTrans (numeratorTranslationComp T U).hom A n
    change H.map ((secondTranslation U).toCatHom ≫ (secondTranslation T).toCatHom) =
      H.map (secondTranslation (T ⊞ U)).toCatHom at h
    exact congrArg ModuleCat.Hom.hom (h.symm.trans (H.map_comp _ _))

end TranslationCoherence

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07 Specs.C07.Slots
open scoped MonoidAlgebra

section Inclusion

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

private def numeratorInclusionSlots (L T : E) (P : Core E) (b : Bool) :
    ((addCore T ⋙ fixFirst L).obj P).obj b ≅
      ((fixFirst L ⋙ secondTranslation T).obj P).obj b := by
  cases b <;> exact Iso.refl _

/-- Numerator translation is compatible with inclusion of every strict fiber. -/
def numeratorInclusionAt (L T : E) :
    addCore T ⋙ fixFirst L ≅ fixFirst L ⋙ secondTranslation T :=
  NatIso.ofComponents (fun P => slotIso (numeratorInclusionSlots L T P)) (by
    intro P Q e
    change arrow (isoRep _) ≫ isoArrow (numeratorInclusionSlots L T Q) =
      isoArrow (numeratorInclusionSlots L T P) ≫ arrow (translateRep T id (isoRep _))
    rw [post_iso, pre_iso]
    apply congrArg arrow
    apply rep_mk_eq
    intro b
    cases b
    · apply Iso.ext
      simp [numeratorInclusionSlots, isoRep, shiftLeg]
      erw [biprod.map_snd, Category.comp_id]
    · apply Iso.ext
      dsimp [numeratorInclusionSlots, isoRep, shiftLeg, swapSummands, swapHom]
      apply biprod.hom_ext'
      · exact (isZero_zero E).eq_of_src _ _
      · apply biprod.hom_ext' <;> simp [Category.assoc, shifted])

abbrev numeratorInclusion (T : E) :
    addCore T ⋙ inclusion ≅ inclusion ⋙ secondTranslation T :=
  numeratorInclusionAt 0 T

private theorem inclusion_intertwines_translation (A : ModuleCat.{u} ℤ) (n : ℕ) (T : E)
    (x : CoreHomology (E := E) A n) :
    let H := classifyingHomology A n
    H.map (inclusion (E := E)).toCatHom ((coreHomologyAction A n)
      (Multiplicative.ofAdd (isoClass T)) x) =
      (fractionHomologyAction A n) (Multiplicative.ofAdd (isoClass T))
        (H.map (inclusion (E := E)).toCatHom x) := by
  let H := classifyingHomology A n
  have h := classifyingHomology_map_eq_of_natTrans (numeratorInclusion T).hom A n
  change H.map ((addCore T).toCatHom ≫ (inclusion (E := E)).toCatHom) =
    H.map ((inclusion (E := E)).toCatHom ≫ (secondTranslation T).toCatHom) at h
  exact ConcreteCategory.congr_hom ((H.map_comp _ _).symm.trans (h.trans (H.map_comp _ _))) x

/-- The inclusion-induced map over the monoid ring, before localization. -/
def inclusionOnHomology (A : ModuleCat.{u} ℤ) (n : ℕ) :
    letI := representationModule _ (coreHomologyAction (E := E) A n)
    letI := representationModule _ (fractionHomologyAction (E := E) A n)
    CoreHomology (E := E) A n →ₗ[ClassRing E] FractionHomology (E := E) A n := by
  let ρ := coreHomologyAction (E := E) A n
  let σ := fractionHomologyAction (E := E) A n
  letI := representationModule _ ρ
  letI := representationModule _ σ
  let g := ((classifyingHomology A n).map (inclusion (E := E)).toCatHom).hom
  refine { toFun := g, map_add' := g.map_add, map_smul' := ?_ }
  intro a x
  induction a using MonoidAlgebra.induction_on with
  | of s =>
      change g ((MonoidAlgebra.lift ℤ _ _ ρ) (MonoidAlgebra.of ℤ _ s) x) =
        (MonoidAlgebra.lift ℤ _ _ σ) (MonoidAlgebra.of ℤ _ s) (g x)
      rw [MonoidAlgebra.lift_of, MonoidAlgebra.lift_of]
      obtain ⟨T, hT⟩ := Quotient.mk_surjective s.toAdd
      have hs : s = Multiplicative.ofAdd (isoClass T) := hT.symm
      rw [hs]
      exact inclusion_intertwines_translation A n T x
  | add a b ha hb => simp only [RingHom.id_apply, add_smul, map_add, ha, hb]
  | smul c a ha =>
      change g ((MonoidAlgebra.lift ℤ _ _ ρ) (c • a) x) =
        (MonoidAlgebra.lift ℤ _ _ σ) (c • a) (g x)
      change g ((MonoidAlgebra.lift ℤ _ _ ρ) a x) =
        (MonoidAlgebra.lift ℤ _ _ σ) a (g x) at ha
      rw [map_smul, map_smul]
      let F := (MonoidAlgebra.lift ℤ _ _ ρ) a
      let G := (MonoidAlgebra.lift ℤ _ _ σ) a
      have hF : (c • F) x = c • F x := (LinearMap.applyₗ (R := ℤ) x).toAddMonoidHom.map_zsmul c F
      have hG : (c • G) (g x) = c • G (g x) :=
        (LinearMap.applyₗ (R := ℤ) (g x)).toAddMonoidHom.map_zsmul c G
      exact (congrArg g hF).trans ((g.toAddMonoidHom.map_zsmul c (F x)).trans
        ((congrArg (c • ·) ha).trans hG.symm))

theorem fractionHomology_denominators_are_units (A : ModuleCat.{u} ℤ) (n : ℕ) :
    letI := representationModule _ (fractionHomologyAction (E := E) A n)
    ∀ s : classDenominators E,
      IsUnit (algebraMap (ClassRing E) (Module.End (ClassRing E) (FractionHomology (E := E) A n)) s.val) := by
  let σ := fractionHomologyAction (E := E) A n
  let := representationModule _ σ
  intro s
  obtain ⟨a, ha⟩ := s.property
  obtain ⟨T, hT⟩ := Quotient.mk_surjective a.toAdd
  let H := classifyingHomology A n
  have h : (fun x : FractionHomology (E := E) A n => s.val • x) =
      (fun x => (H.map (secondTranslation T).toCatHom).hom x) := by
    funext x
    change (MonoidAlgebra.lift ℤ _ _ σ) s.val x = _
    rw [← ha, MonoidAlgebra.lift_of]
    exact congrFun (congrArg (fun b : ClassMonoid E => (σ b : _ → _)) hT).symm x
  apply (Module.End.isUnit_iff _).mpr
  change Function.Bijective (fun x : FractionHomology (E := E) A n => s.val • x)
  rw [h]
  exact (Module.End.isUnit_iff _).mp (fractionHomology_translation_isUnit A n T)

/-- The actual inclusion induces the map out of the module localization. -/
def localizedInclusionOnHomology (A : ModuleCat.{u} ℤ) (n : ℕ) :
    letI := representationModule _ (coreHomologyAction (E := E) A n)
    letI := representationModule _ (fractionHomologyAction (E := E) A n)
    LocalizedModule (classDenominators E) (CoreHomology (E := E) A n) →ₗ[ClassRing E]
      FractionHomology (E := E) A n := by
  letI := representationModule _ (coreHomologyAction (E := E) A n)
  letI := representationModule _ (fractionHomologyAction (E := E) A n)
  exact LocalizedModule.lift (classDenominators E) (inclusionOnHomology A n)
    (fractionHomology_denominators_are_units A n)

end Inclusion

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07 TopologyModelSpec TopologyBisimplicialSpec

section InitialFiber

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

/-- The comma comparison includes the core with its denominator string constantly zero. -/
def initialFiberOnComma :
    verticalNerve (Core E) ⟶ commaBisimplicial (denominator (E := E)) where
  app pq := ↾fun t =>
    ⟨zeroBaseString E pq.1.unop.len, t ⋙ inclusion, 𝟙 (single (0 : E))⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro t
    change (⟨_, _, _⟩ : CommaSimplex denominator _ _) = ⟨_, _, _⟩
    congr 2
    change 𝟙 (single (0 : E)) = denominator.map (inclusion.map (t.map _)) ≫
      𝟙 (single (0 : E)) ≫ 𝟙 (single (0 : E))
    erw [Category.comp_id, Category.comp_id]
    rfl

theorem initialFiberOnComma_projection :
    bisimplicialDiagonal.map (initialFiberOnComma (E := E)) ≫ commaProjection denominator =
      nerveMap inclusion :=
  rfl

theorem initialFiberOnComma_rowZero :
    (rows.map (initialFiberOnComma (E := E))).app (op ⦋0⦌) = coreIntoRow (zeroBaseString E 0) :=
  rfl

end InitialFiber

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec TopologyBisimplicialSpec

section HorizontalFace

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- A horizontal operator postcomposes the joining arrow by the segment from the
old first vertex to the new first vertex. -/
def commaRowChange (F : C ⥤ D) {p p' : SimplexCategory} (a : p' ⟶ p) :
    commaRowFamily F p ⟶ commaRowFamily F p' where
  app q := ↾fun ⟨s, t⟩ =>
    ⟨changeString a s, (nerveMap
      (CostructuredArrow.map (S := F) (s.map (homOfLE (Fin.zero_le (a.toOrderHom 0)))))).app q t⟩
  naturality q q' f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨s, t⟩
    let m := nerveMap
      (CostructuredArrow.map (S := F) (s.map (homOfLE (Fin.zero_le (a.toOrderHom 0)))))
    exact congrArg (Sigma.mk (changeString a s)) (ConcreteCategory.congr_hom (m.naturality f) t)

theorem commaRowIso_horizontal (F : C ⥤ D) {p p' : SimplexCategory} (a : p' ⟶ p) :
    (commaRowIso F p).hom ≫ (rows.obj (commaBisimplicial F)).map a.op =
      commaRowChange F a ≫ (commaRowIso F p').hom := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  rintro ⟨s, t⟩
  change (⟨_, _, _⟩ : CommaSimplex F _ _) = ⟨_, _, _⟩
  congr 2
  change F.map ((t ⋙ CostructuredArrow.proj _ _).map (𝟙 (Fin.last q.unop.len))) ≫ _ = _
  have h := (t ⋙ CostructuredArrow.proj _ _).map_id (Fin.last q.unop.len)
  erw [h, F.map_id, Category.id_comp]
  rfl

end HorizontalFace

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07 TopologyModelSpec TopologyBisimplicialSpec
  SimplicialHomologySpec HomologicalComplex₂ CategoryTheory.Preadditive

theorem totalColumnZeroInclusion_natural {B B' : CoefficientBicomplex.{u}} (f : B ⟶ B') :
    f.f 0 ≫ totalColumnZeroInclusion B' =
      totalColumnZeroInclusion B ≫ HomologicalComplex₂.total.map f (ComplexShape.down ℕ) := by
  ext n : 1
  exact (ιTotal_map B B' f (ComplexShape.down ℕ) 0 n n (Nat.zero_add n)).symm

theorem totalColumnZeroInclusion_isIso (B : CoefficientBicomplex.{u})
    (hz : ∀ p > 0, ∀ q, IsZero ((B.X p).X q)) : IsIso (totalColumnZeroInclusion B) := by
  have (n : ℕ) : IsIso ((totalColumnZeroInclusion B).f n) := by
    let φ := (totalColumnZeroInclusion B).f n
    let ψ : (totalComplex B).X n ⟶ (B.X 0).X n := totalDesc B
      (fun i j hij => match i with
        | 0 => eqToHom (congrArg (B.X 0).X ((Nat.zero_add j).symm.trans hij))
        | p + 1 => 0)
    have hφ : φ ≫ ψ = 𝟙 _ := by
      change ιTotal B (ComplexShape.down ℕ) 0 n n (Nat.zero_add n) ≫ ψ = _
      exact ι_totalDesc B _ _ _ _
    have hψ : ψ ≫ φ = 𝟙 _ := by
      apply HomologicalComplex₂.total.hom_ext _
      intro i j hij
      cases i with
      | zero =>
          have he : j = n := (Nat.zero_add j).symm.trans hij
          subst j
          change φ ≫ ψ ≫ φ = φ ≫ 𝟙 _
          rw [← Category.assoc, hφ, Category.id_comp, Category.comp_id]
      | succ p => exact (hz (p + 1) (Nat.zero_lt_succ p) j).eq_of_src _ _
    exact ⟨⟨ψ, hφ, hψ⟩⟩
  exact HomologicalComplex.Hom.isIso_of_components _

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec TopologyModelSpec TopologyBisimplicialSpec
  SimplicialHomologySpec AlgebraicTopology

abbrev constantBase (X : SSet.{u}) : BisimplicialSet.{u} :=
  CategoryTheory.Prod.snd _ _ ⋙ X

private abbrev constantBaseRows (A : CoefficientCategory.{u}) (X : SSet.{u}) :
    SimplicialObject CoefficientComplex.{u} :=
  ((SimplicialObject.whiskering _ _).obj ((normalizedChains ℤ).obj A)).obj
    (rows.obj (constantBase X))

private abbrev constantBaseBicomplex (A : CoefficientCategory.{u}) (X : SSet.{u}) :
    CoefficientBicomplex.{u} := (normalizedMooreComplex _).obj (constantBaseRows A X)

private theorem constantBaseFace_eq_id (A : CoefficientCategory.{u}) (X : SSet.{u})
    {p : ℕ} (i : Fin (p + 2)) : (constantBaseRows A X).δ i = 𝟙 _ := by
  let f := (rows.obj (constantBase X)).map (SimplexCategory.δ i).op
  have hf : f = 𝟙 X := by
    apply NatTrans.ext
    funext q
    change X.map (𝟙 q) = 𝟙 _
    exact X.map_id q
  exact (congrArg ((normalizedChains ℤ).obj A).map hf).trans
    (((normalizedChains ℤ).obj A).map_id X)

private theorem constantBase_positiveColumn_zero (A : CoefficientCategory.{u}) (X : SSet.{u})
    (p : ℕ) (hp : 0 < p) : IsZero ((constantBaseBicomplex A X).X p) := by
  cases p with
  | zero => exact (Nat.not_lt_zero _ hp).elim
  | succ p =>
    let ι := (inclusionOfMooreComplexMap (constantBaseRows A X)).f (p + 1)
    have h := DoldKan.HigherFacesVanish.inclusionOfMooreComplexMap (X := constantBaseRows A X) p
      (0 : Fin (p + 1)) (by omega)
    change ι ≫ (constantBaseRows A X).δ (0 : Fin (p + 1)).succ = 0 at h
    rw [constantBaseFace_eq_id] at h
    have hι : ι = 0 := (Category.comp_id ι).symm.trans h
    have : Mono ι := by
      dsimp only [ι]
      rw [inclusionOfMooreComplexMap_f]
      infer_instance
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (cancel_mono ι).mp
    rw [Category.id_comp, zero_comp, hι]

private abbrev constantBaseDegreeZero (A : CoefficientCategory.{u}) (X : SSet.{u}) :
    (constantBaseBicomplex A X).X 0 ⟶ ((normalizedChains ℤ).obj A).obj X :=
  (inclusionOfMooreComplexMap (constantBaseRows A X)).f 0

private theorem constantBaseDegreeZero_isIso (A : CoefficientCategory.{u}) (X : SSet.{u}) :
    IsIso (constantBaseDegreeZero A X) := by
  change IsIso (CategoryTheory.Subobject.arrow (⊤ :
     CategoryTheory.Subobject (((normalizedChains ℤ).obj A).obj X)))
  infer_instance

/-- For a bisimplicial set constant in the base direction, the double-normalized
total has exactly the chains in column zero. -/
def constantBaseTotalIso (A : CoefficientCategory.{u}) (X : SSet.{u}) :
    ((totalNormalized ℤ).obj A).obj (constantBase X) ≅ ((normalizedChains ℤ).obj A).obj X := by
  let B := constantBaseBicomplex A X
  letI : IsIso (totalColumnZeroInclusion B) := totalColumnZeroInclusion_isIso B
    (fun p hp q => (HomologicalComplex.eval _ _ q).map_isZero (constantBase_positiveColumn_zero A X p hp))
  letI := constantBaseDegreeZero_isIso A X
  exact (asIso (totalColumnZeroInclusion B)).symm ≪≫ asIso (constantBaseDegreeZero A X)

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07 TopologyModelSpec TopologyBisimplicialSpec
  SimplicialHomologySpec AlgebraicTopology HomologicalComplex₂

private abbrev rowChainsFunctor (A : CoefficientCategory.{u}) :
    BisimplicialSet.{u} ⥤ SimplicialObject CoefficientComplex.{u} :=
  rows ⋙ (SimplicialObject.whiskering _ _).obj ((normalizedChains ℤ).obj A)

private abbrev rawDoubleFunctor (A : CoefficientCategory.{u}) :
    BisimplicialSet.{u} ⥤ CoefficientBicomplex.{u} :=
  rowChainsFunctor A ⋙ alternatingFaceMapComplex _

private abbrev totalNormalization (A : CoefficientCategory.{u}) (X : BisimplicialSet.{u}) :
    ((totalNormalized ℤ).obj A).obj X ⟶ totalComplex ((rawDoubleFunctor A).obj X) :=
  HomologicalComplex₂.total.map (inclusionOfMooreComplexMap ((rowChainsFunctor A).obj X))
    (ComplexShape.down ℕ)

private theorem totalNormalization_naturality (A : CoefficientCategory.{u})
    {X Y : BisimplicialSet.{u}} (α : X ⟶ Y) :
    ((totalNormalized ℤ).obj A).map α ≫ totalNormalization A Y =
      totalNormalization A X ≫ HomologicalComplex₂.total.map ((rawDoubleFunctor A).map α)
        (ComplexShape.down ℕ) :=
  (Functor.whiskerRight (inclusionOfMooreComplex CoefficientComplex.{u})
    (HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.down ℕ))).naturality
      ((rowChainsFunctor A).map α)

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07 SimplicialHomologySpec TopologyBisimplicialSpec
open Specs.KTheoryFoundations.Topology.FilteredColumns (FilteredComplex Construction Preserves)
open CategoryTheory.Preadditive

private abbrev filteredChains : Construction.{0,u} ℤ :=
  KTheoryFoundations.Topology.FilteredColumns.construction ℤ

private abbrev columns := KTheoryFoundations.Topology.FilteredColumns.columns (filteredChains.{u})

private abbrev filteredTotal (B : CoefficientBicomplex.{u}) : FilteredComplex.{0,u} ℤ :=
  ⟨totalComplex B, columnFiltration B, columns.valid B⟩

private def columnSequence (B : CoefficientBicomplex.{u}) : ColumnSpectralSequence B where
  sequence := (filteredChains.realize (filteredTotal B)).sequence
  pageModel r hr p q :=
    (filteredChains.realize (filteredTotal B)).model r hr (p, q)
  differential r hr p q p' q' hp hq x :=
    (filteredChains.realize (filteredTotal B)).differential r hr (p, q) (p', q')
      ⟨(by change (p : ℤ) + (-r) = (p' : ℤ); omega), hq⟩ x
  nextPage r hr p q := (filteredChains.realize (filteredTotal B)).transition r hr (p, q)
  converges p q r hr hp hq :=
    (filteredChains.realize (filteredTotal B)).stable r hr (p, q) hp hq
  convergesOnCycles p q r hr hp hq := 
    (filteredChains.realize (filteredTotal B)).stableOnCycles r hr (p, q) hp hq
  bounded := (filteredChains.realize (filteredTotal B)).bounded

private abbrev firstColumn (B : CoefficientBicomplex.{u}) (p q : ℕ) :=
  (columns.comparison B).first p q

private theorem sequenceHom_ext_of_first
    {C : Type*} [Category* C] [Abelian C] {κ : Type*} {c : ℤ → ComplexShape κ}
    {S T : SpectralSequence C c 1} {f g : S ⟶ T}
    (h : f.hom 1 = g.hom 1) : f = g := by
  apply SpectralSequence.hom_ext
  suffices forall n : ℕ, f.hom (1 + n) (by omega) = g.hom (1 + n) (by omega) by
    intro r hr
    obtain ⟨n, hn⟩ : ∃ n : ℕ, r = 1 + n := ⟨(r - 1).toNat, by omega⟩
    subst r
    exact this n
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    let r : ℤ := 1 + n
    let r' : ℤ := 1 + (n + 1 : ℕ)
    have hr : 1 ≤ r := by dsimp [r]; omega
    have hrr' : r + 1 = r' := by simp [r, r', add_assoc]
    apply HomologicalComplex.Hom.ext
    funext a
    apply (cancel_epi (S.iso r r' a hrr' hr).hom).mp
    rw [← f.comm r r' a hrr' hr, ← g.comm r r' a hrr' hr, ih]

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07 TopologyModelSpec TopologyBisimplicialSpec
  SimplicialHomologySpec AlgebraicTopology
open CategoryTheory.Preadditive

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

private abbrev simplicialH (A : CoefficientCategory.{u}) (q : ℕ) :=
  (simplicialHomology ℤ q).obj A

private abbrev realizationOnH (A : CoefficientCategory.{u}) (q : ℕ) :=
  Functor.whiskerRight sSetTopAdj.unit (simplicialH A q)

private theorem realizedComparison_isIso (A : CoefficientCategory.{u}) (q : ℕ) (X : SSet.{u}) :
    IsIso ((realizationOnH A q).app X) :=
  realizationUnit_homology_isIso A q KTheoryFoundations.SimplicialHomology.realizationComparison X

private theorem simplicialHomology_map_eq_of_natTrans
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {F G : C ⥤ D} (η : F ⟶ G) (A : CoefficientCategory.{u}) (q : ℕ) :
    (simplicialH A q).map (nerveMap F) = (simplicialH A q).map (nerveMap G) := by
  let U := realizationOnH A q
  letI : IsIso (U.app (nerve D)) := realizedComparison_isIso A q _
  apply (cancel_mono (U.app (nerve D))).mp
  have h := classifyingHomology_map_eq_of_natTrans η A q
  exact (U.naturality (nerveMap F)).trans
    ((congrArg (U.app (nerve C) ≫ ·) h).trans (U.naturality (nerveMap G)).symm)

section RowGeometry

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

private abbrev fibersOverStrings (F : C ⥤ D) (p : SimplexCategory)
    (s : ComposableArrows D p.len) : SSet.{u} :=
  nerve (CostructuredArrow F (s.obj 0))

private abbrev commaRowInclusion (F : C ⥤ D) {p : SimplexCategory}
    (s : ComposableArrows D p.len) :
    nerve (CostructuredArrow F (s.obj 0)) ⟶ (rows.obj (commaBisimplicial F)).obj (op p) :=
  SimplicialFamilyHomology.inclusion (fibersOverStrings F p) s ≫ (commaRowIso F p).hom

private theorem commaRowInclusion_horizontal (F : C ⥤ D) {p p' : SimplexCategory}
    (a : p' ⟶ p) (s : ComposableArrows D p.len) :
    commaRowInclusion F s ≫ (rows.obj (commaBisimplicial F)).map a.op =
      nerveMap (CostructuredArrow.map (S := F)
        (s.map (homOfLE (Fin.zero_le (a.toOrderHom 0))))) ≫
        commaRowInclusion F (changeString a s) := by
  rw [Category.assoc, commaRowIso_horizontal, ← Category.assoc]
  rfl

end RowGeometry

section Fractions

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

private abbrev coreToCommaAt (L : Addition E) :
    Core E ⥤ CostructuredArrow (denominator (E := E)) L :=
  coreToComma (L.obj ())

private theorem coreIntoRow_factor {p : ℕ} (s : BaseStrings E p) :
    coreIntoRow s = nerveMap (coreToCommaAt (s.obj 0)) ≫
      commaRowInclusion (p := ⦋p⦌) denominator s := rfl

private theorem maps_comp_eq {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {X Y Z : C} (f g : X ⟶ Y) (k : Y ⟶ Z) (h : F.map f = F.map g) :
    F.map (f ≫ k) = F.map (g ≫ k) := by rw [F.map_comp, F.map_comp, h]

set_option maxHeartbeats 900000 in
private theorem coreHorizontal (A : CoefficientCategory.{u}) (q : ℕ)
    {p p' : ℕ} (a : ⦋p'⦌ ⟶ ⦋p⦌) (s : BaseStrings E p)
    (f : Slots.Rep (s.obj 0) ((changeString a s).obj 0))
    (hf : Slots.arrow f = s.map (homOfLE (Fin.zero_le (a.toOrderHom 0)))) :
    (simplicialH A q).map (coreIntoRow s ≫ (rows.obj (commaBisimplicial denominator)).map a.op) =
      (simplicialH A q).map (nerveMap (addCore f.summand)) ≫
        (simplicialH A q).map (coreIntoRow (changeString a s)) := by
  let H := simplicialH A q
  change H.map (coreIntoRow s ≫ _) = H.map (nerveMap (addCore f.summand)) ≫ H.map _
  rw [← H.map_comp, coreIntoRow_factor s, Category.assoc, commaRowInclusion_horizontal, ← hf,
    coreIntoRow_factor (changeString a s), ← Category.assoc, ← Category.assoc]
  have h := simplicialHomology_map_eq_of_natTrans
    (coreTransport (L := (s.obj 0).obj ()) (L' := ((changeString a s).obj 0).obj ()) f) A q
  change H.map (nerveMap (coreToCommaAt (s.obj 0)) ≫
      nerveMap (CostructuredArrow.map (Slots.arrow f))) =
    H.map (nerveMap (addCore f.summand) ≫ nerveMap (coreToCommaAt ((changeString a s).obj 0))) at h
  let f₁ := nerveMap (coreToCommaAt (s.obj 0)) ≫ nerveMap (CostructuredArrow.map (Slots.arrow f))
  let f₂ := nerveMap (addCore f.summand) ≫ nerveMap (coreToCommaAt ((changeString a s).obj 0))
  let k := commaRowInclusion (p := ⦋p'⦌) denominator (changeString a s)
  change H.map (f₁ ≫ k) = H.map (f₂ ≫ k)
  exact maps_comp_eq H f₁ f₂ k h

private theorem firstVertexFace (A : CoefficientCategory.{u}) :
    rowFaceTransport (E := E) A := by
  intro p q s f hf i
  let H := simplicialH A q
  change H.map (coreIntoRow s ≫ (rows.obj (commaBisimplicial denominator)).map
      (SimplexCategory.δ i).op) =
    H.map (if i = 0 then nerveMap (addCore f.summand) else 𝟙 _) ≫
      H.map (coreIntoRow ((nerve (Addition E)).δ i s))
  by_cases hi : i = 0
  · subst i
    rw [ite_eq_left rfl]
    exact coreHorizontal A q (SimplexCategory.δ 0) s f hf
  · rw [ite_eq_right hi, H.map_id, Category.id_comp]
    let a := SimplexCategory.δ i
    have hz : a.toOrderHom 0 = 0 := Fin.succAbove_ne_zero_zero hi
    have hrep : ∃ fr : Slots.Rep (s.obj 0) ((changeString a s).obj 0),
        fr.summand = 0 ∧ Slots.arrow fr = s.map (homOfLE (Fin.zero_le (a.toOrderHom 0))) := by
      change ∃ fr : Slots.Rep (s.obj 0) (s.obj (a.toOrderHom 0)),
        fr.summand = 0 ∧ Slots.arrow fr = s.map (homOfLE (Fin.zero_le (a.toOrderHom 0)))
      generalize a.toOrderHom 0 = k at hz ⊢
      subst k
      exact ⟨Slots.isoRep (fun _ => Iso.refl _), rfl, (s.map_id 0).symm⟩
    obtain ⟨fr, hfr, hw⟩ := hrep
    have h := coreHorizontal A q a s fr hw
    rw [hfr] at h
    have hzero := simplicialHomology_map_eq_of_natTrans (coreTranslationZero (E := E)).hom A q
    change H.map (nerveMap (addCore (0 : E))) = H.map (𝟙 _) at hzero
    rw [hzero, H.map_id, Category.id_comp] at h
    exact h

private def numeratorInComma (L : Addition E) (T : E) :
    CostructuredArrow (denominator (E := E)) L ⥤ CostructuredArrow denominator L where
  obj x := CostructuredArrow.mk ((numeratorOverBase T).app x.left ≫ x.hom)
  map {x y} f := CostructuredArrow.homMk ((secondTranslation T).map f.left) (by
    change denominator.map ((secondTranslation T).map f.left) ≫
      (numeratorOverBase T).app y.left ≫ y.hom = (numeratorOverBase T).app x.left ≫ x.hom
    exact ((numeratorOverBase T).naturality_assoc f.left y.hom).trans
      (congrArg ((numeratorOverBase T).app x.left ≫ ·) (CostructuredArrow.w f)))
  map_id x := CostructuredArrow.hom_ext _ _ ((secondTranslation T).map_id x.left)
  map_comp f g := CostructuredArrow.hom_ext _ _ ((secondTranslation T).map_comp f.left g.left)

private theorem commaRowInclusion_numerator {p : ℕ} (s : BaseStrings E p) (T : E) :
    commaRowInclusion (p := ⦋p⦌) denominator s ≫
      (rows.map (numeratorOnComma T)).app (op ⦋p⦌) =
    nerveMap (numeratorInComma (s.obj 0) T) ≫ commaRowInclusion (p := ⦋p⦌) denominator s :=
  rfl

private def coreNumeratorInComma (L : Addition E) (T : E) :
    addCore T ⋙ coreToCommaAt L ⟶ coreToCommaAt L ⋙ numeratorInComma L T where
  app P := CostructuredArrow.homMk ((numeratorInclusionAt (L.obj ()) T).hom.app P) (by
    change denominator.map ((numeratorInclusionAt (L.obj ()) T).hom.app P) ≫
      𝟙 L ≫ 𝟙 L = 𝟙 L
    have h : denominator.map ((numeratorInclusionAt (L.obj ()) T).hom.app P) = 𝟙 L := by
      exact Slots.isoArrow_id
    simp only [Category.comp_id]
    exact (Category.comp_id _).trans h)
  naturality P Q f := CostructuredArrow.hom_ext _ _
    ((numeratorInclusionAt (L.obj ()) T).hom.naturality f)

set_option maxHeartbeats 900000 in
private theorem coreRowNumerator (A : CoefficientCategory.{u}) (q : ℕ)
    {p : ℕ} (s : BaseStrings E p) (T : E) :
    (simplicialH A q).map (coreIntoRow s) ≫
      (simplicialH A q).map ((rows.map (numeratorOnComma T)).app (op ⦋p⦌)) =
    (simplicialH A q).map (nerveMap (addCore T)) ≫ (simplicialH A q).map (coreIntoRow s) := by
  let H := simplicialH A q
  change H.map (coreIntoRow s) ≫ H.map _ = H.map (nerveMap (addCore T)) ≫ H.map (coreIntoRow s)
  rw [← H.map_comp, ← H.map_comp, coreIntoRow_factor s, Category.assoc,
    commaRowInclusion_numerator, ← Category.assoc, ← Category.assoc]
  have h := simplicialHomology_map_eq_of_natTrans (coreNumeratorInComma (s.obj 0) T) A q
  change H.map (nerveMap (addCore T) ≫ nerveMap (coreToCommaAt (s.obj 0))) =
    H.map (nerveMap (coreToCommaAt (s.obj 0)) ≫ nerveMap (numeratorInComma (s.obj 0) T)) at h
  let f₁ := nerveMap (coreToCommaAt (s.obj 0)) ≫ nerveMap (numeratorInComma (s.obj 0) T)
  let f₂ := nerveMap (addCore T) ≫ nerveMap (coreToCommaAt (s.obj 0))
  let k := commaRowInclusion (p := ⦋p⦌) denominator s
  change H.map (f₁ ≫ k) = H.map (f₂ ≫ k)
  exact maps_comp_eq H f₁ f₂ k h.symm

private def coreFiberHomologyIso (A : CoefficientCategory.{u}) (q : ℕ) (L : Addition E) :
    CoreHomology (E := E) A q ≅ (simplicialH A q).obj (nerve (CostructuredArrow denominator L)) := by
  let U := realizationOnH A q
  let f := coreToCommaAt L
  letI : IsIso (U.app (nerve (CostructuredArrow denominator L))) := realizedComparison_isIso A q _
  letI : IsIso ((classifyingHomology A q).map f.toCatHom) :=
    coreToComma_homology_isIso (L.obj ()) A q
  exact (asIso ((classifyingHomology A q).map f.toCatHom)) ≪≫
    (asIso (U.app (nerve (CostructuredArrow denominator L)))).symm

private theorem comp_inverse_of_naturality {C : Type*} [Category* C] {X Y X' Y' : C}
    (a : X ⟶ Y) (b : X' ⟶ Y') (u : X ⟶ X') (v : Y ⟶ Y') [IsIso v]
    (h : a ≫ v = u ≫ b) : u ≫ (b ≫ inv v) = a := by
  rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

set_option maxHeartbeats 500000 in
private theorem coreFiberHomologyIso_unit (A : CoefficientCategory.{u}) (q : ℕ) (L : Addition E) :
    (realizationOnH A q).app (nerve (Core E)) ≫ (coreFiberHomologyIso A q L).hom =
      (simplicialH A q).map (nerveMap (coreToCommaAt L)) := by
  let U := realizationOnH A q
  let f := coreToCommaAt L
  let v := U.app (nerve (CostructuredArrow denominator L))
  let a := (simplicialH A q).map (nerveMap f)
  let b := (classifyingHomology A q).map f.toCatHom
  let u := U.app (nerve (Core E))
  have : IsIso v := realizedComparison_isIso A q _
  change u ≫ (b ≫ inv v) = a
  exact comp_inverse_of_naturality a b u v (U.naturality (nerveMap f))

private def moduleIsoOnAdditiveGroups {R : Type*} [Ring R] {M N : ModuleCat.{u} R}
    (i : M ≅ N) : M ≃+ N where
  toFun := fun x => i.hom x
  invFun := fun y => i.inv y
  left_inv := fun x => ConcreteCategory.congr_hom i.hom_inv_id x
  right_inv := fun y => ConcreteCategory.congr_hom i.inv_hom_id y
  map_add' := fun x y => i.hom.hom.map_add x y

set_option maxHeartbeats 950000 in
private def rowHomologyEquiv (A : CoefficientCategory.{u}) (p q : ℕ) :
    (BaseStrings E p →₀ CoreHomology (E := E) A q) ≃ₗ[ℤ]
      (FractionBicomplex E A |>.X p).homology q := by
  let X := fibersOverStrings (denominator (E := E)) ⦋p⦌
  let e : ∀ s : BaseStrings E p, CoreHomology (E := E) A q ≅ (simplicialH A q).obj (X s) :=
    fun s => coreFiberHomologyIso A q (s.obj 0)
  let i := SimplicialFamilyHomology.finsuppIso X A q _ e ≪≫
    (simplicialH A q).mapIso (commaRowIso denominator ⦋p⦌)
  exact (moduleIsoOnAdditiveGroups i).toIntLinearEquiv

private theorem rowHomologyEquiv_single (A : CoefficientCategory.{u}) (p q : ℕ)
    (s : BaseStrings E p)
    (x : (simplicialH A q).obj (nerve (Core E))) :
    (rowHomologyEquiv (E := E) A p q)
      (Finsupp.single s ((realizationOnH A q).app (nerve (Core E)) x)) =
        (simplicialH A q).map (coreIntoRow s) x := by
  let H := simplicialH A q
  let U := realizationOnH A q
  let X := fibersOverStrings (denominator (E := E)) ⦋p⦌
  let e := fun s : BaseStrings E p => coreFiberHomologyIso A q (s.obj 0)
  let g := SimplicialFamilyHomology.finsuppComparison X A q _ e
  let l := SimplicialFamilyHomology.inclusion X s
  let i := (commaRowIso (denominator (E := E)) ⦋p⦌).hom
  change (g ≫ H.map i) (Finsupp.single s (U.app (nerve (Core E)) x)) = _
  change H.map i (g (Finsupp.single s (U.app (nerve (Core E)) x))) = H.map (coreIntoRow s) x
  rw [coreIntoRow_factor, H.map_comp, H.map_comp]
  rw [show g (Finsupp.single s (U.app (nerve (Core E)) x)) =
      ((e s).hom ≫ H.map l) (U.app (nerve (Core E)) x)
      from SimplicialFamilyHomology.finsuppComparison_single X A q _ e s _]
  exact congrArg (fun y => H.map i (H.map l y))
    (ConcreteCategory.congr_hom (coreFiberHomologyIso_unit A q (s.obj 0)) x)

end Fractions

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07 TopologyModelSpec TopologyBisimplicialSpec
  SimplicialHomologySpec AlgebraicTopology CategoryTheory.Preadditive
open scoped BigOperators

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

private abbrev fractionSequence (A : CoefficientCategory.{u}) :=
  columnSequence (FractionBicomplex E A)

private def firstPageEquiv (A : CoefficientCategory.{u}) (p q : ℕ) :
    ((fractionSequence (E := E) A).sequence.page 1).X (p,q) ≃ₗ[ℤ]
      (BaseStrings E p →₀ CoreHomology (E := E) A q) :=
  (firstColumn (FractionBicomplex E A) p q).symm.trans
    (rowHomologyEquiv (E := E) A p q).symm

private theorem firstPageEquiv_inv_single (A : CoefficientCategory.{u}) (p q : ℕ)
    (s : BaseStrings E p) (x : (simplicialH A q).obj (nerve (Core E))) :
    (firstPageEquiv A p q).symm
       (Finsupp.single s ((realizationOnH A q).app (nerve (Core E)) x)) =
      firstColumn (FractionBicomplex E A) p q ((simplicialH A q).map (coreIntoRow s) x) :=
  congrArg (firstColumn (FractionBicomplex E A) p q) (rowHomologyEquiv_single A p q s x)

private theorem firstPageEquiv_summands (A : CoefficientCategory.{u}) :
    firstPageSummands (E := E) A (fractionSequence (E := E) A) (firstPageEquiv A) := by
  intro p q s
  dsimp only
  intro z
  let B := FractionBicomplex E A
  let K := ((normalizedChains ℤ).obj A).obj (nerve (Core E))
  let f := ((normalizedChains ℤ).obj A).map (coreIntoRow s)
  let z' := HomologicalComplex.cyclesMap f q z
  obtain ⟨y, hy, hc⟩ := (columns.comparison B).onCycles p q z'
  refine ⟨y, ?_, ?_⟩
  · exact hy.trans (congrArg (HomologicalComplex₂.ιTotal B (ComplexShape.down ℕ) p q (p+q) rfl)
      (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f q) z))
  · have hh := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f q).symm z
    change (B.X p).homologyπ q z' = (simplicialH A q).map (coreIntoRow s) (K.homologyπ q z) at hh
    rw [hh] at hc
    letI : Module ℤ (filteredCycles B 1 p (p + q)) := (filteredCycles B 1 p (p + q)).module
    have hc' : ((fractionSequence (E := E) A).pageModel 1 le_rfl p q).symm
        (Submodule.Quotient.mk y) =
      firstColumn B p q ((simplicialH A q).map (coreIntoRow s) (K.homologyπ q z)) :=
      (LinearEquiv.symm_apply_eq _).mpr hc.symm
    rw [hc', ← firstPageEquiv_inv_single, LinearEquiv.apply_symm_apply]
    rfl

private abbrev numeratorOnDouble (A : CoefficientCategory.{u}) (T : E) :
    FractionBicomplex E A ⟶ FractionBicomplex E A :=
  (rawDoubleFunctor A).map (numeratorOnComma T)

private abbrev numeratorOnSequence (A : CoefficientCategory.{u}) (T : E) :
    (fractionSequence (E := E) A).sequence ⟶ (fractionSequence (E := E) A).sequence :=
  filteredChains.map (A := filteredTotal (FractionBicomplex E A))
    (B := filteredTotal (FractionBicomplex E A)) (numeratorOnTotal A T)
    (columns.totalPreserves (numeratorOnDouble A T))

private theorem numeratorOnSequence_first_single (A : CoefficientCategory.{u}) (T : E)
    (p q : ℕ) (s : BaseStrings E p) (x : CoreHomology (E := E) A q) :
    firstPageEquiv A p q (((numeratorOnSequence A T).hom 1).f (p,q)
       ((firstPageEquiv A p q).symm (Finsupp.single s x))) =
      Finsupp.single s ((classifyingHomology A q).map (addCore T).toCatHom x) := by
  let U := realizationOnH A q
  let H := simplicialH A q
  letI : IsIso (U.app (nerve (Core E))) := realizedComparison_isIso A q _
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective (U.app (nerve (Core E)))).mp inferInstance x
  rw [firstPageEquiv_inv_single]
  let f := numeratorOnDouble A T
  have hh := columns.natural f p q (H.map (coreIntoRow s) v)
  change (((numeratorOnSequence A T).hom 1).f (p,q))
      (firstColumn (FractionBicomplex E A) p q (H.map (coreIntoRow s) v)) =
    firstColumn (FractionBicomplex E A) p q
      (H.map ((rows.map (numeratorOnComma T)).app (op ⦋p⦌)) (H.map (coreIntoRow s) v)) at hh
  rw [hh]
  rw [show H.map ((rows.map (numeratorOnComma T)).app (op ⦋p⦌)) (H.map (coreIntoRow s) v) =
    H.map (coreIntoRow s) (H.map (nerveMap (addCore T)) v) from
      ConcreteCategory.congr_hom (coreRowNumerator A q s T) v]
  rw [← firstPageEquiv_inv_single, LinearEquiv.apply_symm_apply]
  exact congrArg (Finsupp.single s) (ConcreteCategory.congr_hom (U.naturality (nerveMap (addCore T))) v)

set_option maxHeartbeats 600000 in
private theorem fractionSequence_ext (A : CoefficientCategory.{u})
    {f g : (fractionSequence (E := E) A).sequence ⟶ (fractionSequence (E := E) A).sequence}
    (h : ∀ p q (s : BaseStrings E p) (x : CoreHomology (E := E) A q),
      firstPageEquiv A p q ((f.hom 1).f (p,q) ((firstPageEquiv A p q).symm (Finsupp.single s x))) =
        firstPageEquiv A p q ((g.hom 1).f (p,q) ((firstPageEquiv A p q).symm (Finsupp.single s x)))) :
    f = g := by
  apply sequenceHom_ext_of_first
  apply HomologicalComplex.Hom.ext
  funext a
  obtain ⟨p,q⟩ := a
  let e := firstPageEquiv (E := E) A p q
  let f' := (f.hom 1).f (p,q)
  let g' := (g.hom 1).f (p,q)
  let a := e.toAddEquiv
  have he : a.toAddMonoidHom.comp (f'.hom.toAddMonoidHom.comp a.symm.toAddMonoidHom) =
      a.toAddMonoidHom.comp (g'.hom.toAddMonoidHom.comp a.symm.toAddMonoidHom) :=
    Finsupp.addHom_ext (h p q)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have hz := DFunLike.congr_fun he (a z)
  change a (f' (a.symm (a z))) = a (g' (a.symm (a z))) at hz
  exact a.injective (by simpa only [AddEquiv.symm_apply_apply] using hz)

private def numeratorOnClass (A : CoefficientCategory.{u}) :
    IsoClasses E → CategoryTheory.End (fractionSequence (E := E) A).sequence :=
  Quotient.lift (s := isoSetoid E) (fun T : E => End.of (numeratorOnSequence A T))
    (fun T U ⟨e⟩ => by
      apply End.ext
      apply fractionSequence_ext
      intro p q s x
      change _ = firstPageEquiv A p q (((numeratorOnSequence A U).hom 1).f (p,q)
        ((firstPageEquiv A p q).symm (Finsupp.single s x)))
      change firstPageEquiv A p q (((numeratorOnSequence A T).hom 1).f (p,q)
        ((firstPageEquiv A p q).symm (Finsupp.single s x))) = _
      rw [numeratorOnSequence_first_single, numeratorOnSequence_first_single,
        classifyingHomology_map_eq_of_natTrans (coreTranslationIso e).hom A q])

private def numeratorActionHom (A : CoefficientCategory.{u}) :
    ClassMonoid E →* CategoryTheory.End (fractionSequence (E := E) A).sequence where
  toFun m := numeratorOnClass A m.toAdd
  map_one' := by
    apply End.ext
    change numeratorOnSequence A (0 : E) = 𝟙 _
    apply fractionSequence_ext
    intro p q s x
    rw [numeratorOnSequence_first_single, SpectralSequence.id_hom, HomologicalComplex.id_f,
      ModuleCat.id_apply, LinearEquiv.apply_symm_apply]
    let H := classifyingHomology A q
    have h := classifyingHomology_map_eq_of_natTrans (coreTranslationZero (E := E)).hom A q
    change H.map (addCore (0 : E)).toCatHom = H.map (𝟙 _) at h
    exact congrArg (Finsupp.single s)
      (ConcreteCategory.congr_hom (h.trans (H.map_id _)) x)
  map_mul' a b := by
    change numeratorOnClass A (a.toAdd + b.toAdd) =
      numeratorOnClass A a.toAdd * numeratorOnClass A b.toAdd
    refine Quotient.inductionOn₂ a.toAdd b.toAdd fun T U => ?_
    apply End.ext
    change numeratorOnSequence A (T ⊞ U) = numeratorOnSequence A U ≫ numeratorOnSequence A T
    apply fractionSequence_ext
    intro p q s x
    rw [numeratorOnSequence_first_single, SpectralSequence.comp_hom, HomologicalComplex.comp_f,
      ModuleCat.comp_apply]
    rw [← (firstPageEquiv A p q).symm_apply_apply
      (((numeratorOnSequence A U).hom 1).f (p,q) ((firstPageEquiv A p q).symm (Finsupp.single s x))),
      numeratorOnSequence_first_single, numeratorOnSequence_first_single]
    let H := classifyingHomology A q
    have h := classifyingHomology_map_eq_of_natTrans (coreTranslationComp T U).hom A q
    change H.map ((addCore U).toCatHom ≫ (addCore T).toCatHom) =
      H.map (addCore (T ⊞ U)).toCatHom at h
    rw [← h, H.map_comp]
    rfl

private def numeratorAction (A : CoefficientCategory.{u}) :
    NumeratorAction A (fractionSequence (E := E) A) where
  action := numeratorActionHom A
  onCycles T r hr p q x := filteredChains.mapOnCycles
    (A := filteredTotal (FractionBicomplex E A)) (B := filteredTotal (FractionBicomplex E A))
    (numeratorOnTotal A T) (columns.totalPreserves (numeratorOnDouble A T)) r hr (p,q) x
  onAbutment T p q r hr hp hq x := filteredChains.stableNatural
    (A := filteredTotal (FractionBicomplex E A)) (B := filteredTotal (FractionBicomplex E A))
    (numeratorOnTotal A T) (columns.totalPreserves (numeratorOnDouble A T)) r hr (p,q) hp hq x

private theorem horizontalOnHomology (A : CoefficientCategory.{u}) (p q : ℕ) :
    HomologicalComplex.homologyMap ((FractionBicomplex E A).d (p + 1) p) q =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val •
        (simplicialH A q).map ((rows.obj (commaBisimplicial (denominator (E := E)))).map
          (SimplexCategory.δ i).op) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) q
  change H.map ((FractionBicomplex E A).d (p + 1) p) = _
  rw [alternatingFaceMapComplex_obj_d]
  simp only [AlternatingFaceMapComplex.objD, H.map_sum, H.map_zsmul]
  rfl

private theorem sum_zsmul_apply {I : Type*} {M N : ModuleCat.{u} ℤ}
    (s : Finset I) (a : I → ℤ) (f : I → (M ⟶ N)) (x : M) :
    (∑ i ∈ s, a i • f i) x = ∑ i ∈ s, a i • f i x := by
  let ev : (M ⟶ N) →+ N :=
    { toFun := fun g => g x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (∑ i ∈ s, a i • f i) = _
  rw [_root_.map_sum ev]
  exact Finset.sum_congr rfl (fun i _ => _root_.map_zsmul ev (a i) (f i))

private theorem firstPageEquiv_d (A : CoefficientCategory.{u}) (p q : ℕ) (s : BaseStrings E (p+1))
    (f : Slots.Rep (s.obj 0) (s.obj 1))
    (hf : Slots.arrow f = s.map (homOfLE (show (0 : Fin (p + 2)) ≤ 1 from Fin.zero_le _)))
    (x : CoreHomology (E := E) A q) :
    firstPageEquiv (E := E) A p q
      (((fractionSequence (E := E) A).sequence.page 1).d (p+1,q) (p,q)
        ((firstPageEquiv A (p+1) q).symm (Finsupp.single s x))) =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val • Finsupp.single ((nerve (Addition E)).δ i s)
        (if i = 0 then (classifyingHomology A q).map (addCore f.summand).toCatHom x else x) := by
  let H := simplicialH A q
  let U := realizationOnH A q
  let B := FractionBicomplex E A
  letI : IsIso (U.app (nerve (Core E))) := realizedComparison_isIso A q _
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective (U.app (nerve (Core E)))).mp inferInstance x
  rw [firstPageEquiv_inv_single]
  have hd := (columns.comparison B).horizontal p q (H.map (coreIntoRow s) v)
  change ((fractionSequence (E := E) A).sequence.page 1).d (p+1,q) (p,q)
    (firstColumn B (p+1) q (H.map (coreIntoRow s) v)) =
      firstColumn B p q (HomologicalComplex.homologyMap (B.d (p+1) p) q (H.map (coreIntoRow s) v)) at hd
  rw [hd, horizontalOnHomology]
  change (firstPageEquiv (E := E) A p q) (firstColumn B p q
    ((∑ i : Fin (p+2), (-1 : ℤ)^i.val • H.map
      ((rows.obj (commaBisimplicial denominator)).map (SimplexCategory.δ i).op))
        (H.map (coreIntoRow s) v))) = _
  rw [sum_zsmul_apply]
  simp only [map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ)^i.val • ·) ?_
  have hf' := firstVertexFace (E := E) A p q s f hf i
  let t := (nerve (Addition E)).δ i s
  let a := if i = 0 then nerveMap (addCore f.summand) else 𝟙 (nerve (Core E))
  dsimp only at hf'
  rw [H.map_comp] at hf'
  have hv : H.map ((rows.obj (commaBisimplicial denominator)).map (SimplexCategory.δ i).op)
      (H.map (coreIntoRow s) v) = H.map (coreIntoRow t) (H.map a v) :=
    ConcreteCategory.congr_hom hf' v
  change (firstPageEquiv A p q) (firstColumn B p q
      (H.map ((rows.obj (commaBisimplicial denominator)).map (SimplexCategory.δ i).op)
        (H.map (coreIntoRow s) v))) = _
  rw [hv, ← firstPageEquiv_inv_single, LinearEquiv.apply_symm_apply]
  congr 1
  by_cases hi : i = 0
  · simp only [a, ite_eq_left hi]
    exact ConcreteCategory.congr_hom (U.naturality (nerveMap (addCore f.summand))) v
  · simp only [a, ite_eq_right hi, H.map_id, ModuleCat.id_apply]
    rfl

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open CategoryTheory.Preadditive HomologicalComplex₂ AlgebraicTopology
open StabilizationHomologySpec Specs.C07 TopologyModelSpec TopologyBisimplicialSpec
  SimplicialHomologySpec

private theorem under_iso_naturality {C : Type*} [Category* C]
    {I J X Y U V : C} (i : I ⟶ X) (j : J ⟶ Y) [IsIso i] [IsIso j]
    (k : I ⟶ J) (a : X ⟶ Y) (f : I ⟶ U) (g : J ⟶ V) (b : U ⟶ V)
    (h₁ : k ≫ j = i ≫ a) (h₂ : k ≫ g = f ≫ b) :
    a ≫ (inv j ≫ g) = (inv i ≫ f) ≫ b := by
  apply (cancel_epi i).mp
  rw [← Category.assoc i a, ← h₁, Category.assoc k j, IsIso.hom_inv_id_assoc,
    ← Category.assoc i (inv i ≫ f), IsIso.hom_inv_id_assoc, h₂]

private theorem normalize_constant_column {C : Type*} [Category* C]
    {I X Y U : C} (i : I ⟶ X) (j : I ⟶ Y) [IsIso j]
    (f : X ⟶ U) (k : Y ⟶ U) (h : j ≫ k = i ≫ f) :
    (inv j ≫ i) ≫ f = k := by
  rw [Category.assoc, ← h, IsIso.inv_hom_id_assoc]

private abbrev baseColumnIsoInstance (A : CoefficientCategory.{u}) (X : SSet.{u}) :
    IsIso (totalColumnZeroInclusion (constantBaseBicomplex A X)) :=
  totalColumnZeroInclusion_isIso _ (fun p hp q =>
    (HomologicalComplex.eval _ _ q).map_isZero (constantBase_positiveColumn_zero A X p hp))

set_option maxHeartbeats 700000 in
private theorem constantBaseTotal_natural
    (A A' : CoefficientCategory.{u}) (X X' : SSet.{u})
    (φ : constantBaseRows A X ⟶ constantBaseRows A' X') :
    HomologicalComplex₂.total.map ((normalizedMooreComplex _).map φ) (ComplexShape.down ℕ) ≫
      (constantBaseTotalIso A' X').hom =
    (constantBaseTotalIso A X).hom ≫ φ.app (op ⦋0⦌) := by
  let B := constantBaseBicomplex A X
  let D := constantBaseBicomplex A' X'
  let ψ : B ⟶ D := (normalizedMooreComplex _).map φ
  let i := totalColumnZeroInclusion B
  let j := totalColumnZeroInclusion D
  have : IsIso i := baseColumnIsoInstance A X
  have : IsIso j := baseColumnIsoInstance A' X'
  let f := constantBaseDegreeZero A X
  let g := constantBaseDegreeZero A' X'
  let a := HomologicalComplex₂.total.map ψ (ComplexShape.down ℕ)
  let b := φ.app (op ⦋0⦌)
  have h₁ : ψ.f 0 ≫ j = i ≫ a := totalColumnZeroInclusion_natural ψ
  have h₂ : ψ.f 0 ≫ g = f ≫ b :=
    congrArg (fun z => z.f 0) ((inclusionOfMooreComplex CoefficientComplex.{u}).naturality φ)
  change a ≫ (inv j ≫ g) = (inv i ≫ f) ≫ b
  exact under_iso_naturality i j (ψ.f 0) a f g b h₁ h₂

private abbrev constantBaseFunctor : SSet.{u} ⥤ BisimplicialSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.snd _ _)

private abbrev restrictToConstantBase (C : Type*) [Category* C] :
    (BisimplicialSet.{u} ⥤ C) ⥤ (SSet.{u} ⥤ C) :=
  (Functor.whiskeringLeft _ _ _).obj constantBaseFunctor

private def constantBaseHomologyComparison (n : ℕ) :
    totalHomology ℤ n ⋙ restrictToConstantBase (ModuleCat.{u} ℤ) ≅ simplicialHomology ℤ n := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n
  refine NatIso.ofComponents (fun A => ?_) ?_
  · refine NatIso.ofComponents (fun X => H.mapIso (constantBaseTotalIso A X)) ?_
    intro X Y f
    let φ := (rowChainsFunctor A).map (constantBaseFunctor.map f)
    exact (H.map_comp _ _).symm.trans
      ((congrArg H.map (constantBaseTotal_natural A A X Y φ)).trans (H.map_comp _ _))
  · intro A A' g
    apply NatTrans.ext
    funext X
    let φ := ((SimplicialObject.whiskering _ _).map ((normalizedChains ℤ).map g)).app
      ((rows.obj (constantBase X)))
    exact (H.map_comp _ _).symm.trans
      ((congrArg H.map (constantBaseTotal_natural A A' X X φ)).trans (H.map_comp _ _))

private abbrev diagonalRestriction :
    (SSet.{u} ⥤ ModuleCat.{u} ℤ) ⥤ (BisimplicialSet.{u} ⥤ ModuleCat.{u} ℤ) :=
  (Functor.whiskeringLeft _ _ _).obj bisimplicialDiagonal.{u}

private def normalizedDiagonalComparison (n : ℕ)
    (c : totalHomology ℤ n ≅ simplicialHomology ℤ n ⋙ diagonalRestriction) :
    totalHomology ℤ n ≅ simplicialHomology ℤ n ⋙ diagonalRestriction :=
  let d : simplicialHomology ℤ n ≅ simplicialHomology ℤ n :=
    (constantBaseHomologyComparison n).symm ≪≫
      Functor.isoWhiskerRight c (restrictToConstantBase (ModuleCat.{u} ℤ))
  c ≪≫ Functor.isoWhiskerRight d.symm diagonalRestriction

private theorem normalize_diagonal_on_constant (n : ℕ)
    (c : totalHomology ℤ n ≅ simplicialHomology ℤ n ⋙ diagonalRestriction)
    (A : CoefficientCategory.{u}) (X : SSet.{u}) :
    ((normalizedDiagonalComparison n c).hom.app A).app (constantBase X) =
      ((constantBaseHomologyComparison n).hom.app A).app X := by
  let x := ((c.app A).app (constantBase X))
  let y := (((constantBaseHomologyComparison n).app A).app X)
  change x.hom ≫ (x.inv ≫ y.hom) = y.hom
  exact x.hom_inv_id_assoc y.hom

set_option maxHeartbeats 650000 in
private theorem normalize_constantBase (A : CoefficientCategory.{u}) (X : SSet.{u}) :
    (constantBaseTotalIso A X).inv ≫ totalNormalization A (constantBase X) =
      totalColumnZeroInclusion ((rawDoubleFunctor A).obj (constantBase X)) := by
  let B := constantBaseBicomplex A X
  let D := (rawDoubleFunctor A).obj (constantBase X)
  let j := constantBaseDegreeZero A X
  let i := totalColumnZeroInclusion B
  let f := totalNormalization A (constantBase X)
  let k := totalColumnZeroInclusion D
  have : IsIso j := constantBaseDegreeZero_isIso A X
  have h : j ≫ k = i ≫ f := totalColumnZeroInclusion_natural
    (inclusionOfMooreComplexMap (constantBaseRows A X))
  change (inv j ≫ i) ≫ f = k
  exact normalize_constant_column i j f k h

section

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

private theorem chainMap_of_naturality {C : Type*} [Category* C]
    {X Y Z U V W : C} (i : X ⟶ Y) (a : Y ⟶ Z) (b : Z ⟶ W)
    (c : Y ⟶ U) (d : U ⟶ W) (j : X ⟶ U) (e : X ⟶ V) (f : V ⟶ W)
    (h₁ : a ≫ b = c ≫ d) (h₂ : i ≫ c = j) (h₃ : e ≫ f = j ≫ d) :
    i ≫ a ≫ b = e ≫ f := by
  rw [h₁, ← Category.assoc, h₂, ← h₃]

set_option maxHeartbeats 750000 in
private theorem initialFiberChainMap_normalization (A : CoefficientCategory.{u}) :
    let N := (totalNormalized ℤ).obj A
    let j := (constantBaseTotalIso A (nerve (Core E))).inv
    let a := N.map (initialFiberOnComma (E := E))
    let b := normalizeComparison (E := E) A
    j ≫ a ≫ b = initialFiberChainMap (E := E) A := by
  let X := nerve (Core E)
  let Y := commaBisimplicial (denominator (E := E))
  let α : constantBase X ⟶ Y := initialFiberOnComma (E := E)
  let ι := (constantBaseTotalIso A X).inv
  let a := ((totalNormalized ℤ).obj A).map α
  let b := totalNormalization A Y
  let c := totalNormalization A (constantBase X)
  let φ := (rawDoubleFunctor A).map α
  let d := HomologicalComplex₂.total.map φ (ComplexShape.down ℕ)
  let j := totalColumnZeroInclusion ((rawDoubleFunctor A).obj (constantBase X))
  let e := ((normalizedChains ℤ).obj A).map (coreIntoRow (zeroBaseString E 0))
  let f := totalColumnZeroInclusion (FractionBicomplex E A)
  have h₁ : a ≫ b = c ≫ d := totalNormalization_naturality A α
  have h₂ : ι ≫ c = j := normalize_constantBase A X
  have h₃ : e ≫ f = j ≫ d := totalColumnZeroInclusion_natural φ
  change ι ≫ a ≫ b = e ≫ f
  exact chainMap_of_naturality ι a b c d j e f h₁ h₂ h₃

private theorem compare_edges {C : Type*} [Category* C] {X Y Z U V W W' : C}
    (j : X ⟶ Y) (a : Y ⟶ Z) (ν : Z ⟶ U) (e : U ⟶ W)
    (δ : Z ⟶ V) (π : V ⟶ W') (ι : W' ⟶ W)
    (f : X ⟶ U) (g : X ⟶ V) (s : X ⟶ W')
    (he : ν ≫ e = δ ≫ π ≫ ι) (hj : j ≫ a ≫ ν = f)
    (hs : j ≫ a ≫ δ = g) (hπ : g ≫ π = s) :
    f ≫ e = s ≫ ι := by
  calc
    _ = j ≫ a ≫ ν ≫ e := by rw [← hj]; simp only [Category.assoc]
    _ = (j ≫ a ≫ δ) ≫ π ≫ ι := by rw [he]; simp only [Category.assoc]
    _ = _ := by rw [hs, ← Category.assoc, hπ]

set_option maxHeartbeats 1000000 in
private theorem actualAbutment (A : CoefficientCategory.{u}) (n : ℕ) :
    abutmentComparison (E := E) A n := by
  obtain ⟨c⟩ := KTheoryFoundations.SimplicialHomology.diagonalComparison (R := ℤ) n
  let c' := normalizedDiagonalComparison n c
  obtain ⟨id, hid⟩ := projectedAbutment_of_comparisons (E := E) A n
    KTheoryFoundations.SimplicialHomology.realizationComparison c'
  refine ⟨id, ?_⟩
  let H := simplicialH A n
  let HC := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n
  let X := nerve (Core E)
  let Y := commaBisimplicial (denominator (E := E))
  let α : constantBase X ⟶ Y := initialFiberOnComma (E := E)
  let a := HC.map (((totalNormalized ℤ).obj A).map α)
  let ν := HC.map (normalizeComparison (E := E) A)
  let e := id.abutment.hom
  let δ := (c'.hom.app A).app Y
  let π := H.map (commaProjection (denominator (E := E)))
  let ι := H.map (sSetTopAdj.unit.app (nerve (Fractions E)))
  let j := HC.map (constantBaseTotalIso A X).inv
  let f := HC.map (initialFiberChainMap (E := E) A)
  let g := H.map (bisimplicialDiagonal.map α)
  let s := H.map (nerveMap (inclusion (E := E)))
  have he : ν ≫ e = δ ≫ π ≫ ι := by
    have h := id.projection
    dsimp only at h
    rw [hid] at h
    exact h
  have hj : j ≫ a ≫ ν = f := by
    rw [← HC.map_comp, ← HC.map_comp]
    exact congrArg HC.map (initialFiberChainMap_normalization (E := E) A)
  have hs : j ≫ a ≫ δ = g := by
    have h : a ≫ δ = ((c'.hom.app A).app (constantBase X)) ≫ g := (c'.hom.app A).naturality α
    rw [h, normalize_diagonal_on_constant, ← Category.assoc]
    change (HC.map (constantBaseTotalIso A X).inv ≫ HC.map (constantBaseTotalIso A X).hom) ≫ g = g
    rw [← HC.map_comp, Iso.inv_hom_id, HC.map_id, Category.id_comp]
  have hπ : g ≫ π = s := (H.map_comp _ _).symm.trans
    (congrArg H.map (initialFiberOnComma_projection (E := E)))
  have h := compare_edges j a ν e δ π ι f g s he hj hs hπ
  exact h.trans ((realizationOnH A n).naturality (nerveMap (inclusion (E := E))))

end

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07

/-- The cofibered denominator projection and the actual numerator translations
give the first-quadrant spectral sequence of the stabilization. -/
theorem homologySpectralSequence : StabilizationHomologySpec.homologySpectralSequence.{u} := by
  intro E _ _ _ A
  refine ⟨fractionSequence A, numeratorAction A, firstPageEquiv A, firstPageEquiv_summands A,
    firstVertexFace A, actualAbutment A, ?_, firstPageEquiv_d A⟩
  exact numeratorOnSequence_first_single A

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open CategoryTheory.Preadditive HomologicalComplex₂ AlgebraicTopology
open StabilizationHomologySpec Specs.C07 TopologyModelSpec TopologyBisimplicialSpec
  SimplicialHomologySpec

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

private abbrev columnMap {B D : CoefficientBicomplex.{u}} (f : B ⟶ D) :
    (columnSequence B).sequence ⟶ (columnSequence D).sequence :=
  filteredChains.map (A := filteredTotal B) (B := filteredTotal D)
    (HomologicalComplex₂.total.map f (ComplexShape.down ℕ)) (columns.totalPreserves f)

private abbrev coreBicomplex (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    (A : CoefficientCategory.{u}) := constantBaseBicomplex A (nerve (Core E))

private abbrev coreSequence (A : CoefficientCategory.{u}) := columnSequence (coreBicomplex E A)

private abbrev coreTranslationOnRows (A : CoefficientCategory.{u}) (T : E) :
    constantBaseRows A (nerve (Core E)) ⟶ constantBaseRows A (nerve (Core E)) :=
  (rowChainsFunctor A).map (constantBaseFunctor.map (nerveMap (addCore T)))

private abbrev coreTranslationOnDouble (A : CoefficientCategory.{u}) (T : E) :
    coreBicomplex E A ⟶ coreBicomplex E A :=
  (normalizedMooreComplex _).map (coreTranslationOnRows A T)

private abbrev coreTranslationOnSequence (A : CoefficientCategory.{u}) (T : E) :=
  columnMap (coreTranslationOnDouble A T)

private def coreFirstEquiv (A : CoefficientCategory.{u}) (q : ℕ) :
    ((coreSequence (E := E) A).sequence.page 1).X (0,q) ≃ₗ[ℤ] CoreHomology (E := E) A q := by
  let X := nerve (Core E)
  let j := constantBaseDegreeZero A X
  let U := (realizationOnH A q).app X
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) q
  letI : IsIso j := constantBaseDegreeZero_isIso A X
  letI : IsIso U := realizedComparison_isIso A q X
  exact (firstColumn (coreBicomplex E A) 0 q).symm.trans ((H.mapIso (asIso j)) ≪≫ asIso U).toLinearEquiv

private theorem coreFirstEquiv_first (A : CoefficientCategory.{u}) (q : ℕ)
    (x : ((coreBicomplex E A).X 0).homology q) :
    coreFirstEquiv A q (firstColumn (coreBicomplex E A) 0 q x) =
      (realizationOnH A q).app (nerve (Core E))
        (HomologicalComplex.homologyMap (constantBaseDegreeZero A (nerve (Core E))) q x) := by
    change ((HomologicalComplex.homologyMap (constantBaseDegreeZero A (nerve (Core E))) q) ≫
      (realizationOnH A q).app (nerve (Core E))) ((firstColumn (coreBicomplex E A) 0 q).symm
        (firstColumn (coreBicomplex E A) 0 q x)) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl

private theorem coreFirst_isZero (A : CoefficientCategory.{u}) (p q : ℕ) (hp : 0 < p) :
    IsZero (((coreSequence (E := E) A).sequence.page 1).X (p,q)) := by
  let B := coreBicomplex E A
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) q
  have h : IsZero ((B.X p).homology q) := H.map_isZero
    (constantBase_positiveColumn_zero A (nerve (Core E)) p hp)
  exact h.of_iso ((firstColumn B p q).symm.toModuleIso)

private theorem coreTranslation_first (A : CoefficientCategory.{u}) (q : ℕ) (T : E)
    (x : ((coreSequence (E := E) A).sequence.page 1).X (0,q)) :
    coreFirstEquiv A q (((coreTranslationOnSequence A T).hom 1).f (0,q) x) =
      (classifyingHomology A q).map (addCore T).toCatHom (coreFirstEquiv A q x) := by
  let B := coreBicomplex E A
  obtain ⟨z, rfl⟩ := (firstColumn B 0 q).surjective x
  rw [show (((coreTranslationOnSequence A T).hom 1).f (0,q)) (firstColumn B 0 q z) =
      firstColumn B 0 q (HomologicalComplex.homologyMap ((coreTranslationOnDouble A T).f 0) q z)
    from columns.natural (coreTranslationOnDouble A T) 0 q z, coreFirstEquiv_first, coreFirstEquiv_first]
  let X := nerve (Core E)
  let P := ((normalizedChains ℤ).obj A).map (nerveMap (addCore T))
  let j := constantBaseDegreeZero A X
  let U := realizationOnH A q
  let HC := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) q
  let H := simplicialH A q
  have hj : (coreTranslationOnDouble A T).f 0 ≫ j = j ≫ P :=
    congrArg (fun z => z.f 0)
      ((inclusionOfMooreComplex CoefficientComplex.{u}).naturality (coreTranslationOnRows A T))
  have h₁ : HC.map ((coreTranslationOnDouble A T).f 0) ≫ HC.map j = HC.map j ≫ H.map (nerveMap (addCore T)) :=
    (HC.map_comp _ _).symm.trans ((congrArg HC.map hj).trans (HC.map_comp _ _))
  have h₂ := U.naturality (nerveMap (addCore T))
  have hv := ConcreteCategory.congr_hom h₁ z
  have hu := ConcreteCategory.congr_hom h₂ (HC.map j z)
  exact (congrArg (U.app X : _ → _) hv).trans hu

private theorem coreSequence_ext (A : CoefficientCategory.{u})
    {S : FirstQuadrantSequence.{u}} {f g : (coreSequence (E := E) A).sequence ⟶ S}
    (h : ∀ q, (f.hom 1).f (0,q) = (g.hom 1).f (0,q)) :
    f = g := by
  apply sequenceHom_ext_of_first
  apply HomologicalComplex.Hom.ext
  funext a
  obtain ⟨p,q⟩ := a
  cases p with
  | zero => exact h q
  | succ p => exact (coreFirst_isZero (E := E) A (p+1) q (Nat.zero_lt_succ p)).eq_of_src _ _

private def coreEvaluationOnSequence (A : CoefficientCategory.{u}) :
    IsoClasses E → CategoryTheory.End (coreSequence (E := E) A).sequence :=
  Quotient.lift (s := isoSetoid E) (fun T : E => End.of (coreTranslationOnSequence A T))
    (fun T S ⟨e⟩ => by
      apply End.ext
      change coreTranslationOnSequence A T = coreTranslationOnSequence A S
      apply coreSequence_ext A
      intro q
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply (coreFirstEquiv A q).injective
      change coreFirstEquiv A q (((coreTranslationOnSequence A T).hom 1).f (0,q) x) =
        coreFirstEquiv A q (((coreTranslationOnSequence A S).hom 1).f (0,q) x)
      rw [coreTranslation_first, coreTranslation_first,
        classifyingHomology_map_eq_of_natTrans (coreTranslationIso e).hom A q])

private def coreActionOnSequence (A : CoefficientCategory.{u}) :
    ClassMonoid E →* CategoryTheory.End (coreSequence (E := E) A).sequence where
  toFun m := coreEvaluationOnSequence A m.toAdd
  map_one' := by
    apply End.ext
    change coreTranslationOnSequence A (0 : E) = 𝟙 _
    apply coreSequence_ext A
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (coreFirstEquiv A q).injective
    change coreFirstEquiv A q (((coreTranslationOnSequence A (0 : E)).hom 1).f (0,q) x) =
      coreFirstEquiv A q x
    rw [coreTranslation_first]
    let H := classifyingHomology A q
    have h := classifyingHomology_map_eq_of_natTrans (coreTranslationZero (E := E)).hom A q
    change H.map (addCore (0 : E)).toCatHom = H.map (𝟙 _) at h
    exact ConcreteCategory.congr_hom (h.trans (H.map_id _)) (coreFirstEquiv A q x)
  map_mul' a b := by
    change coreEvaluationOnSequence A (a.toAdd + b.toAdd) =
      coreEvaluationOnSequence A a.toAdd * coreEvaluationOnSequence A b.toAdd
    refine Quotient.inductionOn₂ a.toAdd b.toAdd (fun T U => ?_)
    apply End.ext
    change coreTranslationOnSequence A (T ⊞ U) =
      coreTranslationOnSequence A U ≫ coreTranslationOnSequence A T
    apply coreSequence_ext A
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (coreFirstEquiv A q).injective
    change coreFirstEquiv A q (((coreTranslationOnSequence A (T ⊞ U)).hom 1).f (0,q) x) =
      coreFirstEquiv A q (((coreTranslationOnSequence A T).hom 1).f (0,q)
        (((coreTranslationOnSequence A U).hom 1).f (0,q) x))
    rw [coreTranslation_first, coreTranslation_first, coreTranslation_first]
    let H := classifyingHomology A q
    have h := classifyingHomology_map_eq_of_natTrans (coreTranslationComp T U).hom A q
    change H.map ((addCore U).toCatHom ≫ (addCore T).toCatHom) = H.map (addCore (T ⊞ U)).toCatHom at h
    exact ConcreteCategory.congr_hom (h.symm.trans (H.map_comp _ _)) (coreFirstEquiv A q x)

private abbrev coreIntoDouble (A : CoefficientCategory.{u}) :
    coreBicomplex E A ⟶ FractionBicomplex E A :=
  inclusionOfMooreComplexMap (constantBaseRows A (nerve (Core E))) ≫
    (rawDoubleFunctor A).map (initialFiberOnComma (E := E))

private abbrev coreEdgeOnSequence (A : CoefficientCategory.{u}) :
    (coreSequence (E := E) A).sequence ⟶ (fractionSequence (E := E) A).sequence :=
  columnMap (coreIntoDouble (E := E) A)

private theorem coreEdge_first (A : CoefficientCategory.{u}) (q : ℕ)
    (x : ((coreSequence (E := E) A).sequence.page 1).X (0,q)) :
    firstPageEquiv (E := E) A 0 q (((coreEdgeOnSequence (E := E) A).hom 1).f (0,q) x) =
      Finsupp.single (zeroBaseString E 0) (coreFirstEquiv A q x) := by
  let B := coreBicomplex E A
  obtain ⟨z, rfl⟩ := (firstColumn B 0 q).surjective x
  rw [show (((coreEdgeOnSequence (E := E) A).hom 1).f (0,q)) (firstColumn B 0 q z) =
      firstColumn (FractionBicomplex E A) 0 q (HomologicalComplex.homologyMap ((coreIntoDouble A).f 0) q z)
    from columns.natural (coreIntoDouble (E := E) A) 0 q z, coreFirstEquiv_first]
  let F := ((normalizedChains ℤ).obj A)
  let j := constantBaseDegreeZero A (nerve (Core E))
  let g := F.map (coreIntoRow (zeroBaseString E 0))
  have h : (coreIntoDouble (E := E) A).f 0 = j ≫ g := rfl
  rw [h, HomologicalComplex.homologyMap_comp]
  let y := HomologicalComplex.homologyMap j q z
  change firstPageEquiv A 0 q (firstColumn (FractionBicomplex E A) 0 q
    ((simplicialH A q).map (coreIntoRow (zeroBaseString E 0)) y)) = _
  rw [← firstPageEquiv_inv_single, LinearEquiv.apply_symm_apply]

private def equivariantEdge (A : CoefficientCategory.{u}) :
    (⟨(coreSequence (E := E) A).sequence, coreActionOnSequence A⟩ : Action _ (ClassMonoid E)) ⟶
      (⟨(fractionSequence (E := E) A).sequence, numeratorActionHom A⟩ : Action _ (ClassMonoid E)) where
  hom := coreEdgeOnSequence A
  comm m := by
    change (coreActionOnSequence A m).asHom ≫ coreEdgeOnSequence A =
      coreEdgeOnSequence A ≫ (numeratorActionHom A m).asHom
    obtain ⟨T, hT⟩ := Quotient.mk_surjective m.toAdd
    have hm : m = Multiplicative.ofAdd (isoClass T) := hT.symm
    rw [hm]
    change coreTranslationOnSequence A T ≫ coreEdgeOnSequence A =
      coreEdgeOnSequence A ≫ numeratorOnSequence A T
    apply coreSequence_ext A
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (firstPageEquiv (E := E) A 0 q).injective
    let y := ((coreEdgeOnSequence (E := E) A).hom 1).f (0,q) x
    change firstPageEquiv A 0 q (((coreEdgeOnSequence (E := E) A).hom 1).f (0,q)
        (((coreTranslationOnSequence A T).hom 1).f (0,q) x)) =
      firstPageEquiv A 0 q (((numeratorOnSequence A T).hom 1).f (0,q) y)
    rw [coreEdge_first, coreTranslation_first]
    have hy : y = (firstPageEquiv (E := E) A 0 q).symm
        (Finsupp.single (zeroBaseString E 0) (coreFirstEquiv A q x)) :=
      ((firstPageEquiv (E := E) A 0 q).eq_symm_apply).mpr (coreEdge_first A q x)
    rw [hy, numeratorOnSequence_first_single]

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07 SpectralSequenceLocalization
open CategoryTheory.Preadditive
open scoped MonoidAlgebra BigOperators

section MonomialMaps

variable {M : Type u} [CommMonoid M] {X Y : Type u}
    [AddCommGroup X] [Module (MonoidAlgebra ℤ M) X]
    [AddCommGroup Y] [Module (MonoidAlgebra ℤ M) Y]

private theorem monomial_linear (f : X →+ Y)
    (hf : ∀ (m : M) x, f (MonoidAlgebra.of ℤ M m • x) = MonoidAlgebra.of ℤ M m • f x)
    (r : MonoidAlgebra ℤ M) (x : X) : f (r • x) = r • f x := by
  induction r using MonoidAlgebra.induction_on with
  | of m => exact hf m x
  | add r s hr hs => rw [add_smul, add_smul, map_add, hr, hs]
  | smul c r hr =>
    rw [Algebra.smul_def]
    simp only [mul_smul, algebraMap_int_eq, Int.coe_castRingHom, Int.cast_smul_eq_zsmul, map_zsmul, hr]

private def monomialLinearEquiv (f : X ≃+ Y)
    (hf : ∀ (m : M) x, f (MonoidAlgebra.of ℤ M m • x) = MonoidAlgebra.of ℤ M m • f x) :
    X ≃ₗ[MonoidAlgebra ℤ M] Y :=
  f.toLinearEquiv (monomial_linear f.toAddMonoidHom hf)

end MonomialMaps

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

private abbrev fractionPageAction (A : CoefficientCategory.{u}) :
    Action FirstQuadrantSequence.{u} (ClassMonoid E) :=
  ⟨(fractionSequence (E := E) A).sequence, numeratorActionHom A⟩

private abbrev corePageAction (A : CoefficientCategory.{u}) :
    Action FirstQuadrantSequence.{u} (ClassMonoid E) :=
  ⟨(coreSequence (E := E) A).sequence, coreActionOnSequence A⟩

private abbrev ringSequences (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E] :=
  monoidAlgebraSequenceFunctor ℤ (ClassMonoid E)

private abbrev localSequence (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E] :=
  monomialLocalizationFunctor ℤ (ClassMonoid E)

private def coreRingModule (A : CoefficientCategory.{u}) (q : ℕ) : ModuleCat.{u} (ClassRing E) :=
  letI := representationModule _ (coreHomologyAction (E := E) A q)
  ModuleCat.of (ClassRing E) (CoreHomology (E := E) A q)

private theorem coreRingModule_monomial (A : CoefficientCategory.{u}) (q : ℕ)
    (m : ClassMonoid E) (x : coreRingModule (E := E) A q) :
    MonoidAlgebra.of ℤ (ClassMonoid E) m • x = coreHomologyAction A q m x := by
  change (MonoidAlgebra.lift ℤ _ _ (coreHomologyAction (E := E) A q))
    (MonoidAlgebra.of ℤ (ClassMonoid E) m) x = _
  rw [MonoidAlgebra.lift_of]

private theorem firstPageEquiv_monomial (A : CoefficientCategory.{u}) (p q : ℕ) (m : ClassMonoid E)
    (x : ((fractionSequence (E := E) A).sequence.page 1).X (p,q)) :
    firstPageEquiv A p q ((((numeratorActionHom A m).asHom.hom 1).f (p,q)) x) =
      (MonoidAlgebra.of ℤ (ClassMonoid E) m) •
        (show BaseStrings E p →₀ coreRingModule (E := E) A q from firstPageEquiv A p q x) := by
  obtain ⟨T, hm⟩ := Quotient.mk_surjective m.toAdd
  obtain rfl : m = Multiplicative.ofAdd (isoClass T) := hm.symm
  let W := BaseStrings E p →₀ coreRingModule (E := E) A q
  let s := MonoidAlgebra.of ℤ (ClassMonoid E) (Multiplicative.ofAdd (isoClass T))
  let a := (firstPageEquiv (E := E) A p q).toAddEquiv
  let f := ((numeratorOnSequence A T).hom 1).f (p,q)
  let φ : W →+ W := a.toAddMonoidHom.comp (f.hom.toAddMonoidHom.comp a.symm.toAddMonoidHom)
  let ψ : W →+ W :=
    { toFun := fun y => s • y
      map_zero' := smul_zero _
      map_add' := smul_add _ }
  have h : φ = ψ := by
    apply Finsupp.addHom_ext
    intro i y
    change firstPageEquiv A p q (f ((firstPageEquiv A p q).symm (Finsupp.single i y))) =
      s • (Finsupp.single i y : W)
    rw [numeratorOnSequence_first_single, Finsupp.smul_single, coreRingModule_monomial]
    rfl
  let y : W := a x
  have he : a (f (a.symm y)) = s • y := DFunLike.congr_fun h y
  have hy : a.symm y = x := a.symm_apply_apply x
  rw [hy] at he
  exact he

private abbrev integralPageIso (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    (S : Action FirstQuadrantSequence.{u} (ClassMonoid E)) (r : ℤ) (hr : 1 ≤ r) (a : ℕ × ℕ) :=
  (actionModuleComparison ℤ (ClassMonoid E)).app (((actionPage (ClassMonoid E) r hr).obj S).X a)

private theorem integralPageIso_d (S : Action FirstQuadrantSequence.{u} (ClassMonoid E))
    (r : ℤ) (hr : 1 ≤ r) (a b : ℕ × ℕ)
    (x : (((ringSequences E).obj S).page r hr).X a) :
    (integralPageIso E S r hr b).hom ((((ringSequences E).obj S).page r hr).d a b x) =
      (S.V.page r hr).d a b ((integralPageIso E S r hr a).hom x) := by
  let B := (actionPage (ClassMonoid E) r hr).obj S
  let h := (actionModuleComparison ℤ (ClassMonoid E)).hom.naturality (B.d a b)
  exact ConcreteCategory.congr_hom h x

private def fractionRingFirstEquiv (A : CoefficientCategory.{u}) (p q : ℕ) :
    (((ringSequences E).obj (fractionPageAction A)).page 1).X (p,q) ≃ₗ[ClassRing E]
      (BaseStrings E p →₀ coreRingModule (E := E) A q) := by
  let e := integralPageIso E (fractionPageAction A) 1 le_rfl (p,q)
  let P := (((ringSequences E).obj (fractionPageAction A)).page 1).X (p,q)
  let W := ModuleCat.of (ClassRing E) (BaseStrings E p →₀ coreRingModule (E := E) A q)
  let f : P ≃+ W := (moduleIsoOnAdditiveGroups e).trans (firstPageEquiv (E := E) A p q).toAddEquiv
  apply monomialLinearEquiv (M := ClassMonoid E) (X := P) (Y := W) f
  intro m x
  change firstPageEquiv A p q (e.hom (MonoidAlgebra.of ℤ (ClassMonoid E) m • x)) =
    MonoidAlgebra.of ℤ (ClassMonoid E) m •
      (show BaseStrings E p →₀ coreRingModule (E := E) A q from firstPageEquiv A p q (e.hom x))
  have h := actionModuleComparison_smul ℤ (ClassMonoid E)
    (((actionPage (ClassMonoid E) 1 le_rfl).obj (fractionPageAction A)).X (p,q)) m x
  rw [show e.hom (MonoidAlgebra.of ℤ (ClassMonoid E) m • x) =
      (((numeratorActionHom A m).asHom.hom 1).f (p,q)) (e.hom x) from h]
  exact firstPageEquiv_monomial A p q m (e.hom x)

private def coreRingFirstEquiv (A : CoefficientCategory.{u}) (q : ℕ) :
    (((ringSequences E).obj (corePageAction A)).page 1).X (0,q) ≃ₗ[ClassRing E]
      coreRingModule (E := E) A q := by
  let e := integralPageIso E (corePageAction A) 1 le_rfl (0,q)
  let P := (((ringSequences E).obj (corePageAction A)).page 1).X (0,q)
  let W := coreRingModule (E := E) A q
  let f : P ≃+ W := (moduleIsoOnAdditiveGroups e).trans (coreFirstEquiv (E := E) A q).toAddEquiv
  apply monomialLinearEquiv (M := ClassMonoid E) (X := P) (Y := W) f
  intro m x
  obtain ⟨T, hm⟩ := Quotient.mk_surjective m.toAdd
  obtain rfl : m = Multiplicative.ofAdd (isoClass T) := hm.symm
  let m := Multiplicative.ofAdd (isoClass T)
  change coreFirstEquiv A q (e.hom (MonoidAlgebra.of ℤ (ClassMonoid E) m • x)) =
    MonoidAlgebra.of ℤ (ClassMonoid E) m • (show coreRingModule (E := E) A q from coreFirstEquiv A q (e.hom x))
  have h := actionModuleComparison_smul ℤ (ClassMonoid E)
    (((actionPage (ClassMonoid E) 1 le_rfl).obj (corePageAction A)).X (0,q)) m x
  rw [show e.hom (MonoidAlgebra.of ℤ (ClassMonoid E) m • x) =
      (((coreTranslationOnSequence A T).hom 1).f (0,q)) (e.hom x) from h,
    coreRingModule_monomial]
  exact coreTranslation_first A q T (e.hom x)

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07 SpectralSequenceLocalization
open CategoryTheory.Preadditive TopologyBisimplicialSpec
open scoped MonoidAlgebra BigOperators

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

private abbrev classLocalization (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E] :=
  Localization (classDenominators E)

private abbrev localizeClasses (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E] :=
  localize (classDenominators E)

private abbrev coreLocalModule (A : CoefficientCategory.{u}) (q : ℕ) :=
  (localizeClasses E).obj (coreRingModule (E := E) A q)

private abbrev ringFractionPage (A : CoefficientCategory.{u}) :=
  ((ringSequences E).obj (fractionPageAction A)).page 1

private abbrev localFractionPage (A : CoefficientCategory.{u}) :=
  ((localSequence E).obj (fractionPageAction A)).page 1

private abbrev transportMultiplier (T : E) {n : ℕ} (i : Fin (n+2)) :
    ClassRing E := if i = 0 then (objectDenominator T).val else 1

private abbrev scalarMap {R : Type*} [CommRing R] (M : ModuleCat.{u} R) (a : R) : M ⟶ M :=
  ModuleCat.ofHom (a • (LinearMap.id : M →ₗ[R] M))

private theorem monomial_transport_apply (A : CoefficientCategory.{u}) (q : ℕ) (T : E)
    {n : ℕ} (i : Fin (n+2)) (x : coreRingModule (E := E) A q) :
    transportMultiplier T (n := n) i • x =
      (if i = 0 then (classifyingHomology A q).map (addCore T).toCatHom x
       else (show CoreHomology (E := E) A q from x)) := by
  by_cases h : i = 0
  · simp only [transportMultiplier, ite_eq_left h]
    exact coreRingModule_monomial A q (Multiplicative.ofAdd (isoClass T)) x
  · simp only [transportMultiplier, ite_eq_right h, one_smul]

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 700000 in
private theorem fractionRingFirstEquiv_d (A : CoefficientCategory.{u}) (p q : ℕ)
    (s : BaseStrings E (p+1)) (f : Slots.Rep (s.obj 0) (s.obj 1))
    (hf : Slots.arrow f = s.map (homOfLE (show (0 : Fin (p+2)) ≤ 1 from Fin.zero_le _)))
    (x : coreRingModule (E := E) A q) :
    fractionRingFirstEquiv A p q
      ((ringFractionPage (E := E) A).d (p+1,q) (p,q)
        ((fractionRingFirstEquiv A (p+1) q).symm (Finsupp.single s x))) =
    ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
      (Finsupp.single ((nerve (Addition E)).δ i s)
        (transportMultiplier f.summand (n := p) i • x) :
        BaseStrings E p →₀ coreRingModule (E := E) A q) := by
  let I := fractionPageAction (E := E) A
  let e := integralPageIso E I 1 le_rfl (p,q)
  let e' := integralPageIso E I 1 le_rfl (p+1,q)
  let w : BaseStrings E (p+1) →₀ coreRingModule (E := E) A q := Finsupp.single s x
  let y := (fractionRingFirstEquiv (E := E) A (p+1) q).symm w
  let d := (ringFractionPage (E := E) A).d (p+1,q) (p,q)
  let g := ((fractionSequence (E := E) A).sequence.page 1).d (p+1,q) (p,q)
  have he : e.hom (d y) = g (e'.hom y) :=
    integralPageIso_d I 1 le_rfl (p+1,q) (p,q) y
  have hy : firstPageEquiv A (p+1) q (e'.hom y) = w :=
    (fractionRingFirstEquiv (E := E) A (p+1) q).apply_symm_apply w
  have he' := (firstPageEquiv (E := E) A (p+1) q).eq_symm_apply.mpr hy
  change firstPageEquiv A p q (e.hom (d y)) = _
  refine (congrArg (firstPageEquiv (E := E) A p q) (he.trans (congrArg g he'))).trans ?_
  refine (firstPageEquiv_d A p q s f hf x).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg (fun v : CoreHomology (E := E) A q =>
    (-1 : ℤ)^i.val • Finsupp.single ((nerve (Addition E)).δ i s) v)
    (monomial_transport_apply A q f.summand i x).symm

private def ringSummand (A : CoefficientCategory.{u}) {p : ℕ} (q : ℕ) (s : BaseStrings E p) :
    coreRingModule (E := E) A q ⟶ (ringFractionPage (E := E) A).X (p,q) := by
  let M := coreRingModule (E := E) A q
  let W := ModuleCat.of (ClassRing E) (BaseStrings E p →₀ M)
  let P := (ringFractionPage (E := E) A).X (p,q)
  let e : W ≅ P := (fractionRingFirstEquiv (E := E) A p q).symm.toModuleIso
  let j : M ⟶ W :=
    ModuleCat.ofHom (X := M) (Y := BaseStrings E p →₀ M)
      (Finsupp.lsingle (R := ClassRing E) (M := M) s)
  exact j ≫ e.hom

private theorem ringSummand_apply (A : CoefficientCategory.{u}) {p : ℕ} (q : ℕ)
    (s : BaseStrings E p) (x : coreRingModule (E := E) A q) :
    ringSummand A q s x = (fractionRingFirstEquiv A p q).symm
      (Finsupp.single s x) := rfl

set_option maxHeartbeats 650000 in
private theorem ringSummand_d (A : CoefficientCategory.{u}) (p q : ℕ) (s : BaseStrings E (p+1))
    (f : Slots.Rep (s.obj 0) (s.obj 1))
    (hf : Slots.arrow f = s.map (homOfLE (show (0 : Fin (p+2)) ≤ 1 from Fin.zero_le _))) :
    ringSummand A q s ≫ (ringFractionPage (E := E) A).d (p+1,q) (p,q) =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        (scalarMap (coreRingModule (E := E) A q) (transportMultiplier f.summand (n:=p) i) ≫
          ringSummand A q ((nerve (Addition E)).δ i s)) := by
  let e := fractionRingFirstEquiv (E := E) A p q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply e.injective
  let eval : (coreRingModule (E := E) A q ⟶ (ringFractionPage (E := E) A).X (p,q)) →+
      (BaseStrings E p →₀ coreRingModule (E := E) A q) :=
    { toFun := fun h => e (h x)
      map_zero' := by change e 0 = _; exact map_zero e
      map_add' := fun h k => by change e (h x + k x) = e (h x) + e (k x); exact map_add e _ _ }
  change e _ = eval _
  rw [_root_.map_sum eval]
  simp only [map_zsmul]
  change e ((ringFractionPage (E := E) A).d (p+1,q) (p,q) (ringSummand A q s x)) =
    ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
      e (ringSummand A q ((nerve (Addition E)).δ i s)
        (transportMultiplier f.summand (n := p) i • x))
  simp only [ringSummand_apply, e, LinearEquiv.apply_symm_apply]
  exact fractionRingFirstEquiv_d A p q s f hf x

private theorem localize_scalarMap {R : Type u} [CommRing R] (D : Submonoid R)
    (M : ModuleCat.{u} R) (a : R) :
    (localize D).map (scalarMap M a) = scalarMap ((localize D).obj M) (algebraMap R (Localization D) a) := by
  let f := M.localizedModuleMkLinearMap D
  apply ModuleCat.hom_ext
  change (ModuleCat.localizedModuleMap D (scalarMap M a)).hom =
    (scalarMap (M.localizedModule D) (algebraMap R (Localization D) a)).hom
  apply LinearMap.restrictScalars_injective R
  apply IsLocalizedModule.linearMap_ext D f f
  apply LinearMap.ext
  intro x
  change IsLocalizedModule.map D f f (scalarMap M a).hom (f x) =
    (algebraMap R (Localization D) a) • f x
  rw [IsLocalizedModule.map_apply]
  change f (a • x) = (algebraMap R (Localization D) a) • f x
  exact (f.map_smul a x).trans (IsScalarTower.algebraMap_smul (R := R) _ _ _).symm

private abbrev localSummand (A : CoefficientCategory.{u}) {p : ℕ} (q : ℕ) (s : BaseStrings E p) :
    coreLocalModule (E := E) A q ⟶ (localFractionPage (E := E) A).X (p,q) :=
  (localizeClasses E).map (ringSummand A q s)

private theorem localSummand_d (A : CoefficientCategory.{u}) (p q : ℕ) (s : BaseStrings E (p+1))
    (f : Slots.Rep (s.obj 0) (s.obj 1))
    (hf : Slots.arrow f = s.map (homOfLE (show (0 : Fin (p+2)) ≤ 1 from Fin.zero_le _))) :
    localSummand A q s ≫ (localFractionPage (E := E) A).d (p+1,q) (p,q) =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        (scalarMap (coreLocalModule (E := E) A q)
          (algebraMap (ClassRing E) (classLocalization E) (transportMultiplier f.summand (n:=p) i)) ≫
          localSummand A q ((nerve (Addition E)).δ i s)) := by
  let L := localizeClasses E
  change L.map (ringSummand A q s) ≫ L.map ((ringFractionPage (E := E) A).d (p+1,q) (p,q)) = _
  rw [← L.map_comp, ringSummand_d A p q s f hf]
  simp only [L.map_sum, L.map_zsmul, L.map_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show L.map (scalarMap (coreRingModule (E := E) A q) (transportMultiplier f.summand (n:=p) i)) =
    scalarMap (coreLocalModule (E := E) A q)
      (algebraMap (ClassRing E) (classLocalization E) (transportMultiplier f.summand (n:=p) i))
    from localize_scalarMap _ _ _]

private def localSummandsIso (A : CoefficientCategory.{u}) (p q : ℕ) :
    (∐ fun _ : BaseStrings E p => coreLocalModule (E := E) A q) ≅
      (localFractionPage (E := E) A).X (p,q) := by
  let M := coreRingModule (E := E) A q
  let hc := localizedDirectSum (classDenominators E) (BaseStrings E p) (fun _ => M)
  exact hc.choose ≪≫ (localizeClasses E).mapIso
    ((colimit.isColimit _).coconePointUniqueUpToIso
      (ModuleCat.finsuppCoconeIsColimit (ClassRing E) M (BaseStrings E p)) ≪≫
      (fractionRingFirstEquiv A p q).symm.toModuleIso)

private theorem localSummandsIso_ι (A : CoefficientCategory.{u}) (p q : ℕ) (s : BaseStrings E p) :
    Sigma.ι (fun _ : BaseStrings E p => coreLocalModule (E := E) A q) s ≫
      (localSummandsIso (E := E) A p q).hom = localSummand A q s := by
  let M := coreRingModule (E := E) A q
  let L := localizeClasses E
  let hc := localizedDirectSum (classDenominators E) (BaseStrings E p) (fun _ => M)
  let h₁ := (colimit.isColimit (Discrete.functor (fun _ : BaseStrings E p => M)))
  let h₂ := ModuleCat.finsuppCoconeIsColimit (ClassRing E) M (BaseStrings E p)
  let e := h₁.coconePointUniqueUpToIso h₂
  let g := (fractionRingFirstEquiv (E := E) A p q).symm.toModuleIso.hom
  change Sigma.ι _ s ≫ hc.choose.hom ≫ L.map (e.hom ≫ g) = _
  rw [← Category.assoc, hc.choose_spec, ← L.map_comp, ← Category.assoc]
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom h₁ h₂ ⟨s⟩
  change Sigma.ι _ s ≫ e.hom = ModuleCat.ofHom (Finsupp.lsingle (R := ClassRing E) (M := M) s) at h
  rw [h]
  rfl

private def denominatorUnit (L : E) : (classLocalization E)ˣ :=
  (IsLocalization.map_units (classLocalization E) (objectDenominator L)).unit

private theorem denominatorUnit_val (L : E) :
    (denominatorUnit L : classLocalization E) =
      algebraMap (ClassRing E) (classLocalization E) (objectDenominator L).val :=
  IsUnit.unit_spec _

private theorem denominatorUnit_target {L L' : Addition E} (f : Slots.Rep L L') :
    denominatorUnit (L'.obj ()) = denominatorUnit f.summand * denominatorUnit (L.obj ()) := by
  apply Units.ext
  rw [Units.val_mul, denominatorUnit_val, denominatorUnit_val, denominatorUnit_val,
    ← map_mul]
  exact congrArg (fun s : classDenominators E =>
    algebraMap (ClassRing E) (classLocalization E) s.val) (objectDenominator_target f)

private abbrev scaleAt (A : CoefficientCategory.{u}) (q : ℕ) (L : E) :
    coreLocalModule (E := E) A q ≅ coreLocalModule (E := E) A q :=
  (LinearEquiv.smulOfUnit (M := coreLocalModule (E := E) A q) (denominatorUnit L)⁻¹).toModuleIso

private theorem scaleAt_face (A : CoefficientCategory.{u}) (p q : ℕ) (s : BaseStrings E (p+1))
    (f : Slots.Rep (s.obj 0) (s.obj 1)) (i : Fin (p+2)) :
    scalarMap (coreLocalModule (E := E) A q)
      (algebraMap (ClassRing E) (classLocalization E) (transportMultiplier f.summand (n:=p) i)) ≫
      (scaleAt A q ((((nerve (Addition E)).δ i s).obj 0).obj ())).hom =
    (scaleAt A q ((s.obj 0).obj ())).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let L := (s.obj 0).obj ()
  let L' := (((nerve (Addition E)).δ i s).obj 0).obj ()
  let r := algebraMap (ClassRing E) (classLocalization E) (transportMultiplier f.summand (n:=p) i)
  change (↑((denominatorUnit L')⁻¹) : classLocalization E) • (r • x) =
    (↑((denominatorUnit L)⁻¹) : classLocalization E) • x
  by_cases hi : i = 0
  · have hL : L' = (s.obj 1).obj () := by subst i; rfl
    rw [hL, denominatorUnit_target f, ← mul_smul]
    have hr : r = (denominatorUnit f.summand : classLocalization E) := by
      dsimp only [r, transportMultiplier]
      rw [ite_eq_left hi, denominatorUnit_val]
    rw [hr, ← Units.val_mul]
    have e : (denominatorUnit f.summand * denominatorUnit L)⁻¹ * denominatorUnit f.summand =
        (denominatorUnit L)⁻¹ := by group
    rw [e]
  · have hL : L' = L := by
      change (s.obj ((SimplexCategory.δ i).toOrderHom 0)).obj () = (s.obj 0).obj ()
      congr 2
      exact Fin.succAbove_ne_zero_zero hi
    have hr : r = 1 := by simp [r, transportMultiplier, hi]
    rw [hL, hr, one_smul]

private def localRescale (A : CoefficientCategory.{u}) (p q : ℕ) :
    (localFractionPage (E := E) A).X (p,q) ≅
      (nerveRow (C := Addition E) (coreLocalModule (E := E) A q)).X p :=
  (localSummandsIso A p q).symm ≪≫
    Sigma.mapIso (fun s : BaseStrings E p => scaleAt A q ((s.obj 0).obj ()))

private theorem localSummand_rescale (A : CoefficientCategory.{u}) (p q : ℕ) (s : BaseStrings E p) :
    localSummand A q s ≫ (localRescale A p q).hom =
      (scaleAt A q ((s.obj 0).obj ())).hom ≫
        Sigma.ι (fun _ : BaseStrings E p => coreLocalModule (E := E) A q) s := by
  unfold localRescale
  rw [← localSummandsIso_ι A p q s, Category.assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc, Sigma.ι_mapIso_hom]
  rfl

private theorem nerveRow_inclusion_d {C : Type u} [SmallCategory C]
    {R : Type*} [Ring R] (M : ModuleCat.{u} R) (p : ℕ) (s : ComposableArrows C (p+1)) :
    Sigma.ι (fun _ : ComposableArrows C (p+1) => M) s ≫ (nerveRow (C := C) M).d (p+1) p =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        Sigma.ι (fun _ : ComposableArrows C p => M) ((nerve C).δ i s) := by
  rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d]
  simp only [AlgebraicTopology.AlternatingFaceMapComplex.objD, comp_sum, comp_zsmul]
  refine Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ)^i.val • ·) ?_
  change Sigma.ι _ s ≫
    Sigma.map' (g := fun _ : ComposableArrows C (p+1) => M)
      (f := fun _ : ComposableArrows C p => M)
      (fun x : ComposableArrows C (p+1) => (nerve C).δ i x) (fun _ => 𝟙 M) = _
  rw [Sigma.ι_comp_map', Category.id_comp]

private theorem localRescale_d (A : CoefficientCategory.{u}) (p q : ℕ) :
    (localFractionPage (E := E) A).d (p+1,q) (p,q) ≫ (localRescale A p q).hom =
      (localRescale A (p+1) q).hom ≫
        (nerveRow (C := Addition E) (coreLocalModule (E := E) A q)).d (p+1) p := by
  apply (cancel_epi (localSummandsIso (E := E) A (p+1) q).hom).mp
  apply Sigma.hom_ext
  intro s
  let e := s.map (homOfLE (show (0 : Fin (p+2)) ≤ 1 from Fin.zero_le _))
  obtain ⟨f, hf⟩ := Quotient.mk_surjective e
  change Slots.arrow f = e at hf
  have hι := localSummandsIso_ι A (p+1) q s
  simp only [← Category.assoc, hι]
  rw [localSummand_d A p q s f hf, localSummand_rescale, Category.assoc, nerveRow_inclusion_d]
  simp only [sum_comp, zsmul_comp, comp_sum, comp_zsmul, Category.assoc,
    localSummand_rescale, ← Category.assoc (scalarMap _ _), scaleAt_face]

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07 SpectralSequenceLocalization
open Specs.KTheoryFoundations.Topology.FilteredColumns (FilteredComplex Preserves GradedHomology)
open SimplicialHomologySpec
open scoped MonoidAlgebra

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

private theorem filteredHomology_monotone (C : FilteredComplex.{0,u} ℤ) (n : ℕ) :
    Monotone (fun p => _root_.Specs.KTheoryFoundations.Topology.FilteredColumns.homologyFiltration C.F p n) :=
  fun _ _ hp => Submodule.map_mono (Submodule.comap_mono (C.valid.mono n hp))

private theorem filteredHomology_preserved {C D : FilteredComplex.{0,u} ℤ} {f : C.C ⟶ D.C}
    (h : Preserves C.F D.F f) (p : ℤ) (n : ℕ) (x : C.C.homology n)
    (hx : x ∈ _root_.Specs.KTheoryFoundations.Topology.FilteredColumns.homologyFiltration C.F p n) :
    HomologicalComplex.homologyMap f n x ∈
      _root_.Specs.KTheoryFoundations.Topology.FilteredColumns.homologyFiltration D.F p n := by
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hx
  refine ⟨HomologicalComplex.cyclesMap f n z, ?_, ?_⟩
  · have he := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f n) z
    change D.C.iCycles n (HomologicalComplex.cyclesMap f n z) = f.f n (C.C.iCycles n z) at he
    change D.C.iCycles n (HomologicalComplex.cyclesMap f n z) ∈ D.F p n
    rw [he]
    exact h p n hz
  · exact ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f n).symm z

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

private structure FilteredClassAction (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E] where
  complex : FilteredComplex.{0,u} ℤ
  action : ClassMonoid E →* End (filteredChains.realize complex).sequence
  translation (T : E) : complex.C ⟶ complex.C
  preserves (T : E) : Preserves complex.F complex.F (translation T)
  actual (T : E) : (action (Multiplicative.ofAdd (isoClass T))).asHom =
    filteredChains.map (A := complex) (B := complex) (translation T) (preserves T)

private abbrev FilteredClassAction.sequence (S : FilteredClassAction E) :
    Action FirstQuadrantSequence.{u} (ClassMonoid E) :=
  ⟨(filteredChains.realize S.complex).sequence, S.action⟩

private def fractionFilteredAction (A : CoefficientCategory.{u}) : FilteredClassAction E where
  complex := filteredTotal (FractionBicomplex E A)
  action := numeratorActionHom A
  translation := numeratorOnTotal A
  preserves T := columns.totalPreserves (numeratorOnDouble A T)
  actual _ := rfl

private def coreFilteredAction (A : CoefficientCategory.{u}) : FilteredClassAction E where
  complex := filteredTotal (coreBicomplex E A)
  action := coreActionOnSequence A
  translation T := HomologicalComplex₂.total.map (coreTranslationOnDouble A T) (ComplexShape.down ℕ)
  preserves T := columns.totalPreserves (coreTranslationOnDouble A T)
  actual _ := rfl

private structure ClassActionOnHomology (S : FilteredClassAction E) (n : ℕ) where
  rep : ClassMonoid E →* Module.End ℤ (S.complex.C.homology n)
  actual (T : E) : rep (Multiplicative.ofAdd (isoClass T)) =
    (HomologicalComplex.homologyMap (S.translation T) n).hom

private abbrev ClassActionOnHomology.module {S : FilteredClassAction E} {n : ℕ}
    (P : ClassActionOnHomology S n) : ModuleCat.{u} (ClassRing E) :=
  letI := representationModule _ P.rep
  ModuleCat.of _ (S.complex.C.homology n)

private theorem ClassActionOnHomology.monomial {S : FilteredClassAction E} {n : ℕ}
    (P : ClassActionOnHomology S n) (T : E) (x : P.module) :
    (objectDenominator T).val • x = HomologicalComplex.homologyMap (S.translation T) n x := by
  change (MonoidAlgebra.lift ℤ _ _ P.rep) (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (isoClass T))) x = _
  rw [MonoidAlgebra.lift_of, P.actual]

private abbrev ClassActionOnHomology.additiveLevel {S : FilteredClassAction E} {n : ℕ}
    (_ : ClassActionOnHomology S n) (p : ℤ) : Submodule ℤ (S.complex.C.homology n) :=
  _root_.Specs.KTheoryFoundations.Topology.FilteredColumns.homologyFiltration S.complex.F p n

private def ClassActionOnHomology.level {S : FilteredClassAction E} {n : ℕ}
    (P : ClassActionOnHomology S n) (p : ℤ) : Submodule (ClassRing E) P.module where
  carrier := P.additiveLevel p
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' r x hx := by
    induction r using MonoidAlgebra.induction_on with
    | of m =>
      obtain ⟨T, hm⟩ := Quotient.mk_surjective m.toAdd
      obtain rfl : m = Multiplicative.ofAdd (isoClass T) := hm.symm
      change (objectDenominator T).val • x ∈ P.additiveLevel p
      rw [P.monomial]
      exact filteredHomology_preserved (S.preserves T) p n x hx
    | add r r' hr hr' =>
      change (r + r') • x ∈ P.additiveLevel p
      rw [add_smul]
      exact (P.additiveLevel p).add_mem hr hr'
    | smul c r hr =>
      change (c • r) • x ∈ P.additiveLevel p
      rw [Algebra.smul_def, mul_smul, algebraMap_int_eq, Int.coe_castRingHom, Int.cast_smul_eq_zsmul]
      have hs : c • (r • x) ∈ (P.additiveLevel p).toAddSubgroup :=
        (P.additiveLevel p).toAddSubgroup.zsmul_mem hr c
      exact hs

private theorem ClassActionOnHomology.level_bot {S : FilteredClassAction E} {n : ℕ}
    (P : ClassActionOnHomology S n) : P.level (-1) = ⊥ := by
  apply Submodule.ext
  intro x
  have hb := (filteredChains.realize S.complex).bounded n |>.1
  change x ∈ P.additiveLevel (-1) ↔ x = 0
  change x ∈ P.additiveLevel (-1) ↔ x ∈ (⊥ : Submodule ℤ _)
  exact Iff.of_eq (congrArg (fun t : Submodule ℤ _ => x ∈ t) hb)

private theorem ClassActionOnHomology.level_top {S : FilteredClassAction E} {n : ℕ}
    (P : ClassActionOnHomology S n) : P.level n = ⊤ := by
  apply Submodule.ext
  intro x
  have hb := (filteredChains.realize S.complex).bounded n |>.2
  change x ∈ P.additiveLevel n ↔ x ∈ (⊤ : Submodule ℤ _)
  exact Iff.of_eq (congrArg (fun t : Submodule ℤ _ => x ∈ t) hb)

private theorem ClassActionOnHomology.level_mono {S : FilteredClassAction E} {n : ℕ}
    (P : ClassActionOnHomology S n) : Monotone P.level :=
  fun _ _ h => filteredHomology_monotone S.complex n h

private def ClassActionOnHomology.filtration {S : FilteredClassAction E} {n : ℕ}
    (P : ClassActionOnHomology S n) : FiniteFiltration P.module n where
  level p := P.level ((p : ℤ) - 1)
  mono _ _ hp := P.level_mono (by omega)
  bottom := by exact P.level_bot
  top := by
    have hn : ((n + 1 : ℕ) : ℤ) - 1 = n := by omega
    exact (congrArg P.level hn).trans P.level_top

private def actionConjugatedToHomology {S : FilteredClassAction E} {n : ℕ} {H : CoefficientCategory.{u}}
    (iso : S.complex.C.homology n ≅ H) (ρ : ClassMonoid E →* Module.End ℤ H)
    (h : ∀ T, HomologicalComplex.homologyMap (S.translation T) n ≫ iso.hom =
      iso.hom ≫ ModuleCat.ofHom (ρ (Multiplicative.ofAdd (isoClass T)))) :
    ClassActionOnHomology S n where
  rep := iso.toLinearEquiv.symm.conjRingEquiv.toMonoidHom.comp ρ
  actual T := by
    apply LinearMap.ext
    intro x
    apply iso.toLinearEquiv.injective
    have hx := ConcreteCategory.congr_hom (h T) x
    change iso.toLinearEquiv (HomologicalComplex.homologyMap (S.translation T) n x) =
      ρ (Multiplicative.ofAdd (isoClass T)) (iso.toLinearEquiv x) at hx
    change iso.toLinearEquiv (iso.toLinearEquiv.symm
        (ρ (Multiplicative.ofAdd (isoClass T)) (iso.toLinearEquiv x))) =
      iso.toLinearEquiv (HomologicalComplex.homologyMap (S.translation T) n x)
    rw [LinearEquiv.apply_symm_apply, hx]

private abbrev fractionAbutmentData (A : CoefficientCategory.{u}) (n : ℕ) :=
  (actualAbutment (E := E) A n).choose

private def fractionHomologyRepresentation (A : CoefficientCategory.{u}) (n : ℕ) :
    ClassActionOnHomology (fractionFilteredAction (E := E) A) n :=
  actionConjugatedToHomology (fractionAbutmentData (E := E) A n).abutment
    (fractionHomologyAction A n) (fractionAbutmentData A n).equivariant

open TopologyModelSpec SimplicialHomologySpec in
private def coreAbutmentIso (A : CoefficientCategory.{u}) (n : ℕ) :
    (totalComplex (coreBicomplex E A)).homology n ≅ CoreHomology (E := E) A n := by
  letI : IsIso ((realizationOnH A n).app (nerve (Core E))) := realizedComparison_isIso A n _
  exact (HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n).mapIso
    (constantBaseTotalIso A (nerve (Core E))) ≪≫ asIso ((realizationOnH A n).app (nerve (Core E)))

private theorem map_comparison_natural {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {X Y : C} {W : D}
    (f : X ⟶ X) (j : X ⟶ Y) (g : Y ⟶ Y) (i : F.obj Y ⟶ W) (t : W ⟶ W)
    (h : f ≫ j = j ≫ g) (k : F.map g ≫ i = i ≫ t) :
    F.map f ≫ (F.map j ≫ i) = (F.map j ≫ i) ≫ t := by
  simp only [← Category.assoc, ← F.map_comp]
  rw [h, F.map_comp, Category.assoc, k, ← Category.assoc]

set_option maxHeartbeats 650000 in
private theorem coreAbutmentIso_natural (A : CoefficientCategory.{u}) (n : ℕ) (T : E) :
    HomologicalComplex.homologyMap ((coreFilteredAction (E := E) A).translation T) n ≫
      (coreAbutmentIso (E := E) A n).hom =
    (coreAbutmentIso (E := E) A n).hom ≫ (classifyingHomology A n).map (addCore T).toCatHom := by
  let X := nerve (Core E)
  let t := nerveMap (addCore T)
  let U := realizationOnH A n
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n
  let B : CoefficientComplex.{u} := totalComplex (coreBicomplex E A)
  let C : CoefficientComplex.{u} := ((normalizedChains ℤ).obj A).obj X
  let a : B ⟶ B := (coreFilteredAction (E := E) A).translation T
  let j : B ⟶ C := (constantBaseTotalIso A X).hom
  let g : C ⟶ C := ((normalizedChains ℤ).obj A).map t
  let b := (classifyingHomology A n).map (addCore T).toCatHom
  have h : a ≫ j = j ≫ g := constantBaseTotal_natural A A X X (coreTranslationOnRows A T)
  have k : F.map g ≫ U.app X = U.app X ≫ b := U.naturality t
  exact map_comparison_natural F a j g (U.app X) b h k

private def coreHomologyRepresentation (A : CoefficientCategory.{u}) (n : ℕ) :
    ClassActionOnHomology (coreFilteredAction (E := E) A) n :=
  actionConjugatedToHomology (coreAbutmentIso (E := E) A n) (coreHomologyAction A n)
    (coreAbutmentIso_natural A n)

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07 SpectralSequenceLocalization
open scoped MonoidAlgebra

private theorem firstShape_rel (p q p' q' : ℕ) :
    (homologicalShape 1).Rel (p,q) (p',q') ↔ p' + 1 = p ∧ q = q' := by
  rw [ComplexShape.spectralSequenceNat_rel_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by omega, by omega⟩

private abbrev horizontalRowEmbedding (q : ℕ) :
    (ComplexShape.down ℕ).Embedding (homologicalShape 1) :=
  ComplexShape.Embedding.mk' _ _ (fun p => (p,q)) (fun _ _ h => congrArg Prod.fst h)
    (fun p p' => by
      change p' + 1 = p ↔ (homologicalShape 1).Rel (p,q) (p',q)
      rw [firstShape_rel]
      exact ⟨fun h => ⟨h, rfl⟩, And.left⟩)

private theorem row_prev (p q : ℕ) :
    (homologicalShape 1).prev (p,q) = (p + 1,q) :=
  (homologicalShape 1).prev_eq' ((firstShape_rel _ _ _ _).mpr ⟨rfl, rfl⟩)

private theorem row_next (p q : ℕ) :
    (homologicalShape 1).next (p,q) = (p - 1,q) := by
  cases p with
  | zero =>
    apply (homologicalShape 1).next_eq_self' (0,q)
    rintro ⟨k,l⟩ h
    have he := ((firstShape_rel _ _ _ _).mp h).1
    omega
  | succ p =>
    exact (homologicalShape 1).next_eq' ((firstShape_rel _ _ _ _).mpr ⟨rfl, rfl⟩)

private theorem chain_next (p : ℕ) : (ComplexShape.down ℕ).next p = p - 1 := by
  cases p with
  | zero =>
    apply (ComplexShape.down ℕ).next_eq_self' 0
    intro k h
    change k + 1 = 0 at h
    omega
  | succ p => exact (ComplexShape.down ℕ).next_eq' (show p + 1 = p + 1 from rfl)

section Rows

variable {R : Type*} [Ring R]

private abbrev spectralRow (K : HomologicalComplex (ModuleCat.{u} R) (homologicalShape 1)) (q : ℕ) :=
  K.restriction (horizontalRowEmbedding q)

private abbrev spectralRowHomologyIso
    (K : HomologicalComplex (ModuleCat.{u} R) (homologicalShape 1)) (p q : ℕ) :
    (spectralRow K q).homology p ≅ K.homology (p,q) :=
  K.restrictionHomologyIso (horizontalRowEmbedding q) (p+1) p (p-1)
    ((ComplexShape.down ℕ).prev_eq' (show p+1 = p+1 from rfl)) (chain_next p)
    rfl rfl rfl (row_prev p q) (row_next p q)

private theorem spectralRowHomologyIso_natural
    {K L : HomologicalComplex (ModuleCat.{u} R) (homologicalShape 1)} (f : K ⟶ L) (p q : ℕ) :
    HomologicalComplex.homologyMap (HomologicalComplex.restrictionMap f (horizontalRowEmbedding q)) p ≫
        (spectralRowHomologyIso L p q).hom =
      (spectralRowHomologyIso K p q).hom ≫ HomologicalComplex.homologyMap f (p,q) := by
  let e := horizontalRowEmbedding q
  let g := HomologicalComplex.restrictionMap f e
  let a := (p,q)
  let c (X : HomologicalComplex (ModuleCat.{u} R) (homologicalShape 1)) :=
    X.restrictionCyclesIso e p (p-1) (chain_next p) (show e.f p = a from rfl)
      (show e.f (p-1) = (p-1,q) from rfl) (row_next p q)
  have hi (X : HomologicalComplex (ModuleCat.{u} R) (homologicalShape 1)) :
      (c X).hom ≫ X.iCycles a = (X.restriction e).iCycles p :=
    (HomologicalComplex.restrictionCyclesIso_hom_iCycles X e p (p-1) (chain_next p)
      rfl rfl (row_next p q)).trans (Category.comp_id _)
  have hc : HomologicalComplex.cyclesMap g p ≫ (c L).hom =
      (c K).hom ≫ HomologicalComplex.cyclesMap f a := by
    apply (cancel_mono (L.iCycles a)).mp
    rw [Category.assoc, hi L, HomologicalComplex.cyclesMap_i, Category.assoc,
      HomologicalComplex.cyclesMap_i, ← Category.assoc, hi K]
    rfl
  have hπ (X : HomologicalComplex (ModuleCat.{u} R) (homologicalShape 1)) :
      (X.restriction e).homologyπ p ≫ (spectralRowHomologyIso X p q).hom =
        (c X).hom ≫ X.homologyπ a :=
    X.homologyπ_restrictionHomologyIso_hom e (p+1) p (p-1)
      ((ComplexShape.down ℕ).prev_eq' (show p+1 = p+1 from rfl)) (chain_next p)
      rfl rfl rfl (row_prev p q) (row_next p q)
  change HomologicalComplex.homologyMap g p ≫ (spectralRowHomologyIso L p q).hom =
    (spectralRowHomologyIso K p q).hom ≫ HomologicalComplex.homologyMap f a
  apply (cancel_epi ((K.restriction e).homologyπ p)).mp
  rw [← Category.assoc, HomologicalComplex.homologyπ_naturality, Category.assoc, hπ L,
    ← Category.assoc (HomologicalComplex.cyclesMap g p), hc, Category.assoc,
    ← HomologicalComplex.homologyπ_naturality f a, ← Category.assoc, ← hπ K, Category.assoc]

end Rows

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

private abbrev ringCorePage (A : CoefficientCategory.{u}) :=
  ((ringSequences E).obj (corePageAction A)).page 1

private abbrev localCorePage (A : CoefficientCategory.{u}) :=
  ((localSequence E).obj (corePageAction A)).page 1

private abbrev ringEdge (A : CoefficientCategory.{u}) := (ringSequences E).map (equivariantEdge A)

private abbrev localEdge (A : CoefficientCategory.{u}) := (localSequence E).map (equivariantEdge A)

private theorem ringCorePage_isZero (A : CoefficientCategory.{u}) (p q : ℕ) (hp : 0 < p) :
    IsZero ((ringCorePage (E := E) A).X (p,q)) := by
  let F := restrictMonoidAlgebra ℤ (ClassMonoid E)
  let X := (ringCorePage (E := E) A).X (p,q)
  have z : IsZero (F.obj X) :=
    (coreFirst_isZero (E := E) A p q hp).of_iso (integralPageIso E (corePageAction A) 1 le_rfl (p,q))
  apply (IsZero.iff_id_eq_zero X).2
  apply F.map_injective
  rw [F.map_id, F.map_zero]
  exact (IsZero.iff_id_eq_zero _).1 z

private theorem localCorePage_isZero (A : CoefficientCategory.{u}) (p q : ℕ) (hp : 0 < p) :
    IsZero ((localCorePage (E := E) A).X (p,q)) :=
  (localizeClasses E).map_isZero (ringCorePage_isZero A p q hp)

private def localFractionRowIso (A : CoefficientCategory.{u}) (q : ℕ) :
    spectralRow (localFractionPage (E := E) A) q ≅
      nerveRow (C := Addition E) (coreLocalModule (E := E) A q) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun p => localRescale A p q) ?_
  intro p p' h
  change p' + 1 = p at h
  subst p
  exact (localRescale_d A p' q).symm

private abbrev singleToCoreRow (A : CoefficientCategory.{u}) (q : ℕ) :
    (ChainComplex.single₀ _).obj (coreLocalModule (E := E) A q) ⟶
      spectralRow (localCorePage (E := E) A) q :=
  (ChainComplex.fromSingle₀Equiv _ _).symm
    ((localizeClasses E).map (coreRingFirstEquiv (E := E) A q).symm.toModuleIso.hom)

private theorem singleToCoreRow_isIso (A : CoefficientCategory.{u}) (q : ℕ) :
    IsIso (singleToCoreRow (E := E) A q) := by
  letI : ∀ p, IsIso ((singleToCoreRow (E := E) A q).f p) := by
    intro p
    cases p with
    | zero =>
      rw [ChainComplex.fromSingle₀Equiv_symm_apply_f_zero]
      infer_instance
    | succ p =>
      let K := coreLocalModule (E := E) A q
      exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 K (p+1)
        (Nat.succ_ne_zero p)).isIso (localCorePage_isZero A (p+1) q (Nat.zero_lt_succ p)) _
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem ringEdge_first_zero (A : CoefficientCategory.{u}) (q : ℕ) :
    (coreRingFirstEquiv (E := E) A q).symm.toModuleIso.hom ≫ ((ringEdge A).hom 1).f (0,q) =
      ringSummand A q (zeroBaseString E 0) := by
  let V := actionModuleComparison ℤ (ClassMonoid E)
  let m := ((actionPage (ClassMonoid E) 1 le_rfl).map (equivariantEdge A)).f (0,q)
  let e := integralPageIso E (corePageAction A) 1 le_rfl (0,q)
  let e' := integralPageIso E (fractionPageAction A) 1 le_rfl (0,q)
  let j := (coreRingFirstEquiv (E := E) A q).symm.toModuleIso.hom
  let g := ((ringEdge (E := E) A).hom 1).f (0,q)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (fractionRingFirstEquiv A 0 q).injective
  have hn : e'.hom (g (j x)) = ((coreEdgeOnSequence (E := E) A).hom 1).f (0,q) (e.hom (j x)) :=
    ConcreteCategory.congr_hom (V.hom.naturality m) (j x)
  have hx : coreFirstEquiv A q (e.hom (j x)) = x :=
    (coreRingFirstEquiv (E := E) A q).apply_symm_apply x
  rw [ringSummand_apply]
  change firstPageEquiv A 0 q (e'.hom (g (j x))) =
    fractionRingFirstEquiv A 0 q ((fractionRingFirstEquiv A 0 q).symm
      (Finsupp.single (zeroBaseString E 0) x))
  rw [hn, coreEdge_first, hx, LinearEquiv.apply_symm_apply]

private theorem denominatorUnit_zero : denominatorUnit (0 : E) = 1 := by
  apply Units.ext
  rw [denominatorUnit_val]
  change algebraMap (ClassRing E) (classLocalization E)
    (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (isoClass (0 : E)))) = 1
  rw [isoClass_zero]
  exact (congrArg (algebraMap _ _) (map_one (MonoidAlgebra.of ℤ (ClassMonoid E)))).trans (map_one _)

private theorem single₀_comp {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    {K L M : ChainComplex C ℕ} {X : C}
    (i : X ⟶ K.X 0) (f : K ⟶ L) (g : L ⟶ M) (j : X ⟶ M.X 0)
    (h : (i ≫ f.f 0) ≫ g.f 0 = j) :
    (ChainComplex.fromSingle₀Equiv K X).symm i ≫ f ≫ g =
      (ChainComplex.fromSingle₀Equiv M X).symm j := by
  apply (ChainComplex.fromSingle₀Equiv M X).injective
  simp only [ChainComplex.fromSingle₀Equiv_apply, HomologicalComplex.comp_f,
    ChainComplex.fromSingle₀Equiv_symm_apply_f_zero, ← Category.assoc]
  exact h

private theorem scaleAt_zero (A : CoefficientCategory.{u}) (q : ℕ) :
    (scaleAt A q (0 : E)).hom = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (↑((denominatorUnit (0 : E))⁻¹) : classLocalization E) • x = x
  rw [denominatorUnit_zero]
  simp only [inv_one, Units.val_one, one_smul]

private abbrev localCoreZeroIso (A : CoefficientCategory.{u}) (q : ℕ) :
    coreLocalModule (E := E) A q ≅ (localCorePage (E := E) A).X (0,q) :=
  (localizeClasses E).mapIso (coreRingFirstEquiv (E := E) A q).symm.toModuleIso

private theorem localEdge_zero (A : CoefficientCategory.{u}) (q : ℕ) :
    (localCoreZeroIso (E := E) A q).hom ≫ ((localEdge (E := E) A).hom 1 le_rfl).f (0,q) =
      localSummand A q (zeroBaseString E 0) := by
  let L := localizeClasses E
  let M := coreRingModule (E := E) A q
  let N := (ringFractionPage (E := E) A).X (0,q)
  let i : M ⟶ (ringCorePage (E := E) A).X (0,q) := (coreRingFirstEquiv (E := E) A q).symm.toModuleIso.hom
  let f : (ringCorePage (E := E) A).X (0,q) ⟶ N := ((ringEdge (E := E) A).hom 1 le_rfl).f (0,q)
  let j : M ⟶ N := ringSummand A q (zeroBaseString E 0)
  have h : i ≫ f = j := ringEdge_first_zero (E := E) A q
  exact (L.map_comp i f).symm.trans (congrArg (fun k : M ⟶ N => L.map k) h)

set_option maxHeartbeats 650000 in
private theorem localEdge_initialVertex (A : CoefficientCategory.{u}) (q : ℕ) :
    singleToCoreRow (E := E) A q ≫
      HomologicalComplex.restrictionMap ((localEdge (E := E) A).hom 1) (horizontalRowEmbedding q) ≫
      (localFractionRowIso (E := E) A q).hom =
    initialVertexMap (o := single (0 : E)) (coreLocalModule (E := E) A q) := by
  let M := coreLocalModule (E := E) A q
  let K := spectralRow (localCorePage (E := E) A) q
  let L := spectralRow (localFractionPage (E := E) A) q
  let N := nerveRow (C := Addition E) M
  let i : M ⟶ K.X 0 := (localCoreZeroIso (E := E) A q).hom
  let f : K ⟶ L := HomologicalComplex.restrictionMap
    ((localEdge (E := E) A).hom 1 le_rfl) (horizontalRowEmbedding q)
  let e : L ⟶ N := (localFractionRowIso (E := E) A q).hom
  let j : M ⟶ N.X 0 := Sigma.ι (fun _ : BaseStrings E 0 => M) (zeroBaseString E 0)
  have hf : i ≫ f.f 0 = localSummand A q (zeroBaseString E 0) := localEdge_zero (E := E) A q
  have hs : localSummand A q (zeroBaseString E 0) ≫ e.f 0 = (scaleAt A q (0 : E)).hom ≫ j :=
    localSummand_rescale (E := E) A 0 q (zeroBaseString E 0)
  have hj : (scaleAt A q (0 : E)).hom ≫ j = j :=
    (congrArg (· ≫ j) (scaleAt_zero (E := E) A q)).trans (Category.id_comp j)
  have h : (i ≫ f.f 0) ≫ e.f 0 = j :=
    (congrArg (· ≫ e.f 0) hf).trans (hs.trans hj)
  exact single₀_comp i f e j h

private theorem localRowHomology_isIso (A : CoefficientCategory.{u}) (p q : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (HomologicalComplex.restrictionMap ((localEdge (E := E) A).hom 1) (horizontalRowEmbedding q)) p) := by
  let K := coreLocalModule (E := E) A q
  let o := single (0 : E)
  obtain ⟨_, _, _, h₀, hpos⟩ :=
    initialNerveContraction K (o := o) ((Stabilization.initialZero (E := E)).some)
  let f := HomologicalComplex.restrictionMap ((localEdge (E := E) A).hom 1) (horizontalRowEmbedding q)
  let i := singleToCoreRow (E := E) A q
  let e := (localFractionRowIso (E := E) A q).hom
  letI : IsIso i := singleToCoreRow_isIso A q
  let F := HomologicalComplex.homologyFunctor (ModuleCat (classLocalization E)) (ComplexShape.down ℕ) p
  change IsIso (F.map f)
  have h : IsIso (HomologicalComplex.homologyMap (initialVertexMap (o := o) K) p) := by
    cases p with
    | zero => exact h₀
    | succ p =>
      have hz : IsZero (((ChainComplex.single₀ _).obj K).homology (p+1)) :=
        (HomologicalComplex.ExactAt.of_isZero (h := HomologicalComplex.isZero_single_obj_X
          (ComplexShape.down ℕ) 0 K (p+1) (Nat.succ_ne_zero p))).isZero_homology
      exact hz.isIso (hpos (p+1) (Nat.zero_lt_succ p)) _
  have he : F.map i ≫ F.map f ≫ F.map e = F.map (initialVertexMap (o := o) K) := by
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (localEdge_initialVertex A q)
  haveI : IsIso (F.map i ≫ F.map f ≫ F.map e) := he ▸ h
  haveI : IsIso (F.map f ≫ F.map e) := IsIso.of_isIso_comp_left (F.map i) _
  exact IsIso.of_isIso_comp_right _ (F.map e)

private theorem spectralSequence_second_iso {R : Type*} [Ring R]
    {S T : FirstQuadrant (ModuleCat.{u} R)} (f : S ⟶ T) (p q : ℕ)
    [IsIso (HomologicalComplex.homologyMap (f.hom 1 le_rfl) (p,q))] :
    IsIso ((f.hom 2 (by decide : (1 : ℤ) ≤ 2)).f (p,q)) := by
  let a := (p,q)
  let i := (S.iso 1 2 a rfl le_rfl).hom
  let j := (T.iso 1 2 a rfl le_rfl).hom
  let g := (f.hom 2 (by decide : (1 : ℤ) ≤ 2)).f a
  have h : HomologicalComplex.homologyMap (f.hom 1 le_rfl) a ≫ j = i ≫ g :=
    f.comm 1 2 a rfl le_rfl
  haveI : IsIso (i ≫ g) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_left i g

private theorem spectralRowHomology_isIso {R : Type*} [Ring R]
    {K L : HomologicalComplex (ModuleCat.{u} R) (homologicalShape 1)} (f : K ⟶ L) (p q : ℕ)
    [IsIso (HomologicalComplex.homologyMap (HomologicalComplex.restrictionMap f (horizontalRowEmbedding q)) p)] :
    IsIso (HomologicalComplex.homologyMap f (p,q)) := by
  have h := spectralRowHomologyIso_natural f p q
  haveI : IsIso ((spectralRowHomologyIso K p q).hom ≫ HomologicalComplex.homologyMap f (p,q)) :=
    h ▸ inferInstance
  exact IsIso.of_isIso_comp_left (spectralRowHomologyIso K p q).hom _

set_option maxHeartbeats 550000 in
private theorem localizedEdge_second (A : CoefficientCategory.{u}) :
    ∀ pq, IsIso ((localizeClasses E).map (((ringEdge (E := E) A).hom 2).f pq)) := by
  rintro ⟨p,q⟩
  let m := localEdge (E := E) A
  let f := m.hom 1 le_rfl
  haveI : IsIso (HomologicalComplex.homologyMap
      (HomologicalComplex.restrictionMap f (horizontalRowEmbedding q)) p) :=
    localRowHomology_isIso (E := E) A p q
  haveI : IsIso (HomologicalComplex.homologyMap f (p,q)) := spectralRowHomology_isIso f p q
  exact spectralSequence_second_iso m p q

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07 SpectralSequenceLocalization
open Specs.KTheoryFoundations.Topology.FilteredColumns (Preserves GradedHomology)
open scoped MonoidAlgebra

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

private def quotientAddEquiv {R S X Y : Type*} [Ring R] [Ring S]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module S Y]
    (P : Submodule R X) (Q : Submodule S Y) (e : X ≃+ Y)
    (he : ∀ x, x ∈ P ↔ e x ∈ Q) : (X ⧸ P) ≃+ (Y ⧸ Q) where
  toEquiv := Quotient.congr e.toEquiv (fun x y => by
    rw [Submodule.quotientRel_def, Submodule.quotientRel_def]
    change x - y ∈ P ↔ e x - e y ∈ Q
    rw [← e.map_sub]
    exact he (x - y))
  map_add' := by
    intro x y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective P y
    change Submodule.Quotient.mk (e (x + y)) = Submodule.Quotient.mk (e x + e y)
    rw [map_add]

section Gradeds

variable {S : FilteredClassAction E} {n : ℕ} (P : ClassActionOnHomology S n)

private abbrev upperLevel (p : ℕ) := levelModule (P.filtration.level (p+1))

private theorem upperLevel_mem (p : ℕ) (x : P.module) :
    x ∈ P.filtration.level (p+1) ↔ x ∈ P.additiveLevel p := by
  change x ∈ P.additiveLevel (((p+1 : ℕ) : ℤ) - 1) ↔ x ∈ P.additiveLevel p
  exact Iff.of_eq (congrArg (fun i : ℤ => x ∈ P.additiveLevel i) (by omega))

private def upperLevelEquiv (p : ℕ) : upperLevel P p ≃+ P.additiveLevel p where
  toFun x := ⟨x.val, (upperLevel_mem P p x.val).1 x.property⟩
  invFun x := ⟨x.val, (upperLevel_mem P p x.val).2 x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

private theorem mem_step_range (p : ℕ) (x : upperLevel P p) :
    x ∈ LinearMap.range (step P.filtration p).hom ↔ x.val ∈ P.additiveLevel ((p : ℤ) - 1) := by
  constructor
  · rintro ⟨y, hy⟩
    have hxy : y.val = x.val := congrArg Subtype.val hy
    exact hxy ▸ y.property
  · intro h
    exact ⟨⟨x.val, h⟩, Subtype.ext rfl⟩

private abbrev gradedDenom (p : ℕ) :
    letI : Module ℤ (P.additiveLevel p) := (P.additiveLevel p).module
    Submodule ℤ (P.additiveLevel p) :=
  letI : Module ℤ (P.additiveLevel p) := (P.additiveLevel p).module
  (P.additiveLevel ((p : ℤ) - 1)).comap (P.additiveLevel p).subtype

private abbrev gradedClass (p : ℕ) (x : P.additiveLevel p) :
    GradedHomology S.complex.F p n :=
  letI : Module ℤ (P.additiveLevel p) := (P.additiveLevel p).module
  @Submodule.Quotient.mk ℤ _ _ _ (P.additiveLevel p).module (gradedDenom P p) x

private def gradedQuotient (p : ℕ) :
    graded P.filtration p ≃+ GradedHomology S.complex.F p n :=
  letI : Module ℤ (P.additiveLevel p) := (P.additiveLevel p).module
  (ModuleCat.cokernelIsoRangeQuotient (step P.filtration p)).toLinearEquiv.toAddEquiv.trans
    (@quotientAddEquiv _ ℤ _ _ _ _ _ _ _ (P.additiveLevel p).module
      (LinearMap.range (step P.filtration p).hom) (gradedDenom P p) (upperLevelEquiv P p)
      (mem_step_range P p))

private theorem gradedQuotient_π (p : ℕ) (x : upperLevel P p) :
    gradedQuotient P p (cokernel.π (step P.filtration p) x) =
      gradedClass P p (upperLevelEquiv P p x) := by
  let i := step P.filtration p
  let e := ModuleCat.cokernelIsoRangeQuotient i
  letI : Module ℤ (P.additiveLevel p) := (P.additiveLevel p).module
  let a := @quotientAddEquiv _ ℤ _ _ _ _ _ _ _ (P.additiveLevel p).module
    (LinearMap.range i.hom) (gradedDenom P p) (upperLevelEquiv P p) (mem_step_range P p)
  have h : e.hom (cokernel.π i x) = Submodule.Quotient.mk x :=
    ConcreteCategory.congr_hom (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom i) x
  change a (e.hom (cokernel.π i x)) = _
  rw [h]
  rfl

private theorem gradedQuotient_symm_mk (p : ℕ) (x : P.additiveLevel p) :
    (gradedQuotient P p).symm (gradedClass P p x) =
      cokernel.π (step P.filtration p) ((upperLevelEquiv P p).symm x) := by
  apply (gradedQuotient P p).injective
  rw [AddEquiv.apply_symm_apply, gradedQuotient_π, AddEquiv.apply_symm_apply]

end Gradeds

section Stable

variable {S T : FilteredClassAction E} {p q : ℕ}

private abbrev ringActionPage (S : FilteredClassAction E) (r : ℤ) (hr : 1 ≤ r) :=
  ((ringSequences E).obj S.sequence).page r hr

private abbrev stableUnderlying (P : ClassActionOnHomology S (p+q)) (r : ℤ) (hr : 1 ≤ r)
    (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r) :
    (ringActionPage S r hr).X (p,q) ≃+ GradedHomology S.complex.F p (p+q) :=
  letI : Module ℤ (P.additiveLevel p) := (P.additiveLevel p).module
  letI : Module ℤ (GradedHomology S.complex.F p (p+q)) :=
    Submodule.Quotient.module (gradedDenom P p)
  let v := (filteredChains.realize S.complex).stable r hr (p,q) hp hq
  let w : _ ≃+ GradedHomology S.complex.F p (p+q) := v.toAddEquiv
  (moduleIsoOnAdditiveGroups (integralPageIso E S.sequence r hr (p,q))).trans w

private abbrev stableToGraded (P : ClassActionOnHomology S (p+q)) (r : ℤ) (hr : 1 ≤ r)
    (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r) :
    (ringActionPage S r hr).X (p,q) ≃+ graded P.filtration p :=
  (stableUnderlying P r hr hp hq).trans (gradedQuotient P p).symm

private abbrev stableRep (P : ClassActionOnHomology S (p+q)) (r : ℤ) (hr : 1 ≤ r)
    (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r) (x : P.additiveLevel p) :
    (ringActionPage S r hr).X (p,q) :=
  (stableUnderlying P r hr hp hq).symm (gradedClass P p x)

private theorem stableToGraded_rep (P : ClassActionOnHomology S (p+q)) (r : ℤ) (hr : 1 ≤ r)
    (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r) (x : P.additiveLevel p) :
    stableToGraded P r hr hp hq (stableRep P r hr hp hq x) =
      cokernel.π (step P.filtration p) ((upperLevelEquiv P p).symm x) := by
  change (gradedQuotient P p).symm
    (stableUnderlying P r hr hp hq ((stableUnderlying P r hr hp hq).symm
      (gradedClass P p x))) = _
  rw [AddEquiv.apply_symm_apply]
  exact gradedQuotient_symm_mk P p x

private theorem stableRep_surjective (P : ClassActionOnHomology S (p+q)) (r : ℤ) (hr : 1 ≤ r)
    (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r) :
    Function.Surjective (stableRep P r hr hp hq) := by
  letI : Module ℤ (P.additiveLevel p) := (P.additiveLevel p).module
  exact (stableUnderlying P r hr hp hq).symm.surjective.comp
    (@Submodule.Quotient.mk_surjective ℤ _ _ _ (P.additiveLevel p).module (gradedDenom P p))

private theorem stableRep_image (P : ClassActionOnHomology S (p+q))
    (Q : ClassActionOnHomology T (p+q)) (r : ℤ) (hr : 1 ≤ r)
    (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r)
    (f : S.complex.C ⟶ T.complex.C) (hf : Preserves S.complex.F T.complex.F f)
    (x : P.additiveLevel p) (l : (ringActionPage S r hr).X (p,q) ⟶ (ringActionPage T r hr).X (p,q))
    (he : ∀ v, (integralPageIso E T.sequence r hr (p,q)).hom (l v) =
      ((filteredChains.map f hf).hom r hr).f (p,q)
        ((integralPageIso E S.sequence r hr (p,q)).hom v)) :
    ∃ y : Q.additiveLevel p, y.val = HomologicalComplex.homologyMap f (p+q) x.val ∧
      l (stableRep P r hr hp hq x) = stableRep Q r hr hp hq y := by
  obtain ⟨y, hy, h⟩ := filteredChains.stableNatural f hf r hr (p,q) hp hq x
  refine ⟨y, hy, (stableUnderlying Q r hr hp hq).eq_symm_apply.mpr ?_⟩
  let a := (p,q)
  let e := integralPageIso E S.sequence r hr a
  let e' := integralPageIso E T.sequence r hr a
  let s := (filteredChains.realize S.complex).stable r hr a hp hq
  let s' := (filteredChains.realize T.complex).stable r hr a hp hq
  let v := stableRep P r hr hp hq x
  have hv : e.hom v = s.symm (gradedClass P p x) := by
    apply s.injective
    exact ((stableUnderlying P r hr hp hq).apply_symm_apply (gradedClass P p x)).trans
      (s.apply_symm_apply _).symm
  change s' (e'.hom (l v)) = _
  exact (congrArg s' ((he v).trans (congrArg (((filteredChains.map f hf).hom r hr).f a) hv))).trans h

private theorem stableToGraded_monomial (P : ClassActionOnHomology S (p+q)) (r : ℤ) (hr : 1 ≤ r)
    (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r) (m : ClassMonoid E)
    (v : (ringActionPage S r hr).X (p,q)) :
    stableToGraded P r hr hp hq (MonoidAlgebra.of ℤ _ m • v) =
      MonoidAlgebra.of ℤ _ m • stableToGraded P r hr hp hq v := by
  obtain ⟨X, hm⟩ := Quotient.mk_surjective m.toAdd
  have hm' : m = Multiplicative.ofAdd (isoClass X) := hm.symm
  subst m
  let s := (objectDenominator X).val
  let V := (ringActionPage S r hr).X (p,q)
  let l : V ⟶ V := scalarMap V s
  have he (z : V) : (integralPageIso E S.sequence r hr (p,q)).hom (l z) =
      ((filteredChains.map (S.translation X) (S.preserves X)).hom r hr).f (p,q)
        ((integralPageIso E S.sequence r hr (p,q)).hom z) := by
    let I := ((actionPage (ClassMonoid E) r hr).obj S.sequence).X (p,q)
    let w := (integralPageIso E S.sequence r hr (p,q)).hom z
    have h := actionModuleComparison_smul ℤ (ClassMonoid E) I
      (Multiplicative.ofAdd (isoClass X)) z
    have h' := congrArg (fun a : (filteredChains.realize S.complex).sequence ⟶ _ =>
      (a.hom r hr).f (p,q) w) (S.actual X)
    exact h.trans h'
  obtain ⟨x, rfl⟩ := stableRep_surjective P r hr hp hq v
  obtain ⟨y, hy, h⟩ := stableRep_image P P r hr hp hq (S.translation X) (S.preserves X) x l he
  let i := cokernel.π (step P.filtration p)
  let w := (upperLevelEquiv P p).symm x
  have hy' : (upperLevelEquiv P p).symm y = s • w := by
    apply Subtype.ext
    change y.val = s • (show P.module from x.val)
    exact hy.trans (P.monomial X x.val).symm
  change stableToGraded P r hr hp hq (l (stableRep P r hr hp hq x)) =
    s • stableToGraded P r hr hp hq (stableRep P r hr hp hq x)
  rw [h]
  simp only [stableToGraded_rep, hy']
  exact i.hom.map_smul s w

private def stableRingIso (P : ClassActionOnHomology S (p+q)) (r : ℤ) (hr : 1 ≤ r)
    (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r) :
    (ringActionPage S r hr).X (p,q) ≅ graded P.filtration p :=
  (monomialLinearEquiv (stableToGraded P r hr hp hq) (stableToGraded_monomial P r hr hp hq)).toModuleIso

private theorem gradedMap_π_apply (P : ClassActionOnHomology S (p+q))
    (Q : ClassActionOnHomology T (p+q))
    (f : P.module ⟶ Q.module) (hf : ∀ i x, x ∈ P.filtration.level i → f x ∈ Q.filtration.level i)
    (x : upperLevel P p) :
    gradedMap f hf p (cokernel.π (step P.filtration p) x) =
      cokernel.π (step Q.filtration p) (atLevel f hf (p+1) x) := by
  have h : cokernel.π (step P.filtration p) ≫ gradedMap f hf p =
      atLevel f hf (p+1) ≫ cokernel.π (step Q.filtration p) := by
    dsimp only [gradedMap, cokernel.map]
    exact cokernel.π_desc _ _ _
  exact ConcreteCategory.congr_hom h x

private theorem stableRingIso_natural (P : ClassActionOnHomology S (p+q))
    (Q : ClassActionOnHomology T (p+q)) (r : ℤ) (hr : 1 ≤ r)
    (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r)
    (g : S.complex.C ⟶ T.complex.C) (hg : Preserves S.complex.F T.complex.F g)
    (a : S.sequence ⟶ T.sequence) (ha : a.hom = filteredChains.map g hg)
    (f : P.module ⟶ Q.module) (hf : ∀ i x, x ∈ P.filtration.level i → f x ∈ Q.filtration.level i)
    (hfg : ∀ x : P.module, f x = HomologicalComplex.homologyMap g (p+q) x) :
    (((ringSequences E).map a).hom r hr).f (p,q) ≫ (stableRingIso Q r hr hp hq).hom =
      (stableRingIso P r hr hp hq).hom ≫ gradedMap f hf p := by
  let c := (p,q)
  let l := (((ringSequences E).map a).hom r hr).f c
  let e := integralPageIso E S.sequence r hr c
  let e' := integralPageIso E T.sequence r hr c
  let m := ((actionPage (ClassMonoid E) r hr).map a).f c
  have he (v : (ringActionPage S r hr).X c) : e'.hom (l v) =
      ((filteredChains.map g hg).hom r hr).f c (e.hom v) := by
    have h := ConcreteCategory.congr_hom ((actionModuleComparison ℤ (ClassMonoid E)).hom.naturality m) v
    exact h.trans (congrArg (fun b : (filteredChains.realize S.complex).sequence ⟶ _ =>
      (b.hom r hr).f c (e.hom v)) ha)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := stableRep_surjective P r hr hp hq v
  obtain ⟨y, hy, h₁⟩ := stableRep_image P Q r hr hp hq g hg x l he
  change stableToGraded Q r hr hp hq (l (stableRep P r hr hp hq x)) =
    gradedMap f hf p (stableToGraded P r hr hp hq (stableRep P r hr hp hq x))
  rw [h₁, stableToGraded_rep, stableToGraded_rep, gradedMap_π_apply]
  apply congrArg (cokernel.π (step Q.filtration p))
  apply Subtype.ext
  exact hy.trans (hfg x.val).symm

end Stable

end KTheoryFoundations.StabilizationHomology

namespace KTheoryFoundations.StabilizationHomology

open StabilizationHomologySpec Specs.C07 SpectralSequenceLocalization
open SimplicialHomologySpec TopologyModelSpec TopologyBisimplicialSpec
open Specs.KTheoryFoundations.Topology.FilteredColumns (Preserves)
open scoped MonoidAlgebra

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

private abbrev edgeOnTotal (A : CoefficientCategory.{u}) :
    (coreFilteredAction (E := E) A).complex.C ⟶ (fractionFilteredAction (E := E) A).complex.C :=
  HomologicalComplex₂.total.map (coreIntoDouble (E := E) A) (ComplexShape.down ℕ)

private abbrev edgePreserves (A : CoefficientCategory.{u}) :
    Preserves (coreFilteredAction (E := E) A).complex.F (fractionFilteredAction (E := E) A).complex.F
      (edgeOnTotal (E := E) A) :=
  columns.totalPreserves (coreIntoDouble (E := E) A)

set_option maxHeartbeats 700000 in
private theorem edgeOnTotal_chain (A : CoefficientCategory.{u}) :
    (constantBaseTotalIso A (nerve (Core E))).inv ≫ edgeOnTotal A =
      initialFiberChainMap (E := E) A := by
  let B := coreBicomplex E A
  let D := FractionBicomplex E A
  let X := nerve (Core E)
  let j := constantBaseDegreeZero A X
  let i := totalColumnZeroInclusion B
  let k := totalColumnZeroInclusion D
  let g := ((normalizedChains ℤ).obj A).map (coreIntoRow (zeroBaseString E 0))
  let f := edgeOnTotal (E := E) A
  haveI : IsIso j := constantBaseDegreeZero_isIso A X
  have h : (j ≫ g) ≫ k = i ≫ f := totalColumnZeroInclusion_natural (coreIntoDouble (E := E) A)
  exact normalize_constant_column i j f (g ≫ k) ((Category.assoc j g k).symm.trans h)

private theorem compare_total_edge {C : Type*} [Category* C] {X Y Z U V : C}
    (j : X ≅ Y) (e : X ⟶ Z) (a : Z ⟶ V) (b : Y ⟶ U) (f : U ⟶ V) (g : Y ⟶ Z)
    (he : j.inv ≫ e = g) (hg : g ≫ a = b ≫ f) :
    e ≫ a = (j.hom ≫ b) ≫ f := by
  apply (cancel_epi j.inv).mp
  rw [← Category.assoc, he, hg]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 700000 in
private theorem edgeOnTotal_comparison (A : CoefficientCategory.{u}) (n : ℕ) :
    HomologicalComplex.homologyMap (edgeOnTotal (E := E) A) n ≫ (fractionAbutmentData A n).abutment.hom =
    (coreAbutmentIso (E := E) A n).hom ≫ (classifyingHomology A n).map (inclusion (E := E)).toCatHom := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n
  let X := nerve (Core E)
  let j := F.mapIso (constantBaseTotalIso A X)
  let e := F.map (edgeOnTotal (E := E) A)
  let a := (fractionAbutmentData (E := E) A n).abutment.hom
  let b := (realizationOnH A n).app X
  let f := (classifyingHomology A n).map (inclusion (E := E)).toCatHom
  let g := F.map (initialFiberChainMap (E := E) A)
  have he : j.inv ≫ e = g := (F.map_comp _ _).symm.trans
    (congrArg F.map (edgeOnTotal_chain (E := E) A))
  have hg : g ≫ a = b ≫ f := (actualAbutment (E := E) A n).choose_spec
  exact compare_total_edge j e a b f g he hg

private def representedModule (H : CoefficientCategory.{u})
    (ρ : ClassMonoid E →* Module.End ℤ H) : ModuleCat.{u} (ClassRing E) :=
  letI := representationModule H ρ
  ModuleCat.of (ClassRing E) H

private def conjugatedModuleIso {S : FilteredClassAction E} {n : ℕ} {H : CoefficientCategory.{u}}
    (iso : S.complex.C.homology n ≅ H) (ρ : ClassMonoid E →* Module.End ℤ H)
    (h : ∀ T, HomologicalComplex.homologyMap (S.translation T) n ≫ iso.hom =
      iso.hom ≫ ModuleCat.ofHom (ρ (Multiplicative.ofAdd (isoClass T)))) :
    (actionConjugatedToHomology iso ρ h).module ≅ representedModule H ρ := by
  let P := (actionConjugatedToHomology iso ρ h).module
  let Q := representedModule H ρ
  let e : P ≃+ Q := iso.toLinearEquiv.toAddEquiv
  have he (m : ClassMonoid E) (x : P) :
      e (MonoidAlgebra.of ℤ _ m • x) = MonoidAlgebra.of ℤ _ m • e x := by
    change iso.toLinearEquiv ((MonoidAlgebra.lift ℤ _ _ (actionConjugatedToHomology iso ρ h).rep)
      (MonoidAlgebra.of ℤ _ m) x) =
      (MonoidAlgebra.lift ℤ _ _ ρ) (MonoidAlgebra.of ℤ _ m) (iso.toLinearEquiv x)
    rw [MonoidAlgebra.lift_of, MonoidAlgebra.lift_of]
    change iso.toLinearEquiv (iso.toLinearEquiv.symm (ρ m (iso.toLinearEquiv x))) =
      ρ m (iso.toLinearEquiv x)
    exact iso.toLinearEquiv.apply_symm_apply _
  exact (monomialLinearEquiv e he).toModuleIso

set_option maxHeartbeats 650000 in
private abbrev coreAbutmentRingIso (A : CoefficientCategory.{u}) (n : ℕ) :
    (coreHomologyRepresentation (E := E) A n).module ≅
      representedModule (CoreHomology (E := E) A n) (coreHomologyAction A n) :=
  conjugatedModuleIso (S := coreFilteredAction (E := E) A) (coreAbutmentIso (E := E) A n) (coreHomologyAction A n)
    (coreAbutmentIso_natural A n)

set_option maxHeartbeats 650000 in
private abbrev fractionAbutmentRingIso (A : CoefficientCategory.{u}) (n : ℕ) :
    (fractionHomologyRepresentation (E := E) A n).module ≅
      representedModule (FractionHomology (E := E) A n) (fractionHomologyAction A n) :=
  conjugatedModuleIso (S := fractionFilteredAction (E := E) A) (fractionAbutmentData (E := E) A n).abutment (fractionHomologyAction A n)
    (fractionAbutmentData A n).equivariant

private abbrev ringInclusionOnHomology (A : CoefficientCategory.{u}) (n : ℕ) :
    representedModule (CoreHomology (E := E) A n) (coreHomologyAction A n) ⟶
      representedModule (FractionHomology (E := E) A n) (fractionHomologyAction A n) :=
  ModuleCat.ofHom (X := representedModule (CoreHomology (E := E) A n) (coreHomologyAction A n))
    (Y := representedModule (FractionHomology (E := E) A n) (fractionHomologyAction A n))
    (inclusionOnHomology A n)

private abbrev edgeOnAbutment (A : CoefficientCategory.{u}) (n : ℕ) :
    (coreHomologyRepresentation (E := E) A n).module ⟶ (fractionHomologyRepresentation (E := E) A n).module :=
  (coreAbutmentRingIso (E := E) A n).hom ≫ ringInclusionOnHomology A n ≫
    (fractionAbutmentRingIso (E := E) A n).inv

set_option maxHeartbeats 600000 in
private theorem edgeOnAbutment_apply (A : CoefficientCategory.{u}) (n : ℕ)
    (x : (coreHomologyRepresentation (E := E) A n).module) :
    edgeOnAbutment A n x = HomologicalComplex.homologyMap (edgeOnTotal (E := E) A) n x := by
  let i := (coreAbutmentIso (E := E) A n).hom
  let j := (fractionAbutmentData (E := E) A n).abutment.toLinearEquiv
  let f := (classifyingHomology A n).map (inclusion (E := E)).toCatHom
  let g := HomologicalComplex.homologyMap (edgeOnTotal (E := E) A) n
  have h : j (g x) = f (i x) := ConcreteCategory.congr_hom (edgeOnTotal_comparison (E := E) A n) x
  change j.symm (f (i x)) = g x
  exact j.symm_apply_eq.mpr h.symm

private theorem edgeOnAbutment_preserves (A : CoefficientCategory.{u}) (n : ℕ) :
    ∀ p x, x ∈ (coreHomologyRepresentation (E := E) A n).filtration.level p →
      edgeOnAbutment A n x ∈ (fractionHomologyRepresentation (E := E) A n).filtration.level p := by
  intro p x hx
  let P := coreHomologyRepresentation (E := E) A n
  let Q := fractionHomologyRepresentation (E := E) A n
  change x ∈ P.additiveLevel ((p : ℤ) - 1) at hx
  change edgeOnAbutment A n x ∈ Q.additiveLevel ((p : ℤ) - 1)
  exact (edgeOnAbutment_apply (E := E) A n x).symm ▸
    filteredHomology_preserved (edgePreserves (E := E) A) ((p : ℤ) - 1) n x hx

set_option maxHeartbeats 850000 in
private theorem edgeStableCompatibility (A : CoefficientCategory.{u}) (n : ℕ) :
    StableCompatibility (ringEdge (E := E) A) (edgeOnAbutment A n) (edgeOnAbutment_preserves A n) := by
  intro p hp
  generalize hq : n - p = q
  have hn : p + q = n := by omega
  subst n
  let r : ℤ := (p : ℤ) + (q : ℤ) + 2
  have hr : 2 ≤ r := by dsimp [r]; omega
  have h₁ : (p : ℤ) < r := by dsimp [r]; omega
  have h₂ : (q : ℤ) + 1 < r := by dsimp [r]; omega
  let P := coreHomologyRepresentation (E := E) A (p+q)
  let Q := fractionHomologyRepresentation (E := E) A (p+q)
  exact ⟨r, hr, stableRingIso P r (by omega) h₁ h₂, stableRingIso Q r (by omega) h₁ h₂,
    stableRingIso_natural P Q r (by omega) h₁ h₂ (edgeOnTotal A) (edgePreserves A)
      (equivariantEdge A) rfl (edgeOnAbutment A (p+q)) (edgeOnAbutment_preserves A (p+q))
      (edgeOnAbutment_apply A (p+q))⟩

private theorem localizationOfMap {R : Type u} [CommRing R] (D : Submonoid R)
    {M N : ModuleCat.{u} R} (f : M ⟶ N) [IsIso ((localize D).map f)]
    (hN : ∀ s : D, IsUnit (algebraMap R (Module.End R N) s.val)) : IsLocalizedModule D f.hom := by
  letI : IsLocalizedModule D (LinearMap.id : N →ₗ[R] N) :=
    ⟨hN, fun n => ⟨(n, 1), one_smul D n⟩, fun h => ⟨1, congrArg (1 • ·) h⟩⟩
  let a : M.localizedModule D ⟶ N.localizedModule D := (localize D).map f
  haveI : IsIso a := ‹IsIso ((localize D).map f)›
  let e : M.localizedModule D ≃ₗ[R] N.localizedModule D :=
    (asIso a).toLinearEquiv.restrictScalars R
  let j := IsLocalizedModule.linearEquiv D (N.localizedModuleMkLinearMap D) (LinearMap.id : N →ₗ[R] N)
  let k := e.trans j
  have h : k.toLinearMap.comp (M.localizedModuleMkLinearMap D) = f.hom := by
    apply LinearMap.ext
    intro x
    have he : e (M.localizedModuleMkLinearMap D x) = N.localizedModuleMkLinearMap D (f x) :=
      IsLocalizedModule.map_apply D (M.localizedModuleMkLinearMap D) (N.localizedModuleMkLinearMap D) f.hom x
    change j (e (M.localizedModuleMkLinearMap D x)) = f x
    rw [he]
    exact IsLocalizedModule.linearEquiv_apply D _ _ (f x)
  rw [← h]
  exact IsLocalizedModule.of_linearEquiv D (M.localizedModuleMkLinearMap D) k

private theorem ringInclusion_localized (A : CoefficientCategory.{u}) (n : ℕ) :
    IsLocalizedModule (classDenominators E) (ringInclusionOnHomology (E := E) A n).hom := by
  let P := coreHomologyRepresentation (E := E) A n
  let Q := fractionHomologyRepresentation (E := E) A n
  let L := localizeClasses E
  let a := coreAbutmentRingIso (E := E) A n
  let b := fractionAbutmentRingIso (E := E) A n
  let f := ringInclusionOnHomology (E := E) A n
  let g := edgeOnAbutment (E := E) A n
  haveI : IsIso (L.map g) := localizedAbutmentIso (classDenominators E) (ringEdge A)
    n P.module Q.module P.filtration Q.filtration g (edgeOnAbutment_preserves A n)
    (edgeStableCompatibility A n) (localizedEdge_second A)
  have h : a.inv ≫ g ≫ b.hom = f := by
    change a.inv ≫ (a.hom ≫ f ≫ b.inv) ≫ b.hom = f
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  haveI : IsIso (L.map f) := by
    rw [← h, L.map_comp, L.map_comp]
    infer_instance
  exact localizationOfMap (classDenominators E) f (fractionHomology_denominators_are_units A n)

/-- The inclusion from the core exhibits the homology of the fractions category
as the localization at the isomorphism classes of objects. -/
theorem homologyLocalization : StabilizationHomologySpec.homologyLocalization.{u} := by
  intro E _ _ _ A n
  refine ⟨coreHomologyAction (E := E) A n, fractionHomologyAction (E := E) A n,
    fun _ => rfl, fun _ => rfl, inclusionOnHomology (E := E) A n, fun _ => rfl, ?_⟩
  exact ringInclusion_localized (E := E) A n

end KTheoryFoundations.StabilizationHomology
