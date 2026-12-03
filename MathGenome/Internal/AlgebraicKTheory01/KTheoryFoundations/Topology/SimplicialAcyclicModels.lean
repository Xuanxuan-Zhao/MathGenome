import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Models
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.SimplicialAcyclicModels
import Mathlib.LinearAlgebra.Finsupp.LSum

noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Opposite
open scoped Simplicial

universe u r w

namespace KTheoryFoundations.Topology.SimplicialAcyclicModels

export SimplicialAcyclicModelsSpec
  (Bidegree Coefficients Diagrams rectangle LiftsAtRectangles LiftsOnRectangles
    RectangleResolution atRectangle LocallyHomotopyEquivalentToSingle AugmentedHomotopyEquivalent)

variable {R : Type r} [CommRing R]

abbrev coefficientChains (R : Type r) [CommRing R] :=
  SimplicialAcyclicModelsSpec.coefficientChains.{u} R

abbrev degreeGenerators (R : Type r) [CommRing R] :=
  SimplicialAcyclicModelsSpec.degreeGenerators.{u} R

private abbrev simplexMap {j : Bidegree} {X : BisimplicialSet.{u}} (x : X.obj j) :
    rectangle j ⟶ X :=
  uliftCoyonedaEquiv.symm x

private def unitSimplex (j : Bidegree) : (rectangle.{u} j).obj j :=
  ULift.up (𝟙 j)

private def simplexInclusion (R : Type r) [CommRing R] {j : Bidegree}
    {X : BisimplicialSet.{u}} (x : X.obj j) :
    𝟭 (ModuleCat.{u} R) ⟶ (degreeGenerators R j).obj X where
  app A := ModuleCat.ofHom (Finsupp.lsingle x)
  naturality {A B} f := by
    apply ModuleCat.hom_ext
    ext a
    change Finsupp.single x (f.hom a) =
      Finsupp.mapRange.linearMap f.hom (Finsupp.single x a)
    simp [Finsupp.mapRange.linearMap_apply]

private abbrev unitInclusion (R : Type r) [CommRing R] (j : Bidegree) :
    𝟭 (ModuleCat.{u} R) ⟶ (degreeGenerators R j).obj (rectangle j) :=
  simplexInclusion R (unitSimplex j)

private def extendGenerator {V : Diagrams.{u} R} {j : Bidegree}
    (a : 𝟭 (ModuleCat.{u} R) ⟶ V.obj (rectangle j)) : degreeGenerators R j ⟶ V where
  app X :=
    { app A := ModuleCat.ofHom
        (Finsupp.lsum R (fun x : X.obj j => (a.app A ≫ (V.map (simplexMap x)).app A).hom))
      naturality {A B} f := by
        apply ModuleCat.hom_ext
        apply Finsupp.lhom_ext
        intro x m
        change
          Finsupp.lsum R (fun y : X.obj j => (a.app B ≫ (V.map (simplexMap y)).app B).hom)
            (Finsupp.mapRange.linearMap f.hom (Finsupp.single x m)) =
          ((V.obj X).map f).hom
            (Finsupp.lsum R (fun y : X.obj j => (a.app A ≫ (V.map (simplexMap y)).app A).hom)
              (Finsupp.single x m))
        rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, Finsupp.lsum_single,
          Finsupp.lsum_single]
        have h : f ≫ (a.app B ≫ (V.map (simplexMap x)).app B) =
            (a.app A ≫ (V.map (simplexMap x)).app A) ≫ (V.obj X).map f := by
          have ha := a.naturality f
          change f ≫ a.app B = a.app A ≫ (V.obj (rectangle j)).map f at ha
          simp only [← Category.assoc] at ⊢
          rw [ha, Category.assoc, (V.map (simplexMap x)).naturality f, Category.assoc]
        exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) m }
  naturality {X Y} f := by
    apply NatTrans.ext
    funext A
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro x m
    change Finsupp.lsum R (fun y : Y.obj j => (a.app A ≫ (V.map (simplexMap y)).app A).hom)
        (Finsupp.lmapDomain A R (f.app j) (Finsupp.single x m)) =
      ((V.map f).app A).hom
        (Finsupp.lsum R (fun y : X.obj j => (a.app A ≫ (V.map (simplexMap y)).app A).hom)
          (Finsupp.single x m))
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.lsum_single,
      Finsupp.lsum_single]
    have hx : simplexMap (f.app j x) = simplexMap x ≫ f := by
      apply (uliftCoyonedaEquiv (X := op j) (F := Y)).injective
      rw [uliftCoyonedaEquiv_comp]
      change uliftCoyonedaEquiv (uliftCoyonedaEquiv.symm (f.app j x)) =
        f.app j (uliftCoyonedaEquiv (uliftCoyonedaEquiv.symm x))
      simp
    have h : a.app A ≫ (V.map (simplexMap (f.app j x))).app A =
        (a.app A ≫ (V.map (simplexMap x)).app A) ≫ (V.map f).app A := by
      rw [hx, Functor.map_comp, NatTrans.comp_app, Category.assoc]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) m

/-- A map out of the degree generator is determined by its value on the identity
simplex in the representing rectangle, with coefficients left arbitrary. -/
private theorem degreeGenerators_hom_ext {V : Diagrams.{u} R} {j : Bidegree}
    {f g : degreeGenerators R j ⟶ V}
    (h : unitInclusion R j ≫ f.app (rectangle j) =
      unitInclusion R j ≫ g.app (rectangle j)) : f = g := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext A
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro x m
  have hx : unitInclusion R j ≫ (degreeGenerators R j).map (simplexMap x) =
      simplexInclusion R x := by
    apply NatTrans.ext
    funext B
    apply ModuleCat.hom_ext
    ext t
    change Finsupp.lmapDomain B R ((simplexMap x).app j)
          (Finsupp.single (unitSimplex j) t) = Finsupp.single x t
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    apply congrArg (fun y : X.obj j => Finsupp.single y t)
    change ((uliftCoyonedaEquiv (X := op j) (F := X)).symm x).app j (unitSimplex j) = x
    rw [uliftCoyonedaEquiv_symm_apply_app]
    change X.map (𝟙 j) x = x
    rw [X.map_id]
    rfl
  have key :
      (unitInclusion R j ≫ (degreeGenerators R j).map (simplexMap x)) ≫ f.app X =
      (unitInclusion R j ≫ (degreeGenerators R j).map (simplexMap x)) ≫ g.app X := by
    rw [Category.assoc, f.naturality, ← Category.assoc, h,
      Category.assoc, ← g.naturality, Category.assoc]
  rw [hx] at key
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app key A)) m

private theorem extendGenerator_unit {V : Diagrams.{u} R} {j : Bidegree}
    (a : 𝟭 (ModuleCat.{u} R) ⟶ V.obj (rectangle j)) :
    unitInclusion R j ≫ (extendGenerator a).app (rectangle j) = a := by
  apply NatTrans.ext
  funext A
  apply ModuleCat.hom_ext
  ext m
  change Finsupp.lsum R
      (fun x : (rectangle j).obj j => (a.app A ≫ (V.map (simplexMap x)).app A).hom)
      (Finsupp.single (unitSimplex j) m) = (a.app A).hom m
  rw [Finsupp.lsum_single]
  have h : simplexMap (X := rectangle j) (unitSimplex j) = 𝟙 (rectangle j) := by
    apply (uliftCoyonedaEquiv (X := op j) (F := rectangle.{u} j)).injective
    change uliftCoyonedaEquiv (uliftCoyonedaEquiv.symm (unitSimplex j)) = unitSimplex j
    exact uliftCoyonedaEquiv.apply_symm_apply _
  rw [h, V.map_id, NatTrans.id_app, Category.comp_id]

theorem generators_liftOnRectangles (j : Bidegree) :
    LiftsOnRectangles (degreeGenerators.{u} R j) := by
  intro U V W d e localLift a ha
  have hz : (unitInclusion R j ≫ a.app (rectangle j)) ≫ e.app (rectangle j) = 0 := by
    rw [Category.assoc, ← NatTrans.comp_app, ha]
    exact comp_zero
  obtain ⟨b, hb⟩ := localLift j (unitInclusion R j ≫ a.app (rectangle j)) hz
  refine ⟨extendGenerator b, degreeGenerators_hom_ext ?_⟩
  rw [NatTrans.comp_app, ← Category.assoc, extendGenerator_unit, hb]

theorem retract_liftsOnRectangles {P Q : Diagrams.{u} R}
    (s : Retract P Q) (hQ : LiftsOnRectangles Q) : LiftsOnRectangles P := by
  intro U V W d e h a ha
  obtain ⟨b, hb⟩ := hQ d e h (s.r ≫ a) (by simp [ha])
  exact ⟨s.i ≫ b, by rw [Category.assoc, hb, s.retract_assoc]⟩

theorem coproduct_liftsOnRectangles {ι : Type w} (F : ι → Diagrams.{u} R) [HasCoproduct F]
    (hF : ∀ i, LiftsOnRectangles (F i)) : LiftsOnRectangles (∐ F) := by
  intro U V W d e h a ha
  have lifts (i : ι) : ∃ b : F i ⟶ U, b ≫ d = Sigma.ι F i ≫ a :=
    hF i d e h _ (by simp [ha])
  choose b hb using lifts
  refine ⟨Sigma.desc b, Sigma.hom_ext _ _ (fun i => ?_)⟩
  rw [Sigma.ι_comp_desc_assoc, hb]

section Comparison

variable {P Q : ChainComplex (Diagrams.{u} R) ℕ} {T : Diagrams.{u} R}
    {εP : P.X 0 ⟶ T} {εQ : Q.X 0 ⟶ T}

/-- The lifting conditions construct a chain map extending the identity on the
common augmentation target. At each step the chain map equation one degree
lower makes the proposed right-hand side a cycle. -/
private theorem exists_augmentedMap (hεP : P.d 1 0 ≫ εP = 0)
    (hP : ∀ n, LiftsOnRectangles (P.X n)) (hQ : RectangleResolution εQ) :
    ∃ f : P ⟶ Q, f.f 0 ≫ εQ = εP := by
  obtain ⟨f₀, hf₀⟩ := hP 0 εQ 0 hQ.1 εP (comp_zero)
  obtain ⟨f₁, hf₁⟩ :=
    hP 1 (Q.d 1 0) εQ hQ.2.1 (P.d 1 0 ≫ f₀) (by simp [hf₀, hεP])
  have step (n : ℕ) (g : P.X n ⟶ Q.X n) (f : P.X (n + 1) ⟶ Q.X (n + 1))
      (h : f ≫ Q.d (n + 1) n = P.d (n + 1) n ≫ g) :
      ∃ b : P.X (n + 2) ⟶ Q.X (n + 2),
        b ≫ Q.d (n + 2) (n + 1) = P.d (n + 2) (n + 1) ≫ f := by
    apply hP (n + 2) _ _ (hQ.2.2 n)
    rw [Category.assoc, h, HomologicalComplex.d_comp_d_assoc, zero_comp]
  refine ⟨ChainComplex.mkHom P Q f₀ f₁ hf₁ (fun n p =>
    ⟨(step n p.1 p.2.1 p.2.2).choose, (step n p.1 p.2.1 p.2.2).choose_spec⟩), ?_⟩
  simpa only [ChainComplex.mkHom_f_0] using hf₀

/-- Two lifts of the same augmentation map are homotopic. The next homotopy
component lifts the difference after subtracting the term already accounted for
by the preceding component. -/
private theorem augmentedMaps_homotopic (hP : ∀ n, LiftsOnRectangles (P.X n))
    (hQ : RectangleResolution εQ) {f g : P ⟶ Q}
    (hfg : f.f 0 ≫ εQ = g.f 0 ≫ εQ) : Nonempty (Homotopy f g) := by
  let e := f - g
  have he : e.f 0 ≫ εQ = 0 := by
    simp only [e, HomologicalComplex.sub_f_apply, Preadditive.sub_comp, hfg, sub_self]
  obtain ⟨s₀, hs₀⟩ := hP 0 (Q.d 1 0) εQ hQ.2.1 (e.f 0) he
  have extend (n : ℕ) (s : P.X n ⟶ Q.X (n + 1))
      (hs : e.f (n + 1) ≫ Q.d (n + 1) n =
        P.d (n + 1) n ≫ s ≫ Q.d (n + 1) n) :
      ∃ t : P.X (n + 1) ⟶ Q.X (n + 2),
        e.f (n + 1) = P.d (n + 1) n ≫ s + t ≫ Q.d (n + 2) (n + 1) := by
    obtain ⟨t, ht⟩ := hP (n + 1) _ _ (hQ.2.2 n) (e.f (n + 1) - P.d (n + 1) n ≫ s)
      (by rw [Preadditive.sub_comp, Category.assoc, hs, sub_self])
    exact ⟨t, by rw [ht]; abel⟩
  obtain ⟨s₁, hs₁⟩ := extend 0 s₀ (by rw [e.comm, ← hs₀])
  have step (n : ℕ) (s : P.X n ⟶ Q.X (n + 1)) (t : P.X (n + 1) ⟶ Q.X (n + 2))
      (h : e.f (n + 1) = P.d (n + 1) n ≫ s + t ≫ Q.d (n + 2) (n + 1)) :
      ∃ v : P.X (n + 2) ⟶ Q.X (n + 3),
        e.f (n + 2) = P.d (n + 2) (n + 1) ≫ t + v ≫ Q.d (n + 3) (n + 2) := by
    apply extend (n + 1) t
    rw [e.comm, h, Preadditive.comp_add, HomologicalComplex.d_comp_d_assoc, zero_comp, zero_add]
  refine ⟨Homotopy.equivSubZero.symm (Homotopy.mkInductive e s₀ hs₀.symm s₁ hs₁ ?_)⟩
  intro n p
  exact ⟨(step n p.1 p.2.1 p.2.2).choose, (step n p.1 p.2.1 p.2.2).choose_spec⟩

theorem rectangleComparison (εP : P.X 0 ⟶ T) (εQ : Q.X 0 ⟶ T)
    (hεP : P.d 1 0 ≫ εP = 0) (hεQ : Q.d 1 0 ≫ εQ = 0)
    (hP : ∀ n, LiftsOnRectangles (P.X n)) (hQ : ∀ n, LiftsOnRectangles (Q.X n))
    (lP : RectangleResolution εP) (lQ : RectangleResolution εQ) :
    AugmentedHomotopyEquivalent εP εQ := by
  obtain ⟨f, hf⟩ := exists_augmentedMap hεP hP lQ
  obtain ⟨g, hg⟩ := exists_augmentedMap hεQ hQ lP
  obtain ⟨s⟩ := augmentedMaps_homotopic hP lP (f := f ≫ g) (g := 𝟙 P) (by simp [hg, hf])
  obtain ⟨t⟩ := augmentedMaps_homotopic hQ lQ (f := g ≫ f) (g := 𝟙 Q) (by simp [hf, hg])
  exact ⟨⟨f, g, s, t⟩, hf, hg⟩

end Comparison

section LocalContraction

variable {V : Type*} [Category* V] [Preadditive V] [HasZeroObject V]
    {C : ChainComplex V ℕ} {T : V}

private abbrev single₀ (T : V) : ChainComplex V ℕ :=
  (HomologicalComplex.single V (ComplexShape.down ℕ) 0).obj T

private abbrev single₀Iso (T : V) : (single₀ T).X 0 ≅ T :=
  HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 T

variable (H : HomotopyEquiv C (single₀ T))

/-- The map back from the single complex splits the augmentation. -/
private theorem single_augmentation_section :
    ((single₀Iso T).inv ≫ H.inv.f 0) ≫ (H.hom.f 0 ≫ (single₀Iso T).hom) = 𝟙 T := by
  have h := H.homotopyInvHomId.comm 0
  simp only [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex,
    HomologicalComplex.single_obj_d, comp_zero, zero_add, HomologicalComplex.comp_f,
    HomologicalComplex.id_f] at h
  rw [Category.assoc, ← Category.assoc (H.inv.f 0), h, id_comp, Iso.inv_hom_id]

/-- A closed map in degree zero lifts along the incoming differential. -/
private theorem single_augmentation_lift {A : V} (a : A ⟶ C.X 0)
    (ha : a ≫ H.hom.f 0 ≫ (single₀Iso T).hom = 0) :
    ∃ b : A ⟶ C.X 1, b ≫ C.d 1 0 = a := by
  have hz : a ≫ H.hom.f 0 = 0 := by
    apply (cancel_mono (single₀Iso T).hom).mp
    rw [Category.assoc, ha, zero_comp]
  have h := H.homotopyHomInvId.symm.comm 0
  simp only [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex,
    zero_add, HomologicalComplex.comp_f, HomologicalComplex.id_f] at h
  refine ⟨a ≫ H.homotopyHomInvId.symm.hom 0 1, ?_⟩
  have h' := congrArg (fun f => a ≫ f) h
  simpa only [comp_id, Preadditive.comp_add, ← Category.assoc, hz, zero_comp, add_zero]
    using h'.symm

include H in
/-- A cycle in positive degree lifts along the incoming differential by
precomposing the contraction equation with that cycle. -/
private theorem single_positive_lift {A : V} (n : ℕ) (a : A ⟶ C.X (n + 1))
    (ha : a ≫ C.d (n + 1) n = 0) :
    ∃ b : A ⟶ C.X (n + 2), b ≫ C.d (n + 2) (n + 1) = a := by
  have hz : H.hom.f (n + 1) = 0 :=
    (HomologicalComplex.isZero_single_obj_X _ 0 T _ (Nat.succ_ne_zero n)).eq_of_tgt _ _
  have h := H.homotopyHomInvId.symm.comm (n + 1)
  simp only [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
    HomologicalComplex.comp_f, HomologicalComplex.id_f, hz, zero_comp, add_zero] at h
  refine ⟨a ≫ H.homotopyHomInvId.symm.hom (n + 1) (n + 2), ?_⟩
  have h' := congrArg (fun f => a ≫ f) h
  simpa only [comp_id, Preadditive.comp_add, ← Category.assoc, ha, zero_comp, zero_add]
    using h'.symm

end LocalContraction

theorem rectangleResolution_of_localHomotopyEquiv
    {C : ChainComplex (Diagrams.{u} R) ℕ} {T : Diagrams.{u} R} (ε : C.X 0 ⟶ T)
    (h : LocallyHomotopyEquivalentToSingle ε) : RectangleResolution ε := by
  refine ⟨?_, ?_, ?_⟩
  · intro j a _
    obtain ⟨H, hH⟩ := h j
    refine ⟨a ≫ (single₀Iso (T.obj (rectangle j))).inv ≫ H.inv.f 0, ?_⟩
    calc
      _ = a ≫ (((single₀Iso (T.obj (rectangle j))).inv ≫ H.inv.f 0) ≫
          ε.app (rectangle j)) := by simp only [Category.assoc]
      _ = a := by rw [← hH, single_augmentation_section H, comp_id]
  · intro j a ha
    obtain ⟨H, hH⟩ := h j
    apply single_augmentation_lift H a
    rw [hH, ha]
  · intro n j a ha
    obtain ⟨H, _⟩ := h j
    exact single_positive_lift H n a ha

end KTheoryFoundations.Topology.SimplicialAcyclicModels
