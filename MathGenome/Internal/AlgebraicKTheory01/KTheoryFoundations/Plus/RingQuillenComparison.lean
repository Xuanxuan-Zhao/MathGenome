import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.RingQuillenComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.SmallModuleModels
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizationHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.StabilizationPlusComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ProjectiveKZero
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Covers
import Mathlib.Topology.Homotopy.HSpaces
import Mathlib.Analysis.Convex.PathConnected
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopyExtension
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.SplitExactComparison
/-! Assembly of the ring plus–Q comparison from the split exact comparison. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Set
open scoped Topology ZeroObject unitInterval

universe u v

namespace KTheoryFoundations.RingQuillenComparison

open Specs.C04 Specs.C07 TopologyModelSpec
open Specs.RingQuillenComparison FreeStabilizationSpec StabilizationHomologySpec
open PlusExtensionSpec RingPlusModelSpec StabilizationPlusComparisonSpec
open P202Specs.Topology P202.Topology P202.Cellular
open P202Specs.Topology.HomotopyExtension (subcomplexInclusion)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
  preservesBinaryBiproducts_of_preservesBiproducts PreservesBinaryBiproducts.preserves

private theorem projectiveModel_exists (R : Type u) [Ring R]
    [HasFiniteBiproducts (Projectives R)] : Nonempty (ProjectiveModel R) := by
  obtain ⟨_, _, _, A, _, hA, _⟩ := SmallFiniteProjective.exactModel.{u,0} R
  exact ⟨⟨A, fun S => (hA S).1, fun S => (hA S).2⟩⟩

section Projectives

variable (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)]

private def projectiveClasses : IsoClasses (Projectives R) ≃+ ProjectiveClass R := by
  let F := Specs.C02SmallModels.projectiveComparison.{u,0} R
  letI : HasFiniteBiproducts (FiniteProjective.{u,u} R) :=
    (FiniteProjective.exactStructure_exists R).choose
  let h : IsoClasses (Projectives R) →+ ProjectiveClass R :=
    { toFun := Quotient.lift (fun X => ProjectiveClass.of (F.obj X))
        (fun _ _ ⟨e⟩ => (ProjectiveClass.of_eq_iff_iso _ _).mpr ⟨F.mapIso e⟩)
      map_zero' := by
        change ProjectiveClass.of (F.obj 0) = 0
        rw [← ProjectiveClass.of_zero.{u,u} R]
        exact (ProjectiveClass.of_eq_iff_iso _ _).mpr
          ⟨(F.map_isZero (isZero_zero _)).iso (FiniteProjective.zero_isZero R)⟩
      map_add' := by
        intro a b
        refine Quotient.inductionOn₂ a b fun P Q => ?_
        change ProjectiveClass.of (F.obj (P ⊞ Q)) =
          ProjectiveClass.of (F.obj P) + ProjectiveClass.of (F.obj Q)
        rw [← ProjectiveClass.of_directSum]
        let sumIso :=
          biprod.uniqueUpToIso _ _ (FiniteProjective.directSum_isBilimit (F.obj P) (F.obj Q)).some
        exact (ProjectiveClass.of_eq_iff_iso _ _).mpr ⟨F.mapBiprod P Q ≪≫ sumIso.symm⟩ }
  apply AddEquiv.ofBijective h
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b fun P Q eq => ?_
    obtain ⟨e⟩ := (ProjectiveClass.of_eq_iff_iso _ _).mp eq
    exact isoClass_eq.mpr ⟨F.preimageIso e⟩
  · intro x
    obtain ⟨P, rfl⟩ := ProjectiveClass.of_surjective x
    obtain ⟨Q, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage F P
    exact ⟨isoClass Q, (ProjectiveClass.of_eq_iff_iso _ _).mpr ⟨e⟩⟩

private def projectiveCompletion : Completion (Projectives R) ≃+ KZero R := by
  let e := projectiveClasses R
  let f := MonoidCompletion.lift (MonoidCompletion.of.comp e.toAddMonoidHom)
  let g := MonoidCompletion.lift (MonoidCompletion.of.comp e.symm.toAddMonoidHom)
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · apply Function.LeftInverse.injective (g := g)
    intro x
    obtain ⟨a, b, rfl⟩ := MonoidCompletion.exists_mk x
    change g (f (MonoidCompletion.mk a b)) = _
    rw [MonoidCompletion.lift_mk, map_sub]
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    have hg (c : ProjectiveClass R) : g (MonoidCompletion.of c) =
        MonoidCompletion.of (e.symm c) := DFunLike.congr_fun (MonoidCompletion.lift_comp_of _) c
    rw [hg, hg, e.symm_apply_apply, e.symm_apply_apply, MonoidCompletion.mk_eq_sub]
  · apply Function.RightInverse.surjective (g := g)
    intro x
    obtain ⟨a, b, rfl⟩ := MonoidCompletion.exists_mk x
    change f (g (MonoidCompletion.mk a b)) = _
    rw [MonoidCompletion.lift_mk, map_sub]
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    have hf (c : IsoClasses (Projectives R)) : f (MonoidCompletion.of c) =
        MonoidCompletion.of (e c) := DFunLike.congr_fun (MonoidCompletion.lift_comp_of _) c
    rw [hf, hf, e.apply_symm_apply, e.apply_symm_apply, MonoidCompletion.mk_eq_sub]

private theorem projectiveCompletion_pair (L P : Projectives R) :
    projectiveCompletion R (MonoidCompletion.mk (isoClass P) (isoClass L)) =
      KZero.of (realizedProjective P) - KZero.of (realizedProjective L) := by
  exact MonoidCompletion.lift_mk (MonoidCompletion.of.comp (projectiveClasses R).toAddMonoidHom)
    (isoClass P) (isoClass L)

end Projectives

section ClassifyingSpaces

variable {C D J : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory J]

private abbrev B (C : Type u) [SmallCategory C] :=
  classifyingSpace.obj (Cat.of C)

private abbrev classifyingMap (F : C ⥤ D) : C(B C, B D) :=
  (classifyingSpace.map F.toCatHom).hom

private theorem classifyingMap_id : classifyingMap (𝟭 C) = ContinuousMap.id (B C) := by
  change (classifyingSpace.map (𝟙 (Cat.of C))).hom = _
  exact congrArg TopCat.Hom.hom (classifyingSpace.map_id (Cat.of C))

private theorem classifyingMap_comp (F : C ⥤ D) (G : D ⥤ J) :
    classifyingMap (F ⋙ G) = (classifyingMap G).comp (classifyingMap F) := by
  change (classifyingSpace.map (F.toCatHom ≫ G.toCatHom)).hom = _
  rw [Functor.map_comp]
  rfl

private theorem classifyingMap_vertex (F : C ⥤ D) (x : C) :
    classifyingMap F (classifyingVertex x) = classifyingVertex (F.obj x) :=
  (Topology.basedClassifyingMap F x).point

private theorem pointClassifyingMap {Z : Type v} [TopologicalSpace Z]
    (f : C(B C, Z)) (c : C) {z : Z} (p : Path (f (classifyingVertex c)) z) :
    ∃ g : BasedMap (classifyingVertex c) z, g.map.Homotopic f := by
  let x := classifyingVertex c
  let : CWStructure (Topology.realization.obj (nerve C)) :=
    Topology.realizationCWStructure (nerve C)
  obtain ⟨A, hA⟩ := Topology.realizationVertexSubcomplex (X := nerve C) (nerveEquiv.symm c)
  let K : (f.comp (subcomplexInclusion A)).Homotopy (ContinuousMap.const A z) :=
    { toFun := fun a => p a.1
      continuous_toFun := p.continuous.comp continuous_fst
      map_zero_left := fun a => by
        have ha : a.val = x := by
          exact mem_singleton_iff.mp ((Set.ext_iff.mp hA a.val).mp a.property)
        exact p.source.trans (congrArg f ha.symm)
      map_one_left := fun _ => p.target }
  obtain ⟨g, G, hG⟩ := cwHomotopyExtension (Topology.realization.obj (nerve C)) Z A f _ K
  have hx : x ∈ A.carrier := by
    rw [hA]
    exact mem_singleton x
  exact ⟨⟨g, (G.apply_one x).symm.trans ((hG 1 ⟨x, hx⟩).trans p.target)⟩, ⟨G.symm⟩⟩

end ClassifyingSpaces

section Translations

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

private theorem firstTranslation_inverse (L : E) :
    HasHomotopyInverse (classifyingMap (firstTranslation L)) := by
  refine ⟨classifyingMap (secondTranslation L), ?_, ?_⟩
  · rw [← classifyingMap_comp, ← classifyingMap_id]
    exact (Topology.classifyingNatTrans (Stabilization.commonFirstSecond L)).symm
  · rw [← classifyingMap_comp, ← classifyingMap_id]
    exact (Topology.classifyingNatTrans (Stabilization.commonSecondFirst L)).symm

private theorem secondTranslation_inverse (P : E) :
    HasHomotopyInverse (classifyingMap (secondTranslation P)) := by
  refine ⟨classifyingMap (firstTranslation P), ?_, ?_⟩
  · rw [← classifyingMap_comp, ← classifyingMap_id]
    exact (Topology.classifyingNatTrans (Stabilization.commonSecondFirst P)).symm
  · rw [← classifyingMap_comp, ← classifyingMap_id]
    exact (Topology.classifyingNatTrans (Stabilization.commonFirstSecond P)).symm

private def translatePair (L P : E) : Fractions E ⥤ Fractions E :=
  firstTranslation L ⋙ secondTranslation P

private theorem translatePair_inverse (L P : E) :
    HasHomotopyInverse (classifyingMap (translatePair L P)) := by
  rw [translatePair, classifyingMap_comp]
  exact homotopyInverse_comp _ _ (firstTranslation_inverse L) (secondTranslation_inverse P)

end Translations

section HomotopyGroups

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

private theorem higherInduced_homotopic [HSpace Y] {x : X}
    {f g : BasedMap x (HSpace.e : Y)} (h : f.map.Homotopic g.map) (n : ℕ) :
    higherInduced n f = higherInduced n g := by
  obtain ⟨H⟩ := h
  let e : Y := HSpace.e
  let l : BasedMap e e := ⟨HSpace.hmul.comp ((ContinuousMap.const Y e).prodMk
    (ContinuousMap.id Y)), HSpace.hmul_e_e⟩
  let r : BasedMap e e := ⟨HSpace.hmul.comp ((ContinuousMap.id Y).prodMk
    (ContinuousMap.const Y e)), HSpace.hmul_e_e⟩
  let p : Path e e :=
    ((H.evalAt x).map l.map.continuous).cast
      ((congrArg l.map f.point).trans l.point).symm
      ((congrArg l.map g.point).trans l.point).symm
  obtain ⟨T, hT⟩ := higherBasepointTransport n Y e e p
  have unitCube (m : BasedMap e e) (hm : m.BasedHomotopy (PointedMap.id e))
      (a : CubeMap (n + 1) e) : cubeClass (cubeMap m a) = cubeClass a := by
    have hi := higherBasedHomotopy n Y Y e e m (PointedMap.id e) ⟨hm⟩
    rw [← higherInducedFormula, hi, higherInduced_id]
    rfl
  have hId (a : CubeMap (n + 1) e) : T (cubeClass a) = cubeClass a := by
    let b := cubeMap r a
    have hb : cubeClass b = cubeClass a := unitCube r HSpace.hmulE a
    have hp (t : I) : p t = HSpace.hmul (e, H (t, x)) := rfl
    have hm : MovingCubeHomotopy p b b :=
      { toFun := fun q => HSpace.hmul (a q.2, H (q.1, x))
        continuous_toFun := HSpace.hmul.continuous.comp
          ((a.val.continuous.comp continuous_snd).prodMk
            (H.continuous.comp (continuous_fst.prodMk continuous_const)))
        map_zero_left := fun z => by
          change HSpace.hmul (a z, H (0, x)) = HSpace.hmul (a z, e)
          rw [H.apply_zero, f.point]
        map_one_left := fun z => by
          change HSpace.hmul (a z, H (1, x)) = HSpace.hmul (a z, e)
          rw [H.apply_one, g.point]
        boundary := fun t z hz => by
          change HSpace.hmul (a z, H (t, x)) = p t
          rw [GenLoop.boundary a z hz, hp] }
    simpa only [hb] using hT b b ⟨hm⟩
  ext c
  obtain ⟨a, rfl⟩ := cubeClass_surjective c
  have hm : MovingCubeHomotopy p (cubeMap l (cubeMap f a)) (cubeMap l (cubeMap g a)) :=
    { toFun := fun q => l.map (H (q.1, a q.2))
      continuous_toFun := l.map.continuous.comp (H.continuous.comp
        (continuous_fst.prodMk (a.val.continuous.comp continuous_snd)))
      map_zero_left := fun z => congrArg l.map (H.apply_zero (a z))
      map_one_left := fun z => congrArg l.map (H.apply_one (a z))
      boundary := fun t z hz => by
        change l.map (H (t, a z)) = l.map (H (t, x))
        rw [GenLoop.boundary a z hz] }
  rw [higherInducedFormula, higherInducedFormula]
  simpa only [unitCube l HSpace.eHmul, hId] using hT _ _ ⟨hm⟩

end HomotopyGroups

section DiscreteFibers

variable {X Y Z K : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace K] [DiscreteTopology K]

private abbrev Fiber (d : X → K) (k : K) := {x : X // d x = k}

private theorem continuous_of_discrete_fibers {d : X → K} (hd : Continuous d)
    {f : X → Y} (h : ∀ k, Continuous (fun x : Fiber d k => f x)) : Continuous f := by
  apply continuous_of_cover_nhds (s := fun k => d ⁻¹' {k})
  · intro x
    exact ⟨d x, ((isOpen_discrete {d x}).preimage hd).mem_nhds rfl⟩
  · intro k
    exact continuousOn_iff_continuous_domRestrict.mpr (h k)

private theorem homotopy_preserves_degree (d : C(Y, K)) {f g : C(X, Y)} (H : f.Homotopy g)
    (x : X) (t : I) : d (H (t, x)) = d (f x) := by
  have h := PreconnectedSpace.constant (α := I) inferInstance
    (d.continuous.comp (H.evalAt x).continuous) (x := t) (y := 0)
  exact h.trans (congrArg d (H.apply_zero x))

private def restrictToFiber (f : C(X, Y)) (d : C(X, K)) (e : C(Y, K))
    (hf : ∀ x, e (f x) = d x) (k : K) : C(Fiber d k, Fiber e k) :=
  ⟨fun x => ⟨f x, (hf x).trans x.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem restrictToFiber_inverse (f : C(X, Y)) (d : C(X, K)) (e : C(Y, K))
    (hf : ∀ x, e (f x) = d x) (k : K) (h : HasHomotopyInverse f) :
    HasHomotopyInverse (restrictToFiber f d e hf k) := by
  obtain ⟨g, ⟨hl⟩, ⟨hr⟩⟩ := h
  have hg (y : Y) : d (g y) = e y :=
    (hf (g y)).symm.trans ((homotopy_preserves_degree e hr y 1).symm.trans
      (congrArg e (hr.apply_one y)))
  refine ⟨restrictToFiber g e d hg k, ⟨?_⟩, ⟨?_⟩⟩
  · refine
      { toFun := fun p => ⟨hl (p.1, p.2.val), (homotopy_preserves_degree d hl p.2 p.1).trans
          ((hg (f p.2)).trans ((hf p.2).trans p.2.property))⟩
        continuous_toFun := (hl.continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext (hl.apply_zero x)
        map_one_left := fun x => Subtype.ext (hl.apply_one x) }
  · refine
      { toFun := fun p => ⟨hr (p.1, p.2.val), (homotopy_preserves_degree e hr p.2 p.1).trans
          ((hf (g p.2)).trans ((hg p.2).trans p.2.property))⟩
        continuous_toFun := (hr.continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext (hr.apply_zero x)
        map_one_left := fun x => Subtype.ext (hr.apply_one x) }

private def assemblingMap (d : C(X, K)) (f : ∀ k, C(Y, Fiber d k)) : C(K × Y, X) :=
  ⟨fun p => f p.1 p.2, by
    apply continuous_of_discrete_fibers continuous_fst
    intro k
    refine (continuous_subtype_val.comp ((f k).continuous.comp
      (continuous_snd.comp continuous_subtype_val))).congr ?_
    intro p
    change (f k p.val.2).val = (f p.val.1 p.val.2).val
    cases p with
    | mk p hp => cases hp; rfl⟩

private theorem assemblingMap_inverse (d : C(X, K)) (f : ∀ k, C(Y, Fiber d k))
    (h : ∀ k, HasHomotopyInverse (f k)) : HasHomotopyInverse (assemblingMap d f) := by
  classical
  choose g hl hr using h
  let G : C(X, K × Y) := ⟨fun x => (d x, g (d x) ⟨x, rfl⟩),
    d.continuous.prodMk (continuous_of_discrete_fibers d.continuous (fun k => by
      refine (g k).continuous.congr ?_
      rintro ⟨x, hx⟩
      change g k ⟨x, hx⟩ = g (d x) ⟨x, rfl⟩
      subst k
      rfl))⟩
  have g_eq (x : X) (k : K) (hk : d x = k) :
      g (d x) ⟨x, rfl⟩ = g k ⟨x, hk⟩ := by
    subst k
    rfl
  let H (k : K) := (hl k).some
  let J (k : K) := (hr k).some
  refine ⟨G, ⟨?_⟩, ⟨?_⟩⟩
  · refine
      { toFun := fun p => (p.2.1, H p.2.1 (p.1, p.2.2))
        continuous_toFun := (continuous_fst.comp continuous_snd).prodMk ?_
        map_zero_left := by
          rintro ⟨k, y⟩
          have hk := (f k y).property
          change (k, H k (0, y)) = (d (f k y), g (d (f k y)) ⟨(f k y).val, rfl⟩)
          rw [(H k).apply_zero]
          exact Prod.ext hk.symm (g_eq _ _ hk).symm
        map_one_left := by
          rintro ⟨k, y⟩
          exact Prod.ext rfl ((H k).apply_one y) }
    apply continuous_of_discrete_fibers (continuous_fst.comp continuous_snd)
    intro k
    refine ((H k).continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))).congr ?_
    rintro ⟨p, hp⟩
    change p.2.1 = k at hp
    subst k
    rfl
  · refine
      { toFun := fun p => (J (d p.2) (p.1, ⟨p.2, rfl⟩)).val
        continuous_toFun := ?_
        map_zero_left := fun x => congrArg Subtype.val ((J (d x)).apply_zero ⟨x, rfl⟩)
        map_one_left := fun x => congrArg Subtype.val ((J (d x)).apply_one ⟨x, rfl⟩) }
    apply continuous_of_discrete_fibers (d.continuous.comp continuous_snd)
    intro k
    let j : Fiber (d ∘ Prod.snd : I × X → K) k → Fiber d k :=
      fun p => ⟨p.val.2, p.property⟩
    have cj : Continuous j :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    refine (continuous_subtype_val.comp ((J k).continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk cj))).congr ?_
    rintro ⟨p, hp⟩
    change d p.2 = k at hp
    subst k
    rfl

end DiscreteFibers

open private weakEquivalence_of_homotopyInverse from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

section RingSpace

variable (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)]

local instance : TopologicalSpace (Specs.KZero R) := ⊥
local instance : DiscreteTopology (Specs.KZero R) := ⟨rfl⟩

private def fractionDegree (e : PiZero (FractionSpace R) ≃ KZero R) :
    C(FractionSpace R, Specs.KZero R) :=
  ⟨fun x => e (ZerothHomotopy.mk x), by
    apply continuous_discrete_rng.mpr
    intro k
    obtain ⟨x, hx⟩ := ZerothHomotopy.mk_surjective (e.symm k)
    have hs : (fun x => e (ZerothHomotopy.mk x)) ⁻¹' {k} = pathComponent x := by
      ext y
      change e (ZerothHomotopy.mk y) = k ↔ y ∈ pathComponent x
      rw [← e.apply_symm_apply k, ← hx, e.apply_eq_iff_eq]
      exact ⟨fun h => (Quotient.exact h).symm, fun h => Quotient.sound h.symm⟩
    rw [hs]
    let : CWStructure (FractionSpace R) := Topology.realizationCWStructure _
    let : LocallyPathConnectedSpace (FractionSpace R) := (Topology.cwCoveringConditions _).1
    exact IsOpen.pathComponent x⟩

private theorem fractionDegree_zero (e : PiZero (FractionSpace R) ≃ KZero R)
    (he : ∀ L P : Projectives R, e (component (Specs.C07.pair L P)) =
      KZero.of (realizedProjective P) - KZero.of (realizedProjective L)) :
    pathComponent (classifyingVertex (zeroPair R)) =
      {x | fractionDegree R e x = (0 : KZero R)} := by
  have h₀ : e (component (zeroPair R)) = 0 := by
    rw [he, sub_self]
  ext x
  change Joined (classifyingVertex (zeroPair R)) x ↔ e (ZerothHomotopy.mk x) = 0
  rw [← h₀, e.apply_eq_iff_eq]
  exact ⟨fun h => Quotient.sound h.symm, fun h => (Quotient.exact h).symm⟩

private theorem fractionDegree_translate (e : PiZero (FractionSpace R) ≃ KZero R)
    (he : ∀ L P : Projectives R, e (component (Specs.C07.pair L P)) =
      KZero.of (realizedProjective P) - KZero.of (realizedProjective L))
    (hv : ∀ c, ∃ X : ProjectiveFractions R, component X = c)
    (L P : Projectives R) (x : FractionSpace R) :
    (fractionDegree R e (classifyingMap (translatePair L P) x) : KZero R) =
      (fractionDegree R e x : KZero R) +
        (KZero.of (realizedProjective P) - KZero.of (realizedProjective L)) := by
  obtain ⟨X, hX⟩ := hv (ZerothHomotopy.mk x)
  have hp : Specs.C07.pair (X.obj false) (X.obj true) = X := by
    ext b
    cases b <;> rfl
  let t := classifyingMap (translatePair L P)
  change e (piZeroMap t (ZerothHomotopy.mk x)) = e (ZerothHomotopy.mk x) + _
  rw [← hX, ← hp]
  change e (ZerothHomotopy.mk (t (classifyingVertex (Specs.C07.pair (X.obj false) (X.obj true))))) = _
  rw [classifyingMap_vertex]
  have ht : (translatePair L P).obj (Specs.C07.pair (X.obj false) (X.obj true)) =
      Specs.C07.pair (L ⊞ X.obj false) (P ⊞ X.obj true) := by
    ext b
    cases b <;> rfl
  rw [ht]
  change e (component (Specs.C07.pair (L ⊞ X.obj false) (P ⊞ X.obj true))) =
    e (component (Specs.C07.pair (X.obj false) (X.obj true))) + _
  rw [he, he]
  have ha (A B : Projectives R) : KZero.of (realizedProjective (A ⊞ B)) =
      KZero.of (realizedProjective A) + KZero.of (realizedProjective B) := by
    change MonoidCompletion.of (projectiveClasses R (isoClass (A ⊞ B))) = _
    rw [isoClass_add, map_add, map_add]
    rfl
  rw [ha, ha]
  abel

private def zeroFiber (e : PiZero (FractionSpace R) ≃ KZero R)
    (he : ∀ L P : Projectives R, e (component (Specs.C07.pair L P)) =
      KZero.of (realizedProjective P) - KZero.of (realizedProjective L)) :
    ZeroComponent R ≃ₜ Fiber (fractionDegree R e) (0 : KZero R) :=
  Homeomorph.setCongr (fractionDegree_zero R e he)

private theorem componentTranslation_exists (e : PiZero (FractionSpace R) ≃ KZero R)
    (he : ∀ L P : Projectives R, e (component (Specs.C07.pair L P)) =
      KZero.of (realizedProjective P) - KZero.of (realizedProjective L))
    (hv : ∀ c, ∃ X : ProjectiveFractions R, component X = c)
    (k : Specs.KZero R) :
    ∃ m : C(ZeroComponent R, Fiber (fractionDegree R e) k),
      HasHomotopyInverse m ∧
        ∀ _ : k = (0 : KZero R), ∀ x, (m x).val = x.val := by
  classical
  by_cases h : k = (0 : KZero R)
  · subst k
    exact ⟨zeroFiber R e he, homeomorph_hasHomotopyInverse _, fun _ _ => rfl⟩
  obtain ⟨X, hX⟩ := hv (e.symm k)
  have hp : Specs.C07.pair (X.obj false) (X.obj true) = X := by
    ext b
    cases b <;> rfl
  have hk : KZero.of (realizedProjective (X.obj true)) -
      KZero.of (realizedProjective (X.obj false)) = k := by
    rw [← he, hp, hX, e.apply_symm_apply]
  let t := classifyingMap (translatePair (X.obj false) (X.obj true))
  let d := fractionDegree R e
  let d' : C(FractionSpace R, Specs.KZero R) :=
    ⟨fun x => (d x : KZero R) + k, (continuous_of_discreteTopology
      (f := fun j : Specs.KZero R => (j : KZero R) + k)).comp d.continuous⟩
  have ht (x : FractionSpace R) : d (t x) = d' x := by
    exact (fractionDegree_translate R e he hv _ _ x).trans
      (congrArg (fun j : KZero R => (d x : KZero R) + j) hk)
  let j : Fiber d (0 : KZero R) ≃ₜ Fiber d' k :=
    Homeomorph.setCongr (by
      ext x
      change (d x : KZero R) = 0 ↔ (d x : KZero R) + k = k
      exact ⟨fun h => by rw [h, zero_add],
        fun h => add_right_cancel (h.trans (zero_add k).symm)⟩)
  let z : C(ZeroComponent R, Fiber d (0 : KZero R)) := zeroFiber R e he
  let j' : C(Fiber d (0 : KZero R), Fiber d' k) := j
  exact ⟨(restrictToFiber t d' d ht k).comp (j'.comp z),
    homotopyInverse_comp _ _
      (homotopyInverse_comp _ _ (homeomorph_hasHomotopyInverse _) (homeomorph_hasHomotopyInverse _))
      (restrictToFiber_inverse t d' d ht k (translatePair_inverse _ _)),
    fun hk => (h hk).elim⟩

private theorem higherInduced_componentInclusion (n : ℕ) :
    Function.Bijective (higherInduced n
      (⟨(componentInclusion R).hom, rfl⟩ : BasedMap (zeroPoint R)
        (classifyingVertex (zeroPair R)))) := by
  let i : BasedMap (zeroPoint R) (classifyingVertex (zeroPair R)) :=
    ⟨(componentInclusion R).hom, rfl⟩
  let : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  let o : UnitCube (n + 1) := fun _ => 0
  have ho : o ∈ CubeBoundary (n + 1) := ⟨0, Or.inl rfl⟩
  constructor
  · intro a b hab
    obtain ⟨a, rfl⟩ := cubeClass_surjective a
    obtain ⟨b, rfl⟩ := cubeClass_surjective b
    rw [higherInducedFormula, higherInducedFormula] at hab
    obtain ⟨H⟩ := (higherClassEquality _ _ _ _ _).mp hab
    have hb : H (0, o) = classifyingVertex (zeroPair R) :=
      (H.apply_zero o).trans (GenLoop.boundary (cubeMap i a) o ho)
    have hm (p : I × UnitCube (n + 1)) :
        H p ∈ pathComponent (classifyingVertex (zeroPair R)) := by
      have h := (PathConnectedSpace.joined ((0 : I), o) p).map H.continuous
      rwa [hb] at h
    exact (higherClassEquality _ _ _ _ _).mpr ⟨{
      toFun := fun p => ⟨H p, hm p⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := fun t => Subtype.ext (H.apply_zero t)
      map_one_left := fun t => Subtype.ext (H.apply_one t)
      prop' := fun t z hz => Subtype.ext (H.eq_fst t hz) }⟩
  · intro a
    obtain ⟨a, rfl⟩ := cubeClass_surjective a
    have hm (t : UnitCube (n + 1)) : a t ∈ pathComponent (classifyingVertex (zeroPair R)) := by
      have h : Joined (a o) (a t) := (PathConnectedSpace.joined o t).map a.val.continuous
      rwa [GenLoop.boundary a o ho] at h
    let b : CubeMap (n + 1) (zeroPoint R) :=
      ⟨⟨fun t => ⟨a t, hm t⟩, a.val.continuous.subtype_mk _⟩,
        fun t ht => Subtype.ext (GenLoop.boundary a t ht)⟩
    exact ⟨cubeClass b, (higherInducedFormula n _ _ _ _ i b).trans
      (congrArg cubeClass (by ext t; rfl))⟩

private theorem pointedBijective {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (n : ℕ) (f : BasedMap x y) (h : IsWeakHomotopyEquivalence f.map) :
    Function.Bijective (higherInduced n f) := by
  obtain ⟨f, hf⟩ := f
  cases hf
  exact h.2 n x

private theorem comparisonAtFreeZero (A : ProjectiveModel R)
    (c : Specs.SplitExactComparison.Comparison A.split) (hzero : IsZero (freeObject R 0)) :
    ∃ g : BasedMap (classifyingVertex (zeroPair R)) (KBasepoint A.exact),
      g.map.Homotopic c.toLoops.map := by
  let p : Path (classifyingVertex (zeroPair R))
      (Specs.SplitExactComparison.fractionZero (E := Projectives R)) :=
    Topology.classifyingEdge (Slots.isoArrow fun b => by
      cases b <;> exact hzero.iso (isZero_zero _))
  let q : Path (c.toLoops.map (classifyingVertex (zeroPair R))) (KBasepoint A.exact) :=
    (p.map c.toLoops.map.continuous).cast rfl c.toLoops.point.symm
  exact pointClassifyingMap c.toLoops.map (zeroPair R) q

private theorem productComparison_exists (A : ProjectiveModel R) (M : PlusPair R)
    (d : FreeStabilizationSpec.Comparison R) (F : BasedMap M.point (zeroPoint R))
    (hF : Compares M d F) (c : Specs.SplitExactComparison.Comparison A.split)
    (hcomp : componentCompletion.{u}) :
    ∃ C : ProductComparison A M F, C.stabilized = c := by
  classical
  obtain ⟨e, he, _, _, hv⟩ := hcomp (E := Projectives R)
  let degree := e.trans (projectiveCompletion R).toEquiv
  have hd (L P : Projectives R) : degree (component (Specs.C07.pair L P)) =
      KZero.of (realizedProjective P) - KZero.of (realizedProjective L) := by
    change projectiveCompletion R (e (component (Specs.C07.pair L P))) = _
    rw [he]
    exact projectiveCompletion_pair R L P
  choose T hT hz using componentTranslation_exists R degree hd hv
  let δ := fractionDegree R degree
  let f (k : Specs.KZero R) := (T k).comp F.map
  let b := assemblingMap δ f
  have hb : HasHomotopyInverse b :=
    assemblingMap_inverse δ f (fun k => homotopyInverse_comp _ _ hF.2.2.2.2.2 (hT k))
  obtain ⟨g, hg⟩ := comparisonAtFreeZero R A c d.zeroFree
  have hginv : HasHomotopyInverse g.map := homotopyInverse_of_homotopic hg c.toLoops_inverse
  let i : BasedMap (zeroPoint R) (classifyingVertex (zeroPair R)) :=
    ⟨(componentInclusion R).hom, rfl⟩
  let z := g.comp (i.comp F)
  have hinv : HasHomotopyInverse (g.map.comp b) := homotopyInverse_comp _ _ hb hginv
  have hs (x : M.space) : b ((0 : KZero R), x) = i.map (F.map x) :=
    hz _ rfl (F.map x)
  have hz' : z.map.Homotopic
      (c.toLoops.map.comp ((componentInclusion R).hom.comp F.map)) :=
    hg.comp (ContinuousMap.Homotopic.refl _)
  have hgroup (n : ℕ) : Function.Bijective (higherInduced n z) := by
    have G : IsWeakHomotopyEquivalence g.map :=
      (Topology.whiteheadCompatibility _).mp (weakEquivalence_of_homotopyInverse _ hginv)
    have FI : IsWeakHomotopyEquivalence F.map :=
      (Topology.whiteheadCompatibility _).mp
        (weakEquivalence_of_homotopyInverse _ hF.2.2.2.2.2)
    dsimp only [z]
    rw [higherInduced_comp, higherInduced_comp, MonoidHom.coe_comp, MonoidHom.coe_comp]
    exact (pointedBijective n g G).comp
      ((higherInduced_componentInclusion R n).comp (pointedBijective n F FI))
  refine ⟨{ stabilized := c
            degree := degree
            degree_pair := hd
            product := g.map.comp b
            product_inverse := hinv
            product_degree := ?_
            atZero := z
            zero_slice := ?_
            zero_formula := hz'
            group := fun n => MulEquiv.ofBijective _ (hgroup n)
            group_formula := fun _ => rfl }, rfl⟩
  · intro k x
    have hk : degree (ZerothHomotopy.mk (b (k, x))) = k := (f k x).property
    change piZeroMap g.map (ZerothHomotopy.mk (b (k, x))) = _
    have hk' := degree.injective (hk.trans (degree.apply_symm_apply k).symm)
    exact (congrFun (higherComponents.2 _ _ _ _ hg) _).trans
      (congrArg (piZeroMap c.toLoops.map) hk')
  · let j : C(M.space, Specs.KZero R × M.space) :=
      ⟨fun x => (0, x), continuous_const.prodMk continuous_id⟩
    change ((g.map.comp b).comp j).Homotopic z.map
    have h : (g.map.comp b).comp j = z.map :=
      ContinuousMap.ext fun x => congrArg g.map (hs x)
    rw [h]

end RingSpace

section Naturality

open Specs.SplitExactComparison (IsFractionMap)

variable {E D : Type u} [SmallCategory E] [SmallCategory D]
  [Preadditive E] [Preadditive D] [HasFiniteBiproducts E] [HasFiniteBiproducts D]

private theorem fractionMap_unique {F : E ⥤ D} [F.Additive]
    {G H : Fractions E ⥤ Fractions D} (g : IsFractionMap F G) (h : IsFractionMap F H) :
    G = H := by
  obtain ⟨hg, hmG⟩ := g
  obtain ⟨hh, hmH⟩ := h
  refine CategoryTheory.Functor.ext (F := G) (G := H)
    (fun X => (hg X).trans (hh X).symm) ?_
  intro X Y f
  refine Quotient.inductionOn f fun a => ?_
  have h1 := hmG a
  have h2 := hmH a
  have eq := h1.trans h2.symm
  have eq' := congrArg (fun k => eqToHom (hg X) ≫ k ≫ eqToHom (hg Y).symm) eq
  simpa [Category.assoc] using eq'

variable {R S : Type u} [Ring R] [Ring S]
  [HasFiniteBiproducts (Projectives R)] [HasFiniteBiproducts (Projectives S)]

private theorem exact_of_scalar (A : ProjectiveModel R) (B : ProjectiveModel S)
    {f : R →+* S} (a : ScalarExtension R f) :
    Specs.C01.isExactFunctorValue A.exact B.exact a.projectives := by
  let := a.additive
  refine ⟨a.additive, fun {T} h => (B.split _).mpr ?_⟩
  obtain ⟨s⟩ := (A.split T).mp h
  exact ⟨s.map a.projectives⟩

private theorem scalar_isFractionMap {f : R →+* S} (a : ScalarExtension R f) :
    let := a.additive
    IsFractionMap a.projectives a.fractions := by
  let := a.additive
  refine ⟨a.onObjects, fun {X Y} t => ?_⟩
  rw [a.onArrows t]
  simp

private theorem zeroComparison_natural
    {A : ProjectiveModel R} {B : ProjectiveModel S}
    {M : PlusPair R} {N : PlusPair S}
    {d : FreeStabilizationSpec.Comparison R} {e : FreeStabilizationSpec.Comparison S}
    {F : BasedMap M.point (zeroPoint R)} {G : BasedMap N.point (zeroPoint S)}
    (C : ProductComparison A M F) (D : ProductComparison B N G)
    {f : R →+* S} (a : ScalarComparison A B M N d e F G f)
    (h : (a.q.space.map.comp C.stabilized.toLoops.map).Homotopic
      (D.stabilized.toLoops.map.comp (classifyingMap a.scalar.fractions))) :
    ∀ n, (D.group n).toMonoidHom.comp (higherInduced n a.plus) =
      (higherInduced n a.q.space).comp (C.group n).toMonoidHom := by
  let i := (componentInclusion R).hom
  let j := (componentInclusion S).hom
  let t := classifyingMap a.scalar.fractions
  have hs : j.comp a.scalar.onZeroComponent.map = t.comp i :=
    congrArg TopCat.Hom.hom a.scalar.componentComparison
  have h₀ := (ContinuousMap.Homotopic.refl a.q.space.map).comp C.zero_formula
  have h₁ := h.comp (ContinuousMap.Homotopic.refl (i.comp F.map))
  have h₂ := (ContinuousMap.Homotopic.refl (D.stabilized.toLoops.map.comp j)).comp
    a.plus_natural.homotopic
  have h₃ := D.zero_formula.symm.comp (ContinuousMap.Homotopic.refl a.plus.map)
  have H : (a.q.space.map.comp C.atZero.map).Homotopic (D.atZero.map.comp a.plus.map) := by
    apply h₀.trans
    rw [← ContinuousMap.comp_assoc]
    refine h₁.trans ?_
    have heq : (D.stabilized.toLoops.map.comp t).comp (i.comp F.map) =
        (D.stabilized.toLoops.map.comp j).comp (a.scalar.onZeroComponent.map.comp F.map) := by
      apply ContinuousMap.ext
      intro x
      exact congrArg D.stabilized.toLoops.map (DFunLike.congr_fun hs (F.map x)).symm
    rw [heq]
    apply h₂.trans
    simpa only [ContinuousMap.comp_assoc] using h₃
  intro n
  rw [C.group_formula, D.group_formula, ← higherInduced_comp, ← higherInduced_comp]
  exact higherInduced_homotopic H.symm n

end Naturality

/-- The ring comparison assuming the split exact space comparison. -/
theorem ringQuillenComparison_conditional.{w}
    (split : Specs.SplitExactComparison.splitExactComparison.{w}) :
    Specs.RingQuillenComparison.ringQuillenComparison.{w} := by
  classical
  obtain ⟨comparison, Q, _, natural⟩ := split
  obtain ⟨M, d, homology, F, plus, compares, plus_formula, _, _, naturalPlus⟩ :=
    Plus.stabilizationPlusComparison_exists.{w}
  let A (R : Type w) [Ring R] [HasFiniteBiproducts (Projectives R)] :=
    Classical.choice (projectiveModel_exists R)
  let hC (R : Type w) [Ring R] [HasFiniteBiproducts (Projectives R)] :=
    productComparison_exists R (A R) (M R) (d R) (F R) (compares R)
      (comparison (A R).exact (A R).split) StabilizationHomology.componentCompletion
  let C (R : Type w) [Ring R] [HasFiniteBiproducts (Projectives R)] := (hC R).choose
  refine ⟨A, M, d, F, C, fun R _ _ => ⟨homology R, compares R⟩, ?_⟩
  intro R S _ _ _ _ f
  obtain ⟨a, hfree, hplus⟩ := naturalPlus f
  let ex := exact_of_scalar (A R) (A S) a
  let T : ScalarComparison (A R) (A S) (M R) (M S) (d R) (d S) (F R) (F S) f :=
    ⟨a, ex, Q ex, plus f, plus_formula f, hfree, hplus⟩
  refine ⟨T, zeroComparison_natural (C R) (C S) T ?_⟩
  rw [(hC R).choose_spec, (hC S).choose_spec]
  obtain ⟨G, hG, h⟩ := natural (A R).split (A S).split ex
  have same : G = a.fractions := by
    let : a.projectives.Additive := a.additive
    exact fractionMap_unique hG (scalar_isFractionMap a)
  subst G
  exact h

end KTheoryFoundations.RingQuillenComparison

universe v8_closure_23b21c494fc32f23_u0
theorem _root_.«KTheoryFoundations».«RingQuillenComparison».«ringQuillenComparison» : _root_.«KTheoryFoundations».«Specs».«RingQuillenComparison».«ringQuillenComparison».{v8_closure_23b21c494fc32f23_u0} :=
  @_root_.«KTheoryFoundations».«RingQuillenComparison».«ringQuillenComparison_conditional».{v8_closure_23b21c494fc32f23_u0} (@_root_.«KTheoryFoundations».«SplitExactComparison».«splitExactComparison».{v8_closure_23b21c494fc32f23_u0})
