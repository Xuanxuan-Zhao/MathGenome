import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.QuillenLocalization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.SerreCommaTransport
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKZero
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.FiberGroups
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenB
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Homotopy.HSpaces

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory Simplicial Topology ZeroObject unitInterval Topology.Homotopy

noncomputable section

universe u

namespace KTheoryFoundations.QuillenLocalization

open Specs.D04 TopologyModelSpec FiberGroupSpec
open QuillenKSpace (exactMaps)
open ExactStructure (abelianExactStructure)
open MarkedQuotientObjects (quotientExactFunctor subcategoryExactFunctor)
open P202Specs.Topology (PointedMap)

attribute [local instance] Abelian.hasFiniteBiproducts

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

private theorem basedMap_ext {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} {a b : BasedMap x y} (h : a.map = b.map) : a = b := by
  cases a
  cases b
  cases h
  rfl

private theorem pi_map_comp {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {x : X} {y : Y} {z : Z} (f : BasedMap x y) (g : BasedMap y z) (n : ℕ) (p : PiSucc n x) :
    piSuccMap n (g.comp f) p = piSuccMap n g (piSuccMap n f p) :=
  Quotient.inductionOn' p (fun _ => rfl)

private theorem based_weak_bijective {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f : BasedMap x y) (h : IsWeakEquivalence f.map) (n : ℕ) :
    Function.Bijective (piSuccMap n f) := by
  obtain ⟨f, hf⟩ := f
  subst y
  exact h.2 n x

private def exactSequence {W X Y : Type u}
    [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
    {w : W} {x : X} {y : Y} {i : BasedMap w x} {s : BasedMap x y}
    (c : BasedMap w (fiberBasepoint s))
    (hc : IsWeakEquivalence c.map)
    (hp : (projection s).map.comp c.map = i.map)
    (hzero : Function.Surjective (piSuccMap 0 s)) : ExactSequence (i := i) c := by
  let e (n : ℕ) : PiSucc n w ≃* PiSucc n (fiberBasepoint s) :=
    MulEquiv.ofBijective (piSuccMap n c) (based_weak_bijective c hc n)
  have he (n : ℕ) (v : PiSucc n w) :
      piSuccMap n (projection s) (e n v) = piSuccMap n i v := by
    change piSuccMap n (projection s) (piSuccMap n c v) = _
    exact (pi_map_comp c (projection s) n v).symm.trans
      (congrArg (fun m => piSuccMap n m v) (basedMap_ext hp))
  refine ⟨fun n => (e n).symm.toMonoidHom.comp (FiberGroups.boundaryMap s n),
    fun n p => (e n).apply_symm_apply _, ?_, ?_, ?_, hzero⟩
  · intro n v
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_eq,
      MulEquiv.map_one] using (FiberGroups.exactHomotopyGroups s n).1 v
  · intro n v
    rw [← he, (FiberGroups.exactHomotopyGroups s n).2.1]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_eq]
  · intro n v
    rw [(FiberGroups.exactHomotopyGroups s n).2.2]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(e n).symm p, (he n _).symm.trans (by rw [MulEquiv.apply_symm_apply])⟩
    · rintro ⟨p, rfl⟩
      exact ⟨e n p, he n p⟩

theorem boundaryNatural : BoundaryNatural.{u} := by
  intro W X Y W' X' Y' _ _ _ _ _ _ w x y w' x' y' i s i' s' c c'
    L L' hc' a b d h hh n v
  have L_formula (v) : piSuccMap n c (L.boundary n v) = FiberGroups.boundaryMap s n v :=
    Quotient.inductionOn' v (L.boundary_on_cubes n)
  have L'_formula (v) : piSuccMap n c' (L'.boundary n v) = FiberGroups.boundaryMap s' n v :=
    Quotient.inductionOn' v (L'.boundary_on_cubes n)
  apply hc' n
  rw [← pi_map_comp d c' n]
  have hh' : c'.comp d = (squareFiberMap a b h).comp c := basedMap_ext hh.symm
  rw [hh', pi_map_comp, L_formula, L'_formula]
  exact DFunLike.congr_fun (FiberGroups.boundaryMap_natural a b h n) v

section Grothendieck

variable {A D : Type u} [SmallCategory A] [Abelian A] [SmallCategory D] [Abelian D]
  {EA : ExactStructure A} {ED : ExactStructure D}
  {s : A ⥤ D} (hs : EA.IsExactFunctor ED s) [s.EssSurj]

private theorem relationMap_surjective :
    Function.Surjective (ExactKZero.map.{u,u} EA ED s hs) := by
  let H := ExactKZero.map.{u,u} EA ED s hs
  intro y
  refine Quotient.inductionOn' y ?_
  intro q
  change QuotientAddGroup.mk' _ q ∈ H.range
  induction q using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero]; exact H.range.zero_mem
  | of c =>
    obtain ⟨Y, rfl⟩ := ExactKZeroPresentation.objectClass_surjective c
    exact ⟨ExactKZero.ofObj EA (s.objPreimage Y),
      (ExactKZero.map_ofObj EA ED s hs _).trans (ExactKZero.ofObj_iso ED (s.objObjPreimageIso Y))⟩
  | neg q h => rw [map_neg]; exact H.range.neg_mem h
  | add p q hp hq => rw [map_add]; exact H.range.add_mem hp hq

private theorem groupMap_surjective_zero :
    Function.Surjective (piSuccMap 0 (exactMaps hs).bq) := by
  obtain ⟨e, _, he⟩ := QuillenKZero.comparison.{u,u}
  intro y
  obtain ⟨q, rfl⟩ := (e ED).surjective y
  obtain ⟨p, hp⟩ := relationMap_surjective hs q.toAdd
  refine ⟨e EA (Multiplicative.ofAdd p), ?_⟩
  change (exactMaps hs).group 0 _ = _
  rw [he]
  exact congrArg (fun t => e ED (Multiplicative.ofAdd t)) hp

end Grothendieck

open private classifyingMap classifyingMap_comp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
open private classifyingEdge_id classifyingEdge_heq zeroHomSubsingleton
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace
open private weak_of_homotopic from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenA
open private weakEquivalence_of_homotopyInverse from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
open private weakComp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenB

private theorem classifying_weak_of_equiv {C D : Type u} [SmallCategory C] [SmallCategory D]
    (e : C ≌ D) : IsWeakEquivalence (classifyingMap e.functor) :=
  weakEquivalence_of_homotopyInverse _ (Topology.classifyingEquivalence e)

private theorem classifying_weak_of_iso {C D : Type u} [SmallCategory C] [SmallCategory D]
    {F G : C ⥤ D} (e : F ≅ G) (h : IsWeakEquivalence (classifyingMap F)) :
    IsWeakEquivalence (classifyingMap G) :=
  weak_of_homotopic (Topology.classifyingNatTrans e.hom) h

private def commaNaturality {C D : Type u} [SmallCategory C] [SmallCategory D]
    {F G : C ⥤ D} (e : F ≅ G) {x y : D} (a : x ⟶ y) :
    StructuredArrow.map (T := F) a ⋙ (StructuredArrow.mapNatIso (S := x) e).functor ≅
      (StructuredArrow.mapNatIso (S := y) e).functor ⋙ StructuredArrow.map (T := G) a :=
  NatIso.ofComponents
    (fun z => StructuredArrow.isoMk (Iso.refl _) (by
      change ((a ≫ z.hom) ≫ e.hom.app z.right) ≫ G.map (𝟙 _) =
        a ≫ (z.hom ≫ e.hom.app z.right)
      simp [Category.assoc]))
    (fun _ => StructuredArrow.hom_ext _ _ (by simp))

private theorem transport_of_iso {C D : Type u} [SmallCategory C] [SmallCategory D]
    {F G : C ⥤ D} (e : F ≅ G)
    (h : ∀ {x y : D} (a : x ⟶ y),
      IsWeakEquivalence (classifyingMap (StructuredArrow.map (T := F) a))) {x y : D} (a : x ⟶ y) :
    IsWeakEquivalence (classifyingMap (StructuredArrow.map (T := G) a)) := by
  have h₁ := classifying_weak_of_equiv (StructuredArrow.mapNatIso (S := x) e)
  have h₂ := classifying_weak_of_equiv (StructuredArrow.mapNatIso (S := y) e)
  have hcomp := classifying_weak_of_iso (commaNaturality e a)
    (by rw [classifyingMap_comp]; exact weakComp (h a) h₁)
  rw [classifyingMap_comp] at hcomp
  let E := StructuredArrow.mapNatIso (S := y) e
  have h₃ := weakComp (classifying_weak_of_equiv E.symm) hcomp
  have H : (classifyingMap (E.inverse ⋙ E.functor ⋙ StructuredArrow.map (T := G) a)).Homotopic
      (classifyingMap (StructuredArrow.map (T := G) a)) :=
    Topology.classifyingNatTrans
      ((Functor.associator _ _ _).inv ≫
        Functor.whiskerRight E.counitIso.hom _ ≫ (Functor.leftUnitor _).hom)
  rw [classifyingMap_comp, classifyingMap_comp] at H
  exact weak_of_homotopic H h₃

private def remark {B C D : Type u} [SmallCategory B] [SmallCategory C] [SmallCategory D]
    {F : C ⥤ D} {y : D} (J : B ⥤ StructuredArrow y F) {G : B ⥤ C}
    (e : J ⋙ StructuredArrow.proj y F ≅ G) : B ⥤ StructuredArrow y F where
  obj b := StructuredArrow.mk ((J.obj b).hom ≫ F.map (e.hom.app b))
  map {b b'} f := StructuredArrow.homMk (G.map f) (by
    change ((J.obj b).hom ≫ F.map (e.hom.app b)) ≫ F.map (G.map f) =
      (J.obj b').hom ≫ F.map (e.hom.app b')
    simp only [Category.assoc, ← Functor.map_comp]
    rw [← e.hom.naturality f, F.map_comp, ← Category.assoc]
    exact congrArg (· ≫ F.map (e.hom.app b')) (StructuredArrow.w (J.map f)))
  map_id b := StructuredArrow.hom_ext _ _ (G.map_id b)
  map_comp f g := StructuredArrow.hom_ext _ _ (G.map_comp f g)

private def remarkIso {B C D : Type u} [SmallCategory B] [SmallCategory C] [SmallCategory D]
    {F : C ⥤ D} {y : D} (J : B ⥤ StructuredArrow y F) {G : B ⥤ C}
    (e : J ⋙ StructuredArrow.proj y F ≅ G) : J ≅ remark J e :=
  NatIso.ofComponents (fun b => StructuredArrow.isoMk (e.app b) rfl)
    (fun f => StructuredArrow.hom_ext _ _ (e.hom.naturality f))

private theorem base_path_constant {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) (y : D) (a : StructuredArrow y F)
    (ha : F.obj a.right = y) (hm : HEq a.hom (𝟙 y))
    (c : C(classifyingSpace.obj (Cat.of (StructuredArrow y F)),
      HomotopyFiber (classifyingMap F) (classifyingVertex y)))
    (hc : ∀ z : realization.obj (nerve (StructuredArrow y F) ⊗ Δ[1]),
      (c (realization.map (fst (nerve (StructuredArrow y F)) Δ[1]) z)).val.2
        (unitInterval.symm ((SSet.stdSimplex.toTopObjIsoI.hom
          (realization.map (snd (nerve (StructuredArrow y F)) Δ[1]) z)).down)) =
        realization.map (QuillenBSpec.commaCylinder F y) z) (t : I) :
    (c (classifyingVertex a)).val.2 t = classifyingVertex y := by
  let A := StructuredArrow y F
  let a₁ : (nerve A) _⦋1⦌ := (nerve.edgeMk (𝟙 a)).edge
  let g : (Δ[1] : SSet.{u}) ⟶ nerve A ⊗ Δ[1] := lift (SSet.yonedaEquiv.symm a₁) (𝟙 _)
  let w := SSet.stdSimplex.toTopObjIsoI.inv (ULift.up (unitInterval.symm t))
  have hfst : realization.map (fst (nerve A) Δ[1]) (realization.map g w) =
      classifyingVertex a := by
    rw [← TopCat.comp_app, ← Functor.map_comp, lift_fst]
    exact classifyingEdge_id a _
  have hsnd : realization.map (snd (nerve A) Δ[1]) (realization.map g w) = w := by
    rw [← TopCat.comp_app, ← Functor.map_comp, lift_snd]
    exact ConcreteCategory.congr_hom (realization.map_id _) _
  specialize hc (realization.map g w)
  rw [hfst, hsnd] at hc
  have ht : (SSet.stdSimplex.toTopObjIsoI.hom w).down =
      unitInterval.symm t := congrArg ULift.down
    ((TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI.{u}).apply_symm_apply _)
  rw [ht, unitInterval.symm_symm] at hc
  rw [hc, ← TopCat.comp_app, ← Functor.map_comp]
  have h : g ≫ QuillenBSpec.commaCylinder F y = SSet.yonedaEquiv.symm (nerve.edgeMk a.hom).edge := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hg : SSet.yonedaEquiv g =
        (a₁, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋1⦌)) := by
      change (g.app _ _ : (nerve A) _⦋1⦌ × (Δ[1] : SSet.{u}) _⦋1⦌) = _
      apply Prod.ext
      · exact Equiv.apply_symm_apply SSet.yonedaEquiv a₁
      · rfl
    rw [hg]
    refine ComposableArrows.ext₁ rfl rfl ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change ComposableArrows.hom (((SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋1⦌))).toOrderHom.monotone.functor.prod' a₁) ⋙
      Functor.uncurry.obj (ComposableArrows.mk₁ (QuillenBSpec.commaTransformation F y))) = a.hom
    change a.hom ≫ F.map (𝟙 a.right) = a.hom
    simp
  rw [h]
  exact (classifyingEdge_heq rfl ha hm (unitInterval.symm t)).trans
    (classifyingEdge_id y _)

section Loops

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} {y : Y}

private def translateLoop (p : Loops x) : C(Loops x, Loops x) :=
  ⟨p.trans, continuous_const.path_trans continuous_id⟩

private theorem homotopy_reparam_family {Z : Type u} [TopologicalSpace Z]
    (p : C(Z, Loops x)) (r : C(I, I)) (h0 : r 0 = 0) (h1 : r 1 = 1) :
    p.Homotopic ⟨fun z => (p z).reparam r r.continuous h0 h1, by
      apply Path.continuous_uncurry_iff.mp
      exact (continuous_eval.comp ((p.continuous.comp continuous_fst).prodMk
        (r.continuous.comp continuous_snd)))⟩ := by
  let H (z : I × Z) := (Path.Homotopy.reparam (p z.2) r r.continuous h0 h1).eval z.1
  refine ⟨⟨⟨H, ?_⟩, fun z => Path.Homotopy.eval_zero _, fun z => Path.Homotopy.eval_one _⟩⟩
  apply Path.continuous_uncurry_iff.mp
  let θ (q : (I × Z) × I) : I :=
    ⟨(unitInterval.symm q.1.1 : ℝ) * q.2 + (q.1.1 : ℝ) * (r q.2 : ℝ),
      convex_Icc (0 : ℝ) 1 q.2.2 (r q.2).2
        (unitInterval.nonneg (unitInterval.symm q.1.1))
        (unitInterval.nonneg q.1.1) (by simp)⟩
  have hθ : Continuous θ := by
    apply Continuous.subtype_mk
    change Continuous (fun q : (I × Z) × I =>
      (unitInterval.symm q.1.1 : ℝ) * q.2 + (q.1.1 : ℝ) * (r q.2 : ℝ))
    fun_prop
  exact continuous_eval.comp ((p.continuous.comp (continuous_snd.comp continuous_fst)).prodMk hθ)

private theorem translateLoop_inverse_homotopy (p q : Loops x)
    (H : (p.trans q).Homotopic (Path.refl x)) :
    ((translateLoop p).comp (translateLoop q)).Homotopic (ContinuousMap.id _) := by
  let r : C(I, I) := ⟨fun t => ⟨Path.Homotopy.transAssocReparamAux t,
    Path.Homotopy.transAssocReparamAux_mem_I t⟩, by fun_prop⟩
  have r0 : r 0 = 0 := Subtype.ext Path.Homotopy.transAssocReparamAux_zero
  have r1 : r 1 = 1 := Subtype.ext Path.Homotopy.transAssocReparamAux_one
  let k := (translateLoop p).comp (translateLoop q)
  have he : (⟨fun z => (k z).reparam r r.continuous r0 r1, by
      apply Path.continuous_uncurry_iff.mp
      exact continuous_eval.comp ((k.continuous.comp continuous_fst).prodMk
        (r.continuous.comp continuous_snd))⟩ : C(Loops x, Loops x)) = translateLoop (p.trans q) := by
    ext z : 1
    exact (Path.Homotopy.trans_assoc_reparam p q z).symm
  have hk := homotopy_reparam_family k r r0 r1
  rw [he] at hk
  obtain ⟨H⟩ := H
  have hH : Continuous H.eval := Path.continuous_uncurry_iff.mp H.continuous
  have hcancel : (translateLoop (p.trans q)).Homotopic (translateLoop (Path.refl x)) :=
    ⟨⟨⟨fun z => (H.eval z.1).trans z.2,
      (hH.comp continuous_fst).path_trans continuous_snd⟩,
      fun z => congrArg (·.trans z) H.eval_zero, fun z => congrArg (·.trans z) H.eval_one⟩⟩
  have hunit : (translateLoop (Path.refl x)).Homotopic (ContinuousMap.id _) :=
    ⟨⟨⟨fun z => Path.delayReflLeft z.1 z.2, Path.continuous_delayReflLeft⟩,
      Path.delayReflLeft_zero, Path.delayReflLeft_one⟩⟩
  exact hk.trans (hcancel.trans hunit)

private theorem translateLoop_weak (p : Loops x) : IsWeakEquivalence (translateLoop p) :=
  weakEquivalence_of_homotopyInverse _ ⟨translateLoop p.symm,
    translateLoop_inverse_homotopy _ _ ⟨(Path.Homotopy.reflSymmTrans p).symm⟩,
    translateLoop_inverse_homotopy _ _ ⟨(Path.Homotopy.reflTransSymm p).symm⟩⟩

private theorem bijective_along_path (f : C(X, Y)) {a b : X} (d : Path a b) (n : ℕ)
    (ha : Function.Bijective (piSuccMap n (⟨f, rfl⟩ : BasedMap a (f a)))) :
    Function.Bijective (piSuccMap n (⟨f, rfl⟩ : BasedMap b (f b))) := by
  open P202Specs.Topology in
  let fa : PointedMap X Y a (f a) := ⟨f, rfl⟩
  let fb : PointedMap X Y b (f b) := ⟨f, rfl⟩
  obtain ⟨e, he⟩ := P202.Topology.higherBasepointTransport n X a b d
  obtain ⟨e', he'⟩ := P202.Topology.higherBasepointTransport n Y (f a) (f b) (d.map f.continuous)
  have heq : ∀ p : P202Specs.Topology.HigherPi (n + 1) X a,
      P202Specs.Topology.higherInduced n fb (e p) =
        e' (P202Specs.Topology.higherInduced n fa p) := by
    intro p
    obtain ⟨p, rfl⟩ := P202.Topology.cubeClass_surjective p
    obtain ⟨q, ⟨H⟩⟩ := P202.Topology.movingCubeLift n X a b d p
    rw [he p q ⟨H⟩]
    apply (he' (P202Specs.Topology.cubeMap fa p) (P202Specs.Topology.cubeMap fb q) ?_).symm
    exact ⟨{
      toHomotopy :=
        { toFun := fun z => f (H.toHomotopy z)
          continuous_toFun := f.continuous.comp H.toHomotopy.continuous
          map_zero_left := fun z => congrArg f (H.toHomotopy.apply_zero z)
          map_one_left := fun z => congrArg f (H.toHomotopy.apply_one z) }
      boundary := fun t z hz => congrArg f (H.boundary t z hz) }⟩
  have hac : Function.Bijective (P202Specs.Topology.higherInduced n fa) :=
    (MulOpposite.opEquiv.bijective.comp ha).comp MulOpposite.opEquiv.symm.bijective
  have hbc : Function.Bijective (P202Specs.Topology.higherInduced n fb) :=
    (Function.Bijective.of_comp_iff _ e.bijective).mp
      (show Function.Bijective (fun p => P202Specs.Topology.higherInduced n fb (e p)) by
        simp only [heq]; exact e'.bijective.comp hac)
  exact (MulOpposite.opEquiv.symm.bijective.comp hbc).comp MulOpposite.opEquiv.bijective

private theorem loopMap_weak (f : BasedMap x y) (hf : IsWeakEquivalence f.map) :
    IsWeakEquivalence (loopMap f).map := by
  have h₀ := (FiberGroups.loopComponentEquiv y).bijective.comp (based_weak_bijective f hf 0)
  have h₀' : Function.Bijective (piZeroMap (loopMap f).map) := by
    have h : (FiberGroups.loopComponentEquiv y) ∘ (piSuccMap 0 f) =
        piZeroMap (loopMap f).map ∘ FiberGroups.loopComponentEquiv x :=
      funext (FiberGroups.loopComponentEquiv_natural f)
    apply (Function.Bijective.of_comp_iff _ (FiberGroups.loopComponentEquiv x).bijective).mp
    rw [← h]
    exact h₀
  refine ⟨h₀', fun n p => ?_⟩
  let g := (loopMap f).map
  let e₀ := loopBasepoint x
  let e₁ := loopBasepoint y
  have hg : Function.Bijective (piSuccMap n (loopMap f)) := by
    have h : (FiberGroups.shiftMulEquiv y n) ∘ (piSuccMap (n+1) f) =
        piSuccMap n (loopMap f) ∘ FiberGroups.shiftMulEquiv x n :=
      funext (FiberGroups.shiftMulEquiv_natural f n)
    apply (Function.Bijective.of_comp_iff _ (FiberGroups.shiftMulEquiv x n).bijective).mp
    rw [← h]
    exact (FiberGroups.shiftMulEquiv y n).bijective.comp (based_weak_bijective f hf (n+1))
  have hgP : ∀ q r, g (q.trans r) = (g q).trans (g r) := by
    intro q r
    apply Path.ext
    funext t
    change f.map ((q.trans r) t) = ((g q).trans (g r)) t
    simp only [Path.trans_apply]
    split_ifs <;> rfl
  let a₀ : BasedMap e₀ (p.trans e₀) := ⟨translateLoop p, rfl⟩
  let b₀ : BasedMap e₁ (g (p.trans e₀)) := ⟨translateLoop (g p), by
    change (g p).trans e₁ = g (p.trans e₀)
    rw [hgP, (loopMap f).point]⟩
  let f₀ : BasedMap (p.trans e₀) (g (p.trans e₀)) := ⟨g, rfl⟩
  have hs : f₀.comp a₀ = b₀.comp (loopMap f) := basedMap_ext
    (ContinuousMap.ext (fun q => hgP p q))
  have hb : Function.Bijective (piSuccMap n b₀) :=
    based_weak_bijective b₀ (translateLoop_weak (g p)) n
  have ha : Function.Bijective (piSuccMap n a₀) :=
    based_weak_bijective a₀ (translateLoop_weak p) n
  have hf₀ : Function.Bijective (piSuccMap n f₀) := by
    apply (Function.Bijective.of_comp_iff _ ha).mp
    have hs' : piSuccMap n f₀ ∘ piSuccMap n a₀ = piSuccMap n b₀ ∘ piSuccMap n (loopMap f) :=
      funext fun q => (pi_map_comp a₀ f₀ n q).symm.trans
        ((congrArg (fun m => piSuccMap n m q) hs).trans (pi_map_comp (loopMap f) b₀ n q))
    rw [hs']
    exact hb.comp hg
  let H := Path.Homotopy.transRefl p
  exact bijective_along_path g ⟨⟨H.eval, Path.continuous_uncurry_iff.mp H.continuous⟩,
    H.eval_zero, H.eval_one⟩ n hf₀

end Loops

section Serre

open SerreQuotient
open QuillenCategory
open Specs.C04 (qZero)

variable {A : Type u} [SmallCategory A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]

local notation "EA" => (abelianExactStructure A)
local notation "EB" => (abelianExactStructure (Subcategory P))
local notation "ED" => (abelianExactStructure (Quotient P))
local notation "inc" => exactMaps (subcategoryExactFunctor P)
local notation "loc" => exactMaps (quotientExactFunctor P)
local notation "Qs" => (QuillenCategory.map (quotientExactFunctor P))
local notation "Qi" => (QuillenCategory.map (subcategoryExactFunctor P))

private theorem pointed_transport {x y : QuillenCategory ED} (a : x ⟶ y) :
    IsWeakEquivalence (classifyingMap (StructuredArrow.map (T := (loc).q.pointed) a)) := by
  apply transport_of_iso (loc).q.comparison (a := a)
  rintro ⟨V'⟩ ⟨V⟩ b
  exact SerreCommaTransport.commaTransport P (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (induced_map (quotientExactFunctor P)) b

private theorem lift_to_comma :
    ∃ J : QuillenCategory EB ⥤ StructuredArrow (qZero ED) (loc).q.pointed,
      J ⋙ StructuredArrow.proj _ (loc).q.pointed = (inc).q.pointed ∧
      (∀ b, IsIso (J.obj b).hom) ∧ IsWeakEquivalence (classifyingMap J) := by
  obtain ⟨e, he⟩ := MarkedQuotientObjects.zeroMarkingEquivalence P
  let inc₀ := MarkedQuotientObjects.inclusion Qs (0 : Quotient P)
  let E := StructuredArrow.mapNatIso (S := qZero ED) (loc).q.comparison
  let J := e.functor ⋙ inc₀ ⋙ E.functor
  have hJ : J ⋙ StructuredArrow.proj _ (loc).q.pointed = Qi := he
  let α : J ⋙ StructuredArrow.proj _ (loc).q.pointed ≅ (inc).q.pointed :=
    eqToIso hJ ≪≫ (inc).q.comparison
  have hJweak : IsWeakEquivalence (classifyingMap J) := by
    dsimp only [J]
    rw [classifyingMap_comp, classifyingMap_comp]
    exact weakComp (classifying_weak_of_equiv e)
      (weakComp (MarkedQuotientObjects.quotientMarkingWeakEquivalence P 0)
        (classifying_weak_of_equiv E))
  refine ⟨remark J α, rfl, ?_, classifying_weak_of_iso (remarkIso J α) hJweak⟩
  intro b
  have : IsIso (e.functor.obj b).obj.hom := (e.functor.obj b).property
  change IsIso (((e.functor.obj b).obj.hom ≫ (loc).q.comparison.hom.app _) ≫
    (loc).q.pointed.map (α.hom.app b))
  infer_instance

private theorem delooping :
    ∃ (J : QuillenCategory EB ⥤ StructuredArrow (qZero ED) (loc).q.pointed)
      (_hJ : J ⋙ StructuredArrow.proj _ (loc).q.pointed = (inc).q.pointed),
      (∀ b, IsIso (J.obj b).hom) ∧
      ∃ c : BasedMap (Specs.C04.zeroVertex EB) (fiberBasepoint (loc).bq),
        IsWeakEquivalence c.map ∧
        (fiberProjection (loc).bq.map (Specs.C04.zeroVertex ED)).comp c.map = (inc).bq.map ∧
        ∀ z : realization.obj (nerve (StructuredArrow (qZero ED) (loc).q.pointed) ⊗ Δ[1]),
          ∀ b : Specs.C04.BQ EB,
          realization.map (fst _ (Δ[1] : SSet)) z = classifyingMap J b →
          (c.map b).val.2 (unitInterval.symm ((SSet.stdSimplex.toTopObjIsoI.hom
            (realization.map (snd _ (Δ[1] : SSet)) z)).down)) =
              realization.map (QuillenBSpec.commaCylinder (loc).q.pointed _) z := by
  obtain ⟨J, hJ, hmark, hweak⟩ := lift_to_comma P
  obtain ⟨c, hc, hp, hpath⟩ := QuillenB.quillenB (loc).q.pointed
    (pointed_transport P) (qZero ED)
  have hproj : ∀ b,
      (c (classifyingMap J b)).val.1 = (inc).bq.map b := by
    intro b
    rw [hp]
    change ((classifyingMap (StructuredArrow.proj _ (loc).q.pointed)).comp (classifyingMap J)) b = _
    rw [← classifyingMap_comp, hJ]
    rfl
  let cB : BasedMap (Specs.C04.zeroVertex EB) (fiberBasepoint (loc).bq) :=
    ⟨c.comp (classifyingMap J), by
      apply Subtype.ext
      apply Prod.ext
      · exact (hproj _).trans (inc).bq.point
      · ext t
        let a := J.obj (qZero EB)
        have haR : a.right = qZero EA :=
          (congrArg (fun G : QuillenCategory EB ⥤ QuillenCategory EA => G.obj (qZero EB)) hJ).trans
            (inc).q.point_eq
        have ha : (loc).q.pointed.obj a.right = qZero ED :=
          (congrArg (loc).q.pointed.obj haR).trans (loc).q.point_eq
        have hh (q : QuillenCategory ED) (g : qZero ED ⟶ q) (h : q = qZero ED) :
            HEq g (𝟙 (qZero ED)) := by
          subst q
          letI := zeroHomSubsingleton (A := ED) (ExactStructure.isZero_zeroObject ED) (ExactStructure.isZero_zeroObject ED)
          exact heq_of_eq (Subsingleton.elim _ _)
        have hpoint : classifyingMap J (classifyingVertex (qZero EB)) = classifyingVertex a :=
          (Topology.basedClassifyingMap J (qZero EB)).point
        exact (congrArg (fun z => (c z).val.2 t) hpoint).trans
          (base_path_constant _ _ a ha (hh _ a.hom ha) c hpath t)⟩
  refine ⟨J, hJ, hmark, cB, weakComp hweak hc, ContinuousMap.ext hproj, ?_⟩
  intro z b hz
  change (c (classifyingMap J b)).val.2 _ = _
  exact (congrArg (fun x => (c x).val.2 _) hz).symm.trans (hpath z)

private theorem localizationModel : Nonempty (SerreModel P) := by
  obtain ⟨J, hJ, hmark, c, hc, hp, hpath⟩ := delooping P
  obtain ⟨e, he₀, he₁, he₂⟩ := FiberGroups.loopFiberComparison (loc).bq
  let d : BasedMap (Specs.C04.KBasepoint EB) (fiberBasepoint (loopMap (loc).bq)) :=
    ⟨(⟨e, e.continuous⟩ : C(_, _)).comp (loopMap c).map,
      (congrArg e (loopMap c).point).trans he₀⟩
  refine ⟨⟨EA, EB, ED, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
    subcategoryExactFunctor P, quotientExactFunctor P, inc, loc, ?_⟩⟩
  refine ⟨J, hJ, hmark, c, hc, hp, hpath, d, ?_, ?_, ?_, ?_⟩
  · exact weakComp (loopMap_weak c hc) ((Topology.whiteheadCompatibility _).2
      (P202.Topology.homeomorph_weakHomotopyEquivalence e))
  · apply ContinuousMap.ext
    intro p
    apply Path.ext
    funext t
    exact (he₁ ((loopMap c).map p) t).trans
      (DFunLike.congr_fun hp (p t))
  · exact fun p t r => he₂ ((loopMap c).map p) t r
  · exact exactSequence c hc hp (groupMap_surjective_zero (quotientExactFunctor P))

end Serre

theorem localization : Localization.{u} := by
  intro A _ _ P _
  exact ⟨_, localizationModel P⟩

open private exact_of_preserves from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.MarkedQuotientObjects

theorem pairActionExists : PairActionExists.{u} := by
  intro A A' _ _ _ _ P _ P' _ _ _ M N F h hF
  letI := SerreQuotient.subcategoryAbelian P
  letI := SerreQuotient.subcategoryAbelian P'
  have hF' : ExactStructure.IsExactFunctor M.ambient N.ambient F := hF
  letI : F.Additive := hF'.additive
  obtain ⟨hlim, hcolim⟩ := ((Functor.exact_tfae F).out 1 4).mp (fun S hS =>
    (N.ambient_usual _).mp (hF'.map_conflation ((M.ambient_usual _).mpr hS)))
  letI := hlim
  letI := hcolim
  let R := restrict F h
  let i := SerreQuotient.inclusion P
  let i' := SerreQuotient.inclusion P'
  letI : PreservesFiniteLimits i := (SerreQuotient.inclusion_exact P).1
  letI : PreservesFiniteColimits i := (SerreQuotient.inclusion_exact P).2
  letI : PreservesFiniteLimits (R ⋙ i') := inferInstanceAs (PreservesFiniteLimits (i ⋙ F))
  letI : PreservesFiniteColimits (R ⋙ i') := inferInstanceAs (PreservesFiniteColimits (i ⋙ F))
  letI := preservesFiniteLimits_of_reflects_of_preserves R i'
  letI := preservesFiniteColimits_of_reflects_of_preserves R i'
  have hR : ExactStructure.IsExactFunctor M.sub N.sub R :=
    exact_of_preserves M.sub_usual N.sub_usual R
  let s := SerreQuotient.s P
  let s' := SerreQuotient.s P'
  have hinverts : P.isoModSerre.IsInvertedBy (F ⋙ s') := by
    intro X Y f hf
    obtain ⟨hk, hc⟩ := (P.isoModSerre_iff f).mp hf
    change IsIso (s'.map (F.map f))
    exact (SerreQuotient.isIso_map_iff P' (F.map f)).2
      ⟨P'.prop_of_iso (PreservesKernel.iso F f) (h _ hk),
       P'.prop_of_iso (PreservesCokernel.iso F f) (h _ hc)⟩
  let G := Localization.lift (F ⋙ s') hinverts s
  let e : s ⋙ G ≅ F ⋙ s' := Localization.fac _ hinverts _
  letI : PreservesFiniteLimits (s ⋙ G) := preservesFiniteLimits_of_natIso e.symm
  letI : PreservesFiniteColimits (s ⋙ G) := preservesFiniteColimits_of_natIso e.symm
  letI := (ObjectProperty.SerreClassLocalization.preservesFiniteLimits_comp_iff s P G).1
    (inferInstance : PreservesFiniteLimits (s ⋙ G))
  letI := (ObjectProperty.SerreClassLocalization.preservesFiniteColimits_comp_iff s P G).1
    (inferInstance : PreservesFiniteColimits (s ⋙ G))
  have hG : ExactStructure.IsExactFunctor M.quot N.quot G :=
    exact_of_preserves M.quot_usual N.quot_usual G
  exact ⟨⟨G, e, hR, hG, exactMaps hF', exactMaps hR, exactMaps hG⟩⟩

open private exact_comp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenCategory
open private induced_eq_map from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.MarkedQuotientObjects
open private piSuccMap_of_homotopy piSuccMap_comp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace

section HomotopySquares

variable {X Y X' Y' : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y'] {x : X} {y : Y} {x' : X'} {y' : Y'}
  {f : BasedMap x y} {g : BasedMap x' y'}
  (a : BasedMap x x') (b : BasedMap y y')
  (H : (g.map.comp a.map).HomotopyRel (b.map.comp f.map) {x})

/-- The path appended at the beginning of a fiber path by a homotopy square. -/
private abbrev squarePath (p : HomotopyFiber f.map y) : Path (g.map (a.map p.val.1)) y' :=
  (H.toHomotopy.evalAt p.val.1).trans ((fiberPath p).map b.map.continuous |>.cast rfl b.point.symm)

private def homotopyFiberMap : BasedMap (fiberBasepoint f) (fiberBasepoint g) where
  map := ⟨fun p => ⟨(a.map p.val.1, (squarePath a b H p).toContinuousMap),
    (squarePath a b H p).source, (squarePath a b H p).target⟩, by
    apply Continuous.subtype_mk
    refine (a.map.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk ?_
    apply ContinuousMap.continuous_of_continuous_uncurry
    refine Path.trans_continuous_family
      (fun p : HomotopyFiber f.map y => H.toHomotopy.evalAt p.val.1) ?_
      (fun p => (fiberPath p).map b.map.continuous |>.cast rfl b.point.symm) ?_
    · exact H.continuous.comp (continuous_snd.prodMk
        ((continuous_fst.comp continuous_subtype_val).comp continuous_fst))
    · exact b.map.continuous.comp (continuous_eval.comp
        (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd))⟩
  point := by
    apply Subtype.ext
    apply Prod.ext a.point
    ext t
    change (squarePath a b H (fiberBasepoint f)) t = y'
    rw [Path.trans_apply]
    split_ifs
    · exact (H.eq_fst _ (Set.mem_singleton x)).trans ((congrArg g.map a.point).trans g.point)
    · exact b.point

private theorem homotopyFiberMap_insertion :
    ((homotopyFiberMap a b H).comp (loopsToFiber f)).map.HomotopicRel
      ((loopsToFiber g).comp (loopMap b)).map {loopBasepoint y} := by
  let k := loopMap b
  let h (p : I × Loops y) :=
    (loopsToFiber g).map (Path.delayReflLeft p.1 (k.map p.2))
  have hh (p : Loops y) :
      h (0,p) = (homotopyFiberMap a b H).map ((loopsToFiber f).map p) := by
    apply Subtype.ext
    apply Prod.ext a.point.symm
    ext t
    change Path.delayReflLeft 0 (k.map p) t = (squarePath a b H ((loopsToFiber f).map p)) t
    rw [Path.delayReflLeft_zero]
    simp only [Path.trans_apply]
    split_ifs
    · exact ((H.eq_fst _ (Set.mem_singleton x)).trans ((congrArg g.map a.point).trans g.point)).symm
    · rfl
  refine ⟨{
    toHomotopy :=
      { toFun := h
        continuous_toFun := (loopsToFiber g).map.continuous.comp
          (Path.continuous_delayReflLeft.comp (continuous_fst.prodMk (k.map.continuous.comp continuous_snd)))
        map_zero_left := hh
        map_one_left := fun p => congrArg (loopsToFiber g).map (Path.delayReflLeft_one (k.map p)) }
    prop' := ?_ }⟩
  rintro t _ rfl
  have hk := k.point
  have hr : Path.delayReflLeft t (Path.refl y') = Path.refl y' := by
    ext s
    rfl
  change h (t, loopBasepoint y) = (homotopyFiberMap a b H).map ((loopsToFiber f).map (loopBasepoint y))
  rw [← hh]
  exact (congrArg (loopsToFiber g).map ((congrArg (Path.delayReflLeft t) hk).trans hr)).trans
    (congrArg (loopsToFiber g).map ((congrArg (Path.delayReflLeft 0) hk).trans (by
      rw [Path.delayReflLeft_zero, Path.refl_trans_refl]))).symm

private theorem homotopyBoundary_natural (n : ℕ) :
    (piSuccMap n (homotopyFiberMap a b H)).comp (FiberGroups.boundaryMap f n) =
      (FiberGroups.boundaryMap g n).comp (piSuccMap (n + 1) b) := by
  have he := piSuccMap_of_homotopy (homotopyFiberMap_insertion a b H) n
  rw [piSuccMap_comp, piSuccMap_comp] at he
  ext p
  change piSuccMap n (homotopyFiberMap a b H)
    (piSuccMap n (loopsToFiber f) (FiberGroups.shiftMulEquiv y n p)) = _
  rw [← MonoidHom.comp_apply (piSuccMap n (homotopyFiberMap a b H)),
    he, MonoidHom.comp_apply, ← FiberGroups.shiftMulEquiv_natural b]
  rfl

end HomotopySquares

section ExactSquares

variable {C D E H : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E] [SmallCategory H]
  [Preadditive C] [Preadditive D] [Preadditive E] [Preadditive H]
  [HasFiniteBiproducts C] [HasFiniteBiproducts D] [HasFiniteBiproducts E]
  [HasFiniteBiproducts H]
  {EC : ExactStructure C} {ED : ExactStructure D} {EE : ExactStructure E} {EH : ExactStructure H}
  {F : C ⥤ D} {G : D ⥤ H} {F' : C ⥤ E} {G' : E ⥤ H}
  {hF : EC.IsExactFunctor ED F} {hG : ED.IsExactFunctor EH G}
  {hF' : EC.IsExactFunctor EE F'} {hG' : EE.IsExactFunctor EH G'}

open Specs.C04 (ExactMaps qZero zeroVertex)

private def pointedSquareIso (e : F ⋙ G ≅ F' ⋙ G')
    (f : ExactMaps hF) (g : ExactMaps hG) (f' : ExactMaps hF') (g' : ExactMaps hG') :
    f.q.pointed ⋙ g.q.pointed ≅ f'.q.pointed ⋙ g'.q.pointed := by
  let hFG := exact_comp hF hG
  let hFG' := exact_comp hF' hG'
  let nat := QuillenCategory.mapNatIso hFG hFG' e
  exact (NatIso.hcomp f.q.comparison g.q.comparison).symm ≪≫
    eqToIso (congrArg₂ (· ⋙ ·) (induced_eq_map f.q.underlying_induced)
      (induced_eq_map g.q.underlying_induced)) ≪≫
    eqToIso (QuillenCategory.map_comp hF hG hFG).symm ≪≫ nat ≪≫
    eqToIso (QuillenCategory.map_comp hF' hG' hFG') ≪≫
    eqToIso (congrArg₂ (· ⋙ ·) (induced_eq_map f'.q.underlying_induced)
      (induced_eq_map g'.q.underlying_induced)).symm ≪≫
    (NatIso.hcomp f'.q.comparison g'.q.comparison)

private theorem basedSquareHomotopy (e : F ⋙ G ≅ F' ⋙ G')
    (f : ExactMaps hF) (g : ExactMaps hG) (f' : ExactMaps hF') (g' : ExactMaps hG') :
    ((g.bq).comp f.bq).map.HomotopicRel ((g'.bq).comp f'.bq).map {zeroVertex EC} := by
  let Q := f.q.pointed ⋙ g.q.pointed
  let Q' := f'.q.pointed ⋙ g'.q.pointed
  let eQ := pointedSquareIso e f g f' g'
  have hQ : Q.obj (qZero EC) = qZero EH :=
    (congrArg g.q.pointed.obj f.q.point_eq).trans g.q.point_eq
  have hQ' : Q'.obj (qZero EC) = qZero EH :=
    (congrArg g'.q.pointed.obj f'.q.point_eq).trans g'.q.point_eq
  have h₁ : classifyingMap Q = ((g.bq).comp f.bq).map := by
    rw [classifyingMap_comp]
    exact congrArg₂ ContinuousMap.comp g.bq_formula.symm f.bq_formula.symm
  have h₂ : classifyingMap Q' = ((g'.bq).comp f'.bq).map := by
    rw [classifyingMap_comp]
    exact congrArg₂ ContinuousMap.comp g'.bq_formula.symm f'.bq_formula.symm
  have hh {V W : QuillenCategory EH} (k : V ⟶ W) (hV : V = qZero EH) (hW : W = qZero EH) :
      HEq k (𝟙 (qZero EH)) := by
    subst V W
    letI := zeroHomSubsingleton (A := EH) (X := qZero EH) (Y := qZero EH)
      EH.isZero_zeroObject EH.isZero_zeroObject
    exact heq_of_eq (Subsingleton.elim _ _)
  refine ⟨{ toHomotopy := (QuillenKSpace.classifyingIsoHomotopy eQ).cast h₁ h₂
            prop' := ?_ }⟩
  rintro t _ rfl
  exact (QuillenKSpace.classifyingIsoHomotopy_fixed eQ (qZero EC) (qZero EH) hQ hQ'
    (hh _ hQ hQ') t).trans ((g.bq).comp f.bq).point.symm

private theorem exactSquareGroupMap (e : F ⋙ G ≅ F' ⋙ G')
    (f : ExactMaps hF) (g : ExactMaps hG) (f' : ExactMaps hF') (g' : ExactMaps hG') (n : ℕ) :
    (g.group n).comp (f.group n) = (g'.group n).comp (f'.group n) := by
  rw [g.group_formula, f.group_formula, g'.group_formula, f'.group_formula,
    ← piSuccMap_comp, ← piSuccMap_comp]
  exact piSuccMap_of_homotopy (basedSquareHomotopy e f g f' g') n

end ExactSquares

private theorem serreNaturality_forwardMaps {A A' : Type u}
    [SmallCategory A] [Abelian A] [SmallCategory A'] [Abelian A']
    {P : ObjectProperty A} [P.IsSerreClass] {P' : ObjectProperty A'} [P'.IsSerreClass]
    [HasFiniteBiproducts (Specs.D04Serre.subcategory P)]
    [HasFiniteBiproducts (Specs.D04Serre.subcategory P')]
    (M : SerreModel P) (N : SerreModel P') (F : A ⥤ A')
    (h : ∀ X, P X → P' (F.obj X))
    (hF : Specs.C01.isExactFunctorValue M.ambient N.ambient F)
    (a : PairAction M N F h hF) (n : ℕ) :
    (a.ambientMaps.group n).comp (M.incl.group n) =
      (N.incl.group n).comp (a.subMaps.group n) ∧
    (a.quotientMaps.group n).comp (M.proj.group n) =
      (N.proj.group n).comp (a.ambientMaps.group n) :=
  ⟨exactSquareGroupMap (F := Specs.D04Serre.inclusion P) (G := F)
      (F' := restrict F h) (G' := Specs.D04Serre.inclusion P')
      (Iso.refl _) M.incl a.ambientMaps a.subMaps N.incl n,
    exactSquareGroupMap a.descent M.proj a.quotientMaps a.ambientMaps N.proj n⟩

open private natTransSimplicialCylinder productInverse productInverseCurried productInverse_projection
  realizationMap_const classifyingMap_const from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
open private cylinderPoint cylinderHomotopy cylinder_natural
  productInverse_pair from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenB

section RealizedPrisms

open Convexity

open private standardEdge triangle_simplyConnected from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.EdgePresentation

private abbrev BC (C : Type u) [SmallCategory C] := classifyingSpace.obj (Cat.of C)

/-- The simplicial map classifying a string of natural transformations. -/
private def functorPrism {C D : Type u} [SmallCategory C] [SmallCategory D]
    {n : ℕ} (J : ComposableArrows (C ⥤ D) n) : nerve C ⊗ Δ[n] ⟶ nerve D where
  app _ := ↾fun z => ((SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone.functor.prod' z.1) ⋙
    Functor.uncurry.obj J
  naturality _ _ _ := rfl

private theorem functorPrism_face {C D : Type u} [SmallCategory C] [SmallCategory D]
    {m n : ℕ} (J : ComposableArrows (C ⥤ D) n) (k : ⦋m⦌ ⟶ ⦋n⦌) :
    (𝟙 (nerve C) ⊗ₘ SSet.stdSimplex.map k) ≫ functorPrism J =
      functorPrism (k.toOrderHom.monotone.functor ⋙ J) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  change ((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map k).app d z.2)).toOrderHom.monotone.functor.prod'
    z.1) ⋙ Functor.uncurry.obj J = _
  have hk : SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map k).app d z.2) =
      SSet.stdSimplex.objEquiv z.2 ≫ k := rfl
  rw [hk]
  rfl

private theorem productInverse_map {S T U V : SSet.{u}} (f : S ⟶ U) (g : T ⟶ V)
    (x : realization.obj S) (y : realization.obj T) :
    realization.map (f ⊗ₘ g) (productInverse (x,y)) =
      productInverse (realization.map f x, realization.map g y) := by
  let z := realization.map (f ⊗ₘ g) (productInverse (x,y))
  have h := productInverse_pair x y
  have h₁ : realization.map (fst U V) z = realization.map f x := by
    dsimp only [z]
    rw [← TopCat.comp_app, ← Functor.map_comp, tensorHom_fst, Functor.map_comp, TopCat.comp_app]
    exact congrArg (realization.map f) (congrArg Prod.fst h)
  have h₂ : realization.map (snd U V) z = realization.map g y := by
    dsimp only [z]
    rw [← TopCat.comp_app, ← Functor.map_comp, tensorHom_snd, Functor.map_comp, TopCat.comp_app]
    exact congrArg (realization.map g) (congrArg Prod.snd h)
  exact ((productInverse_projection U V z).symm).trans (congrArg productInverse (Prod.ext h₁ h₂))

private def prismEvaluation {C D : Type u} [SmallCategory C] [SmallCategory D]
    {n : ℕ} (J : ComposableArrows (C ⥤ D) n) :
    C(BC C × StdSimplex ℝ (Fin (n+1)), BC D) := by
  let e := SimplexCategory.toTopHomeo.{u} ⦋n⦌
  letI : T2Space (StdSimplex ℝ (Fin (n+1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  letI : LocallyCompactSpace (realization.obj (Δ[n] : SSet.{u})) :=
    e.locallyCompactSpace_iff.mpr inferInstance
  exact ⟨fun p => realization.map (functorPrism J) (productInverse (p.1,e.symm p.2)),
    (realization.map (functorPrism J)).hom.continuous.comp
      ((ContinuousMap.continuous_uncurry_of_continuous
        (productInverseCurried (nerve C) Δ[n])).comp (continuous_id.prodMap e.symm.continuous))⟩

private theorem prismEvaluation_face {C D : Type u} [SmallCategory C] [SmallCategory D]
    {m n : ℕ} (J : ComposableArrows (C ⥤ D) n) (k : ⦋m⦌ ⟶ ⦋n⦌)
    (b : BC C) (t : StdSimplex ℝ (Fin (m+1))) :
    prismEvaluation J (b, StdSimplex.map k.toOrderHom t) =
      prismEvaluation (k.toOrderHom.monotone.functor ⋙ J) (b,t) := by
  change realization.map (functorPrism J)
    (productInverse (b, ⦋n⦌.toTopHomeo.symm (StdSimplex.map k.toOrderHom t))) = _
  have hk : ⦋n⦌.toTopHomeo.{u}.symm (StdSimplex.map k.toOrderHom t) =
      realization.map (SSet.stdSimplex.map k) (⦋m⦌.toTopHomeo.symm t) :=
    SimplexCategory.toTopHomeo_symm_naturality_apply k t
  rw [hk]
  have hp := productInverse_map (𝟙 (nerve C)) (SSet.stdSimplex.map k) b (⦋m⦌.toTopHomeo.symm t)
  rw [show realization.map (𝟙 (nerve C)) b = b from ConcreteCategory.congr_hom (realization.map_id _) _] at hp
  rw [← hp, ← TopCat.comp_app, ← Functor.map_comp, functorPrism_face]
  rfl

private theorem vertexComparison {C D : Type u} [SmallCategory C] [SmallCategory D]
    {n : ℕ} {J : ComposableArrows (C ⥤ D) n} {c : C} {d : D}
    (h : J ⋙ (evaluation C D).obj c = (Functor.const (Fin (n+1))).obj d)
    (v : StdSimplex ℝ (Fin (n+1))) :
    prismEvaluation J (classifyingVertex c,v) = classifyingVertex d := by
  let k : (Δ[0] : SSet.{u}) ⟶ nerve C := SSet.yonedaEquiv.symm (nerveEquiv.symm c)
  let z := productInverse ((default : realization.obj (Δ[0] : SSet.{u})), ⦋n⦌.toTopHomeo.symm v)
  change realization.map (functorPrism J) (productInverse
    (realization.map k default, ⦋n⦌.toTopHomeo.symm v)) = _
  have hp := productInverse_map k (𝟙 (Δ[n] : SSet.{u})) default (⦋n⦌.toTopHomeo.symm v)
  have hid : realization.map (𝟙 (Δ[n] : SSet.{u})) (⦋n⦌.toTopHomeo.symm v) =
      ⦋n⦌.toTopHomeo.symm v := ConcreteCategory.congr_hom (realization.map_id _) _
  have hp' := hp.trans (congrArg (fun y => productInverse (realization.map k default,y)) hid)
  rw [← hp', ← TopCat.comp_app, ← Functor.map_comp]
  have hs : (k ⊗ₘ 𝟙 (Δ[n] : SSet.{u})) ≫ functorPrism J =
      SSet.const (nerveEquiv.symm d) := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro p
    let R := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone.functor
    have hk : k.app m p.1 = (Functor.const _).obj c := by
      apply CategoryTheory.Functor.ext (fun _ => rfl)
    change (R.prod' (k.app m p.1)) ⋙ Functor.uncurry.obj J = _
    rw [hk]
    have he : (R.prod' ((Functor.const _).obj c)) ⋙ Functor.uncurry.obj J =
        R ⋙ J ⋙ (evaluation C D).obj c := by
      exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ => by simp)
    rw [he, h]
    apply CategoryTheory.Functor.ext (fun _ => rfl)
  rw [hs]
  exact realizationMap_const _ z


private theorem prismEvaluation_edge {C D : Type u} [SmallCategory C] [SmallCategory D]
    {F G : C ⥤ D} (α : F ⟶ G) (b : BC C) (t : I) :
    prismEvaluation (ComposableArrows.mk₁ α) (b, StdSimplex.homeomorphI.symm t) =
      cylinderHomotopy α (t,b) := rfl

private theorem prismEvaluation_concat {C D : Type u} [SmallCategory C] [SmallCategory D]
    {F G H : C ⥤ D} (α : F ⟶ G) (β : G ⟶ H) (b : BC C) (t : I) :
    let J := ComposableArrows.mk₂ α β
    prismEvaluation J (b, standardEdge (SimplexCategory.δ (2 : Fin 3)) t) =
      cylinderHomotopy α (t,b) ∧
    prismEvaluation J (b, standardEdge (SimplexCategory.δ (0 : Fin 3)) t) =
      cylinderHomotopy β (t,b) ∧
    prismEvaluation J (b, standardEdge (SimplexCategory.δ (1 : Fin 3)) t) =
      cylinderHomotopy (α ≫ β) (t,b) := by
  let J := ComposableArrows.mk₂ α β
  have hα : (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor ⋙ J =
      ComposableArrows.mk₁ α := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change (ComposableArrows.mk₂ α β).map' 0 1 = α
    dsimp
  have hβ : (SimplexCategory.δ (0 : Fin 3)).toOrderHom.monotone.functor ⋙ J =
      ComposableArrows.mk₁ β := rfl
  have hαβ : (SimplexCategory.δ (1 : Fin 3)).toOrderHom.monotone.functor ⋙ J =
      ComposableArrows.mk₁ (α ≫ β) := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change α ≫ (ComposableArrows.mk₁ β).hom = α ≫ β
    rfl
  change (prismEvaluation J (b,_) = _) ∧ (prismEvaluation J (b,_) = _) ∧ (prismEvaluation J (b,_) = _)
  refine ⟨?_, ?_, ?_⟩
  · exact (prismEvaluation_face J _ b _).trans (by rw [hα, prismEvaluation_edge])
  · exact (prismEvaluation_face J _ b _).trans (by rw [hβ, prismEvaluation_edge])
  · exact (prismEvaluation_face J _ b _).trans (by rw [hαβ, prismEvaluation_edge])

private theorem cylinderEvaluation_comp {C D B E : Type u} [SmallCategory C] [SmallCategory D]
    [SmallCategory B] [SmallCategory E] {F G : C ⥤ D} (α : F ⟶ G)
    (J : B ⥤ C) (K : D ⥤ E) (b : BC B) (t : I) :
    classifyingMap K (cylinderHomotopy α (t, classifyingMap J b)) =
      cylinderHomotopy (Functor.whiskerLeft J (Functor.whiskerRight α K)) (t,b) := by
  change realization.map (nerveMap K) (realization.map (natTransSimplicialCylinder α)
    (productInverse (realization.map (nerveMap J) b, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t)))) = _
  rw [← show realization.map (𝟙 (Δ[1] : SSet.{u})) (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t)) =
    SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t) from
      ConcreteCategory.congr_hom (realization.map_id _) _,
    ← productInverse_map, ← TopCat.comp_app, ← TopCat.comp_app, ← Functor.map_comp,
    ← Functor.map_comp, cylinder_natural]
  rfl


private abbrev triangleVertex (j : Fin 3) : StdSimplex ℝ (Fin 3) := StdSimplex.single j

private abbrev triangleFirst : Path (triangleVertex 0) (triangleVertex 1) :=
  standardEdge (SimplexCategory.δ (2 : Fin 3))

private abbrev triangleSecond : Path (triangleVertex 1) (triangleVertex 2) :=
  standardEdge (SimplexCategory.δ (0 : Fin 3))

private abbrev triangleDiagonal : Path (triangleVertex 0) (triangleVertex 2) :=
  standardEdge (SimplexCategory.δ (1 : Fin 3))

private def triangleHomotopy :
    Path.Homotopy (triangleSecond.trans triangleDiagonal.symm) triangleFirst.symm :=
  letI := triangle_simplyConnected
  Classical.choice (Path.Homotopic.Quotient.eq.mp (Subsingleton.elim _ _))

private theorem fiberTriangle {B D : Type u} [SmallCategory B] [SmallCategory D]
    {X : Type u} [TopologicalSpace X] {x : X} {o : D} {z : B}
    {f : BasedMap x (classifyingVertex o)}
    (U V : BasedMap (classifyingVertex z) (fiberBasepoint f))
    (J : ComposableArrows (B ⥤ D) 2)
    (H₀ : ∀ p, (U.map p).val.1 = (V.map p).val.1)
    (H₁ : ∀ p t, (U.map p).val.2 t =
      prismEvaluation J (p, (triangleSecond.trans triangleDiagonal.symm) t))
    (H₂ : ∀ p t, (V.map p).val.2 t = prismEvaluation J (p, triangleFirst.symm t))
    (H₃ : J ⋙ (evaluation B D).obj z = (Functor.const (Fin 3)).obj o) :
    U.map.HomotopicRel V.map {classifyingVertex z} := by
  let K : C((I × BC B) × I, BC D) :=
    ⟨fun q => prismEvaluation J (q.1.2, triangleHomotopy (q.1.1,q.2)),
      (prismEvaluation J).continuous.comp ((continuous_snd.comp continuous_fst).prodMk
        (triangleHomotopy.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))⟩
  have h₀ : ∀ r p, K.curry (r,p) 0 = f.map (U.map p).val.1 := by
    intro r p
    change prismEvaluation J (p, triangleHomotopy (r,0)) = _
    rw [triangleHomotopy.eq_fst r (by simp)]
    exact (H₁ p 0).symm.trans (U.map p).property.1
  have h₁ : ∀ r p, K.curry (r,p) 1 = classifyingVertex o := by
    intro r p
    change prismEvaluation J (p, triangleHomotopy (r,1)) = _
    rw [triangleHomotopy.eq_fst r (by simp)]
    exact (H₁ p 1).symm.trans (U.map p).property.2
  let D₀ : C(I × BC B, HomotopyFiber f.map (classifyingVertex o)) :=
    ⟨fun q => ⟨((U.map q.2).val.1, K.curry q), h₀ q.1 q.2, h₁ q.1 q.2⟩,
      (((continuous_fst.comp continuous_subtype_val).comp
        (U.map.continuous.comp continuous_snd)).prodMk K.curry.continuous).subtype_mk _⟩
  refine ⟨{ toHomotopy := ⟨D₀, ?_, ?_⟩, prop' := ?_ }⟩
  · intro p
    apply Subtype.ext
    change ((U.map p).val.1, K.curry (0,p)) = (U.map p).val
    refine Prod.ext rfl (ContinuousMap.ext fun t => ?_)
    change prismEvaluation J (p, triangleHomotopy (0,t)) = _
    rw [triangleHomotopy.apply_zero]
    exact (H₁ p t).symm
  · intro p
    apply Subtype.ext
    change ((U.map p).val.1, K.curry (1,p)) = (V.map p).val
    refine Prod.ext (H₀ p) (ContinuousMap.ext fun t => ?_)
    change prismEvaluation J (p, triangleHomotopy (1,t)) = _
    rw [triangleHomotopy.apply_one]
    exact (H₂ p t).symm
  · rintro r _ rfl
    apply Subtype.ext
    change ((U.map (classifyingVertex z)).val.1, K.curry (r,classifyingVertex z)) =
      (U.map (classifyingVertex z)).val
    refine Prod.ext rfl (ContinuousMap.ext fun t => ?_)
    exact (vertexComparison H₃ _).trans
      (congrArg (fun q : HomotopyFiber f.map (classifyingVertex o) => q.val.2 t) U.point).symm

end RealizedPrisms

section Markings

open private classifyingMap_id from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

variable {B C D : Type u} [SmallCategory B] [SmallCategory C] [SmallCategory D]
  {S : C ⥤ D} {o : D} {x : C} {G : B ⥤ C}

private abbrev markNaturality (J : B ⥤ StructuredArrow o S) :
    (Functor.const B).obj o ⟶ (J ⋙ StructuredArrow.proj o S) ⋙ S :=
  J.whiskerLeft (QuillenBSpec.commaTransformation S o)

private def marking (J : B ⥤ StructuredArrow o S)
    (h : J ⋙ StructuredArrow.proj o S = G) :
    (Functor.const B).obj o ⟶ G ⋙ S :=
  markNaturality J ≫ eqToHom (congrArg (· ⋙ S) h)

private def liftMark (α : (Functor.const B).obj o ⟶ G ⋙ S) :
    B ⥤ StructuredArrow o S where
  obj b := StructuredArrow.mk (α.app b)
  map f := StructuredArrow.homMk (G.map f) (by simpa using (α.naturality f).symm)
  map_id b := StructuredArrow.hom_ext _ _ (G.map_id b)
  map_comp f g := StructuredArrow.hom_ext _ _ (G.map_comp f g)

private theorem marking_lift (α : (Functor.const B).obj o ⟶ G ⋙ S) :
    markNaturality (liftMark α) = α := by
  ext b
  rfl

private theorem cylinder_left {F G : C ⥤ D} (α : F ⟶ G) (J : B ⥤ C) (b : BC B) (t : I) :
    cylinderHomotopy α (t, classifyingMap J b) = cylinderHomotopy (J.whiskerLeft α) (t,b) := by
  have h := cylinderEvaluation_comp α J (𝟭 D) b t
  rw [classifyingMap_id] at h
  exact h

/-- At any point of the realized source the marking contributes the reversed
trace of its natural transformation. -/
private theorem given_marking_path (J : B ⥤ StructuredArrow o S)
    (h : J ⋙ StructuredArrow.proj o S = G)
    (q : BC B → C(I, BC D))
    (hq : ∀ z : realization.obj (nerve (StructuredArrow o S) ⊗ Δ[1]), ∀ b : BC B,
      realization.map (fst _ (Δ[1] : SSet)) z = classifyingMap J b →
      q b (unitInterval.symm ((SSet.stdSimplex.toTopObjIsoI.hom
        (realization.map (snd _ (Δ[1] : SSet)) z)).down)) =
        realization.map (QuillenBSpec.commaCylinder S o) z)
    (b : BC B) (t : I) :
    q b t = cylinderHomotopy (marking J h) (unitInterval.symm t,b) := by
  subst G
  let A := nerve (StructuredArrow o S)
  let v := SSet.stdSimplex.toTopObjIsoI.inv (ULift.up (unitInterval.symm t))
  let z := cylinderPoint A (unitInterval.symm t, classifyingMap J b)
  have he := productInverse_pair (S := A) (T := Δ[1]) (classifyingMap J b) v
  have h₁ : realization.map (fst A Δ[1]) z = classifyingMap J b := congrArg Prod.fst he
  have h₂ : realization.map (snd A Δ[1]) z = v := congrArg Prod.snd he
  have ht : (SSet.stdSimplex.toTopObjIsoI.hom v).down = unitInterval.symm t :=
    congrArg ULift.down ((TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI.{u}).apply_symm_apply _)
  have he' := hq z b h₁
  rw [h₂, ht, unitInterval.symm_symm] at he'
  have hk := cylinder_left (QuillenBSpec.commaTransformation S o) J b (unitInterval.symm t)
  have hm : marking J rfl = markNaturality J := by simp [marking]
  rw [hm]
  exact he'.trans hk

private def compareMark {f : BasedMap (classifyingVertex x) (classifyingVertex o)}
    (hf : classifyingMap S = f.map) (J : B ⥤ StructuredArrow o S) :
    C(BC B, HomotopyFiber f.map (classifyingVertex o)) := by
  let p := classifyingMap (J ⋙ StructuredArrow.proj o S)
  let H := cylinderHomotopy (markNaturality J)
  let q := (⟨fun z => H (unitInterval.symm z.2,z.1),
    H.continuous.comp ((unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst)⟩ :
    C(BC B × I, BC D)).curry
  refine ⟨fun b => ⟨(p b, q b), ?_, ?_⟩, (p.continuous.prodMk q.continuous).subtype_mk _⟩
  · change H (unitInterval.symm 0,b) = f.map (p b)
    rw [unitInterval.symm_zero, H.apply_one]
    change classifyingMap ((J ⋙ StructuredArrow.proj o S) ⋙ S) b = _
    rw [classifyingMap_comp, hf]
    rfl
  · change H (unitInterval.symm 1,b) = classifyingVertex o
    rw [unitInterval.symm_one, H.apply_zero]
    let T := (J ⋙ StructuredArrow.proj o S) ⋙ S
    change classifyingMap (T ⋙ (Functor.const D).obj o) b = classifyingVertex o
    rw [classifyingMap_comp]
    exact DFunLike.congr_fun (classifyingMap_const o) (classifyingMap T b)

private theorem compareMark_projection {f : BasedMap (classifyingVertex x) (classifyingVertex o)}
    (hf : classifyingMap S = f.map) (J : B ⥤ StructuredArrow o S) (b : BC B) :
    (compareMark hf J b).val.1 = classifyingMap (J ⋙ StructuredArrow.proj o S) b := rfl

private theorem compareMark_path {f : BasedMap (classifyingVertex x) (classifyingVertex o)}
    (hf : classifyingMap S = f.map) (J : B ⥤ StructuredArrow o S) (b : BC B) (t : I) :
    (compareMark hf J b).val.2 t = cylinderHomotopy (markNaturality J) (unitInterval.symm t,b) := rfl

private theorem compareMark_composition {B' : Type u} [SmallCategory B']
    {f : BasedMap (classifyingVertex x) (classifyingVertex o)}
    (hf : classifyingMap S = f.map) (J : B ⥤ StructuredArrow o S) (T : B' ⥤ B) :
    compareMark hf (T ⋙ J) = (compareMark hf J).comp (classifyingMap T) := by
  ext p : 1
  apply Subtype.ext
  apply Prod.ext
  · change classifyingMap (T ⋙ (J ⋙ StructuredArrow.proj o S)) p =
      ((classifyingMap (J ⋙ StructuredArrow.proj o S)).comp (classifyingMap T)) p
    rw [classifyingMap_comp]
  · exact ContinuousMap.ext (fun t => (cylinder_left (markNaturality J) T p (unitInterval.symm t)).symm)

private theorem compareMark_eq {f : BasedMap (classifyingVertex x) (classifyingVertex o)}
    (hf : classifyingMap S = f.map) (J : B ⥤ StructuredArrow o S)
    (g : C(BC B, HomotopyFiber f.map (classifyingVertex o)))
    (hproj : ∀ b, (g b).val.1 = classifyingMap (J ⋙ StructuredArrow.proj o S) b)
    (hpath : ∀ b t, (g b).val.2 t = cylinderHomotopy (markNaturality J) (unitInterval.symm t,b)) :
    g = compareMark hf J := by
  ext b : 1
  apply Subtype.ext
  exact Prod.ext ((hproj b).trans (compareMark_projection hf J b).symm)
    (ContinuousMap.ext fun t => (hpath b t).trans (compareMark_path hf J b t).symm)

private theorem const_postcompose_eq {D' : Type u} [SmallCategory D'] (T : D ⥤ D') :
    (Functor.const B).obj o ⋙ T = (Functor.const B).obj (T.obj o) := by
  refine CategoryTheory.Functor.ext (F := (Functor.const B).obj o ⋙ T)
    (G := (Functor.const B).obj (T.obj o)) (fun _ => rfl) ?_
  intro i j f
  simp

private def whiskerMark {D' : Type u} [SmallCategory D'] (T : D ⥤ D') {o' : D'}
    (ho : T.obj o = o') {Q : B ⥤ D} (α : (Functor.const B).obj o ⟶ Q) :
    (Functor.const B).obj o' ⟶ Q ⋙ T :=
  eqToHom ((congrArg (Functor.const B).obj ho.symm).trans (const_postcompose_eq T).symm) ≫
    Functor.whiskerRight α T

private theorem cylinder_eqToHom {D' : Type u} [SmallCategory D']
    {F F' G : B ⥤ D'} (e : F' = F) (α : F ⟶ G) (b : BC B) (t : I) :
    cylinderHomotopy (eqToHom e ≫ α) (t,b) = cylinderHomotopy α (t,b) := by
  subst F'
  simp

private theorem cylinder_whiskerMark {D' : Type u} [SmallCategory D'] (T : D ⥤ D') {o' : D'}
    (ho : T.obj o = o') {Q : B ⥤ D} (α : (Functor.const B).obj o ⟶ Q) (b : BC B) (t : I) :
    classifyingMap T (cylinderHomotopy α (t,b)) =
      cylinderHomotopy (whiskerMark T ho α) (t,b) := by
  rw [whiskerMark, cylinder_eqToHom]
  have h := cylinderEvaluation_comp α (𝟭 B) T b t
  rw [classifyingMap_id] at h
  exact h

private def isoMarkedLifts (J K : B ⥤ StructuredArrow o S)
    (e : J ⋙ StructuredArrow.proj o S ≅ K ⋙ StructuredArrow.proj o S)
    (h : ∀ b, Subsingleton (o ⟶ S.obj (K.obj b).right)) : J ≅ K :=
  NatIso.ofComponents (fun b => StructuredArrow.isoMk (e.app b) ((h b).elim _ _))
    (fun f => StructuredArrow.hom_ext _ _ (e.hom.naturality f))

private theorem isoMarkedLifts_homotopy
    {f : BasedMap (classifyingVertex x) (classifyingVertex o)}
    (hf : classifyingMap S = f.map) (J K : B ⥤ StructuredArrow o S)
    (e : J ⋙ StructuredArrow.proj o S ≅ K ⋙ StructuredArrow.proj o S)
    (h : ∀ b, Subsingleton (o ⟶ S.obj (K.obj b).right))
    (b₀ : B) (hJ : (J.obj b₀).right = x) (hK : (K.obj b₀).right = x)
    (hx : Subsingleton (x ⟶ x)) :
    (compareMark hf J).HomotopicRel (compareMark hf K) {classifyingVertex b₀} := by
  let Z := J.obj b₀
  have hobj : K.obj b₀ = Z :=
    (StructuredArrow.obj_ext (J.obj b₀) (K.obj b₀) (hJ.trans hK.symm) ((h b₀).elim _ _)).symm
  have hss : Subsingleton (Z ⟶ Z) := by
    have hss' : Subsingleton (Z.right ⟶ Z.right) := by rw [hJ]; exact hx
    exact ⟨fun p q => StructuredArrow.hom_ext _ _ (hss'.elim _ _)⟩
  let E := isoMarkedLifts J K e h
  have hh {p q : StructuredArrow o S} (r : p ⟶ q) (hp : p = Z) (hq : q = Z) :
      HEq r (𝟙 Z) := by
    subst p q
    exact heq_of_eq (hss.elim _ _)
  have H : (classifyingMap J).HomotopyRel (classifyingMap K) {classifyingVertex b₀} := by
    refine { toHomotopy := QuillenKSpace.classifyingIsoHomotopy E, prop' := ?_ }
    rintro t _ rfl
    exact (QuillenKSpace.classifyingIsoHomotopy_fixed E b₀ Z rfl hobj
      (hh (E.hom.app b₀) rfl hobj) t).trans
      (Topology.basedClassifyingMap J b₀).point.symm
  exact ⟨H.compContinuousMap (compareMark hf (𝟭 (StructuredArrow o S))) |>.cast
    (by rw [← compareMark_composition, Functor.comp_id])
    (by rw [← compareMark_composition, Functor.comp_id])⟩

end Markings

section CompareBoundaries

variable {W X Y W' X' Y' : Type u} [TopologicalSpace W] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace W'] [TopologicalSpace X'] [TopologicalSpace Y']
  {w : W} {x : X} {y : Y} {w' : W'} {x' : X'} {y' : Y'}
  {i : BasedMap w x} {s : BasedMap x y} {i' : BasedMap w' x'} {s' : BasedMap x' y'}
  {c : BasedMap w (fiberBasepoint s)} {c' : BasedMap w' (fiberBasepoint s')}

/-- Transport of the exact-sequence identification in a homotopy-commutative diagram. -/
private theorem compareBoundaries
    (L : ExactSequence (i := i) c) (L' : ExactSequence (i := i') c')
    (hc' : IsWeakEquivalence c'.map) (a : BasedMap x x') (b : BasedMap y y')
    (d : BasedMap w w')
    (H : (s'.map.comp a.map).HomotopyRel (b.map.comp s.map) {x})
    (h : ((homotopyFiberMap a b H).comp c).map.HomotopicRel (c'.comp d).map {w}) (n : ℕ) :
    (piSuccMap n d).comp (L.boundary n) = (L'.boundary n).comp (piSuccMap (n + 1) b) := by
  have e := piSuccMap_of_homotopy h n
  rw [piSuccMap_comp, piSuccMap_comp] at e
  have L_formula (v) : piSuccMap n c (L.boundary n v) = FiberGroups.boundaryMap s n v :=
    Quotient.inductionOn' v (L.boundary_on_cubes n)
  have L'_formula (v) :
      piSuccMap n c' (L'.boundary n v) = FiberGroups.boundaryMap s' n v :=
    Quotient.inductionOn' v (L'.boundary_on_cubes n)
  ext v
  apply (based_weak_bijective c' hc' n).injective
  change piSuccMap n c' (piSuccMap n d (L.boundary n v)) =
    piSuccMap n c' (L'.boundary n (piSuccMap (n + 1) b v))
  rw [← MonoidHom.comp_apply (piSuccMap n c'), ← e, MonoidHom.comp_apply,
    L_formula, L'_formula]
  exact DFunLike.congr_fun (homotopyBoundary_natural a b H n) v

end CompareBoundaries

section SerreNaturalityProof

open Specs.C04 (qZero zeroVertex)
open Specs.D04Serre (inclusion quotientFunctor subcategory)

private theorem zero_q_hom_subsingleton
    {D : Type u} [SmallCategory D] [Preadditive D] [HasFiniteBiproducts D]
    {S : ExactStructure D} {X : QuillenCategory S}
    (a : qZero S ⟶ X) (ha : IsIso a) : Subsingleton (qZero S ⟶ X) := by
  obtain ⟨e, _, _⟩ := (QuillenCategory.isIso_iff_existsUnique a).mp ha
  exact zeroHomSubsingleton (A := S) (X := qZero S) (Y := X)
    S.isZero_zeroObject (S.isZero_zeroObject.of_iso e.symm)

private theorem zero_q_between
    {D : Type u} [SmallCategory D] [Preadditive D] [HasFiniteBiproducts D]
    {S : ExactStructure D} {X Y : QuillenCategory S} (hx : X = qZero S) (hy : Y = qZero S) :
    Subsingleton (X ⟶ Y) := by
  subst X Y
  exact zeroHomSubsingleton (A := S) (X := qZero S) (Y := qZero S)
    S.isZero_zeroObject S.isZero_zeroObject

private def pointedCylinder
    {C D : Type u} [SmallCategory C] [SmallCategory D] [Preadditive D] [HasFiniteBiproducts D]
    {S : ExactStructure D}
    {F G : C ⥤ QuillenCategory S} (α : F ⟶ G) {z : C}
    (hF : F.obj z = qZero S) (hG : G.obj z = qZero S)
    {f g : BasedMap (classifyingVertex z) (zeroVertex S)}
    (hf : classifyingMap F = f.map) (hg : classifyingMap G = g.map) :
    f.map.HomotopyRel g.map {classifyingVertex z} where
  toHomotopy := (cylinderHomotopy α).cast hf hg
  prop' := by
    rintro t _ rfl
    have ht : ComposableArrows.mk₁ α ⋙ (evaluation C (QuillenCategory S)).obj z =
        (Functor.const (Fin 2)).obj (qZero S) := by
      apply ComposableArrows.ext₁ hF hG
      exact (zero_q_between hF hG).elim _ _
    exact ((prismEvaluation_edge α _ t).symm.trans (vertexComparison ht _)).trans f.point.symm

variable {A A' : Type u} [SmallCategory A] [Abelian A] [SmallCategory A'] [Abelian A']
  {P : ObjectProperty A} [P.IsSerreClass] {P' : ObjectProperty A'} [P'.IsSerreClass]
  [HasFiniteBiproducts (subcategory P)] [HasFiniteBiproducts (subcategory P')]
  (M : SerreModel P) (N : SerreModel P') {F : A ⥤ A'}
  {h : ∀ X, P X → P' (F.obj X)}
  {hF : Specs.C01.isExactFunctorValue M.ambient N.ambient F}
  (a : PairAction M N F h hF)

local notation "mA" => a.ambientMaps
local notation "mB" => a.subMaps
local notation "mD" => a.quotientMaps
local notation "iQ" => M.incl.q.pointed
local notation "jQ" => N.incl.q.pointed
local notation "sQ" => M.proj.q.pointed
local notation "tQ" => N.proj.q.pointed
local notation "aQ" => a.ambientMaps.q.pointed
local notation "bQ" => a.quotientMaps.q.pointed
local notation "dQ" => a.subMaps.q.pointed

private def quotientSquare : aQ ⋙ tQ ≅ sQ ⋙ bQ :=
  pointedSquareIso a.descent.symm mA N.proj M.proj mD

private def inclusionSquare : iQ ⋙ aQ ≅ dQ ⋙ jQ :=
  pointedSquareIso (F := inclusion P) (G := F) (F' := restrict F h) (G' := inclusion P')
    (Iso.refl _) M.incl mA mB N.incl

private def quotientHomotopy :
    (N.proj.bq.map.comp (mA).bq.map).HomotopyRel ((mD).bq.map.comp M.proj.bq.map)
      {zeroVertex M.ambient} :=
  pointedCylinder (f := N.proj.bq.comp (mA).bq) (g := (mD).bq.comp M.proj.bq)
    (quotientSquare M N a).hom
    ((congrArg (tQ).obj (mA).q.point_eq).trans N.proj.q.point_eq)
    ((congrArg (bQ).obj M.proj.q.point_eq).trans (mD).q.point_eq)
    ((classifyingMap_comp _ _).trans (congrArg₂ ContinuousMap.comp N.proj.bq_formula.symm (mA).bq_formula.symm))
    ((classifyingMap_comp _ _).trans (congrArg₂ ContinuousMap.comp (mD).bq_formula.symm M.proj.bq_formula.symm))

private def transportedMark :
    (Functor.const (QuillenCategory M.sub)).obj (qZero N.quot) ⟶ (iQ ⋙ aQ) ⋙ tQ :=
  whiskerMark bQ (mD).q.point_eq (marking M.data.lift M.data.lift_projection) ≫
    (iQ).whiskerLeft (quotientSquare M N a).inv

private theorem mark_triangle :
    transportedMark M N a ≫ (iQ).whiskerLeft (quotientSquare M N a).hom =
      whiskerMark bQ (mD).q.point_eq (marking M.data.lift M.data.lift_projection) := by
  ext p
  simp [transportedMark]

private theorem target_comparison :
    N.data.delooped.map = compareMark N.proj.bq_formula.symm N.data.lift := by
  apply compareMark_eq
  · intro p
    rw [N.data.lift_projection]
    exact (DFunLike.congr_fun N.data.delooped_projection p).trans
      (DFunLike.congr_fun N.incl.bq_formula p)
  · intro p t
    have hp := given_marking_path N.data.lift rfl (fun p => (N.data.delooped.map p).val.2)
      N.data.delooped_path p t
    have hmark : marking N.data.lift rfl = markNaturality N.data.lift := by simp [marking]
    exact hp.trans (by rw [hmark])

private theorem localizationFiber_natural :
    ((homotopyFiberMap (mA).bq (mD).bq (quotientHomotopy M N a)).comp M.data.delooped).map.HomotopicRel
      (N.data.delooped.comp (mB).bq).map {zeroVertex M.sub} := by
  let α := transportedMark M N a
  let β := (iQ).whiskerLeft (quotientSquare M N a).hom
  let J := liftMark α
  let K := dQ ⋙ N.data.lift
  have he : J ⋙ StructuredArrow.proj _ tQ ≅ K ⋙ StructuredArrow.proj _ tQ :=
    (inclusionSquare M N a) ≪≫ eqToIso
      (congrArg (dQ ⋙ ·) N.data.lift_projection.symm)
  have hk b : Subsingleton ((qZero N.quot) ⟶ (tQ).obj (K.obj b).right) :=
    zero_q_hom_subsingleton (K.obj b).hom (N.data.marking_is_iso ((dQ).obj b))
  have hI : (iQ).obj (qZero M.sub) = qZero M.ambient := M.incl.q.point_eq
  have hJ : (J.obj (qZero M.sub)).right = qZero N.ambient :=
    (congrArg (aQ).obj hI).trans (mA).q.point_eq
  have hK : (K.obj (qZero M.sub)).right = qZero N.ambient :=
    (Functor.congr_obj N.data.lift_projection _).trans
      ((congrArg (jQ).obj (mB).q.point_eq).trans N.incl.q.point_eq)
  have hL := isoMarkedLifts_homotopy N.proj.bq_formula.symm J K he hk (qZero M.sub)
    hJ hK (zero_q_between (S := N.ambient) rfl rfl)
  have hR : compareMark N.proj.bq_formula.symm K = (N.data.delooped.comp (mB).bq).map := by
    rw [compareMark_composition, ← target_comparison N]
    exact congrArg (N.data.delooped.map.comp ·) (mB).bq_formula.symm
  rw [hR] at hL
  let V : BasedMap (zeroVertex M.sub) (fiberBasepoint N.proj.bq) :=
    ⟨compareMark N.proj.bq_formula.symm J, by
      obtain ⟨H⟩ := hL
      exact (H.fst_eq_snd (Set.mem_singleton (zeroVertex M.sub))).trans (N.data.delooped.comp (mB).bq).point⟩
  refine (fiberTriangle (f := N.proj.bq)
    ((homotopyFiberMap (mA).bq (mD).bq (quotientHomotopy M N a)).comp M.data.delooped)
    V (ComposableArrows.mk₂ α β) ?_ ?_ ?_ ?_).trans hL
  · intro p
    change (mA).bq.map (M.data.delooped.map p).val.1 =
      (compareMark N.proj.bq_formula.symm J p).val.1
    rw [compareMark_projection]
    change (mA).bq.map (M.data.delooped.map p).val.1 = classifyingMap (iQ ⋙ aQ) p
    rw [classifyingMap_comp]
    exact (congrArg (mA).bq.map (DFunLike.congr_fun M.data.delooped_projection p)).trans
      (DFunLike.congr_fun (congrArg₂ ContinuousMap.comp (mA).bq_formula M.incl.bq_formula) p)
  · intro p t
    change squarePath (mA).bq (mD).bq (quotientHomotopy M N a) (M.data.delooped.map p) t =
      prismEvaluation (ComposableArrows.mk₂ α β) (p, (triangleSecond.trans triangleDiagonal.symm) t)
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · let r : I := ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩
      change cylinderHomotopy (quotientSquare M N a).hom
        (r, (M.data.delooped.map p).val.1) = _
      have hp : (M.data.delooped.map p).val.1 = classifyingMap iQ p :=
        (DFunLike.congr_fun M.data.delooped_projection p).trans (DFunLike.congr_fun M.incl.bq_formula p)
      rw [hp]
      exact (cylinder_left (quotientSquare M N a).hom iQ p r).trans
        (prismEvaluation_concat α β p r).2.1.symm
    · let r : I := ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩
      change (mD).bq.map ((M.data.delooped.map p).val.2 r) =
        prismEvaluation (ComposableArrows.mk₂ α β) (p, triangleDiagonal (unitInterval.symm r))
      rw [(mD).bq_formula]
      have hp := given_marking_path M.data.lift M.data.lift_projection
        (fun p => (M.data.delooped.map p).val.2) M.data.delooped_path p r
      rw [hp]
      change classifyingMap bQ (cylinderHomotopy (marking M.data.lift M.data.lift_projection)
        (unitInterval.symm r,p)) = _
      rw [cylinder_whiskerMark bQ (mD).q.point_eq]
      exact ((prismEvaluation_concat α β p (unitInterval.symm r)).2.2.trans (by
        change cylinderHomotopy (transportedMark M N a ≫ β) _ = _
        rw [mark_triangle])).symm
  · intro p t
    change (compareMark N.proj.bq_formula.symm J p).val.2 t =
      prismEvaluation (ComposableArrows.mk₂ α β) (p, triangleFirst (unitInterval.symm t))
    rw [compareMark_path, marking_lift]
    exact (prismEvaluation_concat α β p (unitInterval.symm t)).1.symm
  · have hz₁ : (tQ).obj ((aQ).obj ((iQ).obj (qZero M.sub))) = qZero N.quot :=
      (congrArg (tQ).obj hJ).trans N.proj.q.point_eq
    have hz₂ : (bQ).obj ((sQ).obj ((iQ).obj (qZero M.sub))) = qZero N.quot :=
      (congrArg (bQ).obj ((congrArg (sQ).obj hI).trans M.proj.q.point_eq)).trans (mD).q.point_eq
    exact ComposableArrows.ext₂ rfl hz₁ hz₂
      ((zero_q_between rfl hz₁).elim _ _) ((zero_q_between hz₁ hz₂).elim _ _)

end SerreNaturalityProof

/-- The entire localization long exact sequence commutes with exact maps of Serre pairs. -/
theorem serreNaturality : SerreNaturality.{u} := by
  intro A A' _ _ _ _ P _ P' _ _ _ M N F h hF a n
  refine ⟨?_, serreNaturality_forwardMaps M N F h hF a n⟩
  rw [a.subMaps.group_formula, a.quotientMaps.group_formula]
  exact compareBoundaries M.data.groups N.data.groups N.data.delooped_weak
    a.ambientMaps.bq a.quotientMaps.bq a.subMaps.bq (quotientHomotopy M N a)
    (localizationFiber_natural M N a) n

end KTheoryFoundations.QuillenLocalization
