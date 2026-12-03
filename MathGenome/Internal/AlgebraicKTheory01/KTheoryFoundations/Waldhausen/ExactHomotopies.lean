import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.SConstruction
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.ExactHomotopies
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial unitInterval Topology

universe u v

namespace KTheoryFoundations.Waldhausen

set_option backward.isDefEq.respectTransparency false

open private diagonalNerve diagonalVertex normalizationCylinderBase const_zero_diag
  normalizationPrismProjection_homeomorph normalizationPrismProjection_end
  normalizationPrismProjection_base realization_const_apply intervalValue
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.SConstruction

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
  {W : WaldhausenStructure C} {V : WaldhausenStructure D} {F G : C ⥤ D}

private def intervalFunctor (F G : C ⥤ D) : Fin 2 → C ⥤ D :=
  Fin.cases F (fun _ => G)

private def intervalIso (e : F ≅ G) (b : Fin 2) : F ≅ intervalFunctor F G b :=
  Fin.cases (motive := fun b => F ≅ intervalFunctor F G b) (Iso.refl F) (fun _ => e) b

variable (hF : IsExact W V F) (hG : IsExact W V G)
  (zF : F.obj W.zero = V.zero) (zG : G.obj W.zero = V.zero)

include hF hG in
private theorem intervalFunctor_exact (b : Fin 2) : IsExact W V (intervalFunctor F G b) :=
  Fin.cases (motive := fun b => IsExact W V (intervalFunctor F G b)) hF (fun _ => hG) b

include zF zG in
private theorem intervalFunctor_zero (b : Fin 2) :
    (intervalFunctor F G b).obj W.zero = V.zero :=
  Fin.cases (motive := fun b => (intervalFunctor F G b).obj W.zero = V.zero)
    zF (fun _ => zG) b

private abbrev intervalFlags (b : Fin 2) (n : ℕ) : wS W n ⥤ wS V n :=
  mapWeakSStrict W V (intervalFunctor F G b) (intervalFunctor_exact hF hG b)
    (intervalFunctor_zero zF zG b) n

private def flagEndpointIso (e : F ≅ G) (b : Fin 2) {n : ℕ} (A : wS W n) :
    (mapWeakSStrict W V F hF zF n).obj A ≅ (intervalFlags hF hG zF zG b n).obj A :=
  WideSubcategory.isoMk (ObjectProperty.isoMk _ (Functor.isoWhiskerLeft A.obj.obj (intervalIso e b)))
    (fun _ => V.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _))
    (fun _ => V.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _))

/-- Apply the functor selected by the interval coordinate at each vertex of the
chain, transporting its arrows along the given isomorphism. -/
private def transportChain (e : F ≅ G) {n : ℕ} (x : ComposableArrows (wS W n) n)
    (b : Fin (n + 1) → Fin 2) : ComposableArrows (wS V n) n where
  obj i := (intervalFlags hF hG zF zG (b i) n).obj (x.obj i)
  map {i j} f := (flagEndpointIso hF hG zF zG e (b i) (x.obj i)).inv ≫
    (mapWeakSStrict W V F hF zF n).map (x.map f) ≫
    (flagEndpointIso hF hG zF zG e (b j) (x.obj j)).hom
  map_id _ := by simp
  map_comp _ _ := by simp

private def isoCylinderMap (e : F ≅ G) : normalizationCylinder W ⟶ diagonalNerve V where
  app _ := ↾fun x => transportChain hF hG zF zG e x.1 x.2.toOrderHom
  naturality _ _ _ := rfl

private lemma transportChain_const (e : F ≅ G) {n : ℕ}
    (x : ComposableArrows (wS W n) n) (b : Fin 2) :
    transportChain hF hG zF zG e x (fun _ => b) =
      ((intervalFlags hF hG zF zG b n).mapComposableArrows n).obj x := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply WideSubcategory.hom_ext
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext p
  let a := (intervalIso e b).app ((x.obj i).obj.obj.obj p)
  let a' := (intervalIso e b).app ((x.obj j).obj.obj.obj p)
  change a.inv ≫ F.map ((x.map f).hom.hom.app p) ≫ a'.hom =
    (intervalFunctor F G b).map ((x.map f).hom.hom.app p)
  rw [← cancel_epi a.hom, Iso.hom_inv_id_assoc]
  exact (intervalIso e b).hom.naturality ((x.map f).hom.hom.app p)

private lemma isoCylinderMap_end (e : F ≅ G) (b : Fin 2) :
    normalizationCylinderEndpoint W b ≫ isoCylinderMap hF hG zF zG e =
      Topology.bisimplicialDiagonal.map (exactDoubleNerve W V (intervalFunctor F G b)
        (intervalFunctor_exact hF hG b) (intervalFunctor_zero zF zG b)) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  exact transportChain_const hF hG zF zG e x b

private lemma isoCylinderMap_base (e : F ≅ G) :
    normalizationCylinderBase W ≫ isoCylinderMap hF hG zF zG e =
      SSet.const (diagonalVertex V) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  change transportChain hF hG zF zG e ((SSet.const (diagonalVertex W)).app n x)
    (SSet.stdSimplex.objEquiv x).toOrderHom = (SSet.const (diagonalVertex V)).app n x
  rw [const_zero_diag, const_zero_diag]
  have h (b : Fin 2) :
      (intervalFlags hF hG zF zG b n.unop.len).obj ⟨zeroFlag W n.unop.len⟩ =
        (⟨zeroFlag V n.unop.len⟩ : wS V n.unop.len) :=
    congrArg WideSubcategory.mk (SConstructionSpec.strictMap_zeroFlag W V _ _ _ _)
  refine CategoryTheory.Functor.ext (fun i => h _) (fun i j f => ?_)
  apply WideSubcategory.hom_ext
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext p
  let b := (SSet.stdSimplex.objEquiv x).toOrderHom i
  exact ((intervalFunctor_zero zF zG b).symm ▸ V.zeroIsZero :
    IsZero ((intervalFunctor F G b).obj W.zero)).eq_of_src _ _

/-- Naturally isomorphic strict exact functors induce homotopic realized maps
relative to the canonical zero vertex. -/
theorem realizedMapStrict_homotopic_of_iso (e : F ≅ G) :
    ContinuousMap.HomotopicRel (SConstructionSpec.realizedMapStrict W V F hF zF).map
      (SConstructionSpec.realizedMapStrict W V G hG zG).map {realizedBasepoint W} := by
  obtain ⟨prism, hprism⟩ :=
    isHomeomorph_iff_exists_homeomorph.mp (normalizationPrismProjection_homeomorph W)
  have inv (y : I × realizedS W) (z : Topology.realization.obj (normalizationCylinder W))
      (h : normalizationPrismProjection W z = y) : prism.symm y = z :=
    prism.symm_apply_eq.mpr ((congrFun hprism z).trans h).symm
  let p : Path (intervalValue.{max u v} 0) (intervalValue.{max u v} 1) :=
    ((JoinedIn.of_segment_subset ((convex_Icc (0 : ℝ) 1).segment_subset
      (intervalValue.{max u v} 0).2 (intervalValue.{max u v} 1).2)).joined_subtype).somePath
  let H : C(I × realizedS W, realizedS V) :=
    (Topology.realization.map (isoCylinderMap hF hG zF zG e)).hom.comp
      ((⟨prism.symm, prism.symm.continuous⟩ : C(_, _)).comp
        (p.toContinuousMap.prodMap (ContinuousMap.id _)))
  refine ⟨⟨⟨H, ?_, ?_⟩, ?_⟩⟩
  · intro x
    change Topology.realization.map (isoCylinderMap hF hG zF zG e)
      (prism.symm (p 0, x)) = _
    rw [p.source, inv _ _ (normalizationPrismProjection_end W 0 x),
      ← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, isoCylinderMap_end]
    rfl
  · intro x
    change Topology.realization.map (isoCylinderMap hF hG zF zG e)
      (prism.symm (p 1, x)) = _
    rw [p.target, inv _ _ (normalizationPrismProjection_end W 1 x),
      ← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, isoCylinderMap_end]
    rfl
  · intro t x hx
    subst x
    change Topology.realization.map (isoCylinderMap hF hG zF zG e)
      (prism.symm (p t, realizedBasepoint W)) = _
    rw [inv _ _ (normalizationPrismProjection_base W (p t)), ← TopCat.comp_app,
      ← CategoryTheory.Functor.map_comp, isoCylinderMap_base]
    exact (realization_const_apply (Y := diagonalNerve V) (diagonalVertex V) _).trans
      (SConstructionSpec.realizedMapStrict W V F hF zF).point.symm

/-- A homotopy relative to the source basepoint lifts to endpoint-fixed loops
by applying the homotopy at each point of a loop. -/
private def loopMapHomotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} {f g : Topology.BasedMap x y}
    (H : ContinuousMap.HomotopyRel f.map g.map {x}) :
    ContinuousMap.HomotopyRel (Topology.loopMap f).map (Topology.loopMap g).map
      {Topology.loopBasepoint x} := by
  have fixed (t : I) : H (t, x) = y := (H.eq_fst t (Set.mem_singleton x)).trans f.point
  let φ (s : I × Topology.Loops x) : Topology.Loops y :=
    { toContinuousMap := ⟨fun t => H (s.1, s.2 t), by fun_prop⟩
      source' := by simpa only [Path.source] using fixed s.1
      target' := by simpa only [Path.target] using fixed s.1 }
  have hφ : Continuous φ := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun a : (I × Topology.Loops x) × I => H (a.1.1, a.1.2 a.2))
    fun_prop
  exact ⟨⟨⟨φ, hφ⟩, fun p => by ext t; exact H.apply_zero _,
      fun p => by ext t; exact H.apply_one _⟩,
    fun t p hp => by
      have e := Set.mem_singleton_iff.mp hp
      subst p
      ext s
      exact H.eq_fst t (Set.mem_singleton x)⟩

/-- Naturally isomorphic exact functors induce based homotopic K-space maps. -/
theorem kMap_homotopic_of_iso (e : F ≅ G) :
    ContinuousMap.HomotopicRel (KMap W V F hF).map (KMap W V G hG).map {KBasepoint W} := by
  obtain ⟨H⟩ := realizedMapStrict_homotopic_of_iso
    (exactComposite hF (SConstructionSpec.normalize_isExact V))
    (exactComposite hG (SConstructionSpec.normalize_isExact V))
    (ite_eq_left hF.1) (ite_eq_left hG.1) (Functor.isoWhiskerRight e (normalizeZeros V))
  exact ⟨loopMapHomotopy H⟩

end KTheoryFoundations.Waldhausen
