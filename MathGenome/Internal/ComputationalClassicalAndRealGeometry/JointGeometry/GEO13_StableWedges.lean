import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableWedges
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.CategoryTheory.Filtered.Final

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped unitInterval Topology DirectSum
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open JointGeometry.StableWedges.Specs

universe u

namespace JointGeometry.StableWedges

open private continuous_to_kification from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

private theorem continuous_into_productSpace {D : Type} [TopologicalSpace D]
    [CompactSpace D] [T2Space D] {J : Type u} {X : J → BasedSpace.{u}}
    {f : D → productSpace X} (hf : ∀ i, Continuous fun t => f t i) : Continuous f := by
  let K : CompHaus.{u} := CompHaus.of (ULift.{u} D)
  let g : C(K, ∀ i, X i) := ⟨fun x => f x.down,
    (continuous_pi hf).comp Homeomorph.ulift.continuous⟩
  have hg := @continuous_to_kification (∀ i, X i) inferInstance K g
  exact @Continuous.comp D K (productSpace X) _ K.toTop.str (productSpace X).space.str
    _ _ hg Homeomorph.ulift.symm.continuous

private def assembleLoops {J : Type u} {X : J → BasedSpace.{u}} {n : ℕ}
    (a : ∀ i, CubicalLoop n (X i)) : CubicalLoop n (productSpace X) :=
  ⟨⟨fun v i => a i v, continuous_into_productSpace fun i => (a i).val.continuous⟩,
    fun v hv => funext fun i => GenLoop.boundary (a i) v hv⟩

private theorem productLoop_homotopic {J : Type u} {X : J → BasedSpace.{u}} {n : ℕ}
    {a b : CubicalLoop n (productSpace X)}
    (h : ∀ i, GenLoop.Homotopic (mapLoop (productSpaceProjection X i) a)
      (mapLoop (productSpaceProjection X i) b)) : GenLoop.Homotopic a b := by
  classical
  let H i := Classical.choice (h i)
  exact ⟨{
    toFun := fun v i => H i v
    continuous_toFun := continuous_into_productSpace fun i => (H i).continuous
    map_zero_left := fun v => funext fun i => (H i).map_zero_left v
    map_one_left := fun v => funext fun i => (H i).map_one_left v
    prop' := fun t v hv => funext fun i => (H i).eq_fst t hv
  }⟩

private def productPiCoordinates {J : Type u} (X : J → BasedSpace.{u}) (n : ℕ)
    (z : HomotopyGroup.Pi n (productSpace X) (productSpace X).point) (i : J) :
    HomotopyGroup.Pi n (X i) (X i).point :=
  Quotient.map (mapLoop (productSpaceProjection X i)) (fun _ _ =>
    mapLoop_homotopic (productSpaceProjection X i)) z

private theorem productPiCoordinates_bijective {J : Type u} (X : J → BasedSpace.{u}) (n : ℕ) :
    Function.Bijective (productPiCoordinates X n) := by
  classical
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b (fun α β h => Quotient.sound ?_)
    apply productLoop_homotopic
    intro i
    exact Quotient.exact (congrFun h i)
  · intro z
    let a (i : J) : CubicalLoop n (X i) := Quotient.out (z i)
    refine ⟨Quotient.mk' (assembleLoops a), funext fun i => ?_⟩
    change Quotient.mk' (mapLoop (productSpaceProjection X i) (assembleLoops a)) = z i
    rw [show mapLoop (productSpaceProjection X i) (assembleLoops a) = a i from
      GenLoop.ext _ _ (fun _ => rfl)]
    exact Quotient.out_eq _

open JointGeometry.CWReplacement
open P202Specs.Topology (higherInduced rawHigherMap)

private theorem omega_transition_isIso (E : Spectrum.{u}) (hE : IsOmegaSpectrum E)
    (j : ℤ) (n : ℕ) : IsIso ((stablePiDiagram E j).map (homOfLE (Nat.le_succ n))) := by
  let k := excessDegree j + n
  let m := tailStart j + n
  let f := adjoint (E.structureMap m)
  have hf := (hE m).2 (k + 1) (E.stage m).point
  let f' : P202Specs.Topology.PointedMap (E.stage m) (loops (E.stage (m + 1)))
        (E.stage m).point (loops (E.stage (m + 1))).point := ⟨f.hom, f.point_eq⟩
  have hraw : Function.Bijective (rawHigherMap (k + 1) f') := by
    have transport (y : loops (E.stage (m + 1))) (hy : f.hom (E.stage m).point = y) :
        Function.Bijective (higherInduced (k + 1)
          (⟨f.hom, hy⟩ : P202Specs.Topology.PointedMap _ _ (E.stage m).point y)) := by
      subst y
      exact hf
    have hop : Function.Bijective (higherInduced (k + 1) f') :=
      transport _ f.point_eq
    exact MulOpposite.opEquiv.symm.bijective.comp (hop.comp MulOpposite.opEquiv.bijective)
  have hpi : Function.Bijective (piMap f k) := by
    suffices (piMap f k : _ → _) = rawHigherMap (k + 1) f' by
      rw [this]
      exact hraw
    funext a
    refine Quotient.inductionOn a (fun α => ?_)
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ (fun _ => rfl)
  apply (ConcreteCategory.isIso_iff_bijective _).2
  simp only [stablePiDiagram, Functor.ofSequence_map_homOfLE_succ]
  change Function.Bijective
    (((piMap (E.structureMap m) (k + 1)).comp (suspendPi (E.stage m) k)) : _ → _)
  have he : Function.Bijective (fun a => loopPiEquiv (E.stage (m + 1)) (k + 2)
      (piMap f k a)) := (loopPiEquiv _ _).bijective.comp hpi
  suffices (((piMap (E.structureMap m) (k + 1)).comp (suspendPi (E.stage m) k)) : _ → _) =
      fun a => loopPiEquiv (E.stage (m + 1)) (k + 2) (piMap f k a) by
    rw [this]
    exact he
  funext a
  refine Quotient.inductionOn a (fun α => ?_)
  apply congrArg Quotient.mk'
  exact GenLoop.ext _ _ (fun _ => rfl)

private theorem initial_colimit_map_isIso {C : Type*} [Category C] (F : ℕ ⥤ C) [HasColimit F]
    (h : ∀ n, IsIso (F.map (homOfLE (Nat.le_succ n)))) :
    IsIso (colimit.ι F 0) := by
  have he : F.IsEventuallyConstantFrom 0 := by
    intro n f
    obtain rfl := Subsingleton.elim f (homOfLE (Nat.zero_le n))
    induction n with
    | zero =>
      rw [Subsingleton.elim (homOfLE (Nat.zero_le 0) : 0 ⟶ 0) (𝟙 0), F.map_id]
      infer_instance
    | succ n ih =>
      rw [← homOfLE_comp (Nat.zero_le n) (Nat.le_succ n), F.map_comp]
      let := ih
      let := h n
      infer_instance
  exact he.isIso_ι_of_isColimit (colimit.isColimit F)

private def stageCoordinates {J : Type u} (E : J → ConvenientSpectrum.{u}) (j : ℤ) (n : ℕ) :
    (stablePiDiagram (productSpectrum E).obj j).obj n →
      ∀ i, (stablePiDiagram (E i).obj j).obj n :=
  fun z i => (stablePiNatTrans (productProjection E i).hom j).app n z

private theorem stageCoordinates_bijective {J : Type u} (E : J → ConvenientSpectrum.{u})
    (j : ℤ) (n : ℕ) : Function.Bijective (stageCoordinates E j n) :=
  productPiCoordinates_bijective (fun i => (E i).obj.stage (tailStart j + n))
    (excessDegree j + n + 2)

theorem omegaProductPi_conditional : Expected.omegaProductPi.{u} := by
  intro J E hE j
  let P := productSpectrum E
  let F := stablePiDiagram P.obj j
  let G (i : J) := stablePiDiagram (E i).obj j
  have hn {a b : ℕ} (f : a ⟶ b) (x : F.obj a) (i : J) :
      stageCoordinates E j b (F.map f x) i = (G i).map f (stageCoordinates E j a x i) :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      ((stablePiNatTrans (productProjection E i).hom j).naturality f)) x
  have ht (n : ℕ) : IsIso (F.map (homOfLE (Nat.le_succ n))) := by
    let f := homOfLE (Nat.le_succ n)
    have hi (i : J) : Function.Bijective ((G i).map f) := by
      let := omega_transition_isIso (E i).obj (hE i) j n
      exact (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
    apply (ConcreteCategory.isIso_iff_bijective _).2
    constructor
    · intro x y h
      apply (stageCoordinates_bijective E j n).1
      funext i
      apply (hi i).1
      rw [← hn f x i, ← hn f y i, h]
    · intro y
      choose z hz using fun i => (hi i).2 (stageCoordinates E j (n + 1) y i)
      obtain ⟨x, hx⟩ := (stageCoordinates_bijective E j n).2 z
      refine ⟨x, (stageCoordinates_bijective E j (n + 1)).1 (funext fun i => ?_)⟩
      rw [hn f x i, hx, hz i]
  have hp : Function.Bijective (colimit.ι F 0) :=
    (ConcreteCategory.isIso_iff_bijective _).1 (initial_colimit_map_isIso F ht)
  have hg (i : J) : Function.Bijective (colimit.ι (G i) 0) :=
    (ConcreteCategory.isIso_iff_bijective _).1
      (initial_colimit_map_isIso (G i) (omega_transition_isIso (E i).obj (hE i) j))
  have hc (x : F.obj 0) (i : J) :
      productPiComparison E j (colimit.ι F 0 x) i =
        colimit.ι (G i) 0 (stageCoordinates E j 0 x i) :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (ι_colimMap (stablePiNatTrans (productProjection E i).hom j) 0)) x
  constructor
  · intro x y h
    obtain ⟨a, rfl⟩ := hp.2 x
    obtain ⟨b, rfl⟩ := hp.2 y
    congr 1
    apply (stageCoordinates_bijective E j 0).1
    funext i
    apply (hg i).1
    rw [← hc a i, ← hc b i, h]
  · intro y
    choose z hz using fun i => (hg i).2 (y i)
    obtain ⟨x, hx⟩ := (stageCoordinates_bijective E j 0).2 z
    refine ⟨colimit.ι F 0 x, funext fun i => ?_⟩
    rw [hc, hx, hz i]

open private wedgeSpace_isCG from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

private def wedgeSpaceDesc {J : Type u} {X : J → BasedSpace.{u}} {Y : BasedSpace.{u}}
    (f : ∀ i, BasedMap (X i) Y) : BasedMap (wedgeSpace X) Y := by
  let g : PUnit ⊕ (Σ i, X i) → Y :=
    Sum.elim (fun _ => Y.point) (fun x => f x.1 x.2)
  have hg : ∀ a b, wedgeRel X a b → g a = g b := by
    rintro _ _ ⟨i, rfl, rfl⟩
    exact (f i).point_eq
  exact ⟨⟨Quot.lift g hg, continuous_quot_lift hg <| continuous_sumElim.2
    ⟨continuous_const, continuous_sigma fun i => (f i).hom.continuous⟩⟩, rfl⟩

private def rawWedgeDesc {J : Type u} {E : J → Spectrum.{u}} {F : Spectrum.{u}}
    (f : ∀ i, E i ⟶ F) : wedge E ⟶ F where
  level n := wedgeSpaceDesc fun i => (f i).level n
  commute n t := by
    intro z
    refine Quot.inductionOn z ?_
    rintro (_ | ⟨i, x⟩)
    · change (F.stage (n + 1)).point =
        F.structureMap n (suspMk _ t (F.stage n).point)
      rw [suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq]
    · exact (f i).commute n t x

private def strictWedgeDesc {J : Type u} {E : J → ConvenientSpectrum.{u}}
    {F : ConvenientSpectrum.{u}} (f : ∀ i, E i ⟶ F) : convenientWedge E ⟶ F :=
  spectrumReflectionDesc (fun n => wedgeSpace_isCG _ fun i => ((E i).property n).1)
    (rawWedgeDesc fun i => (f i).hom)

private theorem strictWedgeDesc_fac {J : Type u} {E : J → ConvenientSpectrum.{u}}
    {F : ConvenientSpectrum.{u}} (f : ∀ i, E i ⟶ F) (i : J) :
    convenientWedgeSummand E i ≫ strictWedgeDesc f = f i := by
  apply ObjectProperty.hom_ext convenientStages
  apply SpectrumMap.ext
  intro n x
  rfl

def strictWedgeCoproduct {J : Type u} (E : J → ConvenientSpectrum.{u}) :
    IsColimit (Cofan.mk (convenientWedge E) (convenientWedgeSummand E)) := by
  refine Cofan.IsColimit.mk _ (fun s => strictWedgeDesc s.inj) ?_ ?_
  · exact fun s i => strictWedgeDesc_fac s.inj i
  · intro s g hg
    apply spectrumReflectionDesc_unique _ (rawWedgeDesc (fun i => (s.inj i).hom))
    apply SpectrumMap.ext
    intro n x
    refine Quot.inductionOn x ?_
    rintro (_ | ⟨i, x⟩)
    · exact (g.hom.level n).point_eq
    · exact congrArg (fun a : E i ⟶ s.pt => a.hom.level n x) (hg i)

private def zeroSpectrumMap (E F : Spectrum.{u}) : E ⟶ F where
  level n := BasedMap.const (E.stage n) (F.stage n)
  commute _ _ _ := by
    change _ = F.structureMap _ (suspMk _ _ (F.stage _).point)
    rw [suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq]
    rfl

private theorem stablePiMap_zeroSpectrumMap (E F : Spectrum.{u}) (j : ℤ) :
    stablePiMap (zeroSpectrumMap E F) j = 0 := by
  apply colimit.hom_ext
  intro n
  change colimit.ι (stablePiDiagram E j) n ≫
    colimMap (stablePiNatTrans (zeroSpectrumMap E F) j) =
      colimit.ι (stablePiDiagram E j) n ≫
        (0 : colimit (stablePiDiagram E j) ⟶ colimit (stablePiDiagram F j))
  rw [ι_colimMap, comp_zero]
  have h : (stablePiNatTrans (zeroSpectrumMap E F) j).app n = 0 := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    rintro ⟨a⟩
    let m := tailStart j + n
    change (Quotient.mk' (mapLoop (BasedMap.const (E.stage m) (F.stage m)) a) :
      HomotopyGroup.Pi (excessDegree j + n + 2) (F.stage m) (F.stage m).point) = Quotient.mk' GenLoop.const
    exact congrArg Quotient.mk' (GenLoop.ext _ _ (fun _ => rfl))
  rw [h, zero_comp]

private def wedgeProjection {J : Type u} [DecidableEq J] (E : J → ConvenientSpectrum.{u})
    (i : J) : convenientWedge E ⟶ E i :=
  strictWedgeDesc fun k => if h : k = i then h.symm ▸ 𝟙 (E i) else
    ⟨zeroSpectrumMap (E k).obj (E i).obj⟩

theorem wedgePiComparison_injective {J : Type u} (E : J → ConvenientSpectrum.{u}) (j : ℤ) :
    Function.Injective (wedgePiComparison E j) := by
  classical
  let A (i : J) : Type u := stablePi (E i).obj j
  have hl (i : J) (x : ⨁ i, A i) :
      stablePiMap (wedgeProjection E i).hom j (wedgePiComparison E j x) = x i := by
    let lhs := (stablePiMap (wedgeProjection E i).hom j).hom.comp (wedgePiComparison E j)
    let rhs : (⨁ i, A i) →+ A i := DFinsupp.evalAddMonoidHom i
    suffices lhs = rhs from DFunLike.congr_fun this x
    apply DirectSum.addHom_ext
    intro k v
    change stablePiMap (wedgeProjection E i).hom j (wedgePiComparison E j (DirectSum.of A k v)) =
      DirectSum.of A k v i
    rw [wedgePiComparison, DirectSum.toAddMonoid_of]
    change (stablePiMap (convenientWedgeSummand E k).hom j ≫
      stablePiMap (wedgeProjection E i).hom j) v = _
    have hm := (stablePiFunctor j).map_comp
      (convenientWedgeSummand E k).hom (wedgeProjection E i).hom
    refine (congrArg (fun g : stablePi (E k).obj j ⟶ stablePi (E i).obj j => g v) hm.symm).trans ?_
    change stablePiMap (convenientWedgeSummand E k ≫ wedgeProjection E i).hom j v = _
    rw [wedgeProjection, strictWedgeDesc_fac]
    by_cases h : k = i
    · subst k
      erw [dite_eq_left rfl, DirectSum.of_eq_same]
      exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom ((stablePiFunctor j).map_id _)) v
    · erw [dite_eq_right h]
      have hv : DirectSum.of A k v i = 0 := DirectSum.of_eq_of_ne (β := A) k i v (Ne.symm h)
      rw [hv]
      change stablePiMap (zeroSpectrumMap _ _) j v = _
      exact DFunLike.congr_fun
        (congrArg AddCommGrpCat.Hom.hom (stablePiMap_zeroSpectrumMap _ _ j)) v
  intro x y h
  apply DirectSum.ext
  intro i
  rw [← hl i x, ← hl i y, h]

theorem wedgeCohomology_of_wedgeCoproduct (h : Expected.wedgeCoproduct.{u}) :
    Expected.wedgeCohomology.{u} := by
  intro J E hE H q
  obtain ⟨hc⟩ := h E hE
  constructor
  · intro a b hab
    exact Cofan.IsColimit.hom_ext hc a b (congrFun hab)
  · intro f
    exact ⟨Cofan.IsColimit.desc hc f, funext (Cofan.IsColimit.fac hc f)⟩

open P202Specs.Topology (PointedMap componentMap cubeClass cubeMap)

private structure CompactProductCoordinates {J : Type u} (P : BasedSpace.{u})
    (X : J → BasedSpace.{u}) where
  equiv : P ≃ (∀ i, X i)
  continuous_proj : ∀ i, Continuous fun p => equiv p i
  continuous_assemble : ∀ {D : Type} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    (f : ∀ i, C(D, X i)), Continuous fun x => equiv.symm (fun i => f i x)

private def spaceCoordinates {J : Type u} (X : J → BasedSpace.{u}) :
    CompactProductCoordinates (productSpace X) X where
  equiv := Equiv.refl _
  continuous_proj i := (productSpaceProjection X i).hom.continuous
  continuous_assemble f := continuous_into_productSpace fun i => (f i).continuous

private def loopCoordinates {J : Type u} (X : J → BasedSpace.{u}) :
    CompactProductCoordinates (loops (productSpace X)) (fun i => loops (X i)) where
  equiv :=
    { toFun := fun p i => (asPath p).map (productSpaceProjection X i).hom.continuous
      invFun := fun f =>
        ⟨⟨fun t i => asPath (f i) t,
          continuous_into_productSpace fun i => (asPath (f i)).continuous⟩,
          funext fun i => (asPath (f i)).source, funext fun i => (asPath (f i)).target⟩
      left_inv := fun p => loop_ext fun _ => rfl
      right_inv := fun p => funext fun _ => loop_ext fun _ => rfl }
  continuous_proj i := continuous_induced_rng.mpr
    ((ContinuousMap.continuous_postcomp (productSpaceProjection X i).hom).comp
      continuous_induced_dom)
  continuous_assemble := by
    intro D _ _ _ f
    let g : C(D × I, productSpace X) :=
      ⟨fun x i => asPath (f i x.1) x.2, continuous_into_productSpace fun i =>
        (show Continuous (fun p : Path (X i).point (X i).point × I => p.1 p.2) from
          continuous_eval).comp ((f i).continuous.prodMap continuous_id)⟩
    exact continuous_induced_rng.mpr g.curry.continuous

namespace CompactProductCoordinates

variable {J : Type u} {P Q : BasedSpace.{u}} {X Y : J → BasedSpace.{u}}

private def proj (c : CompactProductCoordinates P X) (i : J) : C(P, X i) :=
  ⟨fun p => c.equiv p i, c.continuous_proj i⟩

private theorem components_bijective (c : CompactProductCoordinates P X) :
    Function.Bijective (fun x : ZerothHomotopy P => fun i => componentMap (c.proj i) x) := by
  classical
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y fun a b h => Quotient.sound ?_
    have hp (i : J) : Joined (c.equiv a i) (c.equiv b i) := Quotient.exact (congrFun h i)
    let f (i : J) := (hp i).somePath
    exact ⟨⟨⟨fun t => c.equiv.symm (fun i => f i t), c.continuous_assemble fun i =>
      (f i).toContinuousMap⟩,
      c.equiv.injective (by rw [c.equiv.apply_symm_apply]; exact funext fun i => (f i).source),
      c.equiv.injective (by rw [c.equiv.apply_symm_apply]; exact funext fun i => (f i).target)⟩⟩
  · intro x
    refine ⟨ZerothHomotopy.mk (c.equiv.symm fun i => Quotient.out (x i)), funext fun i => ?_⟩
    change ZerothHomotopy.mk (c.equiv (c.equiv.symm (fun i => Quotient.out (x i))) i) = x i
    rw [c.equiv.apply_symm_apply]
    exact Quotient.out_eq _

private def pointedProj (c : CompactProductCoordinates P X) (p : P) (i : J) :
    PointedMap P (X i) p (c.equiv p i) :=
  ⟨c.proj i, rfl⟩

private theorem higher_bijective (c : CompactProductCoordinates P X) (p : P) (n : ℕ) :
    Function.Bijective (fun x : P202Specs.Topology.HigherPi (n + 1) P p =>
      fun i => higherInduced n (c.pointedProj p i) x) := by
  classical
  constructor
  · intro x y h
    apply MulOpposite.opEquiv.symm.injective
    change x.unop = y.unop
    refine Quotient.inductionOn₂ x.unop y.unop (motive := fun a b =>
      (∀ i, higherInduced n (c.pointedProj p i) (MulOpposite.op a) =
        higherInduced n (c.pointedProj p i) (MulOpposite.op b)) → a = b)
      (fun a b h => Quotient.sound ?_) (fun i => congrFun h i)
    have hyp (i : J) : GenLoop.Homotopic (cubeMap (c.pointedProj p i) a)
        (cubeMap (c.pointedProj p i) b) :=
      Quotient.exact (congrArg MulOpposite.unop (h i))
    let H (i : J) := Classical.choice (hyp i)
    refine ⟨{
      toFun := fun v => c.equiv.symm fun i => H i v
      continuous_toFun := c.continuous_assemble fun i => (H i).toContinuousMap
      map_zero_left := fun v => c.equiv.injective ?_
      map_one_left := fun v => c.equiv.injective ?_
      prop' := fun t v hv => c.equiv.injective ?_
    }⟩
    · rw [c.equiv.apply_symm_apply]
      exact funext fun i => (H i).map_zero_left v
    · rw [c.equiv.apply_symm_apply]
      exact funext fun i => (H i).map_one_left v
    · change c.equiv (c.equiv.symm (fun i => H i (t, v))) = c.equiv (a v)
      rw [c.equiv.apply_symm_apply]
      exact funext fun i => (H i).eq_fst t hv
  · intro x
    let a (i : J) := Quotient.out (x i).unop
    let b : GenLoop (Fin (n + 1)) P p :=
      ⟨⟨fun t => c.equiv.symm (fun i => a i t), c.continuous_assemble fun i => (a i).val⟩,
        fun v hv => c.equiv.injective (by
          change c.equiv (c.equiv.symm (fun i => a i v)) = c.equiv p
          rw [c.equiv.apply_symm_apply]
          exact funext fun i => GenLoop.boundary (a i) v hv)⟩
    refine ⟨cubeClass b, funext fun i => ?_⟩
    apply MulOpposite.opEquiv.symm.injective
    change Quotient.mk' (cubeMap (c.pointedProj p i) b) = (x i).unop
    have h : cubeMap (c.pointedProj p i) b = a i := by
      apply GenLoop.ext
      intro t
      change c.equiv (c.equiv.symm (fun k => a k t)) i = a i t
      rw [c.equiv.apply_symm_apply]
    rw [h]
    exact Quotient.out_eq _

private theorem weakEquivalence (c : CompactProductCoordinates P X)
    (d : CompactProductCoordinates Q Y) (f : C(P, Q)) (g : ∀ i, C(X i, Y i))
    (comm : ∀ p i, d.equiv (f p) i = g i (c.equiv p i))
    (hg : ∀ i, P202Specs.Topology.IsWeakHomotopyEquivalence (g i)) :
    P202Specs.Topology.IsWeakHomotopyEquivalence f := by
  have transfer {A B : Type u} {V W : J → Type u}
      {a : A → ∀ i, V i} {b : B → ∀ i, W i} {F : A → B}
      {G : ∀ i, V i → W i} (ha : Function.Bijective a)
      (hb : Function.Bijective b) (hG : ∀ i, Function.Bijective (G i))
      (h : ∀ x i, b (F x) i = G i (a x i)) : Function.Bijective F := by
    constructor
    · intro x y he
      exact ha.1 (funext fun i => (hG i).1 ((h x i).symm.trans ((congrArg
        (fun z => b z i) he).trans (h y i))))
    · intro y
      choose z hz using fun i => (hG i).2 (b y i)
      obtain ⟨x, hx⟩ := ha.2 z
      exact ⟨x, hb.1 (funext fun i => (h x i).trans ((congrArg
        (fun v : ∀ k, V k => G i (v i)) hx).trans (hz i)))⟩
  constructor
  · refine transfer c.components_bijective d.components_bijective (fun i => (hg i).1) ?_
    intro x i
    refine Quotient.inductionOn x fun p => ?_
    exact congrArg ZerothHomotopy.mk (comm p i)
  · intro n p
    let G (i : J) : PointedMap (X i) (Y i) (c.equiv p i) (d.equiv (f p) i) :=
      ⟨g i, (comm p i).symm⟩
    have hG (i : J) : Function.Bijective (higherInduced n (G i)) := by
      have h' (y : Y i) (hy : g i (c.equiv p i) = y) :
          Function.Bijective (higherInduced n
            (⟨g i, hy⟩ : PointedMap (X i) (Y i) (c.equiv p i) y)) := by
        subst y
        exact (hg i).2 n (c.equiv p i)
      exact h' _ (comm p i).symm
    refine transfer (c.higher_bijective p n) (d.higher_bijective (f p) n) hG ?_
    intro x i
    let φ (x : P202Specs.Topology.HigherPi (n + 1) P p) : Prop :=
      higherInduced n (d.pointedProj (f p) i)
          (higherInduced n (⟨f, rfl⟩ : PointedMap P Q p (f p)) x) =
        higherInduced n (G i) (higherInduced n (c.pointedProj p i) x)
    change φ (MulOpposite.op x.unop)
    refine Quotient.inductionOn x.unop (motive := fun a => φ (MulOpposite.op a)) (fun a => ?_)
    apply congrArg cubeClass
    exact GenLoop.ext _ _ fun t => comm (a t) i

end CompactProductCoordinates

theorem productIsOmega_conditional : Expected.productIsOmega.{u} := by
  intro J E hE n
  refine (spaceCoordinates (fun i => (E i).obj.stage n)).weakEquivalence
    (loopCoordinates (fun i => (E i).obj.stage (n + 1)))
    (adjoint ((productSpectrum E).obj.structureMap n)).hom
    (fun i => (adjoint ((E i).obj.structureMap n)).hom) ?_ (fun i => hE i n)
  intro p i
  exact loop_ext fun _ => rfl

private def wedgeSpaceProjection {J : Type u} [DecidableEq J] (X : J → BasedSpace.{u})
    (i : J) : BasedMap (wedgeSpace X) (X i) :=
  wedgeSpaceDesc fun k => if h : k = i then h.symm ▸ BasedMap.id (X i) else
    BasedMap.const (X k) (X i)

private theorem wedgeSpaceProjection_of {J : Type u} [DecidableEq J] (X : J → BasedSpace.{u})
    (i : J) (x : X i) : wedgeSpaceProjection X i (wedgeInclusion X i x) = x := by
  change (if h : i = i then h.symm ▸ BasedMap.id (X i) else
    BasedMap.const (X i) (X i)) x = x
  rw [dite_eq_left rfl]
  rfl

private theorem wedgeSpaceProjection_of_ne {J : Type u} [DecidableEq J]
    (X : J → BasedSpace.{u}) {i k : J} (hki : k ≠ i) (x : X k) :
    wedgeSpaceProjection X i (wedgeInclusion X k x) = (X i).point := by
  change (if h : k = i then h.symm ▸ BasedMap.id (X i) else
    BasedMap.const (X k) (X i)) x = _
  rw [dite_eq_right hki]
  rfl

private theorem wedgeSpaceProjection_ext {J : Type u} [DecidableEq J]
    (X : J → BasedSpace.{u}) {x y : wedgeSpace X}
    (h : ∀ i, wedgeSpaceProjection X i x = wedgeSpaceProjection X i y) : x = y := by
  revert h
  induction x using Quot.ind with
  | mk a =>
    induction y using Quot.ind with
    | mk b =>
      rcases a with _ | ⟨i, x⟩ <;> rcases b with _ | ⟨k, y⟩
      · intro
        rfl
      · intro h
        change (wedgeSpace X).point = wedgeInclusion X k y
        change ∀ i, wedgeSpaceProjection X i (wedgeSpace X).point =
          wedgeSpaceProjection X i (wedgeInclusion X k y) at h
        have he : (X k).point = y := by
          simpa only [wedgeSpaceProjection_of, BasedMap.point_eq] using h k
        rw [← he, BasedMap.point_eq]
      · intro h
        change wedgeInclusion X i x = (wedgeSpace X).point
        change ∀ k, wedgeSpaceProjection X k (wedgeInclusion X i x) =
          wedgeSpaceProjection X k (wedgeSpace X).point at h
        have he : x = (X i).point := by
          simpa only [wedgeSpaceProjection_of, BasedMap.point_eq] using h i
        rw [he, BasedMap.point_eq]
      · intro h
        change wedgeInclusion X i x = wedgeInclusion X k y
        change ∀ l, wedgeSpaceProjection X l (wedgeInclusion X i x) =
          wedgeSpaceProjection X l (wedgeInclusion X k y) at h
        by_cases hik : i = k
        · subst k
          exact congrArg (wedgeInclusion X i) (by simpa only [wedgeSpaceProjection_of] using h i)
        · have hx : x = (X i).point := by
            simpa only [wedgeSpaceProjection_of, wedgeSpaceProjection_of_ne X (Ne.symm hik)] using h i
          have hy : y = (X k).point := by
            simpa only [wedgeSpaceProjection_of, wedgeSpaceProjection_of_ne X hik] using (h k).symm
          rw [hx, hy, BasedMap.point_eq, BasedMap.point_eq]

private theorem wedgeSpace_isCGWH {J : Type u} (X : J → BasedSpace.{u}) (h : ∀ i, IsCGWH (X i)) :
    IsCGWH (wedgeSpace X) := by
  classical
  refine ⟨wedgeSpace_isCG X fun i => (h i).1, fun K a b => ?_⟩
  have he : {x | a x = b x} =
      ⋂ i, {x | wedgeSpaceProjection X i (a x) = wedgeSpaceProjection X i (b x)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i => congrArg (wedgeSpaceProjection X i) h, wedgeSpaceProjection_ext X⟩
  rw [he]
  exact isClosed_iInter fun i => (h i).2 K
    ((wedgeSpaceProjection X i).hom.comp a) ((wedgeSpaceProjection X i).hom.comp b)

/-- A compact subset of the weak wedge meets finitely many summands away from
the common point. This uses the final topology and closed points. -/
theorem compact_wedge_finite_summands {J : Type u} (X : J → BasedSpace.{u})
    (hX : ∀ i, T1Space (X i)) (K : Set (wedgeSpace X)) (hK : IsCompact K) :
    {i | ∃ x : X i, x ≠ (X i).point ∧ wedgeInclusion X i x ∈ K}.Finite := by
  classical
  let S := {i | ∃ x : X i, x ≠ (X i).point ∧ wedgeInclusion X i x ∈ K}
  choose x hx hxK using (fun i : S => i.property)
  let z (i : S) := wedgeInclusion X i.val (x i)
  have hcoord (i k : S) :
      wedgeSpaceProjection X i.val (z k) =
        if h : k = i then h.symm ▸ x i else (X i.val).point := by
    by_cases h : k = i
    · subst k
      simp [z, wedgeSpaceProjection_of]
    · rw [dite_eq_right h]
      exact wedgeSpaceProjection_of_ne X (fun he => h (Subtype.ext he)) (x k)
  have hz : Function.Injective z := by
    intro i k hi
    by_contra hn
    have hp := congrArg (wedgeSpaceProjection X i.val) hi
    rw [hcoord i i, hcoord i k, dite_eq_left rfl, dite_eq_right (Ne.symm hn)] at hp
    exact hx i hp
  have closed_image (A : Set S) : IsClosed (z '' A) := by
    apply isQuotientMap_quot_mk.isClosed_preimage.1
    apply isClosed_sum_iff.2
    constructor
    · have he : Sum.inl ⁻¹' (Quot.mk (wedgeRel X) ⁻¹' (z '' A)) = ∅ := by
        ext p
        constructor
        · rintro ⟨i, hi, he⟩
          have hp := congrArg (wedgeSpaceProjection X i.val) he
          change wedgeSpaceProjection X i.val (z i) = (X i.val).point at hp
          rw [hcoord i i, dite_eq_left rfl] at hp
          exact False.elim (hx i hp)
        · exact False.elim
      erw [he]
      exact isClosed_empty
    · apply isClosed_sigma_iff.2
      intro i
      let := hX i
      by_cases hi : i ∈ S
      · let k : S := ⟨i, hi⟩
        have he :
            Sigma.mk i ⁻¹' (Sum.inr ⁻¹' (Quot.mk (wedgeRel X) ⁻¹' (z '' A))) =
              if k ∈ A then {x k} else ∅ := by
          ext a
          change wedgeInclusion X i a ∈ z '' A ↔ _
          constructor
          · rintro ⟨l, hl, he⟩
            have hkl : k = l := by
              by_contra hne
              have hp := congrArg (wedgeSpaceProjection X l.val) he
              change wedgeSpaceProjection X l.val (z l) =
                wedgeSpaceProjection X l.val (wedgeInclusion X k.val a) at hp
              rw [hcoord l l, dite_eq_left rfl, wedgeSpaceProjection_of_ne X
                (fun h => hne (Subtype.ext h))] at hp
              exact hx l hp
            subst l
            have hp := congrArg (wedgeSpaceProjection X i) he
            change wedgeSpaceProjection X k.val (z k) =
              wedgeSpaceProjection X k.val (wedgeInclusion X k.val a) at hp
            rw [hcoord k k, dite_eq_left rfl, wedgeSpaceProjection_of] at hp
            simpa [hl] using hp.symm
          · by_cases hk : k ∈ A
            · simp only [hk, ite_true, Set.mem_singleton_iff]
              rintro rfl
              exact ⟨k, hk, rfl⟩
            · simp [hk]
        erw [he]
        split <;> simp
      · have he :
            Sigma.mk i ⁻¹' (Sum.inr ⁻¹' (Quot.mk (wedgeRel X) ⁻¹' (z '' A))) = ∅ := by
          ext a
          change wedgeInclusion X i a ∈ z '' A ↔ _
          constructor
          · rintro ⟨k, hk, he⟩
            have hki : i ≠ k.val := fun he => hi (he.symm ▸ k.property)
            have hp := congrArg (wedgeSpaceProjection X k.val) he
            rw [hcoord k k, dite_eq_left rfl, wedgeSpaceProjection_of_ne X hki] at hp
            exact False.elim (hx k hp)
          · exact False.elim
        erw [he]
        exact isClosed_empty
  have hr : IsCompact (Set.range z) := by
    rw [← Set.image_univ]
    exact hK.of_isClosed_subset (closed_image Set.univ) (by rintro _ ⟨i, _, rfl⟩; exact hxK i)
  have hd : IsDiscrete (Set.range z) := by
    apply isDiscrete_iff_forall_mem_exists_isClosed.2
    intro T hT
    refine ⟨z '' (z ⁻¹' T), closed_image _, ?_⟩
    rw [Set.image_preimage_eq_inter_range, Set.inter_assoc, Set.inter_self, Set.inter_eq_left.mpr hT]
  have := (hr.finite hd).to_subtype
  exact Set.finite_coe_iff.1 (Finite.of_injective (fun i : S => (⟨z i, ⟨i, rfl⟩⟩ : Set.range z))
    (fun _ _ h => hz (congrArg Subtype.val h)))

private def rawConvenientWedge {J : Type u} (E : J → ConvenientSpectrum.{u}) :
    ConvenientSpectrum.{u} :=
  ⟨wedge (fun i => (E i).obj), fun n =>
    wedgeSpace_isCGWH _ fun i => (E i).property n⟩

private def wedgeReflectionIso {J : Type u} (E : J → ConvenientSpectrum.{u}) :
    rawConvenientWedge E ≅ convenientWedge E where
  hom := ⟨spectrumReflectionMap _ _⟩
  inv := spectrumReflectionDesc _ (𝟙 (rawConvenientWedge E).obj)
  hom_inv_id := by
    apply ObjectProperty.hom_ext convenientStages
    exact spectrumReflectionDesc_fac _ _
  inv_hom_id := by
    apply ObjectProperty.hom_ext convenientStages
    apply SpectrumMap.ext
    intro n z
    exact Quotient.inductionOn z fun x => rfl

private def wedgeKeep {J : Type u} (E : J → Spectrum.{u}) (s : Finset J)
    [DecidableEq J] : wedge E ⟶ wedge E :=
  rawWedgeDesc fun i => if i ∈ s then wedgeSummand E i else zeroSpectrumMap (E i) (wedge E)

private def rescale (left : Bool) (s t : I) : I :=
  Set.projIcc 0 1 zero_le_one (if left then (1 + (s : ℝ)) * (t : ℝ)
    else (1 + (s : ℝ)) * (t : ℝ) - (s : ℝ))

private theorem continuous_rescale (left : Bool) : Continuous fun p : I × I => rescale left p.1 p.2 := by
  cases left <;> unfold rescale <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    exact continuous_projIcc.comp (by fun_prop)

private theorem rescale_start (left : Bool) (t : I) : rescale left 0 t = t := by
  cases left <;> simp [rescale, Set.projIcc_of_mem zero_le_one t.property]

private theorem rescale_zero (left : Bool) (s : I) : rescale left s 0 = 0 := by
  cases left <;> simp [rescale, Set.projIcc_of_le_left, unitInterval.nonneg s]

private theorem rescale_one (left : Bool) (s : I) : rescale left s 1 = 1 := by
  cases left <;> simp [rescale, Set.projIcc_of_right_le, unitInterval.nonneg s]

/-- On the summands, slide the suspension coordinate into the first or
second half while keeping its endpoints fixed. -/
private def wedgeSplitCylinder {J : Type u} (E : J → Spectrum.{u}) (m : ℕ)
    (B : J → Bool) :
    C((wedge E).stage m × (I × I), (wedge E).stage (m + 1)) := by
  let X n := fun i => (E i).stage n
  let g (a : PUnit ⊕ (Σ i, X m i)) (p : I × I) : wedgeSpace (X (m + 1)) :=
    a.elim (fun _ => (wedgeSpace (X (m + 1))).point) (fun q =>
      wedgeInclusion (X (m + 1)) q.1 ((E q.1).structureMap m
        (suspMk _ (rescale (B q.1) p.1 p.2) q.2)))
  have hg (p : I × I) : ∀ a b, wedgeRel (X m) a b → g a p = g b p := by
    rintro _ _ ⟨i, rfl, rfl⟩
    change wedgeInclusion (X (m + 1)) i ((E i).structureMap m
      (suspMk _ (rescale (B i) p.1 p.2) ((E i).stage m).point)) = _
    rw [suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq, BasedMap.point_eq]
    rfl
  let f (p : (wedge E).stage m × (I × I)) := Quot.lift (fun a => g a p.2) (hg p.2) p.1
  refine ⟨f, ?_⟩
  apply isQuotientMap_quot_mk.continuous_lift_prod_left
  have hc (i : J) : Continuous fun p : X m i × (I × I) => g (Sum.inr ⟨i, p.1⟩) p.2 :=
    (wedgeInclusion (X (m + 1)) i).hom.continuous.comp <|
      ((E i).structureMap m).hom.continuous.comp <| (continuous_suspMk _).comp <|
        ((continuous_rescale (B i)).comp continuous_snd).prodMk continuous_fst
  have hs : Continuous fun p : (Σ i, X m i) × (I × I) => g (Sum.inr p.1) p.2 :=
    ((continuous_sigma (f := fun z : Σ i, X m i × (I × I) =>
      g (Sum.inr ⟨z.1, z.2.1⟩) z.2.2) hc).comp Homeomorph.sigmaProdDistrib.continuous)
  exact ((continuous_sumElim.2 ⟨continuous_const, hs⟩).comp
    Homeomorph.sumProdDistrib.continuous).congr (by rintro ⟨a | a, p⟩ <;> rfl)

private theorem wedgeSplitCylinder_start {J : Type u} (E : J → Spectrum.{u}) (m : ℕ)
    (B : J → Bool) (x : (wedge E).stage m) (t : I) :
    wedgeSplitCylinder E m B (x, 0, t) = (wedge E).structureMap m (suspMk _ t x) := by
  refine Quot.inductionOn x ?_
  rintro (_ | ⟨i, x⟩)
  · rfl
  · change wedgeInclusion (fun k => (E k).stage (m + 1)) i ((E i).structureMap m (suspMk _ (rescale (B i) 0 t) x)) =
      wedgeInclusion (fun k => (E k).stage (m + 1)) i ((E i).structureMap m (suspMk _ t x))
    rw [rescale_start]

private theorem wedgeSplitCylinder_endpoint {J : Type u} (E : J → Spectrum.{u}) (m : ℕ)
    (B : J → Bool) (x : (wedge E).stage m) (s t : I) (ht : t = 0 ∨ t = 1) :
    wedgeSplitCylinder E m B (x, s, t) = ((wedge E).stage (m + 1)).point := by
  refine Quot.inductionOn x ?_
  rintro (_ | ⟨i, x⟩)
  · rfl
  · change wedgeInclusion (fun k => (E k).stage (m + 1)) i ((E i).structureMap m (suspMk _ (rescale (B i) s t) x)) = _
    rcases ht with rfl | rfl
    · rw [rescale_zero, suspMk_eq_point (Or.inl rfl), BasedMap.point_eq, BasedMap.point_eq]
      rfl
    · rw [rescale_one, suspMk_eq_point (Or.inr (Or.inl rfl)), BasedMap.point_eq, BasedMap.point_eq]
      rfl

private def wedgeRemove {J : Type u} (E : J → Spectrum.{u}) (s : Finset J)
    [DecidableEq J] : wedge E ⟶ wedge E :=
  rawWedgeDesc fun i => if i ∈ s then zeroSpectrumMap (E i) (wedge E) else wedgeSummand E i

private def wedgeStep {J : Type u} (E : J → Spectrum.{u}) {m d : ℕ}
    (a : CubicalLoop d ((wedge E).stage m)) : CubicalLoop (d + 1) ((wedge E).stage (m + 1)) :=
  mapLoop ((wedge E).structureMap m) (suspendLoop a)

private theorem wedgeSplitCylinder_finish {J : Type u} [DecidableEq J] (E : J → Spectrum.{u})
    (m : ℕ) (s : Finset J) (x : (wedge E).stage m) (t : I) :
    wedgeSplitCylinder E m (fun i => decide (i ∈ s)) (x, 1, t) =
      if (t : ℝ) ≤ 1 / 2 then (wedge E).structureMap m (suspMk _
        (Set.projIcc 0 1 zero_le_one (2 * t)) ((wedgeKeep E s).level m x))
      else (wedge E).structureMap m (suspMk _
        (Set.projIcc 0 1 zero_le_one (2 * t - 1)) ((wedgeRemove E s).level m x)) := by
  refine Quot.inductionOn x ?_
  rintro (_ | ⟨i, x⟩)
  · split <;> exact ((wedge E).structureMap m).point_eq.symm.trans
      (congrArg ((wedge E).structureMap m)
        (suspMk_eq_point (Or.inr (Or.inr rfl)))).symm
  · let X := fun k => (E k).stage (m + 1)
    have hl : (wedgeKeep E s).level m (wedgeInclusion _ i x) =
        if i ∈ s then wedgeInclusion _ i x else ((wedge E).stage m).point := by
      change (if i ∈ s then wedgeSummand E i else zeroSpectrumMap (E i) (wedge E)).level m x = _
      by_cases h : i ∈ s <;> simp only [ite_eq_left, h] <;> rfl
    have hr : (wedgeRemove E s).level m (wedgeInclusion _ i x) =
        if i ∈ s then ((wedge E).stage m).point else wedgeInclusion _ i x := by
      change (if i ∈ s then zeroSpectrumMap (E i) (wedge E) else wedgeSummand E i).level m x = _
      by_cases h : i ∈ s <;> simp only [ite_eq_left, h] <;> rfl
    change wedgeInclusion X i ((E i).structureMap m
      (suspMk _ (rescale (decide (i ∈ s)) 1 t) x)) = _
    erw [hl, hr]
    have hone : ((1 : I) : ℝ) = 1 := rfl
    by_cases hi : i ∈ s <;> by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [ite_eq_left ht, hi, decide_true, rescale, hone, ite_true]
      norm_num
      rfl
    · simp only [ite_eq_right ht, hi, decide_true, rescale, hone, ite_true]
      have hp : (Set.projIcc 0 1 zero_le_one ((1 + 1) * (t : ℝ)) : I) = 1 :=
        Set.projIcc_of_right_le _ (by linarith)
      rw [hp, suspMk_eq_point (Or.inr (Or.inl rfl)), BasedMap.point_eq, BasedMap.point_eq]
      change _ = (wedge E).structureMap m (suspMk _ _ ((wedge E).stage m).point)
      rw [suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq]
      rfl
    · simp only [ite_eq_left ht, hi, decide_false, rescale, hone, ite_false,
        Bool.false_eq_true]
      have hp : (Set.projIcc 0 1 zero_le_one ((1 + 1) * (t : ℝ) - 1) : I) = 0 :=
        Set.projIcc_of_le_left _ (by linarith)
      rw [hp, suspMk_eq_point (Or.inl rfl), BasedMap.point_eq, BasedMap.point_eq]
      change _ = (wedge E).structureMap m (suspMk _ _ ((wedge E).stage m).point)
      rw [suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq]
      rfl
    · simp only [ite_eq_right ht, hi, decide_false, rescale, hone, ite_false, Bool.false_eq_true]
      norm_num
      rfl

private theorem wedgeStep_split {J : Type u} [DecidableEq J] (E : J → Spectrum.{u})
    (s : Finset J) {m d : ℕ} (a : CubicalLoop d ((wedge E).stage m)) :
    GenLoop.Homotopic (wedgeStep E a)
      (GenLoop.transAt (Fin.last d) (wedgeStep E (mapLoop ((wedgeKeep E s).level m) a))
        (wedgeStep E (mapLoop ((wedgeRemove E s).level m) a))) := by
  refine ⟨{
    toFun := fun p => wedgeSplitCylinder E m (fun i => decide (i ∈ s))
      (a (Fin.init p.2), p.1, p.2 (Fin.last d))
    continuous_toFun := (wedgeSplitCylinder E m _).continuous.comp
      ((a.val.continuous.comp ((continuous_init d).comp continuous_snd)).prodMk
        (continuous_fst.prodMk ((continuous_apply _).comp continuous_snd)))
    map_zero_left := fun v => wedgeSplitCylinder_start E m _ _ _
    map_one_left := ?_
    prop' := ?_
  }⟩
  · intro v
    rw [wedgeSplitCylinder_finish]
    change _ = if (v (Fin.last d) : ℝ) ≤ 1 / 2 then
      wedgeStep E (mapLoop ((wedgeKeep E s).level m) a)
        (Function.update v (Fin.last d) (Set.projIcc 0 1 zero_le_one (2 * v (Fin.last d))))
      else wedgeStep E (mapLoop ((wedgeRemove E s).level m) a)
        (Function.update v (Fin.last d) (Set.projIcc 0 1 zero_le_one (2 * v (Fin.last d) - 1)))
    by_cases hv : (v (Fin.last d) : ℝ) ≤ 1 / 2
    · rw [ite_eq_left hv, ite_eq_left hv]
      change _ = (wedge E).structureMap m (suspMk _
        (Function.update v (Fin.last d) _ (Fin.last d))
        ((wedgeKeep E s).level m (a (Fin.init (Function.update v (Fin.last d) _)))))
      rw [Function.update_self]
      congr 4
      funext i
      exact (Function.update_of_ne (Fin.castSucc_ne_last i) _ _).symm
    · rw [ite_eq_right hv, ite_eq_right hv]
      change _ = (wedge E).structureMap m (suspMk _
        (Function.update v (Fin.last d) _ (Fin.last d))
        ((wedgeRemove E s).level m (a (Fin.init (Function.update v (Fin.last d) _)))))
      rw [Function.update_self]
      congr 4
      funext i
      exact (Function.update_of_ne (Fin.castSucc_ne_last i) _ _).symm
  · rintro t v ⟨i, hi⟩
    have h0 := GenLoop.boundary (wedgeStep E a) v ⟨i, hi⟩
    change wedgeSplitCylinder E m (fun i => decide (i ∈ s)) (a (Fin.init v), t, v (Fin.last d)) = wedgeStep E a v
    rw [h0]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · rw [GenLoop.boundary a _ ⟨k, hi⟩]
      rfl
    · exact wedgeSplitCylinder_endpoint E m _ _ t _ hi

private def stableClass (E : Spectrum.{u}) (j : ℤ) (n : ℕ)
    (a : CubicalLoop (excessDegree j + n + 2) (E.stage (tailStart j + n))) : stablePi E j :=
  colimit.ι (stablePiDiagram E j) n (Quotient.mk' a)

private theorem stableClass_map {E F : Spectrum.{u}} (f : E ⟶ F) (j : ℤ) (n : ℕ)
    (a : CubicalLoop (excessDegree j + n + 2) (E.stage (tailStart j + n))) :
    stablePiMap f j (stableClass E j n a) =
      stableClass F j n (mapLoop (f.level (tailStart j + n)) a) :=
  DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (ι_colimMap (stablePiNatTrans f j) n)) (Quotient.mk' a)

private theorem stableClass_step {J : Type u} (E : J → Spectrum.{u}) (j : ℤ) (n : ℕ)
    (a : CubicalLoop (excessDegree j + n + 2) ((wedge E).stage (tailStart j + n))) :
    stableClass (wedge E) j (n + 1) (wedgeStep E a) = stableClass (wedge E) j n a := by
  let F := stablePiDiagram (wedge E) j
  have ht : F.map (homOfLE (Nat.le_succ n)) (Quotient.mk' a) =
      Quotient.mk' (wedgeStep E a) := by
    dsimp only [F, stablePiDiagram]
    rw [Functor.ofSequence_map_homOfLE_succ]
    rfl
  exact (congrArg (colimit.ι F (n + 1)) ht).symm.trans
    (ConcreteCategory.congr_hom (colimit.w F (homOfLE (Nat.le_succ n))) (Quotient.mk' a))

private theorem stableClass_wedge_split {J : Type u} [DecidableEq J] (E : J → Spectrum.{u})
    (j : ℤ) (n : ℕ) (s : Finset J)
    (a : CubicalLoop (excessDegree j + n + 2) ((wedge E).stage (tailStart j + n))) :
    stableClass (wedge E) j n a =
      stableClass (wedge E) j n (mapLoop ((wedgeRemove E s).level (tailStart j + n)) a) +
      stableClass (wedge E) j n (mapLoop ((wedgeKeep E s).level (tailStart j + n)) a) := by
  rw [← stableClass_step E j n a, ← stableClass_step E j n (mapLoop ((wedgeRemove E s).level _) a),
    ← stableClass_step E j n (mapLoop ((wedgeKeep E s).level _) a)]
  unfold stableClass
  let F := stablePiDiagram (wedge E) j
  let q (b : CubicalLoop (excessDegree j + n + 2 + 1)
      ((wedge E).stage (tailStart j + n + 1))) : F.obj (n + 1) := Quotient.mk' b
  have he : q (wedgeStep E a) =
      q (wedgeStep E (mapLoop ((wedgeRemove E s).level _) a)) +
        q (wedgeStep E (mapLoop ((wedgeKeep E s).level _) a)) :=
    (Quotient.sound (wedgeStep_split E s a)).trans
      (HomotopyGroup.mul_spec (i := Fin.last _)).symm
  let f := (colimit.ι F (n + 1)).hom
  exact (congrArg (fun x : F.obj (n + 1) => f x) he).trans (f.map_add _ _)

private def rawWedgePiComparison {J : Type u} (E : J → Spectrum.{u}) (j : ℤ) :
    (⨁ i, stablePi (E i) j) →+ stablePi (wedge E) j := by
  classical
  exact DirectSum.toAddMonoid fun i => (stablePiMap (wedgeSummand E i) j).hom

private noncomputable local instance :
    PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
  preservesFilteredColimitsOfSize_of_univLE.{u, u} (forget AddCommGrpCat.{u})

private theorem rawWedgePiComparison_surjective {J : Type u} (E : J → Spectrum.{u})
    (hE : ∀ i n, T1Space ((E i).stage n)) (j : ℤ) :
    Function.Surjective (rawWedgePiComparison E j) := by
  classical
  let W := wedge E
  intro y
  obtain ⟨n, ⟨a⟩, rfl⟩ := Concrete.colimit_exists_rep (stablePiDiagram W j) y
  let m := tailStart j + n
  let X := fun i => (E i).stage m
  let R := (rawWedgePiComparison E j).range
  have finite_support (b : CubicalLoop (excessDegree j + n + 2) (W.stage m)) :
      {i | ∃ x : X i, x ≠ (X i).point ∧ wedgeInclusion X i x ∈ Set.range b}.Finite :=
    compact_wedge_finite_summands X (fun i => hE i m) _ (isCompact_range b.val.continuous)
  have finite_sum (s : Finset J) (b : CubicalLoop (excessDegree j + n + 2) (W.stage m))
      (hs : ∀ i x, x ≠ (X i).point → wedgeInclusion X i x ∈ Set.range b → i ∈ s) :
      stableClass W j n b ∈ R := by
    induction s using Finset.induction_on generalizing b with
    | empty =>
      have hb : b = GenLoop.const := by
        apply GenLoop.ext
        intro t
        have H : ∀ z : W.stage m, z ∈ Set.range b → z = (W.stage m).point := by
          intro z
          refine Quot.inductionOn z ?_
          rintro (_ | ⟨i, x⟩) hx
          · rfl
          · change wedgeInclusion X i x = (wedgeSpace X).point
            have he : x = (X i).point := by
              by_contra h
              exact Finset.notMem_empty i (hs i x h hx)
            rw [he, BasedMap.point_eq]
        exact H _ ⟨t, rfl⟩
      subst b
      have hzero : stableClass W j n GenLoop.const = 0 :=
        (colimit.ι (stablePiDiagram W j) n).hom.map_zero
      rw [hzero]
      exact R.zero_mem
    | insert i s hi ih =>
      let l := mapLoop ((wedgeKeep E {i}).level m) b
      let r := mapLoop ((wedgeRemove E {i}).level m) b
      have hsplit : stableClass W j n b = stableClass W j n r + stableClass W j n l :=
        stableClass_wedge_split E j n {i} b
      have hl : stableClass W j n l ∈ R := by
        let c := mapLoop (wedgeSpaceProjection X i) b
        have he : l = mapLoop ((wedgeSummand E i).level m) c := by
          apply GenLoop.ext
          intro v
          have H (z : W.stage m) : (wedgeKeep E {i}).level m z =
              (wedgeSummand E i).level m (wedgeSpaceProjection X i z) := by
            refine Quot.inductionOn z ?_
            rintro (_ | ⟨k, x⟩)
            · exact ((wedgeSummand E i).level m).point_eq.symm
            · change (if k ∈ ({i} : Finset J) then wedgeSummand E k
                else zeroSpectrumMap (E k) W).level m x =
                  (wedgeSummand E i).level m (wedgeSpaceProjection X i (wedgeInclusion X k x))
              by_cases hk : k = i
              · subst k
                rw [ite_eq_left (Finset.mem_singleton_self i), wedgeSpaceProjection_of]
              · rw [ite_eq_right (by simpa using hk), wedgeSpaceProjection_of_ne X hk]
                exact ((wedgeSummand E i).level m).point_eq.symm
          exact H (b v)
        refine ⟨DirectSum.of (fun k => (stablePi (E k) j : Type u)) i
          (stableClass (E i) j n c), ?_⟩
        rw [rawWedgePiComparison, DirectSum.toAddMonoid_of, he]
        exact stableClass_map (wedgeSummand E i) j n c
      have hr : stableClass W j n r ∈ R := by
        apply ih r
        intro k x hx hz
        obtain ⟨v, hv⟩ := hz
        have hn : wedgeInclusion X k x ≠ (wedgeSpace X).point := by
          intro e
          apply hx
          have he := congrArg (wedgeSpaceProjection X k) e
          simpa only [wedgeSpaceProjection_of, BasedMap.point_eq] using he
        have H (z : W.stage m) (hz : z ∈ Set.range b)
            (he : (wedgeRemove E {i}).level m z = wedgeInclusion X k x) : k ∈ s := by
          revert hz he
          refine Quot.inductionOn z ?_
          rintro (_ | ⟨q, y⟩) hz he
          · exact (hn he.symm).elim
          · change (if q ∈ ({i} : Finset J) then zeroSpectrumMap (E q) W
              else wedgeSummand E q).level m y = wedgeInclusion X k x at he
            by_cases hq : q = i
            · rw [ite_eq_left (Finset.mem_singleton.2 hq)] at he
              exact (hn he.symm).elim
            · rw [ite_eq_right (Finset.notMem_singleton.2 hq)] at he
              change wedgeInclusion X q y = wedgeInclusion X k x at he
              have hqk : q = k := by
                by_contra hnq
                have hh := congrArg (wedgeSpaceProjection X k) he
                rw [wedgeSpaceProjection_of_ne X hnq, wedgeSpaceProjection_of] at hh
                exact hx hh.symm
              subst q
              exact (Finset.mem_insert.1 (hs k x hx (he ▸ hz))).resolve_left hq
        exact H (b v) ⟨v, rfl⟩ hv
      rw [hsplit]
      exact R.add_mem hr hl
  let s := (finite_support a).toFinset
  exact finite_sum s a (fun i x hx hz => (Set.Finite.mem_toFinset _).2 ⟨x, hx, hz⟩)

theorem wedgePi_conditional : Expected.wedgePi.{u} := by
  intro J E hE j
  classical
  refine ⟨wedgePiComparison_injective E j, ?_⟩
  let F := fun i => (E i).obj
  let r := (wedgeReflectionIso E).hom.hom
  have ht (i n) : T1Space ((F i).stage n) := by
    obtain ⟨X, e, _⟩ := hE i
    let := (X n).hausdorff
    exact (e n).t1Space
  have hraw := rawWedgePiComparison_surjective F ht j
  have : IsIso r := ((convenientStages.ι).mapIso (wedgeReflectionIso E)).isIso_hom
  have : IsIso (stablePiMap r j) := (stablePiFunctor j).map_isIso r
  have hs := (ConcreteCategory.isIso_iff_bijective (stablePiMap r j)).1 inferInstance
  have he : (stablePiMap r j).hom.comp (rawWedgePiComparison F j) = wedgePiComparison E j := by
    apply DirectSum.addHom_ext
    intro i x
    change stablePiMap r j (rawWedgePiComparison F j (DirectSum.of _ i x)) =
      wedgePiComparison E j (DirectSum.of _ i x)
    rw [rawWedgePiComparison, wedgePiComparison, DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of]
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      ((stablePiFunctor j).map_comp (wedgeSummand F i) r).symm) x
  intro y
  obtain ⟨b, hb⟩ := hs.2 y
  obtain ⟨a, ha⟩ := hraw b
  exact ⟨a, (DFunLike.congr_fun he a).symm.trans ((congrArg (stablePiMap r j) ha).trans hb)⟩

private def strictProductLift {J : Type u} {E : J → ConvenientSpectrum.{u}}
    {F : ConvenientSpectrum.{u}} (f : ∀ i, F ⟶ E i) : F ⟶ productSpectrum E :=
  ⟨{
    level := fun n => productSpaceLift (F.property n).1 fun i => (f i).hom.level n
    commute := fun n t x => funext fun i => (f i).hom.commute n t x
  }⟩

theorem strictProductLift_fac {J : Type u} {E : J → ConvenientSpectrum.{u}}
    {F : ConvenientSpectrum.{u}} (f : ∀ i, F ⟶ E i) (i : J) :
    strictProductLift f ≫ productProjection E i = f i := by
  apply ObjectProperty.hom_ext convenientStages
  exact SpectrumMap.ext fun _ _ => rfl

def strictSpectrumProduct {J : Type u} (E : J → ConvenientSpectrum.{u}) :
    IsLimit (Fan.mk (productSpectrum E) (productProjection E)) :=
  Fan.IsLimit.mk _ (fun s => strictProductLift s.proj)
    (fun s i => strictProductLift_fac s.proj i)
    (fun s _g h => ObjectProperty.hom_ext _ <| SpectrumMap.ext fun n x =>
      funext fun i => congrArg (fun k : s.pt ⟶ E i => k.hom.level n x) (h i))

open JointGeometry.StableModels.Specs (SpectrumHomotopy)
open private compactlyGenerated_interval_prod from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

private def productSpectrumHomotopy {J : Type u} {E : J → ConvenientSpectrum.{u}}
    {F : ConvenientSpectrum.{u}} (g h : F ⟶ productSpectrum E)
    (H : ∀ i, SpectrumHomotopy (g ≫ productProjection E i).hom (h ≫ productProjection E i).hom) :
    SpectrumHomotopy g.hom h.hom where
  level n :=
    { toFun := fun p i => (H i).level n p
      continuous_toFun := by
        let := (F.property n).1
        let : UCompactlyGeneratedSpace.{u} (I × F.obj.stage n) :=
          compactlyGenerated_interval_prod
        apply continuous_from_uCompactlyGeneratedSpace _
        intro K a
        exact continuous_to_kification ⟨fun p i => (H i).level n (a p), continuous_pi fun i =>
          ((H i).level n).continuous.comp a.continuous⟩
      map_zero_left := fun x => funext fun i => ((H i).level n).map_zero_left x
      map_one_left := fun x => funext fun i => ((H i).level n).map_one_left x
      prop' := fun t x hx => funext fun i => ((H i).level n).eq_fst t hx }
  commute := fun n s t x => funext fun i => (H i).commute n s t x

/-- The strict comparison for CW sources suffices to transport the product
universal property to localized morphisms. -/
theorem omegaProduct_of_cwOmegaMaps
    (hMap : JointGeometry.StableModels.Specs.Expected.cwOmegaMaps.{u}) :
    Expected.omegaProduct.{u} := by
  intro J E hE
  classical
  let P := productSpectrum E
  let L := stableLocalization.{u}
  let t := Fan.mk (L.obj P) (fun i => L.map (productProjection E i))
  have hP := productIsOmega_conditional E hE
  have onCW (C : ConvenientSpectrum.{u}) (hC : HasCWStructure C.obj) :
      Function.Bijective (fun f : L.obj C ⟶ L.obj P => fun i => f ≫ t.proj i) := by
    constructor
    · intro f g h
      obtain ⟨f', rfl⟩ := (hMap C P hC hP).1 f
      obtain ⟨g', rfl⟩ := (hMap C P hC hP).1 g
      have h' (i : J) : L.map (f' ≫ productProjection E i) =
          L.map (g' ≫ productProjection E i) := by
        rw [Functor.map_comp, Functor.map_comp]
        exact congrFun h i
      exact ((hMap C P hC hP).2 f' g').2
        ⟨productSpectrumHomotopy f' g' fun i => Classical.choice
          (((hMap C (E i) hC (hE i)).2 _ _).1 (h' i))⟩
    · intro f
      choose g hg using fun i => (hMap C (E i) hC (hE i)).1 (f i)
      refine ⟨L.map (strictProductLift g), funext fun i => ?_⟩
      change L.map (strictProductLift g) ≫ L.map (productProjection E i) = f i
      rw [← Functor.map_comp,
        strictProductLift_fac]
      exact hg i
  have test (A : stableCategory.{u}) :
      Function.Bijective (fun f : A ⟶ t.pt => fun i => f ≫ t.proj i) := by
    let O := (Localization.Construction.objEquiv convenientStableEquivalence.{u}).symm A
    have eO : L.obj O = A := (Localization.Construction.objEquiv _).apply_symm_apply A
    obtain ⟨C, c, hC, _, hc⟩ := JointGeometry.CWReplacement.cwReplacement O
    have : IsIso (L.map c) := convenientStableEquivalence.Q_inverts c hc
    let e : L.obj C ≅ A := (asIso (L.map c)).trans (eqToIso eO)
    constructor
    · intro f g he
      apply (cancel_epi e.hom).1
      apply (onCW C hC).1
      funext i
      simpa only [Category.assoc] using congrArg (fun z => e.hom ≫ z i) he
    · intro f
      obtain ⟨g, hg⟩ := (onCW C hC).2 (fun i => e.hom ≫ f i)
      refine ⟨e.inv ≫ g, funext fun i => ?_⟩
      change (e.inv ≫ g) ≫ t.proj i = f i
      have hgi : g ≫ t.proj i = e.hom ≫ f i := congrFun hg i
      rw [Category.assoc, hgi, Iso.inv_hom_id_assoc]
  exact ⟨Fan.IsLimit.mk t (fun s => Classical.choose ((test s.pt).2 s.proj))
    (fun s i => congrFun (Classical.choose_spec ((test s.pt).2 s.proj)) i)
    (fun s g hg => (test s.pt).1 ((funext hg).trans
      (Classical.choose_spec ((test s.pt).2 s.proj)).symm))⟩

/-- The map with the specified diagonal and zero off-diagonal components is a
stable equivalence when only finitely many summands survive in each degree. -/
theorem wedgeToProduct_stableEquivalence {J : Type u} (E F : J → ConvenientSpectrum.{u})
    (hE : ∀ i, HasCWStructure (E i).obj) (hF : ∀ i, IsOmegaSpectrum (F i).obj)
    (f : ∀ i, E i ⟶ F i) (hf : ∀ i, convenientStableEquivalence (f i))
    (w : convenientWedge E ⟶ productSpectrum F)
    (onDiag : ∀ i, convenientWedgeSummand E i ≫ w ≫ productProjection F i = f i)
    (offDiag : ∀ i k, i ≠ k → ∀ n (x : (E i).obj.stage n),
      (convenientWedgeSummand E i ≫ w ≫ productProjection F k).hom.level n x =
        ((F k).obj.stage n).point)
    (finiteDegree : ∀ j : ℤ, {i | ¬ Subsingleton (stablePi (F i).obj j)}.Finite) :
    convenientStableEquivalence w := by
  classical
  intro j
  let A (i : J) : Type u := stablePi (E i).obj j
  let B (i : J) : Type u := stablePi (F i).obj j
  let τ (i : J) : A i →+ B i := (stablePiMap (f i).hom j).hom
  have hτ (i : J) : Function.Bijective (τ i) :=
    (ConcreteCategory.isIso_iff_bijective _).1 (hf i j)
  let lhs := (productPiComparison F j).comp
    ((stablePiMap w.hom j).hom.comp (wedgePiComparison E j))
  let rhs : (⨁ i, A i) →+ (∀ i, B i) := AddMonoidHom.pi fun i =>
    (τ i).comp (DFinsupp.evalAddMonoidHom i)
  have he : lhs = rhs := by
    apply DirectSum.addHom_ext
    intro i x
    funext k
    change stablePiMap (productProjection F k).hom j
        (stablePiMap w.hom j (wedgePiComparison E j (DirectSum.of A i x))) =
      τ k (DirectSum.of A i x k)
    rw [wedgePiComparison, DirectSum.toAddMonoid_of]
    change (stablePiMap (convenientWedgeSummand E i).hom j ≫
      stablePiMap w.hom j ≫ stablePiMap (productProjection F k).hom j) x = _
    have hm := ((stablePiFunctor j).map_comp (convenientWedgeSummand E i).hom
      (w.hom ≫ (productProjection F k).hom)).trans
      (congrArg ((stablePiFunctor j).map (convenientWedgeSummand E i).hom ≫ ·)
        ((stablePiFunctor j).map_comp w.hom (productProjection F k).hom))
    refine (congrArg (fun g : stablePi (E i).obj j ⟶ stablePi (F k).obj j => g x) hm.symm).trans ?_
    change stablePiMap (convenientWedgeSummand E i ≫ w ≫ productProjection F k).hom j x = _
    by_cases hik : i = k
    · subst k
      rw [onDiag, DirectSum.of_eq_same]
    · have hzero : (convenientWedgeSummand E i ≫ w ≫ productProjection F k).hom =
          zeroSpectrumMap (E i).obj (F k).obj := SpectrumMap.ext (offDiag i k hik)
      rw [hzero]
      have hv : DirectSum.of A i x k = 0 := DirectSum.of_eq_of_ne (β := A) i k x (Ne.symm hik)
      rw [hv, map_zero]
      exact DFunLike.congr_fun
        (congrArg AddCommGrpCat.Hom.hom (stablePiMap_zeroSpectrumMap _ _ j)) x
  have hb : Function.Bijective rhs := by
    constructor
    · intro x y h
      apply DirectSum.ext
      intro i
      exact (hτ i).1 (congrFun h i)
    · intro y
      let s := (finiteDegree j).toFinset
      let x (i : s) : A i := Classical.choose ((hτ i).2 (y i))
      refine ⟨DFinsupp.mk s x, funext fun i => ?_⟩
      change τ i (DFinsupp.mk s x i) = y i
      by_cases hi : i ∈ s
      · rw [DFinsupp.mk_of_mem hi]
        exact Classical.choose_spec ((hτ i).2 (y i))
      · have h : Subsingleton (B i) := by
          by_contra hn
          exact hi (Set.Finite.mem_toFinset _ |>.2 hn)
        exact h.elim _ _
  have hl : Function.Bijective lhs := he.symm ▸ hb
  have hW := wedgePi_conditional E hE j
  have hP := omegaProductPi_conditional F hF j
  apply (ConcreteCategory.isIso_iff_bijective _).2
  constructor
  · intro x y h
    obtain ⟨a, rfl⟩ := hW.2 x
    obtain ⟨b, rfl⟩ := hW.2 y
    exact congrArg (wedgePiComparison E j) (hl.1 (congrArg (productPiComparison F j) h))
  · intro y
    obtain ⟨x, hx⟩ := hl.2 (productPiComparison F j y)
    exact ⟨wedgePiComparison E j x, hP.1 hx⟩

/-- The strict wedge-to-product comparison with diagonal maps `f i`. -/
def wedgeToProduct {J : Type u} {E F : J → ConvenientSpectrum.{u}}
    (f : ∀ i, E i ⟶ F i) : convenientWedge E ⟶ productSpectrum F := by
  classical
  exact strictWedgeDesc fun i => strictProductLift fun k =>
    if h : i = k then h ▸ f i else ⟨zeroSpectrumMap (E i).obj (F k).obj⟩

theorem wedgeToProduct_isStableEquivalence {J : Type u} (E F : J → ConvenientSpectrum.{u})
    (hE : ∀ i, HasCWStructure (E i).obj) (hF : ∀ i, IsOmegaSpectrum (F i).obj)
    (f : ∀ i, E i ⟶ F i) (hf : ∀ i, convenientStableEquivalence (f i))
    (finiteDegree : ∀ j : ℤ, {i | ¬ Subsingleton (stablePi (F i).obj j)}.Finite) :
    convenientStableEquivalence (wedgeToProduct f) := by
  classical
  refine wedgeToProduct_stableEquivalence E F hE hF f hf (wedgeToProduct f) ?_ ?_ finiteDegree
  · intro i
    unfold wedgeToProduct
    rw [← Category.assoc, strictWedgeDesc_fac, strictProductLift_fac]
    exact dite_eq_left rfl
  · intro i k hik n x
    unfold wedgeToProduct
    rw [← Category.assoc, strictWedgeDesc_fac, strictProductLift_fac]
    erw [dite_eq_right hik]
    rfl

private def wedgeHomotopyCylinder {J : Type u} {X : J → BasedSpace.{u}} {Y : BasedSpace.{u}}
    {f g : ∀ i, BasedMap (X i) Y}
    (H : ∀ i, (f i).hom.HomotopyRel (g i).hom {(X i).point}) :
    C(I × wedgeSpace X, Y) := by
  let a : C(I × (Σ i, X i), Y) :=
    ⟨fun p => H p.2.1 (p.1, p.2.2), by
      have h : Continuous (fun p : (Σ i, X i) × I => H p.1.1 (p.2, p.1.2)) :=
        (continuous_sigma (f := fun z : Σ i, X i × I => H z.1 (z.2.2, z.2.1))
          (fun i => (H i).continuous.comp continuous_swap)).comp
          Homeomorph.sigmaProdDistrib.continuous
      exact h.comp continuous_swap⟩
  let b : C(I × (PUnit ⊕ (Σ i, X i)), Y) :=
    ⟨fun p => p.2.elim (fun _ => Y.point) (fun z => a (p.1, z)),
      ((continuous_sumElim.2 ⟨continuous_const, a.continuous⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t, x | x⟩ <;> rfl)⟩
  exact liftInterval b (by
    rintro t _ _ ⟨i, rfl, rfl⟩
    exact ((H i).eq_fst t (Set.mem_singleton _)).trans (f i).point_eq)

private def rawSpectrumWedgeHomotopy {J : Type u} {E : J → Spectrum.{u}}
    {F : Spectrum.{u}} (g h : wedge E ⟶ F)
    (H : ∀ i, SpectrumHomotopy (wedgeSummand E i ≫ g) (wedgeSummand E i ≫ h)) :
    SpectrumHomotopy g h where
  level n :=
    { toFun := wedgeHomotopyCylinder fun i => (H i).level n
      continuous_toFun := (wedgeHomotopyCylinder fun i => (H i).level n).continuous
      map_zero_left := fun x => Quot.inductionOn x (by
        rintro (_ | ⟨i, x⟩)
        · exact (g.level n).point_eq.symm
        · exact ((H i).level n).map_zero_left x)
      map_one_left := fun x => Quot.inductionOn x (by
        rintro (_ | ⟨i, x⟩)
        · exact (h.level n).point_eq.symm
        · exact ((H i).level n).map_one_left x)
      prop' := fun t x hx => by
        change x = ((wedge E).stage n).point at hx
        subst x
        exact (g.level n).point_eq.symm }
  commute n s t x := by
    refine Quot.inductionOn x ?_
    rintro (_ | ⟨i, x⟩)
    · change (F.stage (n + 1)).point = F.structureMap n (suspMk _ t (F.stage n).point)
      rw [suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq]
    · exact (H i).commute n s t x

private def whiskerSpectrumHomotopy {C E F : Spectrum.{u}} {g h : E ⟶ F}
    (H : SpectrumHomotopy g h) (k : C ⟶ E) : SpectrumHomotopy (k ≫ g) (k ≫ h) where
  level n :=
    { toFun := fun p => H.level n (p.1, k.level n p.2)
      continuous_toFun := (H.level n).continuous.comp
        (continuous_fst.prodMk ((k.level n).hom.continuous.comp continuous_snd))
      map_zero_left := fun x => (H.level n).map_zero_left (k.level n x)
      map_one_left := fun x => (H.level n).map_one_left (k.level n x)
      prop' := fun t x hx => by
        change x = (C.stage n).point at hx
        subst x
        exact (H.level n).eq_fst t (Set.mem_singleton_iff.2 (k.level n).point_eq) }
  commute n s t x := by
    change H.level (n + 1) (s, k.level (n + 1) (C.structureMap n (suspMk _ t x))) =
      F.structureMap n (suspMk _ t (H.level n (s, k.level n x)))
    rw [k.commute]
    exact H.commute n s t (k.level n x)

private def spectrumWedgeHomotopy {J : Type u} {E : J → ConvenientSpectrum.{u}}
    {F : ConvenientSpectrum.{u}} (g h : convenientWedge E ⟶ F)
    (H : ∀ i, SpectrumHomotopy (convenientWedgeSummand E i ≫ g).hom
      (convenientWedgeSummand E i ≫ h).hom) : SpectrumHomotopy g.hom h.hom := by
  let e := wedgeReflectionIso E
  have hcomp (k : convenientWedge E ⟶ F) :
      e.inv.hom ≫ (e.hom.hom ≫ k.hom) = k.hom := by
    rw [← Category.assoc]
    have he : e.inv.hom ≫ e.hom.hom = 𝟙 (convenientWedge E).obj :=
      congrArg (fun a : convenientWedge E ⟶ convenientWedge E => a.hom) e.inv_hom_id
    rw [he, Category.id_comp]
  have HH : SpectrumHomotopy (e.hom.hom ≫ g.hom) (e.hom.hom ≫ h.hom) :=
    rawSpectrumWedgeHomotopy _ _ fun i => by
      have hi (k : convenientWedge E ⟶ F) :
          wedgeSummand (fun j => (E j).obj) i ≫ (e.hom.hom ≫ k.hom) =
            (convenientWedgeSummand E i ≫ k).hom :=
        (Category.assoc (wedgeSummand (fun j => (E j).obj) i) e.hom.hom k.hom).symm
      exact (hi g).symm ▸ (hi h).symm ▸ H i
  exact hcomp g ▸ hcomp h ▸ whiskerSpectrumHomotopy HH e.inv.hom

open JointGeometry.StableModels
  (homotopyClassesFunctor cwOmegaMaps_of_inversion localized_maps_eq_of_homotopy)

open private spectrumMapSetoid mapClass mapClass_surjective replacementMap_stable
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

/-- Restrict a strict spectrum homotopy class to localized maps on the summands. -/
private def wedgeClassCoordinates {J : Type u} (E : J → ConvenientSpectrum.{u})
    (F : ConvenientSpectrum.{u}) :
    (homotopyClassesFunctor (convenientWedge E)).obj F →
      (∀ i, stableLocalization.obj (E i) ⟶ stableLocalization.obj F) :=
  fun x => Quotient.liftOn (ULift.down x)
    (fun f i => stableLocalization.map (convenientWedgeSummand E i ≫ f))
    (by
      rintro f g ⟨H⟩
      have he := localized_maps_eq_of_homotopy (f := f) (g := g) H
      funext i
      rw [Functor.map_comp, Functor.map_comp, he])

private theorem wedgeClassCoordinates_bijective
    (hMap : JointGeometry.StableModels.Specs.Expected.cwOmegaMaps.{u})
    {J : Type u} (E : J → ConvenientSpectrum.{u}) (hE : ∀ i, HasCWStructure (E i).obj)
    (F : ConvenientSpectrum.{u}) (hF : IsOmegaSpectrum F.obj) :
    Function.Bijective (wedgeClassCoordinates E F) := by
  classical
  constructor
  · intro x y h
    obtain ⟨f, rfl⟩ := mapClass_surjective (convenientWedge E) F x
    obtain ⟨g, rfl⟩ := mapClass_surjective (convenientWedge E) F y
    have H (i : J) := ((hMap (E i) F (hE i) hF).2 _ _).1 (congrFun h i)
    exact congrArg ULift.up (Quotient.sound
      ⟨spectrumWedgeHomotopy f g fun i => Classical.choice (H i)⟩)
  · intro f
    choose g hg using fun i => (hMap (E i) F (hE i) hF).1 (f i)
    refine ⟨mapClass (strictWedgeDesc g), funext fun i => ?_⟩
    change stableLocalization.map (convenientWedgeSummand E i ≫ strictWedgeDesc g) = f i
    rw [strictWedgeDesc_fac]
    exact hg i

private theorem wedgeClasses_map_bijective
    (hMap : JointGeometry.StableModels.Specs.Expected.cwOmegaMaps.{u})
    {J : Type u} (E : J → ConvenientSpectrum.{u}) (hE : ∀ i, HasCWStructure (E i).obj)
    {A B : ConvenientSpectrum.{u}} (hA : IsOmegaSpectrum A.obj) (hB : IsOmegaSpectrum B.obj)
    (w : A ⟶ B) (hw : convenientStableEquivalence w) :
    Function.Bijective ((homotopyClassesFunctor (convenientWedge E)).map w) := by
  let L := stableLocalization.{u}
  have : IsIso (L.map w) := convenientStableEquivalence.Q_inverts w hw
  let e : L.obj A ≅ L.obj B := asIso (L.map w)
  have hA' := wedgeClassCoordinates_bijective hMap E hE A hA
  have hB' := wedgeClassCoordinates_bijective hMap E hE B hB
  have hcomp (x : (homotopyClassesFunctor (convenientWedge E)).obj A) (i : J) :
      wedgeClassCoordinates E B ((homotopyClassesFunctor (convenientWedge E)).map w x) i =
        wedgeClassCoordinates E A x i ≫ L.map w := by
    obtain ⟨f, rfl⟩ := mapClass_surjective (convenientWedge E) A x
    change L.map (convenientWedgeSummand E i ≫ f ≫ w) =
      L.map (convenientWedgeSummand E i ≫ f) ≫ L.map w
    rw [← Category.assoc, Functor.map_comp]
  constructor
  · intro x y h
    apply hA'.1
    funext i
    apply (cancel_mono (L.map w)).1
    exact (hcomp x i).symm.trans
      ((congrArg (fun z => wedgeClassCoordinates E B z i) h).trans (hcomp y i))
  · intro y
    obtain ⟨x, hx⟩ := hA'.2 (fun i => wedgeClassCoordinates E B y i ≫ e.inv)
    refine ⟨x, hB'.1 (funext fun i => ?_)⟩
    calc
      _ = wedgeClassCoordinates E A x i ≫ L.map w := hcomp x i
      _ = (wedgeClassCoordinates E B y i ≫ e.inv) ≫ e.hom :=
        congrArg (fun z => z ≫ L.map w) (congrFun hx i)
      _ = _ := by rw [Category.assoc, e.inv_hom_id, Category.comp_id]

/-- The homotopy-class map out of the wedge inverts stable equivalences
between Ω-spectra because its restrictions do so on every CW summand. -/
theorem wedgeCoproduct_of_cwOmegaMaps
    (hMap : JointGeometry.StableModels.Specs.Expected.cwOmegaMaps.{u}) :
    Expected.wedgeCoproduct.{u} := by
  intro J E hE
  classical
  let W := convenientWedge E
  let L := stableLocalization.{u}
  let t := Cofan.mk (L.obj W) (fun i => L.map (convenientWedgeSummand E i))
  obtain ⟨Q, η, hQ⟩ := JointGeometry.CWReplacement.telescopeSpectrification.{u}
  have hΩ (F : ConvenientSpectrum.{u}) : IsOmegaSpectrum (Q.obj F).obj :=
    (hQ F).choose_spec.2.2.2.1
  have hη (F : ConvenientSpectrum.{u}) : convenientStableEquivalence (η.app F) :=
    (hQ F).choose_spec.2.2.2.2
  have hWMap (F : ConvenientSpectrum.{u}) (hF : IsOmegaSpectrum F.obj) :
      Function.Surjective (fun f : W ⟶ F => L.map f) ∧
        ∀ f g : W ⟶ F, L.map f = L.map g ↔ Nonempty (SpectrumHomotopy f.hom g.hom) := by
    refine cwOmegaMaps_of_inversion W Q η hη ?_ F
      (wedgeClasses_map_bijective hMap E hE hF (hΩ F) (η.app F) (hη F))
    intro A B f hf
    apply (ConcreteCategory.isIso_iff_bijective _).2
    exact wedgeClasses_map_bijective hMap E hE (hΩ A) (hΩ B) (Q.map f)
      (replacementMap_stable Q η hη f hf)
  have onOmega (F : ConvenientSpectrum.{u}) (hF : IsOmegaSpectrum F.obj) :
      Function.Bijective (fun f : t.pt ⟶ L.obj F => fun i => t.inj i ≫ f) := by
    constructor
    · intro f g h
      obtain ⟨f', rfl⟩ := (hWMap F hF).1 f
      obtain ⟨g', rfl⟩ := (hWMap F hF).1 g
      have h' (i : J) : L.map (convenientWedgeSummand E i ≫ f') =
          L.map (convenientWedgeSummand E i ≫ g') := by
        rw [Functor.map_comp, Functor.map_comp]
        exact congrFun h i
      exact ((hWMap F hF).2 _ _).2
        ⟨spectrumWedgeHomotopy f' g' fun i => Classical.choice
          (((hMap (E i) F (hE i) hF).2 _ _).1 (h' i))⟩
    · intro f
      choose g hg using fun i => (hMap (E i) F (hE i) hF).1 (f i)
      refine ⟨L.map (strictWedgeDesc g), funext fun i => ?_⟩
      change L.map (convenientWedgeSummand E i) ≫ L.map (strictWedgeDesc g) = f i
      rw [← Functor.map_comp, strictWedgeDesc_fac]
      exact hg i
  have test (A : stableCategory.{u}) :
      Function.Bijective (fun f : t.pt ⟶ A => fun i => t.inj i ≫ f) := by
    let O := (Localization.Construction.objEquiv convenientStableEquivalence.{u}).symm A
    have eO : L.obj O = A := (Localization.Construction.objEquiv _).apply_symm_apply A
    obtain ⟨_, _, _, _, hΩ, he⟩ := hQ O
    have : IsIso (L.map (η.app O)) := convenientStableEquivalence.Q_inverts _ he
    let e : A ≅ L.obj (Q.obj O) := (eqToIso eO.symm).trans (asIso (L.map (η.app O)))
    constructor
    · intro f g heq
      apply (cancel_mono e.hom).1
      apply (onOmega _ hΩ).1
      funext i
      simpa only [← Category.assoc] using congrArg (fun z => z i ≫ e.hom) heq
    · intro f
      obtain ⟨g, hg⟩ := (onOmega _ hΩ).2 (fun i => f i ≫ e.hom)
      refine ⟨g ≫ e.inv, funext fun i => ?_⟩
      change t.inj i ≫ (g ≫ e.inv) = f i
      have hgi : t.inj i ≫ g = f i ≫ e.hom := congrFun hg i
      rw [← Category.assoc, hgi, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact ⟨Cofan.IsColimit.mk t (fun s => Classical.choose ((test s.pt).2 s.inj))
    (fun s i => congrFun (Classical.choose_spec ((test s.pt).2 s.inj)) i)
    (fun s g hg => (test s.pt).1 ((funext hg).trans
      (Classical.choose_spec ((test s.pt).2 s.inj)).symm))⟩

theorem wedgePi : Expected.wedgePi.{u} := wedgePi_conditional

theorem wedgeCoproduct : Expected.wedgeCoproduct.{u} :=
  wedgeCoproduct_of_cwOmegaMaps JointGeometry.StableModels.cwOmegaMaps

theorem productIsOmega : Expected.productIsOmega.{u} := productIsOmega_conditional

theorem omegaProduct : Expected.omegaProduct.{u} :=
  omegaProduct_of_cwOmegaMaps JointGeometry.StableModels.cwOmegaMaps

theorem omegaProductPi : Expected.omegaProductPi.{u} := omegaProductPi_conditional

theorem wedgeCohomology : Expected.wedgeCohomology.{u} :=
  wedgeCohomology_of_wedgeCoproduct wedgeCoproduct

end JointGeometry.StableWedges
