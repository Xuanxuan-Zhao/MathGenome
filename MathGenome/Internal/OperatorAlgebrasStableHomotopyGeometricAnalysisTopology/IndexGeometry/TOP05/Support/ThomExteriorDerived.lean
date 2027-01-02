import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorDerived
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomRankPoint
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorDescent
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import Batteries.Tactic.OpenPrivate

/-!
The descent comparison is natural on arbitrary Hausdorff bases. Its computation
on free generators requires stability of the maps to presented rank spaces.
We prove this by first adjoining disjoint basepoints and then comparing the
mapping cones of the marked zero spheres. We also represent the localized
comparison by weak equivalences of actual orthogonal spectra.
-/

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- Use a fibrant replacement of the codomain to realize an isomorphism by
two actual weak equivalences, with a common target. -/
theorem comparisonRoof (D : DayModel) {X Y : Sp.{0}} (h : let := D.mc; IsCofibrant X)
    (e : orthQ.obj X ≅ orthQ.obj Y) :
    ∃ (Z : Sp.{0}) (i : X ⟶ Z) (j : Y ⟶ Z), orthWeak i ∧ orthWeak j ∧
      e.hom ≫ orthQ.map j = orthQ.map i := by
  let := D.mc
  let : IsCofibrant X := h
  let : orthQ.{0}.IsLocalization (weakEquivalences Sp.{0}) := by
    rw [D.hw]
    infer_instance
  let j := FibrantObject.HoCat.iResolutionObj Y
  have w : orthWeak j := by rw [← D.hw, ← weakEquivalence_iff]; infer_instance
  have := orthWeak.Q_inverts j w
  obtain ⟨i,hi⟩ := map_surjective_of_isLocalization orthQ X
    (FibrantObject.HoCat.resolutionObj Y) (e.hom ≫ orthQ.map j)
  have : IsIso (orthQ.map i) := by rw [hi]; infer_instance
  exact ⟨_,i,j,reflectsOrthWeak i,w,hi.symm⟩

variable {B : BU} (F : BottSystem B) (M : Realization B) (D : DayModel)
    (C : ∀ P : Base B, Resolution M D P)

theorem modelRoof (ext : ExtType F M D) (P Q : Base B) :
    let := D.tensor
    ∃ (Z : Sp.{0}) (i : (C P).C ⊗ (C Q).C ⟶ Z) (j : (C (box F P Q)).C ⟶ Z),
      orthWeak i ∧ orthWeak j ∧
      (onModels F M D C ext P Q).hom ≫ orthQ.map j = orthQ.map i := by
  let := D.mc
  let := D.tensor
  exact comparisonRoof D (D.cm.prop_tensor _ _ (C P).cof (C Q).cof) (onModels F M D C ext P Q)

/-- The monoidal comparison on a pair of cofibrant representatives. -/
def DayModel.cofibrantTensor {X Y : Sp.{0}} (hx : let := D.mc; IsCofibrant X)
    (hy : let := D.mc; IsCofibrant Y) :
    letI := D.derivedTensor
    letI := D.tensor
    orthQ.obj X ⊗ orthQ.obj Y ≅ orthQ.obj (X ⊗ Y) :=
  letI := D.mc
  letI := D.tensor
  letI := D.sym
  letI := D.cm
  letI := D.derivedTensor
  letI := D.derivedSym
  letI := D.braided
  Functor.Monoidal.μIso (CofibrantObject.ι ⋙ orthQ.{0}) ⟨X,hx⟩ ⟨Y,hy⟩

/-- Move a pair of maps from cofibrant spectra through the comparison.
The maps themselves may be arbitrary, including composites. -/
theorem onModels_apply (ext : ExtType F M D) {P Q : Base B} {X Y : Sp.{0}}
    (hx : let := D.mc; IsCofibrant X) (hy : let := D.mc; IsCofibrant Y)
    (i : X ⟶ (C P).C) (j : Y ⟶ (C Q).C) :
    letI := D.derivedTensor
    letI := D.tensor
    ((orthQ.map i ≫ (C P).iso.hom) ⊗ₘ (orthQ.map j ≫ (C Q).iso.hom)) ≫ (ext P Q).hom =
      (D.cofibrantTensor hx hy).hom ≫ orthQ.map (i ⊗ₘ j) ≫
        (onModels F M D C ext P Q).hom ≫ (C (box F P Q)).iso.hom := by
  let _ := D.mc
  let _ := D.tensor
  let _ := D.sym
  let _ := D.cm
  let _ := D.derivedTensor
  let _ := D.derivedSym
  let _ := D.braided
  let f : (⟨X,hx⟩ : CofibrantObject Sp.{0}) ⟶ ⟨_,(C P).cof⟩ := ObjectProperty.homMk i
  let g : (⟨Y,hy⟩ : CofibrantObject Sp.{0}) ⟶ ⟨_,(C Q).cof⟩ := ObjectProperty.homMk j
  have h : (orthQ.map i ⊗ₘ orthQ.map j) ≫ (D.cofibrantTensor (C P).cof (C Q).cof).hom =
      (D.cofibrantTensor hx hy).hom ≫ orthQ.map (i ⊗ₘ j) :=
    Functor.LaxMonoidal.μ_natural (CofibrantObject.ι ⋙ orthQ.{0}) f g
  rw [← Category.assoc,← h]
  simp only [onModels,DayModel.cofibrantTensor,Iso.trans_hom,Iso.symm_hom,tensorIso_hom,
    Category.assoc,Iso.inv_hom_id,Iso.hom_inv_id_assoc,Category.comp_id,tensorHom_comp_tensorHom_assoc]

end IndexGeometry.TOP05.ThomFunctor.Exterior

open CategoryTheory JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.StableModels JointGeometry.SpaceCofibers.Specs JointGeometry.StableExcision.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
namespace Augmentation
open Spaces TriangleSpec StableConesSpec
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev S := Sequential.suspensionSpectrumOf.{0}
abbrev loc := stableLocalization.{0}

variable {X Y : Objects.{0}}

theorem homotopy (f g : S X ⟶ S Y)
    (h : (f.hom.level 0).hom.HomotopicRel (g.hom.level 0).hom {X.val.point}) :
    loc.map f = loc.map g :=
  localized_maps_eq_of_homotopy ((suspensionSpectrum_homotopy_iff
    (X := X.val) (f := f.hom) (g := g.hom)).mpr h).some

theorem localizedInverse (f : BasedMap X.val Y.val) (h : HasBasedInverse f) :
    IsIso (loc.map (freeMap (X := X) (Y := Y) f)) := by
  obtain ⟨g,h₁,h₂⟩ := h
  refine ⟨loc.map (freeMap (X := Y) (Y := X) g),?_,?_⟩
  · rw [← Functor.map_comp,← loc.map_id (S X)]
    exact homotopy _ _ h₁
  · rw [← Functor.map_comp,← loc.map_id (S Y)]
    exact homotopy _ _ h₂

abbrev plusObj (X : Objects.{0}) [T2Space X.val] : Objects.{0} :=
  ⟨Spaces.plus (TopCat.of X.val),by
    let := X.property.1
    change UCompactlyGeneratedSpace.{0} (X.val ⊕ PUnit) ∧ WeakHausdorff (X.val ⊕ PUnit)
    exact ⟨inferInstance,weakHausdorff_of_t2⟩⟩

variable [T2Space X.val] [T2Space Y.val]

def adjoin (f : BasedMap X.val Y.val) : BasedMap (plusObj X).val (plusObj Y).val :=
  ⟨⟨Sum.map f.hom id, f.hom.continuous.sumMap continuous_id⟩,rfl⟩

abbrev two : Objects.{0} :=
  ⟨Spaces.plus (TopCat.of Unit),by
    change UCompactlyGeneratedSpace.{0} (Unit ⊕ PUnit) ∧ WeakHausdorff (Unit ⊕ PUnit)
    exact ⟨inferInstance,weakHausdorff_of_t2⟩⟩

def mark (X : Objects.{0}) [T2Space X.val] : BasedMap two.val (plusObj X).val :=
  ⟨⟨Sum.map (fun _ => X.val.point) id,continuous_const.sumMap continuous_id⟩,rfl⟩

def forgetPoint (X : Objects.{0}) [T2Space X.val] : BasedMap (plusObj X).val X.val :=
  ⟨⟨Sum.elim id (fun _ => X.val.point),continuous_sum_dom.mpr ⟨continuous_id,continuous_const⟩⟩,rfl⟩

theorem markHEP (h : ExtendsAtPoint X.val) : hep (mark X) := by
  intro Z hz g p h0 hp
  obtain ⟨H,e,b⟩ := h Z hz ⟨fun x => g (.inl x),g.hom.continuous.comp continuous_inl⟩
    ⟨fun t => p (t,.inl ()),p.continuous.comp (continuous_id.prodMk continuous_const)⟩
      (h0 (.inl ()))
  let m : I × (X.val ⊕ PUnit) → Z :=
    Sum.elim H (fun _ => Z.point) ∘ Homeomorph.prodSumDistrib
  have cm : Continuous m :=
    (show Continuous (Sum.elim H (fun _ : I × PUnit => Z.point)) from
      continuous_sum_dom.mpr ⟨H.continuous,continuous_const⟩).comp
      Homeomorph.prodSumDistrib.continuous
  refine ⟨⟨m,cm⟩,?_,?_⟩
  · rintro (x|⟨⟩)
    · exact e x
    · exact g.point_eq.symm
  · rintro t (⟨⟩|⟨⟩)
    · exact b t
    · exact (hp t).symm

theorem quotientPoint (X : Objects.{0}) [T2Space X.val] :
    ∃ e : BasedMap (quotientSpace (mark X)) X.val, Triangles.invertible e ∧
      ∀ x : (plusObj X).val, e (Quot.mk _ x) = forgetPoint X x := by
  have eq (x : (plusObj X).val) (h : x ∈ Set.range (mark X).hom) :
      forgetPoint X x = X.val.point := by
    obtain ⟨a,rfl⟩ := h
    rcases a with ⟨⟩|⟨⟩ <;> rfl
  let e : BasedMap (quotientSpace (mark X)) X.val :=
    ⟨⟨Quot.lift (forgetPoint X).hom (fun x y h => (eq x h.1).trans (eq y h.2).symm),
      continuous_quot_lift _ (forgetPoint X).hom.continuous⟩,rfl⟩
  let i : BasedMap X.val (quotientSpace (mark X)) :=
    ⟨⟨fun x => Quot.mk _ (.inl x),continuous_quot_mk.comp continuous_inl⟩,
      Quot.sound ⟨⟨.inl (),rfl⟩,⟨.inr .unit,rfl⟩⟩⟩
  refine ⟨e,⟨i,?_,fun _ => rfl⟩,fun _ => rfl⟩
  rintro ⟨x|⟨⟩⟩
  · rfl
  · exact i.point_eq

abbrev whisker (X : Objects.{0}) [T2Space X.val] : Objects.{0} :=
  ⟨mappingCone (mark X),StableCones.coneCGWH _ two.property (plusObj X).property⟩

theorem collapsePoint (h : ExtendsAtPoint X.val) :
    ∃ a : BasedMap (whisker X).val X.val,
      IsIso (loc.map (freeMap (X := whisker X) (Y := X) a)) ∧
      (∀ x, a (coneInclusion (mark X) x) = forgetPoint X x) ∧
      ∀ t x, a (coneCylinder (mark X) (t,x)) = X.val.point := by
  obtain ⟨q,hq,kq,iq⟩ := StableCones.comparison (mark X) two.property (plusObj X).property
    (markHEP (X := X) h)
  obtain ⟨e,he,pe⟩ := quotientPoint X
  let Z : Objects.{0} := ⟨quotientSpace (mark X),by
    obtain ⟨i,l,r⟩ := he
    let u : quotientSpace (mark X) ≃ₜ X.val :=
      ⟨⟨e.hom,i.hom,l,r⟩,e.hom.continuous,i.hom.continuous⟩
    let := X.property.1
    let := u.symm.t2Space
    let := (plusObj X).property.1
    exact ⟨uCompactlyGeneratedSpace_of_coinduced u.symm.continuous u.symm.isQuotientMap.eq_coinduced,weakHausdorff_of_t2⟩⟩
  refine ⟨e.comp q,?_,fun x => (congrArg e.hom (hq x)).trans (pe x),
    fun t x => (congrArg e.hom (kq t x)).trans e.point_eq⟩
  have eq : freeMap (X := whisker X) (Y := X) (e.comp q) =
      freeMap (X := whisker X) (Y := Z) q ≫ freeMap (X := Z) (Y := X) e :=
    ObjectProperty.hom_ext _ (Triangles.free_ext fun _ => rfl)
  have i := localizedInverse (X := whisker X) (Y := Z) q iq
  have j : IsIso (freeMap (X := Z) (Y := X) e) :=
    (Triangles.liftIso (A := S Z) (B := S X) _
      (Triangles.free_iso (X := Z.val) (E := (S X).obj) e he (fun _ => Triangles.invId _))).isIso_hom
  rw [eq,Functor.map_comp]
  infer_instance

def coneIso (X : Objects.{0}) [T2Space X.val] :
    S (whisker X) ≅ Triangles.raw (freeMap (X := two) (Y := plusObj X) (mark X)) :=
  Triangles.liftIso _ (Triangles.free_iso (X := (whisker X).val)
    (E := mappingCofiber (freeMap (X := two) (Y := plusObj X) (mark X)).hom)
    (BasedMap.id _) (Triangles.invId _) (Triangles.cone_iso (X := two) (Y := plusObj X) (mark X)))

/-- Compare the mapping cones of the inclusions of the marked zero spheres.
Collapsing the whiskers recovers the original based map. -/
theorem stableReduced (f : BasedMap X.val Y.val)
    (hx : ExtendsAtPoint X.val) (hy : ExtendsAtPoint Y.val)
    (hf : convenientStableEquivalence (freeMap (X := plusObj X) (Y := plusObj Y)
      (adjoin (X := X) (Y := Y) f))) :
    IsIso (loc.map (freeMap (X := X) (Y := Y) f)) := by
  obtain ⟨a,ia,al,ar⟩ := collapsePoint (X := X) hx
  obtain ⟨b,ib,bl,br⟩ := collapsePoint (X := Y) hy
  let i := freeMap (X := two) (Y := plusObj X) (mark X)
  let j := freeMap (X := two) (Y := plusObj Y) (mark Y)
  let g := freeMap (X := plusObj X) (Y := plusObj Y) (adjoin (X := X) (Y := Y) f)
  have sq : i.hom ≫ g.hom = (𝟙 (S two).obj) ≫ j.hom := by
    apply Triangles.free_ext
    rintro (⟨⟩|⟨⟩)
    · exact congrArg (Sum.inl (β := PUnit)) f.point_eq
    · rfl
  let k : Triangles.raw i ⟶ Triangles.raw j := ⟨cofiberMap (𝟙 (S two).obj) g.hom sq⟩
  obtain ⟨pr,_⟩ := Triangles.additive.{0}
  let := pr
  have hi : convenientStableEquivalence (𝟙 (S two)) := by
    intro d
    change IsIso ((stableGroupFunctor d).map (𝟙 (S two)))
    infer_instance
  have wk : convenientStableEquivalence k :=
    Triangles.coneEquivalence (f := i) (f' := j) (𝟙 _) g sq hi hf
  have ik : IsIso (loc.map k) := convenientStableEquivalence.Q_inverts k wk
  let A := freeMap (X := whisker X) (Y := X) a
  let B := freeMap (X := whisker Y) (Y := Y) b
  have eq : A ≫ freeMap (X := X) (Y := Y) f =
      (coneIso X).hom ≫ k ≫ (coneIso Y).inv ≫ B := by
    have e : A ≫ freeMap (X := X) (Y := Y) f =
        (coneIso X).hom ≫ k ≫ ((coneIso Y).inv ≫ B) := by
      apply ObjectProperty.hom_ext _
      apply Triangles.free_ext
      have ev (z : (whisker Y).val) : (coneIso Y).inv.hom.level 0 z = z :=
        congrArg (fun m : S (whisker Y) ⟶ S (whisker Y) => m.hom.level 0 z) (coneIso Y).hom_inv_id
      intro x
      refine Cofiber.coneInd (mark X) (P := fun z => f (a z) =
        b ((coneIso Y).inv.hom.level 0 (k.hom.level 0 z))) ?_ ?_ x
      · intro y
        rw [al,ev]
        refine Eq.trans ?_ (bl (adjoin (X := X) (Y := Y) f y)).symm
        rcases y with y|⟨⟩
        · rfl
        · exact f.point_eq
      · intro t y
        rw [ar,ev,f.point_eq]
        exact (br t y).symm
    exact e
  have iu : IsIso (loc.map B) := ib
  have hh : IsIso (loc.map A ≫ loc.map (freeMap (X := X) (Y := Y) f)) := by
    rw [← Functor.map_comp,eq]
    simp only [Functor.map_comp]
    change IsIso (loc.map _ ≫ loc.map k ≫ loc.map _ ≫ loc.map B)
    infer_instance
  exact IsIso.of_isIso_comp_left (loc.map A) _

open JointTopology.Homotopy LevelSpec
open private mapPathEnd_cubes from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
open private pathGraph graphFirst graphEval graphEnd pathGraph_weakHausdorff kStage forgetK from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels_SuspensionRectification
open private compactlyGenerated_kification weakHausdorff_kification continuous_to_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

omit [T2Space X.val] [T2Space Y.val] in
theorem sectionUpToHomotopy (c : liftsTrivial Y)
    (f : BasedMap X.val Y.val) (h : P202Specs.Topology.IsWeakHomotopyEquivalence f.hom) :
    ∃ s : BasedMap Y.val X.val, (f.comp s).hom.HomotopicRel (BasedMap.id Y.val).hom {Y.val.point} := by
  let Z : Objects.{0} := ⟨kStage (pathGraph f),
    ⟨@compactlyGenerated_kification (pathGraph f) _,
      @weakHausdorff_kification (pathGraph f) _ (pathGraph_weakHausdorff f X.property.2 Y.property.2)⟩⟩
  let p : BasedMap Z.val Y.val := (graphEnd f).comp (forgetK _)
  have hp : ∀ n, lifts (bd n) p.hom := by
    intro n a b he
    obtain ⟨l,hl,hr⟩ := mapPathEnd_cubes f h n ((forgetK _).hom.comp a) b (DFunLike.congr_fun he)
    refine ⟨⟨l, continuous_to_kification (K := CompHaus.of (Disk n)) l⟩,
      ContinuousMap.ext hl,ContinuousMap.ext hr⟩
  obtain ⟨s,hs⟩ := c Z Y p (LevelModel.serreOfBoundary hp) (LevelModel.weakOfBoundary hp) (.id _)
  let u := (forgetK (pathGraph f)).comp s
  refine ⟨(graphFirst f).comp u,⟨⟨⟨(graphEval f).comp
    ⟨fun z => (u z.2,z.1),(u.hom.continuous.comp continuous_snd).prodMk continuous_fst⟩,?_,?_⟩,?_⟩⟩⟩
  · intro y
    exact (u y).property
  · intro y
    exact congrArg (fun m : BasedMap Y.val Y.val => m y) hs
  · intro t y hy
    obtain rfl : y = Y.val.point := hy
    change graphEval f (u Y.val.point,t) = f (graphFirst f (u Y.val.point))
    rw [u.point_eq,(graphFirst f).point_eq,f.point_eq]
    rfl

open private singularStage realizedBasedCW realizedVertex_mem_openCell from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_Cellular

open P202.Cellular

theorem extendsCW (A : BasedSpace.{0}) [CWStructure A] (h : A.point ∈ skeleton A 0) :
    ExtendsAtPoint A := by
  obtain ⟨C,hc⟩ := P202.Topology.CellularApproximation.exists_vertexSubcomplex A.point h
  intro Z _ g p e
  obtain ⟨_,H,hr⟩ := P202.Topology.cwHomotopyExtension A Z C g (.const _ (p 1))
    { toFun := fun z => p z.1
      continuous_toFun := p.continuous.comp continuous_fst
      map_zero_left := by
        intro a
        exact e.trans (congrArg g (show a.val = A.point by
          simpa only [hc,Set.mem_singleton_iff] using a.property).symm)
      map_one_left := fun _ => rfl }
  exact ⟨H.toContinuousMap,H.apply_zero,fun t => hr t ⟨A.point,hc.symm ▸ Set.mem_singleton _⟩⟩

theorem goodReplacement (A : Objects.{0}) :
    ∃ (W : Objects.{0}) (u : BasedMap W.val A.val), T2Space W.val ∧ ExtendsAtPoint W.val ∧
      HPi.Spec.weakEquivalence u.hom := by
  obtain ⟨K,v,f,w⟩ := singularStage A.val
  let W := realizedBasedCW v
  refine ⟨⟨W.toBasedSpace,basedCW_isCGWH W⟩,f,W.hausdorff,?_,w⟩
  let c : CWStructure W.toBasedSpace := KTheoryFoundations.Topology.realizationCWStructure K
  apply extendsCW
  obtain ⟨i,hi⟩ := realizedVertex_mem_openCell v
  exact Set.mem_iUnion.mpr ⟨0,Set.mem_iUnion.mpr ⟨by simp,Set.mem_iUnion.mpr ⟨i,hi⟩⟩⟩

omit [T2Space X.val] in
/-- A CW approximation admits a section up to based homotopy by the lifting
property of X. This allows the source X to be merely weak Hausdorff. -/
theorem reduceSource (c : liftsTrivial X) (f : BasedMap X.val Y.val)
    (hf : HPi.Spec.weakEquivalence f.hom) (hy : ExtendsAtPoint Y.val)
    (transfer : ∀ (W : Objects.{0}) [T2Space W.val] (g : BasedMap W.val Y.val),
      HPi.Spec.weakEquivalence g.hom → convenientStableEquivalence
        (freeMap (X := plusObj W) (Y := plusObj Y) (adjoin (X := W) (Y := Y) g))) :
    IsIso (loc.map (freeMap (X := X) (Y := Y) f)) := by
  obtain ⟨W,u,ht,hw,hu⟩ := goodReplacement X
  obtain ⟨s,hs⟩ := sectionUpToHomotopy (X := W) (Y := X) c u hu
  let U := freeMap (X := W) (Y := X) u
  let V := freeMap (X := X) (Y := W) s
  let F := freeMap (X := X) (Y := Y) f
  have eq : loc.map V ≫ loc.map U = 𝟙 _ := by
    rw [← Functor.map_comp,← loc.map_id (S X)]
    exact homotopy _ _ hs
  have hwf : IsIso (loc.map U ≫ loc.map F) := by
    have e : U ≫ F = freeMap (X := W) (Y := Y) (f.comp u) :=
      ObjectProperty.hom_ext _ (Triangles.free_ext fun _ => rfl)
    rw [← Functor.map_comp,e]
    exact stableReduced (X := W) (Y := Y) _ hw hy
      (transfer W _ (P202.Topology.weakHomotopyEquivalence_comp _ _ hu hf))
  have iu : IsIso (loc.map U) := by
    refine ⟨loc.map V,?_,eq⟩
    apply (cancel_mono (loc.map U ≫ loc.map F)).mp
    rw [Category.assoc,← Category.assoc (loc.map V),eq,Category.id_comp,Category.id_comp]
  exact IsIso.of_isIso_comp_left (loc.map U) _

open JointTopology.Bundles.Grass JointTopology.Bundles.Frames
open BottSpaceSpec ThomFunctorSpec ThomLevels Block
variable {B : BU} (M : Realization B)

def constantBase (B : BU) (X : Objects.{0}) [T2Space X.val] : Base B :=
  ⟨X.val,.const _ B.pt⟩

def zeroVector (A : Utower) := A.rep (ThomRing.first ℂ 0) 0

theorem constantPresented (B : BU) (X : Objects.{0}) [T2Space X.val] :
    Presented (constantBase B X) 0 :=
  ⟨0,.const _ (spanMap (ThomRing.first ℂ 0)),fun _ => frameZero B⟩

def plusChart (X : Objects.{0}) [T2Space X.val] :
    BasedMap (plusObj X).val (level (constantBase B X) M.A 0) := by
  let P := constantBase B X
  have h (x : P.X) : Supports P M.A 0 x (zeroVector M.A) :=
    .inr ⟨_,ThomRing.first ℂ 0,0,frameZero B,rfl⟩
  let a : X.val ⊕ PUnit → Raw P M.A 0 :=
    Sum.elim (fun x => .inl ⟨(x,zeroVector M.A),h x⟩) (fun _ => .inr ())
  have ca : Continuous a := continuous_sum_dom.mpr
    ⟨continuous_inl.comp ((continuous_id.prodMk continuous_const).subtype_mk h),continuous_const⟩
  let := (plusObj X).property.1
  exact ⟨⟨q P M.A 0 ∘ inK ∘ a,(show Continuous (q P M.A 0) from
    continuous_quot_mk).comp (intoK ca)⟩,rfl⟩

theorem plusChart_homeo (X : Objects.{0}) [T2Space X.val] :
    Triangles.invertible (plusChart M X) := by
  classical
  let A := M.A
  let P := constantBase B X
  let D := {z : P.X × A.level 0 // Supports P A 0 z.1 z.2}
  have alt (x : P.X) (y : A.level 0) (h : Supports P A 0 x y) (hy : y ≠ A.pt 0) :
      y = zeroVector A := by
    obtain ⟨v,hv⟩ := fixedFiber (frameZero B) A y h hy
    exact hv.trans (congrArg (A.rep (ThomRing.first ℂ 0)) (Subsingleton.elim v 0))
  have ne : zeroVector A ≠ A.pt 0 := ThomRing.rep_ne _ _ _
  let := (A.U 0).cw
  have ht : T2Space (A.level 0) := inferInstanceAs (T2Space (A.U 0).space)
  have cl : IsClopen {z : D | z.val.2 = A.pt 0} := by
    have e : {z : D | z.val.2 = A.pt 0} = {z : D | z.val.2 = zeroVector A}ᶜ := by
      ext z
      exact ⟨fun he he' => ne (he'.symm.trans he),fun h =>
        Classical.byContradiction fun hy => h (alt _ _ z.property hy)⟩
    exact ⟨isClosed_eq continuous_subtype_val.snd continuous_const, by
      rw [e]
      exact (isClosed_eq continuous_subtype_val.snd continuous_const).isOpen_compl⟩
  let a : Raw P A 0 → (plusObj X).val :=
    Sum.elim (fun z => if z.val.2 = A.pt 0 then .inr .unit else .inl z.val.1) (fun _ => .inr .unit)
  have ca : Continuous a := by
    refine continuous_sum_dom.mpr ⟨?_,continuous_const⟩
    exact continuous_if (p := fun z : D => z.val.2 = A.pt 0)
      (by rw [cl.frontier_eq]; simp) continuous_const.continuousOn
      (continuous_inl.comp continuous_subtype_val.fst).continuousOn
  have ep (z : Raw P A 0) (h : infinity P A 0 z) : a z = (plusObj X).val.point := by
    rcases z with z|⟨⟩
    · exact ite_eq_left h
    · rfl
  let b : BasedMap (level P A 0) (plusObj X).val :=
    ⟨⟨Quot.lift (a ∘ outK) (fun x y h => (ep x h.1).trans (ep y h.2).symm),
      by
        have hq : Topology.IsQuotientMap (q P A 0) := isQuotientMap_quot_mk
        exact hq.continuous_iff.mpr (ca.comp (forget (X := Raw P A 0)))⟩,rfl⟩
  refine ⟨b,?_,?_⟩
  · rintro (x|⟨⟩)
    · exact ite_eq_right ne
    · rfl
  · intro y
    rcases levelCases y with rfl|⟨x,t,ht,rfl⟩
    · rfl
    change plusChart M X (if t = A.pt 0 then .inr .unit else .inl x) = _
    split
    · rename_i e
      exact (q_pt (P := P) (A := A) (r := 0) (z := .inl ⟨(x,t),ht⟩) e).symm
    · rename_i e
      obtain rfl := alt x t ht e
      rfl


private def changeSpace {U V : BasedSpace.{0}} (e : U = V) : BasedMap U V := by
  subst V
  exact BasedMap.id _

private theorem changeInvertible {U V W : BasedSpace.{0}} (e : U = V) (a : BasedMap W U)
    (ha : Triangles.invertible a) : Triangles.invertible ((changeSpace e).comp a) := by
  subst V
  exact ha

private theorem changeNatural {U V U' V' : BasedSpace.{0}} (e : U = V) (d : U' = V')
    (p : BasedMap V V') (q : BasedMap U U') (h : HEq p q) (x : U) :
    p (changeSpace e x) = changeSpace d (q x) := by
  subst V V'
  obtain rfl := eq_of_heq h
  rfl

/-- For a constant classifying map at the origin, the zero chart is X
with a disjoint basepoint, and the invertible tail starts at zero. -/
def plusIso (X : Objects.{0}) [T2Space X.val] :
    S (plusObj X) ≅ (M.obj (constantBase B X)).E := by
  let C := M.obj (constantBase B X)
  let a := (changeSpace (C.stages 0).1.symm).comp (plusChart M X)
  exact Triangles.liftIso _ (Triangles.free_iso (X := (plusObj X).val) (E := C.E.obj)
    a (changeInvertible _ _ (plusChart_homeo M X))
    (fun n => presentedTail M (constantPresented B X) n (Nat.zero_le n)))

def constantMap (B : BU) (f : BasedMap X.val Y.val) :
    Over (constantBase B X) (constantBase B Y) := ⟨f.hom,fun _ => rfl⟩

theorem plusIso_natural (f : BasedMap X.val Y.val) :
    (plusIso M X).hom ≫ M.map (constantMap (X := X) (Y := Y) B f) =
    freeMap (X := plusObj X) (Y := plusObj Y) (adjoin (X := X) (Y := Y) f) ≫
      (plusIso M Y).hom := by
  let u := constantMap (X := X) (Y := Y) B f
  obtain ⟨m,h,_,act⟩ := M.formula u 0
  apply ObjectProperty.hom_ext _
  apply Triangles.free_ext
  intro x
  refine (changeNatural _ ((M.obj (constantBase B Y)).stages 0).1.symm _ m h
    (plusChart M X x)).trans ?_
  apply congrArg (changeSpace ((M.obj (constantBase B Y)).stages 0).1.symm)
  rcases x with x|⟨⟩
  · exact (act x (zeroVector M.A) (.inr ⟨_,ThomRing.first ℂ 0,0,frameZero B,rfl⟩)).choose_spec
  · exact m.point_eq

theorem stablePlus (w : M.Invariance) (f : BasedMap X.val Y.val)
    (hf : HPi.Spec.weakEquivalence f.hom) :
    convenientStableEquivalence (freeMap (X := plusObj X) (Y := plusObj Y)
      (adjoin (X := X) (Y := Y) f)) := by
  apply stableOfIso
  have hw : IsIso (loc.map (M.map (constantMap (X := X) (Y := Y) B f))) :=
    w (constantMap (X := X) (Y := Y) B f) hf
  have hi : IsIso (loc.map (freeMap (X := plusObj X) (Y := plusObj Y)
      (adjoin (X := X) (Y := Y) f)) ≫ loc.map (plusIso M Y).hom) := by
    rw [← Functor.map_comp,← plusIso_natural,Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (loc.map (plusIso M Y).hom)

omit [T2Space X.val] in
theorem stableFromCofibrant (w : M.Invariance) (c : liftsTrivial X) (f : BasedMap X.val Y.val)
    (hf : HPi.Spec.weakEquivalence f.hom) (hy : ExtendsAtPoint Y.val) :
    convenientStableEquivalence (freeMap (X := X) (Y := Y) f) :=
  stableOfIso _ (reduceSource (X := X) (Y := Y) c f hf hy fun W _ g hg =>
    stablePlus M (X := W) (Y := Y) w g hg)

/-- The suspension spectrum extension retains the given map at level zero.
The Hausdorff and extension hypotheses follow from the finite presentation. -/
theorem stableInputs (w : M.Invariance) (P : Base B) : StableInputs M P := by
  intro r hp h K c a ha
  let Y : Objects.{0} := ⟨level P M.A r,h⟩
  obtain ⟨ht,he⟩ := rankPoint (A := M.A) hp
  let : T2Space Y.val := ht
  exact ⟨freeMap (X := K) (Y := Y) a,
    stableFromCofibrant M (X := K) (Y := Y) w c a ha he,rfl⟩

end Augmentation

open BottSpaceSpec ThomFunctorSpec OrthogonalComparison ConvolutionSpec
open Filtration Filtration.Reedy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {B : BU} (F : BottSystem B) (M : Realization B)

open OrthogonalSpec
open scoped OnePoint

/-- The non-basepoint of the representable zero sphere is sent to the
zero vector of the rank-zero Thom space. This identifies the strict map
independently of the isomorphism chosen between the two free spectra. -/
theorem strictUnit_generator (D : DayModel) :
    letI := D.tensor
    OrderedSmash.castSpace ((M.obj (point B)).stages 0).1
      ((strictUnit M D).hom.hom.level 0 (D.sphere 0 ⟨unit 0⟩)) =
    ThomFunctorSpec.mk (point B) M.A 0 () (Augmentation.zeroVector M.A)
      (.inr ⟨_,ThomRing.first ℂ 0,0,frameZero B,rfl⟩) := by
  let _ := D.tensor
  let e := strictUnit M D
  let x := D.sphere 0 ⟨unit 0⟩
  have ne : x ≠ ((𝟙_ Sp.{0}).val.level 0).point := by
    intro h
    have eq := (D.sphere 0).injective (h.trans (D.base 0).symm)
    exact OnePoint.coe_ne_infty _ (congrArg ULift.down eq)
  have hn : e.hom.hom.level 0 x ≠ ((M.obj (point B)).E.obj.stage 0).point := by
    intro h
    have k : e.inv.hom.level 0 (e.hom.hom.level 0 x) = x :=
      congrArg (fun f : restriction.obj (𝟙_ Sp.{0}) ⟶ restriction.obj (𝟙_ Sp.{0}) =>
        f.hom.level 0 x) e.hom_inv_id
    rw [h,(e.inv.hom.level 0).point_eq] at k
    exact ne k.symm
  have cast_ne {X Y : BasedSpace.{0}} (a : X = Y) {z : X} (hz : z ≠ X.point) :
      OrderedSmash.castSpace a z ≠ Y.point := by
    subst Y
    exact hz
  obtain ⟨c,hc,hv⟩ := pointChart (frameZero B) M.A
  obtain ⟨v,h⟩ := c.surjective
    (OrderedSmash.castSpace ((M.obj (point B)).stages 0).1 (e.hom.hom.level 0 x))
  cases v using OnePoint.rec with
  | infty => exact (cast_ne _ hn (h.symm.trans hc)).elim
  | coe v =>
    apply vector_injective (point B) (fun _ _ _ => Subsingleton.elim ..) M.A 0
    rw [← h,hv,Subsingleton.elim v 0]
    rfl

/-- Both span comparisons use the same intermediate ordered smash.
Retain the charts, paths and diagram maps for computing iterated products. -/
structure Construction where
  day : DayModel
  closed : letI := day.tensor; MonoidalClosed Sp.{0}
  exhaustion : Exhaustion B
  ring : ThomRingSpec.Ring M.A
  comparison : ThomRingSpec.comparison ring
  swap : ThomRingSpec.swapHomotopy ring
  charts : ChartsAt F M exhaustion ring
  ordered : OrderedSmash M exhaustion charts.rank
  geometry : OrderedSmash.Geometry F M exhaustion charts ordered
  interchange : Interchange.Concrete M day exhaustion ordered
  rectification : Spans.Rectification

/-- Choose the common ranks and paths before evaluating at either base. -/
def construction (w : M.Invariance) : Construction F M := by
  let E := (existsExhaustion F).some
  let D := closedDayModel.choose
  have h := smashGeometry F M w E
  let X := h.choose_spec.choose_spec.choose
  have k := h.choose_spec.choose_spec.choose_spec
  exact ⟨D,closedDayModel.choose_spec.some,E,h.choose,k.1,k.2.1,h.choose_spec.choose,X,
    k.2.2.some,(Interchange.concreteComparison M D E X).some,Spans.rectification.some⟩

namespace Construction
variable {F M} (C : Construction F M)

/-- The map of localized diagrams before realizing their telescopes. -/
def diagrams : Pairing C.day F M C.exhaustion C.closed :=
  Descent.pairing C.interchange C.geometry C.closed C.rectification

/-- Rectification gives an isomorphism in the localization of diagrams, so
its realization is invertible even for bases of unbounded rank. -/
def product : ModelPairing F M C.day := by
  let _ := C.day.tensor
  intro P Q
  have hi : IsIso (C.diagrams P Q) := by
    unfold diagrams Descent.pairing
    infer_instance
  exact @asIso _ _ _ _ (globalMap C.day F M C.exhaustion C.closed C.diagrams P Q)
    (Augmented.descend_iso (A := src C.day M C.exhaustion C.closed P Q)
      (B := dst F M C.exhaustion P Q) (C.diagrams P Q))

theorem product_natural :
    Commutes F M C.day (fun P Q => (C.product P Q).hom) :=
  global_natural C.day F M C.exhaustion C.closed C.diagrams
    (Descent.natural C.interchange C.geometry C.closed C.rectification)

/-- The formula at every node uses the pullbacks of the same chart and
sum homotopy across all pairs of bases. -/
theorem evaluates (w : M.Invariance) :
    Evaluates C.day F M C.exhaustion C.closed w C.ring C.charts C.diagrams :=
  Descent.formula C.interchange C.geometry C.closed C.rectification w

theorem bounded (w : M.Invariance) (P Q : Base B)
    (hp : CompactSpace P.X ∨ ∃ r, Block.Presented P r)
    (hq : CompactSpace Q.X ∨ ∃ s, Block.Presented Q s) :
    Generator.Matches w C.product C.ring P Q :=
  global_formula C.day F M C.exhaustion C.closed w C.ring C.diagrams P Q hp hq
    (evaluated C.day F M C.exhaustion C.closed w C.ring C.charts C.diagrams (C.evaluates w) P Q)

/-- Use the strict sphere comparison and the derived tensor comparison
with the same functorial resolutions in both variables and the output. -/
def toBinaryModel (w : M.Invariance) : BinaryModel F M where
  day := C.day
  models := resolved M C.day
  u := sphereUnit M C.day
  ext := descendPair F M C.day C.product
  unit_formula := sphereUnit_formula M C.day
  natural := descendNatural F M C.day C.product C.product_natural
  roof := modelRoof F M C.day (resolved M C.day) (descendPair F M C.day C.product)
  ring := C.ring
  comparison := C.comparison
  swap := C.swap
  geometry P Q hp hq := (C.bounded w P Q hp hq).geometric
    (Augmentation.stableInputs M w P) (Augmentation.stableInputs M w Q)

theorem unit_eq (w : M.Invariance) :
    (C.toBinaryModel w).u = sphereUnit M C.day := rfl

theorem onModels_eq (w : M.Invariance) (P Q : Base B) :
    onModels F M C.day (resolved M C.day) (C.toBinaryModel w).ext P Q = C.product P Q :=
  onModels_descendPair F M C.day C.product P Q

/-- Restrict the actual global pairing to any common stage of the two
bases. The output map is the inclusion of the corresponding box. -/
theorem restrict (w : M.Invariance) (P Q : Base B) (i : Filtration.Index) :
    letI := C.day.tensor
    orthQ.map (derived.map (M.map (inc C.exhaustion P i)) ⊗ₘ
      derived.map (M.map (inc C.exhaustion Q i))) ≫
      (onModels F M C.day (resolved M C.day) (C.toBinaryModel w).ext P Q).hom =
    (evaluate i).map (C.diagrams P Q) ≫
      orthQ.map (derived.map (M.map (boxMap F (inc C.exhaustion P i) (inc C.exhaustion Q i)))) := by
  let _ := C.day.tensor
  rw [C.onModels_eq]
  exact global_restrict C.day F M C.exhaustion C.closed C.diagrams P Q i

/-- The two free maps at stage i compute the actual pairing on arbitrary
bases by the ordered block map, its sum homotopy and the box inclusion. -/
theorem onGenerators (w : M.Invariance) (P Q : Base B) (i : Filtration.Index) :
    letI := C.day.tensor
    orthQ.map (Generator.input M (part C.exhaustion P i) (C.charts.rank i) ⊗ₘ
      Generator.input M (part C.exhaustion Q i) (C.charts.rank i)) ≫
    orthQ.map (derived.map (M.map (inc C.exhaustion P i)) ⊗ₘ
      derived.map (M.map (inc C.exhaustion Q i))) ≫
    (onModels F M C.day (resolved M C.day) (C.toBinaryModel w).ext P Q).hom ≫
      (resolved M C.day (box F P Q)).iso.hom =
    C.charts.product C.day w P Q i ≫
      C.day.e.functor.map (M.arrow (boxMap F (inc C.exhaustion P i) (inc C.exhaustion Q i))) := by
  let _ := C.day.tensor
  rw [← Category.assoc _ _ (resolved M C.day (box F P Q)).iso.hom,C.restrict,Category.assoc,
    resolvedNatural,← C.evaluates w P Q i,Category.assoc,Category.assoc]
  rfl

/-- Include the cofibrant generator of the i-th part in the full Thom spectrum. -/
def generator (P : Base B) (i : Filtration.Index) :
    orthQ.obj (Generator.freeAt M (part C.exhaustion P i) (C.charts.rank i)) ⟶ Tobj M C.day P :=
  orthQ.map (Generator.input M (part C.exhaustion P i) (C.charts.rank i) ≫
    derived.map (M.map (inc C.exhaustion P i))) ≫ (resolved M C.day P).iso.hom

/-- The stage calculation in the derived tensor, with the Day comparison
on the two free spectra explicitly included. -/
theorem external_on_generators (w : M.Invariance) (P Q : Base B) (i : Filtration.Index) :
    letI := C.day.derivedTensor
    (C.generator P i ⊗ₘ C.generator Q i) ≫ ((C.toBinaryModel w).ext P Q).hom =
      (C.day.cofibrantTensor
        (Generator.freeAt_cof M C.day (part C.exhaustion P i) (C.charts.rank i))
        (Generator.freeAt_cof M C.day (part C.exhaustion Q i) (C.charts.rank i))).hom ≫
      C.charts.product C.day w P Q i ≫
        C.day.e.functor.map (M.arrow (boxMap F (inc C.exhaustion P i) (inc C.exhaustion Q i))) := by
  let _ := C.day.derivedTensor
  let _ := C.day.tensor
  unfold generator
  refine (onModels_apply F M C.day (resolved M C.day) (C.toBinaryModel w).ext (P := P) (Q := Q)
    (Generator.freeAt_cof M C.day _ _) (Generator.freeAt_cof M C.day _ _) _ _).trans ?_
  rw [← tensorHom_comp_tensorHom,Functor.map_comp,Category.assoc,C.onGenerators]

end Construction

/-- The derived block product on all Hausdorff bases, with the sphere
unit and the ordered stabilization formula on bounded presentations. -/
theorem binaryModel (w : M.Invariance) : Nonempty (BinaryModel F M) :=
  ⟨(construction F M w).toBinaryModel w⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior
