import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorLeftJointLifts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftArrowLifting

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec CellularFiltration
open JointGeometry.StableModels.SuspensionGeometry.Specs
open TelescopeSpec (next)
local notation "I₀" => Filtration.Index
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe v
variable {B : BU} (M : Realization B) (F : BottSystem B) (w : M.Invariance)
  [p : Preadditive H] {J : Type v} (G : J → Object B)
namespace Support
section
open Filtration UnitDescent
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs
variable (E : Exhaustion B) (j : I₀) (n : ℕ)
variable (h : patches B n ⊆ E.sets j)
variable {X Y : Object B}

theorem compare_inc (X : Object B) :
    RelativeTower.inc (layerCone M X.base) ⟨n⟩ ≫ compare M E j n h X =
      RelativeTower.inc (partCone M E X.base) j := by
  unfold RelativeTower.inc compare
  rw [← L.map_comp,onCone_inc,Category.id_comp]

theorem compare_natural (v : Arrow X Y) :
    coneMap M v n ≫ compare M E j n h Y = compare M E j n h X ≫ partMap M E j v := by
  unfold coneMap induced compare partMap
  rw [← L.map_comp,← L.map_comp,onCone_comp,onCone_comp]
  apply congrArg L.map
  have congrSquare {U V U' V' : ConvenientSpectrum.{0}} {f : U ⟶ V} {g : U' ⟶ V'}
      {r r' : U ⟶ U'} {s s' : V ⟶ V'}
      {k : f ≫ s = r ≫ g} {k' : f ≫ s' = r' ≫ g}
      (e : r = r') (l : s = s') : onCone r s k = onCone r' s' k' := by
    subst r' s'
    rfl
  apply congrSquare
  · rw [← M.compose,← M.compose]
    rfl
  · rw [Category.comp_id,Category.id_comp]

end
open Filtration UnitDescent JointGeometry.StableModels.Specs
variable (E : Exhaustion B) (j : I₀) (n : ℕ) (h : patches B n ⊆ E.sets j)

theorem part_lift (P : Base B) :
    ∃ y : rel (partCone M E P) j ⟶ M.T P,
      RelativeTower.inc (partCone M E P) j ≫ y = defect M F w P := by
  apply (((Triangles.exactness p ((partCone M E P).ι.app j)).1 _).1 _).mp
  change M.arrow (Filtration.inc E P j) ≫ defect M F w P = 0
  obtain ⟨r,hr⟩ := boundedPart F E P j
  rw [defect,← Category.assoc,Preadditive.comp_sub,left_natural,left_natural,
    ((holds_iff M F w _).mp (presented M F w hr)).1,sub_self,zero_comp]

/-- The obstruction to naturality of the chosen lifts is already pulled
back from the suspended inverse image of one compact subset of BU. -/
def throughPart (X : Object B) :=
  bd (layerCone M X.base) ⟨n⟩ ≫ (suspensionFunctor ⋙ L).map (M.map (fromLayer E j n h X))

theorem partMap_inc {X Y : Object B} (v : Arrow X Y) :
    RelativeTower.inc (partCone M E X.base) j ≫ partMap M E j v =
      M.arrow v.mor ≫ RelativeTower.inc (partCone M E Y.base) j := by
  unfold RelativeTower.inc partMap Realization.arrow
  rw [← L.map_comp,onCone_inc,L.map_comp]

include h in
theorem common_factor :
    ∃ x : Values M G n, Lifts M F w G x ∧
      ∀ a b (v : Arrow (G a) (G b)),
        ∃ d : (suspensionFunctor ⋙ L).obj (M.obj (part E (G a).base j)).E ⟶ M.T (G b).base,
          gap M G x v = throughPart M E j n h (G a) ≫ d := by
  choose y hy using part_lift M F w E j
  let x : Values M G n := fun a => compare M E j n h (G a) ≫ y (G a).base
  refine ⟨x,?_,?_⟩
  · intro a
    unfold x
    rw [← Category.assoc,compare_inc,hy]
  intro a b v
  let c := partCone M E (G a).base
  let k : rel c j ⟶ M.T (G b).base :=
    y (G a).base ≫ M.arrow v.mor - partMap M E j v ≫ y (G b).base
  have hk : RelativeTower.inc c j ≫ k = 0 := by
    unfold k c
    rw [Preadditive.comp_sub,← Category.assoc,hy,← Category.assoc,partMap_inc,
      Category.assoc,hy,defect_natural,sub_self]
  obtain ⟨d,hd⟩ := (((Triangles.exactness p (c.ι.app j)).2.1 _).1 _).mp hk
  change bd c j ≫ d = k at hd
  refine ⟨d,?_⟩
  have cmp : compare M E j n h (G a) ≫ bd c j = throughPart M E j n h (G a) := by
    unfold compare bd throughPart
    rw [← L.map_comp,onCone_bd,L.map_comp]
    rfl
  rw [← cmp,Category.assoc,hd]
  unfold gap k x
  rw [Preadditive.comp_sub,Category.assoc,← Category.assoc (coneMap M v n),compare_natural,
    Category.assoc]

def Supported (X : Object B) : Prop := Set.range X.base.f ⊆ E.sets j

theorem throughPart_zero (X : Object B) (hx : Supported E j X) :
    throughPart M E j n h X = 0 := by
  let r : ThomFunctorSpec.Over X.base (part E X.base j) :=
    ⟨⟨fun x => ⟨x,hx (Set.mem_range_self x)⟩,continuous_id.subtype_mk _⟩,fun _ => rfl⟩
  apply (((Triangles.exactness p ((layerCone M X.base).ι.app ⟨n⟩)).2.2 _).1 _).mpr
  refine ⟨(suspensionFunctor ⋙ L).map (M.map r),?_⟩
  change (suspensionFunctor ⋙ L).map (M.map ((layers X.base).incl ⟨n⟩)) ≫
    (suspensionFunctor ⋙ L).map (M.map r) = (suspensionFunctor ⋙ L).map (M.map _)
  rw [← Functor.map_comp,← M.compose]
  rfl

theorem compact_sources (K : Set B.Space) (hk : IsCompact K) :
    ∃ x : Values M G n, Lifts M F w G x ∧
      ∀ a b (v : Arrow (G a) (G b)), Set.range (G a).base.f ⊆ K →
        x a ≫ M.arrow v.mor = coneMap M v n ≫ x b := by
  let E' := (construction F M w).exhaustion
  obtain ⟨k,hk'⟩ := E'.captures _ (hk.union (compact_patches B n))
  have hn := Set.Subset.trans Set.subset_union_right hk'
  obtain ⟨x,lx,hx⟩ := common_factor M F w G E' k n hn
  refine ⟨x,lx,?_⟩
  intro a b v e
  obtain ⟨d,hd⟩ := hx a b v
  have hs : Supported E' k (G a) := e.trans (Set.subset_union_left.trans hk')
  apply sub_eq_zero.mp
  exact hd.trans (by rw [throughPart_zero M E' k n hn _ hs,zero_comp])

omit p in
theorem throughPart_grow (X : Object B) {k : I₀} (e : j ≤ k) :
    throughPart M E j n h X ≫
      (suspensionFunctor ⋙ L).map (M.map (grow E X.base e)) =
      throughPart M E k n (h.trans (E.mono e)) X := by
  unfold throughPart
  rw [Category.assoc,← Functor.map_comp,← M.compose]
  rfl

include h in
theorem compact_kill (X : Object B) (A : H) (ha : CompactSpec.Compact A)
    (f : A ⟶ (seq M X).obj n) :
    ∃ k : I₀, ∃ e : j ≤ k,
      f ≫ throughPart M E k n (h.trans (E.mono e)) X = 0 := by
  let D := (tower E X.base).diagram M ⋙ suspensionFunctor ⋙ L
  let c := (suspensionFunctor ⋙ L).mapCocone (partCone M E X.base)
  let q : A ⟶ D.obj j := f ≫ throughPart M E j n h X
  have zero : q ≫ c.ι.app j = 0 := by
    change (f ≫ bd (layerCone M X.base) ⟨n⟩ ≫
      (suspensionFunctor ⋙ L).map (M.map (fromLayer E j n h X))) ≫
      (suspensionFunctor ⋙ L).map (M.map (Filtration.inc E X.base j)) = 0
    rw [Category.assoc,Category.assoc,← Functor.map_comp,← M.compose,← Category.assoc]
    exact (((Triangles.exactness p ((layerCone M X.base).ι.app ⟨n⟩)).2.2 A).2 _).mpr ⟨f,rfl⟩
  obtain ⟨k,e,hk⟩ := (Telescope.compactMaps D c (suspended M (tower E X.base)) A ha).2 j q zero
  refine ⟨k,e,?_⟩
  rw [← throughPart_grow M E j n h X e,← Category.assoc]
  exact hk

/-- A single sequence works simultaneously for all targets and arrows.
The cut-off depends only on the source probe. -/
theorem approximate :
    ∃ x : I₀ → Values M G n, (∀ k, Lifts M F w G (x k)) ∧
      (∀ K : Set B.Space, IsCompact K →
        ∀ᶠ k in Filter.atTop, ∀ a, Set.range (G a).base.f ⊆ K → ∀ b (v : Arrow (G a) (G b)), gap M G (x k) v = 0) ∧
      (∀ a (A : H), CompactSpec.Compact A → ∀ f : A ⟶ (seq M (G a)).obj n,
        ∀ᶠ k in Filter.atTop, ∀ b (v : Arrow (G a) (G b)), f ≫ gap M G (x k) v = 0) := by
  let T := (construction F M w).exhaustion
  obtain ⟨i,hi⟩ := T.captures _ (compact_patches B n)
  let h' (k : I₀) := hi.trans (T.mono (le_max_left i k))
  choose x hx fac using fun k => common_factor M F w G T (max i k) n (h' k)
  refine ⟨x,hx,?_,?_⟩
  · intro K ha
    obtain ⟨l,hl⟩ := T.captures _ ha
    filter_upwards [Filter.eventually_ge_atTop l] with k ek
    intro a sub b v
    obtain ⟨d,hd⟩ := fac k a b v
    have hs : Supported T (max i k) (G a) := sub.trans (hl.trans (T.mono (ek.trans (le_max_right _ _))))
    rw [hd,throughPart_zero M T _ n (h' k) _ hs,zero_comp]
  · intro a A ha f
    obtain ⟨l,e,hl⟩ := compact_kill M T i n hi (G a) A ha f
    filter_upwards [Filter.eventually_ge_atTop l] with k ek
    intro b v
    obtain ⟨d,hd⟩ := fac k a b v
    have ek' : l ≤ max i k := ek.trans (le_max_right _ _)
    rw [hd,← throughPart_grow M T l n (hi.trans (T.mono e)) (G a) ek',
      ← Category.assoc,← Category.assoc,hl,zero_comp,zero_comp]
end Support
end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DiagramComparison
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy
open OrthogonalComparison OrthogonalSpec ConvolutionSpec
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.StableExcision.Specs StableConesSpec
open Localization.Construction
set_option linter.unusedSectionVars false
local notation "J₀" => Filtration.Index
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
variable [p : Preadditive H]

local instance : HasColimitsOfSize.{0,0} Sp.{0} := LevelModel.orthColimits

abbrev c (X : Reedy.Diagram) := restriction.mapCocone (colimit.cocone (replace.obj X))
abbrev node (i : J₀) := replace ⋙ Reedy.ev.obj i ⋙ restriction
abbrev out := total ⋙ restriction
variable {X Y Z : Reedy.Diagram}
theorem square (f : X ⟶ Y) (i : J₀) :
    (c X).ι.app i ≫ out.map f = (node i).map f ≫ (c Y).ι.app i := by
  change restriction.map (includeAt X i) ≫ restriction.map (total.map f) =
    restriction.map ((replace.map f).app i) ≫ restriction.map (includeAt Y i)
  rw [← restriction.map_comp,include_natural,restriction.map_comp]

def cones (i : J₀) : Reedy.Diagram ⥤ H where
  obj X := rel (c X) i
  map f := L.map (onCone _ _ (square f i))
  map_id X := by
    rw [← L.map_id]
    apply congrArg L.map
    exact (cone_congr ((node i).map_id X) (out.map_id X) (k := by simp)).trans (cone_identity _ _)
  map_comp f g := by
    rw [← L.map_comp,onCone_comp]
    exact congrArg L.map (cone_congr ((node i).map_comp f g) (out.map_comp f g))

theorem node_iso (i : J₀) (f : X ⟶ Y) (h : W f) :
    IsIso (orthQ.map ((replace.map f).app i)) := by
  have e : (replace.map f).app i ≫ (project Y).app i = (project X).app i ≫ f.app i :=
    NatTrans.congr_app (project_natural f) i
  have := projection_iso X i
  have := projection_iso Y i
  have := orthWeak.Q_inverts _ (h i)
  have iso : IsIso (orthQ.map ((replace.map f).app i) ≫ orthQ.map ((project Y).app i)) := by
    rw [← orthQ.map_comp,e,orthQ.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (orthQ.map ((project Y).app i))

theorem cone_inverts (i : J₀) : W.IsInvertedBy (cones i) := by
  intro X Y f hf
  apply Sequential.stableEquivalences.Q_inverts
  exact cone_weak _ _ (square f i)
    (@reflectsOrthWeak _ _ _ (node_iso i f hf))
    (@reflectsOrthWeak _ _ _ (total_inverts f hf))

def localized (i : J₀) : W.Localization ⥤ H := lift (cones i) (cone_inverts i)

theorem localized_map (i : J₀) (f : X ⟶ Y) :
    (localized i).map (W.Q.map f) = (cones i).map f := by
  have e := Functor.congr_hom (fac (cones i) (cone_inverts i)) f
  exact e.trans (by rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id])

theorem tel (D : DayModel) (X : Reedy.Diagram) :
    TelescopeSpec.Tel _ (L.mapCocone (c X)) :=
  Telescope.preserve _ _ D.loc.symm _ (colimitTel D X)

theorem tel_susp (X : Reedy.Diagram) :
    TelescopeSpec.Tel _ ((suspensionFunctor ⋙ L).mapCocone (c X)) := by
  obtain ⟨S,⟨hs⟩,⟨hf⟩⟩ := Triangles.suspensionEquivalence.{0}
  apply Telescope.preserve _ _ (hs ≪≫ hf.symm)
  let U := LevelModel.orthFinal (replace.obj X)
  let A := restriction.mapCocone U.s
  have fam (n : ℕ) : Nonempty (CellUnion (forwardShiftFunctor.mapCocone A) n) := by
    obtain ⟨q⟩ := Telescope.orthUnion (step_cof X) (n+1)
    exact ⟨⟨q.embedding,q.labels,q.cell,q.bounded,q.weak⟩⟩
  have t := Telescope.unions _ (forwardShiftFunctor.mapCocone A) fam
  apply Telescope.ofPi
  intro j
  obtain ⟨v⟩ := Telescope.piColimit t j
  let R := restriction ⋙ forwardShiftFunctor ⋙ L ⋙ Triangles.P j
  exact ⟨IsColimit.ofIsoColimit (show IsColimit (R.mapCocone U.s) from v)
    ((Cocone.functoriality (replace.obj X) R).mapIso (U.hc.uniqueUpToIso (colimit.isColimit _)))⟩

theorem edge_square (f : X ⟶ Y) (i : J₀) :
    (node i).map f ≫ ((replace.obj Y) ⋙ restriction).map (TelescopeSpec.step i) =
      ((replace.obj X) ⋙ restriction).map (TelescopeSpec.step i) ≫
        (node (TelescopeSpec.next i)).map f := by
  exact (Functor.whiskerRight (replace.map f) restriction).naturality (TelescopeSpec.step i) |>.symm

def transitionMap (i : J₀) : W.Q ⋙ localized i ⟶ W.Q ⋙ localized (TelescopeSpec.next i) where
  app X := RelativeTower.advance (c X) i
  naturality X Y f := by
    change (localized i).map (W.Q.map f) ≫ _ = _ ≫ (localized _).map (W.Q.map f)
    rw [localized_map,localized_map]
    exact induced_comm (c X) (c Y) (fun j => (node j).map f) (out.map f)
      (square f) (edge_square f) i

private theorem natural {F G : W.Localization ⥤ H} (t : W.Q ⋙ F ⟶ W.Q ⋙ G)
    (f : W.Q.obj X ⟶ W.Q.obj Y) : F.map f ≫ t.app Y = t.app X ≫ G.map f := by
  have h := (natTransExtension t).naturality f
  rw [natTransExtension_app,natTransExtension_app,NatTransExtension.app_eq,
    NatTransExtension.app_eq] at h
  exact h

private def liftMap {C E : Type*} [Category* C] [Category* E] {W : MorphismProperty C}
    (G : C ⥤ E) (h : W.IsInvertedBy G) {A B : C} (f : W.Q.obj A ⟶ W.Q.obj B) : G.obj A ⟶ G.obj B :=
  (lift G h).map (X := W.Q.obj A) (Y := W.Q.obj B) f

def act (i : J₀) (f : W.Q.obj X ⟶ W.Q.obj Y) : rel (c X) i ⟶ rel (c Y) i :=
  liftMap (cones i) (cone_inverts i) (A := X) (B := Y) f

theorem transition (i : J₀) (f : W.Q.obj X ⟶ W.Q.obj Y) :
    act i f ≫ RelativeTower.advance (c Y) i =
      RelativeTower.advance (c X) i ≫ act (TelescopeSpec.next i) f := by
  exact natural (transitionMap i) f

variable (D : DayModel)
def entryMap (i : J₀) : W.Q ⋙ realize ⋙ D.e.inverse ⟶ W.Q ⋙ localized i where
  app X := D.loc.hom.app (total.obj X) ≫ RelativeTower.inc (c X) i
  naturality X Y f := by
    change D.e.inverse.map (realize.map (W.Q.map f)) ≫ _ = _ ≫ (localized i).map (W.Q.map f)
    rw [realize_map,localized_map]
    have e := induced_inc (c X) (c Y) (fun j => (node j).map f) (out.map f) (square f) i
    rw [← Category.assoc]
    exact (congrArg (· ≫ RelativeTower.inc (c Y) i) (D.loc.hom.naturality (total.map f))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e.symm).trans (Category.assoc _ _ _).symm))

theorem entry (i : J₀) (f : W.Q.obj X ⟶ W.Q.obj Y) :
    D.e.inverse.map (realize.map f) ≫ D.loc.hom.app (total.obj Y) ≫ RelativeTower.inc (c Y) i =
      (D.loc.hom.app (total.obj X) ≫ RelativeTower.inc (c X) i) ≫ act i f := by
  exact natural (entryMap D i) f

def sourceIso (X : Reedy.Diagram) (i : J₀) :
    L.obj ((node i).obj X) ≅ D.e.inverse.obj (orthQ.obj (X.obj i)) := by
  have := projection_iso X i
  exact (D.loc.app _).symm ≪≫ D.e.inverse.mapIso (asIso (orthQ.map ((project X).app i)))

theorem sourceIso_nat (i : J₀) (f : X ⟶ Y) :
    L.map ((node i).map f) ≫ (sourceIso D Y i).hom =
      (sourceIso D X i).hom ≫ D.e.inverse.map (orthQ.map (f.app i)) := by
  have e : (replace.map f).app i ≫ (project Y).app i = (project X).app i ≫ f.app i :=
    NatTrans.congr_app (project_natural f) i
  change (restriction ⋙ L).map ((replace.map f).app i) ≫ D.loc.inv.app _ ≫
      (orthQ ⋙ D.e.inverse).map ((project Y).app i) =
    (D.loc.inv.app _ ≫ (orthQ ⋙ D.e.inverse).map ((project X).app i)) ≫
      (orthQ ⋙ D.e.inverse).map (f.app i)
  rw [← Category.assoc,D.loc.inv.naturality,Category.assoc,Category.assoc,
    ← Functor.map_comp,← Functor.map_comp,e]

variable (S : H ≌ H) (α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor)
def suspIso (X : Reedy.Diagram) (i : J₀) :=
  α.app ((node i).obj X) ≪≫ S.functor.mapIso (sourceIso D X i)

theorem suspIso_nat (i : J₀) (f : X ⟶ Y) :
    (suspensionFunctor ⋙ L).map ((node i).map f) ≫ (suspIso D S α Y i).hom =
      (suspIso D S α X i).hom ≫ S.functor.map (D.e.inverse.map (orthQ.map (f.app i))) := by
  change _ ≫ α.hom.app _ ≫ S.functor.map (sourceIso D Y i).hom =
    (α.hom.app _ ≫ S.functor.map (sourceIso D X i).hom) ≫ _
  rw [← Category.assoc,α.hom.naturality,Category.assoc,Category.assoc]
  change _ ≫ S.functor.map (L.map ((node i).map f)) ≫ _ = _
  rw [← S.functor.map_comp,sourceIso_nat,S.functor.map_comp]

def boundaryMap (i : J₀) :
    W.Q ⋙ localized i ⟶ W.Q ⋙ evaluate i ⋙ D.e.inverse ⋙ S.functor where
  app X := bd (c X) i ≫ (suspIso D S α X i).hom
  naturality X Y f := by
    change (localized i).map (W.Q.map f) ≫ _ =
      _ ≫ S.functor.map (D.e.inverse.map ((evaluate i).map (W.Q.map f)))
    rw [localized_map,evaluate_map]
    change induced (c X) (c Y) (fun j => (node j).map f) (out.map f) (square f) i ≫
      bd (c Y) i ≫ _ = _
    rw [← Category.assoc,← induced_bd,Category.assoc,suspIso_nat,Category.assoc]

include D in
theorem boundary_equal (i : J₀) (f g : W.Q.obj X ⟶ W.Q.obj Y)
    (e : (evaluate i).map f = (evaluate i).map g) :
    act i f ≫ bd (c Y) i = act i g ≫ bd (c Y) i := by
  obtain ⟨S,⟨α⟩,_⟩ := Triangles.suspensionEquivalence.{0}
  have eq (u : W.Q.obj X ⟶ W.Q.obj Y) :
      act i u ≫ bd (c Y) i ≫ (suspIso D S α Y i).hom =
        (bd (c X) i ≫ (suspIso D S α X i).hom) ≫ S.functor.map (D.e.inverse.map ((evaluate i).map u)) := by
    exact natural (boundaryMap D S α i) u
  rw [← cancel_mono (suspIso D S α Y i).hom,Category.assoc,Category.assoc,eq,eq,e]

section
variable {U V : J₀ ⥤ ConvenientSpectrum.{0}} (a : Cocone U) (b : Cocone V)

theorem kill (ha : TelescopeSpec.Tel _ (L.mapCocone a))
    (hs : TelescopeSpec.Tel _ ((suspensionFunctor ⋙ L).mapCocone a))
    (d : ∀ i, rel a i ⟶ rel b i)
    (step : ∀ i, d i ≫ RelativeTower.advance b i = RelativeTower.advance a i ≫ d (TelescopeSpec.next i))
    (zero : ∀ i, d i ≫ bd b i = 0) {T : H}
    (y : L.obj b.pt ⟶ T) (hy : ∀ i, L.map (b.ι.app i) ≫ y = 0) :
    ∀ i (x : rel b i ⟶ T), RelativeTower.inc b i ≫ x = y → d i ≫ x = 0 := by
  choose z hz using fun i => (((Triangles.exactness p (b.ι.app i)).1 T).1 y).mp (hy i)
  change ∀ i, RelativeTower.inc b i ≫ z i = y at hz
  have uniq (i) (u v : rel b i ⟶ T) (e : RelativeTower.inc b i ≫ u = RelativeTower.inc b i ≫ v) :
      d i ≫ u = d i ≫ v := by
    have h : RelativeTower.inc b i ≫ (u - v) = 0 := by rw [Preadditive.comp_sub,e,sub_self]
    obtain ⟨t,ht⟩ := (((Triangles.exactness p (b.ι.app i)).2.1 T).1 _).mp h
    change bd b i ≫ t = u - v at ht
    rw [← sub_eq_zero,← Preadditive.comp_sub,← ht,← Category.assoc,zero,zero_comp]
  have vanish := relative_vanish a ha hs (RelativeTower.advance a) (advance_spec a)
    (fun i => d i ≫ z i) (by
      intro i
      rw [← Category.assoc,← step,Category.assoc]
      apply uniq
      rw [← Category.assoc,(advance_spec b i).1,hz,hz])
  intro i x hx
  exact (uniq i x (z i) (hx.trans (hz i).symm)).trans (vanish i)
end

include D in
theorem annihilate (f g : W.Q.obj X ⟶ W.Q.obj Y)
    (e : ∀ i, (evaluate i).map f = (evaluate i).map g)
    {T : H} (y : L.obj (c Y).pt ⟶ T)
    (hy : ∀ i, L.map ((c Y).ι.app i) ≫ y = 0) :
    D.e.inverse.map (realize.map f) ≫ D.loc.hom.app (total.obj Y) ≫ y =
      D.e.inverse.map (realize.map g) ≫ D.loc.hom.app (total.obj Y) ≫ y := by
  let d : ∀ i, rel (c X) i ⟶ rel (c Y) i :=
    fun i => act i f - act i g
  have step (i) : d i ≫ RelativeTower.advance (c Y) i =
      RelativeTower.advance (c X) i ≫ d (TelescopeSpec.next i) := by
    unfold d
    rw [Preadditive.sub_comp,transition,transition,Preadditive.comp_sub]
  have zero (i) : d i ≫ bd (c Y) i = 0 := by
    unfold d
    rw [Preadditive.sub_comp,boundary_equal D i f g (e i),sub_self]
  let i : J₀ := ⟨0⟩
  obtain ⟨x,hx⟩ := (((Triangles.exactness p ((c Y).ι.app i)).1 T).1 y).mp (hy i)
  change RelativeTower.inc (c Y) i ≫ x = y at hx
  have k := kill (c X) (c Y) (tel D X) (tel_susp X) d step zero y hy i x hx
  unfold d at k
  rw [Preadditive.sub_comp,sub_eq_zero] at k
  rw [← hx,← Category.assoc (D.loc.hom.app _),← Category.assoc,← Category.assoc
    (D.e.inverse.map (realize.map g)),entry,entry,Category.assoc _ (act i f),Category.assoc _ (act i g),k]

theorem descend_kill {A B : Augmented}
    (f g : W.Q.obj A.diagram ⟶ W.Q.obj B.diagram)
    (e : ∀ i, (evaluate i).map f = (evaluate i).map g)
    {T : H} (y : D.e.inverse.obj (orthQ.obj B.cone.pt) ⟶ T)
    (hy : ∀ i, D.e.inverse.map (orthQ.map (B.cone.ι.app i)) ≫ y = 0) :
    D.e.inverse.map (Augmented.descend (A := A) (B := B) f) ≫ y =
      D.e.inverse.map (Augmented.descend (A := A) (B := B) g) ≫ y := by
  have := A.iso
  let t := D.e.inverse.map (orthQ.map (augment B.cone)) ≫ y
  let z : L.obj (c B.diagram).pt ⟶ T := D.loc.inv.app (total.obj B.diagram) ≫ t
  have hz (i : J₀) : L.map ((c B.diagram).ι.app i) ≫ z = 0 := by
    change (restriction ⋙ L).map (includeAt B.diagram i) ≫ D.loc.inv.app _ ≫
      (orthQ ⋙ D.e.inverse).map (augment B.cone) ≫ y = 0
    rw [← Category.assoc,D.loc.inv.naturality,Category.assoc,← Category.assoc
      ((orthQ ⋙ D.e.inverse).map _),← Functor.map_comp,include_augment,Functor.map_comp,
      Category.assoc]
    change _ ≫ _ ≫ D.e.inverse.map (orthQ.map (B.cone.ι.app i)) ≫ y = 0
    rw [hy,comp_zero,comp_zero]
  have eq := annihilate D f g e z hz
  unfold z at eq
  simp only [Iso.hom_inv_id_app_assoc] at eq
  simp only [Augmented.descend,Functor.map_comp,Category.assoc]
  exact congrArg (_ ≫ ·) eq

def unwrap {A : SH} {U : H} (r : A ≅ D.e.functor.obj U) : D.e.inverse.obj A ≅ U :=
  D.e.inverse.mapIso r ≪≫ (D.e.unitIso.app U).symm

theorem unwrap_comm {A B : SH} {U V : H} {f : A ⟶ B} {g : U ⟶ V}
    (r : A ≅ D.e.functor.obj U) (s : B ≅ D.e.functor.obj V)
    (h : f ≫ s.hom = r.hom ≫ D.e.functor.map g) :
    D.e.inverse.map f ≫ (unwrap D s).hom = (unwrap D r).hom ≫ g := by
  change D.e.inverse.map f ≫ D.e.inverse.map s.hom ≫ D.e.unitIso.inv.app V =
    (D.e.inverse.map r.hom ≫ D.e.unitIso.inv.app U) ≫ g
  rw [← Category.assoc,← Functor.map_comp,h,Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg (_ ≫ ·) (D.e.unitIso.inv.naturality g)

open MonoidalCategory UnitDescent FilteredTrace
variable {B : BU} (M : Realization B) (F : BottSystem B) (w : M.Invariance) (P : Base B)
local notation "C₀" => construction F M w

def comparison (b : Bool) :=
  if b then left.composite w P C₀ else left.canonical C₀ w P

theorem computes (b : Bool) :
    let C := C₀
    let r := (resolved M C.day P).iso
    (orthQ.map (left.enter C P) ≫
      Augmented.descend (A := UnitCocone.inputs C (point B) P) (B := unary P C)
        (comparison M F w P b)) ≫ r.hom =
      r.hom ≫ C.day.e.functor.map (leftMap F M w P b ≫ (leftTransport M F w P).hom) := by
  let C := C₀
  let := C.day.tensor
  let := C.day.derivedTensor
  dsimp only
  rw [Functor.map_comp,leftMap]
  erw [(UnitDescent.model F M w).day.e.functor.map_preimage,Category.assoc]
  cases b
  · rw [show comparison M F w P false = left.canonical C w P from rfl,
      left.canonical_descend,← Category.assoc,left.enter_cancel]
    simp [leftExterior]
    erw [← (construction F M w).day.e.functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
  · rw [show comparison M F w P true = left.composite w P C from rfl,
      left.enter_formula C w]
    simp only [Category.assoc]
    erw [left.realizes w P C]
    rfl

theorem defect_annihilates {T : H} (z : M.T P ⟶ T)
    (hz : ∀ i, M.arrow (Filtration.inc (construction F M w).exhaustion P i) ≫ z = 0) :
    defect M F w P ≫ z = 0 := by
  let C := C₀
  let r := (resolved M C.day P).iso
  let y := (unwrap C.day r).hom ≫ z
  have hy (i) : C.day.e.inverse.map (orthQ.map ((unary P C).cone.ι.app i)) ≫ y = 0 := by
    let j := Filtration.inc C.exhaustion P i
    have h := unwrap_comm C.day _ _ (resolvedNatural M C.day j)
    change C.day.e.inverse.map (orthQ.map (derived.map (M.map j))) ≫ (unwrap C.day r).hom ≫ z = 0
    rw [← Category.assoc,h,Category.assoc,hz,comp_zero]
  have h := descend_kill C.day (A := UnitCocone.inputs C (point B) P) (B := unary P C)
    (comparison M F w P true) (comparison M F w P false) (left.canonical_node C w P) y hy
  have e (b : Bool) := unwrap_comm C.day r r (computes M F w P b)
  rw [defect,Preadditive.sub_comp,Preadditive.sub_comp,sub_eq_zero]
  apply (cancel_epi (unwrap C.day r).hom).mp
  rw [← Category.assoc _ _ z,← e true,← Category.assoc (unwrap C.day r).hom _ z,← e false,
    Functor.map_comp,Functor.map_comp]
  simp only [Category.assoc]
  exact congrArg (_ ≫ ·) h

theorem defect_square :
    defect M F w P ≫ defect M F w P = 0 := by
  apply defect_annihilates
  intro i
  rw [defect,← Category.assoc,Preadditive.comp_sub,(on_parts F M w P i).1,sub_self,zero_comp]

/-- Factor through any map through which every bounded inclusion lifts. -/
theorem factor {R : ConvenientSpectrum.{0}} (u : R ⟶ (M.obj P).E)
    (h : ∀ i, ∃ a : M.T (part (C₀).exhaustion P i) ⟶ L.obj R,
      a ≫ L.map u = M.arrow (Filtration.inc (C₀).exhaustion P i)) :
    ∃ t : M.T P ⟶ L.obj R, t ≫ L.map u = defect M F w P := by
  apply (((Triangles.exactness p u).1 (M.T P)).2 _).mp
  apply defect_annihilates
  intro i
  exact (((Triangles.exactness p u).1 _).2 _).mpr (h i)

/-- The defect both lifts to and vanishes on the disjoint family of parts. -/
theorem fold_factor (E : Exhaustion B) :
    (∃ t : M.T P ⟶ M.T (family E P), t ≫ M.arrow (fold E P) = defect M F w P) ∧
      M.arrow (fold E P) ≫ defect M F w P = 0 := by
  constructor
  · apply factor M F w P (M.map (fold E P))
    intro i
    obtain ⟨j,hj⟩ := E.captures _ ((C₀).exhaustion.compact i)
    let l : ThomFunctorSpec.Over (part (C₀).exhaustion P i) (family E P) :=
      ⟨⟨fun x => ⟨j,⟨x.val,hj x.property⟩⟩,
        continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)⟩,fun _ => rfl⟩
    refine ⟨L.map (M.map l),?_⟩
    rw [← Functor.map_comp,← M.compose]
    rfl
  · rw [defect,← Category.assoc,Preadditive.comp_sub,(fold_units M F w E P).1,sub_self,zero_comp]


namespace Transfer
set_option maxHeartbeats 800000
local notation "Sq" => CategoryTheory.Arrow
open Enriched
abbrev derive := derived.{0} ⋙ restriction
def forward : replacement.{0} ⟶ derive :=
  Functor.whiskerLeft replacement kanAdjunction.unit

def inducedIso {U V : Spec₀ ⥤ Spec₀} (u : U ⟶ V)
    (h : ∀ X, convenientStableEquivalence (u.app X)) (A : Sq Spec₀) :
    cofib.obj (U.mapArrow.obj A) ≅ cofib.obj (V.mapArrow.obj A) :=
  let f := ((Functor.mapArrowFunctor _ _).map u).app A
  have := invert f (h _) (h _)
  asIso (cofib.map f)

theorem induced_nat {U V : Spec₀ ⥤ Spec₀} (u : U ⟶ V)
    (h : ∀ X, convenientStableEquivalence (u.app X)) {A B : Sq Spec₀} (f : A ⟶ B) :
    cofib.map (U.mapArrow.map f) ≫ (inducedIso u h B).hom =
      (inducedIso u h A).hom ≫ cofib.map (V.mapArrow.map f) := by
  let a := (Functor.mapArrowFunctor _ _).map u
  exact (cofib.map_comp _ _).symm.trans ((congrArg cofib.map (a.naturality f)).trans
    (cofib.map_comp _ _))

def forth (A : Sq Spec₀) := inducedIso forward (fun X => Quillen.unitStable _ (replaced X).1) A
def backIso (A : Sq Spec₀) := inducedIso projection.{0} (fun X => (replaced X).2) A

def fromDerived (A : Sq Spec₀) : cofib.obj (derive.mapArrow.obj A) ≅ cofib.obj A :=
  (forth A).symm ≪≫ backIso A

theorem fromDerived_nat {A B : Sq Spec₀} (f : A ⟶ B) :
    cofib.map (derive.mapArrow.map f) ≫ (fromDerived B).hom =
      (fromDerived A).hom ≫ cofib.map f := by
  apply (cancel_epi (forth A).hom).mp
  have h : cofib.map (replacement.mapArrow.map f) ≫ (forth B).hom =
      (forth A).hom ≫ cofib.map (derive.mapArrow.map f) :=
    induced_nat forward _ f
  change _ ≫ _ ≫ (forth B).inv ≫ (backIso B).hom =
    _ ≫ ((forth A).inv ≫ (backIso A).hom) ≫ _
  rw [← Category.assoc,← h,Category.assoc,Iso.hom_inv_id_assoc,Category.assoc,
    Iso.hom_inv_id_assoc]
  exact induced_nat projection _ f

theorem fromDerived_into (A : Sq Spec₀) :
    into (derive.mapArrow.obj A) ≫ (fromDerived A).hom =
      (roundTrip.app A.right).hom ≫ into A := by
  have h : into (replacement.mapArrow.obj A) ≫ (forth A).hom =
      L.map (forward.app A.right) ≫ into (derive.mapArrow.obj A) :=
    into_map (((Functor.mapArrowFunctor _ _).map forward).app A)
  have e : IsIso (L.map (forward.app A.right)) :=
    Sequential.stableEquivalences.Q_inverts _ (Quillen.unitStable _ (replaced _).1)
  apply (cancel_epi (L.map (forward.app A.right))).mp
  change _ ≫ _ ≫ (forth A).inv ≫ (backIso A).hom = _
  rw [← Category.assoc,← h,Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc]
  have k : L.map (forward.app A.right) ≫ (roundTrip.app A.right).hom =
      L.map (projection.app A.right) := by
    let a := localizedIso Sequential.stableEquivalences.{0}.Q Sequential.stableEquivalences.{0}
      forward (fun Y => Quillen.unitStable _ (replaced Y).1)
    let b := localizedIso Sequential.stableEquivalences.{0}.Q Sequential.stableEquivalences.{0}
      projection (fun Y => (replaced Y).2)
    change (a.app _).hom ≫ (a.app _).inv ≫ (b.app _).hom = _
    rw [Iso.hom_inv_id_assoc]
    rfl
  rw [k]
  exact into_map (((Functor.mapArrowFunctor _ _).map projection).app A)

variable (i : J₀)
abbrev legOf (A : Augmented) := CategoryTheory.Arrow.mk (restriction.map (A.cone.ι.app i))
abbrev legOfMap {A B : Augmented} (u : A.diagram ⟶ B.diagram) (v : A.cone.pt ⟶ B.cone.pt)
    (e : A.cone.ι.app i ≫ v = u.app i ≫ B.cone.ι.app i) : legOf i A ⟶ legOf i B :=
  CategoryTheory.Arrow.homMk' (restriction.map (u.app i)) (restriction.map v)
    (by rw [← restriction.map_comp,← restriction.map_comp,e])

def augSquare (A : Augmented) :
    CategoryTheory.Arrow.mk ((c A.diagram).ι.app i) ⟶ legOf i A :=
  CategoryTheory.Arrow.homMk' (restriction.map ((project A.diagram).app i))
    (restriction.map (augment A.cone))
    (by change _ = restriction.map (includeAt A.diagram i) ≫ _
        rw [← restriction.map_comp,← restriction.map_comp,include_augment])

def augIso (A : Augmented) : rel (c A.diagram) i ≅ cofib.obj (legOf i A) :=
  have := invert (augSquare i A) (project_weak A.diagram i)
    (@reflectsOrthWeak _ _ _ A.iso)
  asIso (cofib.map (augSquare i A))

variable {A B' : Augmented}
theorem aug_natural (u : A.diagram ⟶ B'.diagram) (v : A.cone.pt ⟶ B'.cone.pt)
    (e : ∀ j, A.cone.ι.app j ≫ v = u.app j ≫ B'.cone.ι.app j) :
    act i (W.Q.map u) ≫ (augIso i B').hom =
      (augIso i A).hom ≫ cofib.map (legOfMap i (A := A) (B := B') u v (e i)) := by
  have l : act i (W.Q.map u) = (cones i).map u := localized_map i u
  let f : CategoryTheory.Arrow.mk ((c A.diagram).ι.app i) ⟶
      CategoryTheory.Arrow.mk ((c B'.diagram).ι.app i) :=
    CategoryTheory.Arrow.homMk' _ _ (square u i).symm
  rw [l]
  change cofib.map f ≫ cofib.map (augSquare i B') = cofib.map (augSquare i A) ≫ _
  rw [← cofib.map_comp,← cofib.map_comp]
  apply congrArg cofib.map
  apply CategoryTheory.Arrow.hom_ext
  · change restriction.map ((replace.map u).app i) ≫ restriction.map ((project B'.diagram).app i) =
      restriction.map ((project A.diagram).app i) ≫ restriction.map (u.app i)
    rw [← restriction.map_comp,← restriction.map_comp]
    exact congrArg restriction.map (NatTrans.congr_app (project_natural u) i)
  · change restriction.map (total.map u) ≫ restriction.map (augment B'.cone) =
      restriction.map (augment A.cone) ≫ restriction.map v
    rw [← restriction.map_comp,← restriction.map_comp,augment_natural _ _ u v e]

def transport (f : W.Q.obj A.diagram ⟶ W.Q.obj B'.diagram) :
    cofib.obj (legOf i A) ⟶ cofib.obj (legOf i B') :=
  (augIso i A).inv ≫ act i f ≫ (augIso i B').hom

variable {A' B'' : Augmented}
theorem transport_natural
    (f : W.Q.obj A.diagram ⟶ W.Q.obj B'.diagram)
    (g : W.Q.obj A'.diagram ⟶ W.Q.obj B''.diagram)
    (u : A.diagram ⟶ A'.diagram) (v : B'.diagram ⟶ B''.diagram)
    (a : A.cone.pt ⟶ A'.cone.pt) (b : B'.cone.pt ⟶ B''.cone.pt)
    (ha : ∀ j, A.cone.ι.app j ≫ a = u.app j ≫ A'.cone.ι.app j)
    (hb : ∀ j, B'.cone.ι.app j ≫ b = v.app j ≫ B''.cone.ι.app j)
    (e : W.Q.map u ≫ g = f ≫ W.Q.map v) :
    cofib.map (legOfMap i (A := A) (B := A') u a (ha i)) ≫
        transport i (A := A') (B' := B'') g =
      transport i (A := A) (B' := B') f ≫
        cofib.map (legOfMap i (A := B') (B := B'') v b (hb i)) := by
  have k : act i (W.Q.map u) ≫ act i g = act i f ≫ act i (W.Q.map v) := by
    have eq := congrArg (localized i).map e
    rw [Functor.map_comp,Functor.map_comp] at eq
    exact eq
  apply (cancel_epi (augIso i A).hom).mp
  unfold transport
  rw [← Category.assoc,← aug_natural i (A := A) (B' := A') u a ha,Category.assoc,
    Iso.hom_inv_id_assoc,← Category.assoc,k,Category.assoc,
    aug_natural i (A := B') (B' := B'') v b hb,Category.assoc,Iso.hom_inv_id_assoc,
    Category.assoc]

def toTotal (A : Augmented) :=
  D.e.inverse.map (orthQ.map (augment A.cone)) ≫ D.loc.hom.app A.cone.pt

theorem toTotal_into (A : Augmented) :
    toTotal D A ≫ into (legOf i A) =
      (D.loc.hom.app (total.obj A.diagram) ≫ RelativeTower.inc (c A.diagram) i) ≫
        (augIso i A).hom := by
  have h : RelativeTower.inc (c A.diagram) i ≫ (augIso i A).hom =
      L.map (restriction.map (augment A.cone)) ≫ into (legOf i A) := into_map (augSquare i A)
  unfold toTotal
  rw [Category.assoc,Category.assoc,h,← Category.assoc,← Category.assoc]
  exact congrArg (· ≫ into (legOf i A)) (D.loc.hom.naturality (augment A.cone))

theorem transport_into (f : W.Q.obj A.diagram ⟶ W.Q.obj B'.diagram) :
    D.loc.hom.app A.cone.pt ≫ into (legOf i A) ≫ transport i (A := A) (B' := B') f =
      D.e.inverse.map (Augmented.descend (A := A) (B := B') f) ≫
        D.loc.hom.app B'.cone.pt ≫ into (legOf i B') := by
  have := A.iso
  apply (cancel_epi (D.e.inverse.map (orthQ.map (augment A.cone)))).mp
  rw [← Category.assoc,← Category.assoc,← Category.assoc _ (D.e.inverse.map (Augmented.descend _)),
    ← D.e.inverse.map_comp,Augmented.descend,IsIso.hom_inv_id_assoc,D.e.inverse.map_comp]
  change (toTotal D A ≫ _) ≫ _ = (_ ≫ _) ≫ _
  rw [toTotal_into,transport,Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc,← entry,
    Category.assoc,Category.assoc,Category.assoc]
  exact congrArg (D.e.inverse.map (realize.map f) ≫ ·) (by
    rw [← Category.assoc,← toTotal_into]; exact Category.assoc _ _ _)

include D in
theorem transport_exit (f g : W.Q.obj A.diagram ⟶ W.Q.obj B'.diagram)
    (e : (evaluate i).map f = (evaluate i).map g) :
    transport i (A := A) (B' := B') f ≫ exitMap (legOf i B') =
      transport i (A := A) (B' := B') g ≫ exitMap (legOf i B') := by
  have h : (augIso i B').hom ≫ exitMap (legOf i B') =
      bd (c B'.diagram) i ≫ (suspensionFunctor ⋙ L).map (augSquare i B').left :=
    map_exit (augSquare i B')
  simp only [transport,Category.assoc,h]
  rw [← Category.assoc (act i f),← Category.assoc (act i g),boundary_equal D i f g e]

section
variable {F M} (C : Construction F M)
variable (hi : Covered C.exhaustion (point B) i)
abbrev input (P : Base B) := UnitCocone.inputs C (point B) P
abbrev actOn {U V : Base B} (u : ThomFunctorSpec.Over U V) :=
  sourceMap C.day M C.exhaustion C.closed (.id (point B)) u

include hi in
theorem point_iso : IsIso ((left.includePoint C P).app i) := by
  let := C.day.tensor
  have := covered_iso M C.exhaustion hi
  change IsIso (derived.map (M.map (Filtration.inc C.exhaustion (point B) i)) ⊗ₘ
    𝟙 (derived.obj (M.obj (part C.exhaustion P i)).E))
  infer_instance

def nodeEnter : (unary P C).diagram.obj i ⟶ (input C P).diagram.obj i :=
  have := point_iso P i C hi
  (left.insertDiagram C P).app i ≫ inv ((left.includePoint C P).app i)

theorem enter_square :
    (unary P C).cone.ι.app i ≫ left.enter C P =
      nodeEnter P i C hi ≫ (input C P).cone.ι.app i := by
  have := point_iso P i C hi
  unfold input
  rw [nodeEnter,left.include_comm,Category.assoc,IsIso.inv_hom_id_assoc]
  exact left.enter_natural C (Filtration.inc C.exhaustion P i)

def enterArrow : legOf i (unary P C) ⟶ legOf i (input C P) :=
  CategoryTheory.Arrow.homMk' (restriction.map (nodeEnter P i C hi))
    (restriction.map (left.enter C P)) (by rw [← restriction.map_comp,← restriction.map_comp,enter_square])

variable {U V : Base B} (u : ThomFunctorSpec.Over U V)

theorem node_natural :
    (unaryMap C u).app i ≫ nodeEnter V i C hi = nodeEnter U i C hi ≫ (actOn C u).app i := by
  have := point_iso U i C hi
  have := point_iso V i C hi
  have h : (actOn C u).app i ≫ (left.includePoint C V).app i =
      (left.includePoint C U).app i ≫ (left.fullMap C u).app i :=
    NatTrans.congr_app (left.include_square C u) i
  apply (cancel_mono ((left.includePoint C V).app i)).mp
  rw [nodeEnter,nodeEnter,Category.assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id,
    Category.assoc,h,Category.assoc,IsIso.inv_hom_id_assoc]
  exact NatTrans.congr_app (left.insert_square C u) i

def fullAction : (input C U).cone.pt ⟶ (input C V).cone.pt :=
  let := C.day.tensor
  (resolved M C.day (point B)).C ◁ derived.map (M.map u)

theorem action_square (j : J₀) :
    (input C U).cone.ι.app j ≫ fullAction C u =
      (actOn C u).app j ≫ (input C V).cone.ι.app j := by
  let := C.day.tensor
  let E := C.exhaustion
  change (derived.map (M.map (Filtration.inc E (point B) j)) ⊗ₘ derived.map (M.map (Filtration.inc E U j))) ≫
    ((resolved M C.day (point B)).C ◁ derived.map (M.map u)) =
    (derived.map (M.map (Filtration.push E (.id (point B)) j)) ⊗ₘ derived.map (M.map (Filtration.push E u j))) ≫
      (derived.map (M.map (Filtration.inc E (point B) j)) ⊗ₘ derived.map (M.map (Filtration.inc E V j)))
  rw [point_push,← id_tensorHom,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
    mapSquare M (Filtration.inc E U j) u (Filtration.push E u j) (Filtration.inc E V j)
      (fun _ => rfl),Category.id_comp]
  erw [Category.comp_id]

theorem unary_square (j : J₀) :
    (unary U C).cone.ι.app j ≫ derived.map (M.map u) =
      (unaryMap C u).app j ≫ (unary V C).cone.ι.app j :=
  mapSquare M (Filtration.inc C.exhaustion U j) u (Filtration.push C.exhaustion u j)
    (Filtration.inc C.exhaustion V j) (fun _ => rfl)

abbrev unaryArrow := legOfMap i (A := unary U C) (B := unary V C)
  (unaryMap C u) (derived.map (M.map u)) (unary_square C u i)
abbrev inputArrow := legOfMap i (A := input C U) (B := input C V)
  (actOn C u) (fullAction C u) (action_square C u i)

theorem enter_natural :
    unaryArrow i C u ≫ enterArrow V i C hi = enterArrow U i C hi ≫ inputArrow i C u := by
  apply CategoryTheory.Arrow.hom_ext
  · change restriction.map ((unaryMap C u).app i) ≫ restriction.map (nodeEnter V i C hi) =
      restriction.map (nodeEnter U i C hi) ≫ restriction.map ((actOn C u).app i)
    rw [← restriction.map_comp,← restriction.map_comp,node_natural]
  · change restriction.map (derived.map (M.map u)) ≫ restriction.map (left.enter C V) =
      restriction.map (left.enter C U) ≫ restriction.map (fullAction C u)
    rw [← restriction.map_comp,← restriction.map_comp]
    exact congrArg restriction.map (left.enter_natural C u)
end

variable (hi : Covered (construction F M w).exhaustion (point B) i)

def paired (b : Bool) : cofib.obj (legOf i (unary P C₀)) ⟶ cofib.obj (legOf i (unary P C₀)) :=
  cofib.map (enterArrow P i C₀ hi) ≫
    transport i (A := input C₀ P) (B' := unary P C₀) (comparison M F w P b)

variable {U V : Base B} (u : ThomFunctorSpec.Over U V)
theorem paired_natural (b : Bool) :
    cofib.map (unaryArrow i C₀ u) ≫ paired M F w V i hi b =
      paired M F w U i hi b ≫ cofib.map (unaryArrow i C₀ u) := by
  have he : W.Q.map (actOn C₀ u) ≫ comparison M F w V b =
      comparison M F w U b ≫ W.Q.map (unaryMap C₀ u) := by
    cases b
    · exact left.canonical_natural C₀ w u
    · exact left.composite_natural w C₀ u
  unfold paired
  rw [← Category.assoc,← cofib.map_comp,enter_natural,cofib.map_comp,Category.assoc,Category.assoc]
  exact congrArg (cofib.map (enterArrow U i C₀ hi) ≫ ·)
    (transport_natural i (A := input C₀ U) (B' := unary U C₀)
      (A' := input C₀ V) (B'' := unary V C₀) _ _ _ _ _ _
      (action_square C₀ u) (unary_square C₀ u) he)

theorem paired_exit :
    paired M F w P i hi true ≫ exitMap (legOf i (unary P C₀)) =
    paired M F w P i hi false ≫ exitMap (legOf i (unary P C₀)) := by
  rw [paired,paired,Category.assoc,Category.assoc]
  exact congrArg (cofib.map (enterArrow P i C₀ hi) ≫ ·)
    (transport_exit (C₀).day i (A := input C₀ P) (B' := unary P C₀)
      (comparison M F w P true) (comparison M F w P false) (left.canonical_node C₀ w P i))

abbrev original (E : Exhaustion B) (P : Base B) :=
  CategoryTheory.Arrow.mk (M.map (Filtration.inc E P i))
abbrev cofiberIso :=
  fromDerived (original M i (C₀).exhaustion P)

def action (b : Bool) : cofib.obj (original M i (C₀).exhaustion P) ⟶
    cofib.obj (original M i (C₀).exhaustion P) :=
  (cofiberIso M F w P i).inv ≫ paired M F w P i hi b ≫ (cofiberIso M F w P i).hom

theorem paired_into (b : Bool) :
    let C := C₀
    C.day.loc.hom.app (unary P C).cone.pt ≫ into (legOf i (unary P C)) ≫ paired M F w P i hi b =
      C.day.e.inverse.map (orthQ.map (left.enter C P) ≫
        Augmented.descend (A := input C P) (B := unary P C) (comparison M F w P b)) ≫
        C.day.loc.hom.app (unary P C).cone.pt ≫ into (legOf i (unary P C)) := by
  let C := C₀
  have e : (C.day.loc.hom.app (unary P C).cone.pt) ≫
      L.map (enterArrow P i C hi).right =
      C.day.e.inverse.map (orthQ.map (left.enter C P)) ≫
        C.day.loc.hom.app (input C P).cone.pt :=
    (C.day.loc.hom.naturality (left.enter C P)).symm
  dsimp only
  rw [paired,← Category.assoc (into _),into_map,Category.assoc,← Category.assoc,e,
    Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg (_ ≫ ·) (transport_into C.day i (A := input C P) (B' := unary P C)
    (comparison M F w P b))

theorem unwrap_eq :
    let C := C₀
    (unwrap C.day (resolved M C.day P).iso).hom =
      C.day.loc.hom.app (unary P C).cone.pt ≫ (roundTrip.app (M.obj P).E).hom := by
  let D := (C₀).day
  let X := derived.obj (M.obj P).E
  let r := (roundTrip.app (M.obj P).E).hom
  let t := D.loc.hom.app X
  change D.e.inverse.map ((D.e.counitIso.inv.app (orthQ.obj X) ≫
    D.e.functor.map t) ≫ D.e.functor.map r) ≫ D.e.unitIso.inv.app _ = t ≫ r
  rw [Category.assoc,← D.e.functor.map_comp,Functor.map_comp,Category.assoc]
  erw [D.e.unitIso.inv.naturality (t ≫ r)]
  simp

theorem action_into (b : Bool) :
    into (original M i (C₀).exhaustion P) ≫ action M F w P i hi b =
      (leftMap F M w P b ≫ (leftTransport M F w P).hom) ≫ into (original M i (C₀).exhaustion P) := by
  let C := C₀
  let j := original M i C.exhaustion P
  let r := (resolved M C.day P).iso
  let z := (unwrap C.day r).hom
  have e : C.day.loc.hom.app (unary P C).cone.pt ≫
      into (legOf i (unary P C)) ≫ (cofiberIso M F w P i).hom = z ≫ into j := by
    rw [show z = _ from unwrap_eq M F w P,Category.assoc]
    exact congrArg (_ ≫ ·) (fromDerived_into j)
  apply (cancel_epi z).mp
  have h := unwrap_comm C.day r r (computes M F w P b)
  change _ ≫ _ = z ≫ _ at h
  rw [← Category.assoc,← e,action,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,
    ← Category.assoc _ (paired _ _ _ _ _ _ _),← Category.assoc,paired_into,
    Category.assoc,Category.assoc,e,← Category.assoc,h,Category.assoc]

abbrev squareOf (E : Exhaustion B) :
    original M i E U ⟶ original M i E V :=
  CategoryTheory.Arrow.homMk' (M.map (Filtration.push E u i)) (M.map u)
    (by rw [← M.compose,← M.compose]; rfl)

theorem action_natural (b : Bool) :
    cofib.map (squareOf M i u (C₀).exhaustion) ≫ action M F w V i hi b =
      action M F w U i hi b ≫ cofib.map (squareOf M i u (C₀).exhaustion) := by
  let f := squareOf M i u (C₀).exhaustion
  have e : cofib.map (unaryArrow i C₀ u) ≫ (cofiberIso M F w V i).hom =
      (cofiberIso M F w U i).hom ≫ cofib.map f := fromDerived_nat f
  apply (cancel_epi (cofiberIso M F w U i).hom).mp
  unfold action
  rw [← Category.assoc,← e,Category.assoc,Iso.hom_inv_id_assoc,
    ← Category.assoc,paired_natural,Category.assoc,e,Category.assoc,Iso.hom_inv_id_assoc,
    Category.assoc]

def relativeDefect := action M F w P i hi true - action M F w P i hi false

theorem relativeDefect_into :
    into (original M i (C₀).exhaustion P) ≫ relativeDefect M F w P i hi =
      defect M F w P ≫ into (original M i (C₀).exhaustion P) := by
  rw [relativeDefect,Preadditive.comp_sub,action_into,action_into,defect,
    Preadditive.sub_comp,Preadditive.sub_comp]

theorem relativeDefect_natural :
    cofib.map (squareOf M i u (C₀).exhaustion) ≫ relativeDefect M F w V i hi =
      relativeDefect M F w U i hi ≫ cofib.map (squareOf M i u (C₀).exhaustion) := by
  rw [relativeDefect,relativeDefect,Preadditive.comp_sub,Preadditive.sub_comp,
    action_natural,action_natural]

theorem relativeDefect_factor :
    ∃ x : cofib.obj (original M i (C₀).exhaustion P) ⟶ M.T P,
      x ≫ into (original M i (C₀).exhaustion P) = relativeDefect M F w P i hi := by
  let C := C₀
  let a := legOf i (unary P C)
  let d := paired M F w P i hi true - paired M F w P i hi false
  have h : d ≫ exitMap a = 0 := by
    unfold d a
    rw [Preadditive.sub_comp,paired_exit,sub_self]
  obtain ⟨t,ht⟩ := (((Triangles.exactness p a.hom).2.1 (cofib.obj a)).2 d).mp h
  change t ≫ into a = d at ht
  let e := cofiberIso M F w P i
  let j := original M i C.exhaustion P
  have k : into a ≫ e.hom = (roundTrip.app (M.obj P).E).hom ≫ into j :=
    fromDerived_into j
  refine ⟨e.inv ≫ t ≫ (roundTrip.app (M.obj P).E).hom,?_⟩
  rw [Category.assoc,Category.assoc,← k,← Category.assoc t,ht]
  unfold d relativeDefect action
  rw [Preadditive.sub_comp,Preadditive.comp_sub]


open CellularFiltration
universe v
variable {J : Type v} (G : J → Object B) (n : ℕ)
variable (h : patches B n ⊆ (construction F M w).exhaustion.sets i)

abbrev quotient (P : Base B) := cofib.obj (original M i (C₀).exhaustion P)
abbrev quotientMap := cofib.map (squareOf M i u (C₀).exhaustion)
abbrev projectTo (P : Base B) : M.T P ⟶ quotient M F w i P :=
  into (original M i (C₀).exhaustion P)

def projected (X : Object B) : (seq M X).obj n ⟶ quotient M F w i X.base :=
  Support.compare M (C₀).exhaustion i n h X ≫ relativeDefect M F w X.base i hi

theorem projected_inc (X : Object B) :
    RelativeTower.inc (layerCone M X.base) ⟨n⟩ ≫ projected M F w i hi n h X =
      defect M F w X.base ≫ projectTo M F w i X.base := by
  rw [projected,← Category.assoc,Support.compare_inc]
  exact relativeDefect_into M F w X.base i hi

theorem projected_natural {X Y : Object B} (v : Arrow X Y) :
    projected M F w i hi n h X ≫ quotientMap M F w i v.mor =
      coneMap M v n ≫ projected M F w i hi n h Y := by
  rw [projected,projected,Category.assoc,← Category.assoc (coneMap _ _ _),
    Support.compare_natural,Category.assoc]
  exact congrArg (_ ≫ ·) (relativeDefect_natural M F w i hi v.mor).symm

theorem projected_factor (X : Object B) :
    ∃ a : (seq M X).obj n ⟶ M.T X.base,
      a ≫ projectTo M F w i X.base = projected M F w i hi n h X := by
  obtain ⟨x,hx⟩ := relativeDefect_factor M F w X.base i hi
  refine ⟨Support.compare M (C₀).exhaustion i n h X ≫ x,?_⟩
  rw [Category.assoc,projected,← hx]

theorem projectTo_natural :
    M.arrow u ≫ projectTo M F w i V = projectTo M F w i U ≫ quotientMap M F w i u :=
  (into_map (squareOf M i u (C₀).exhaustion)).symm

def SupportedMap (E : Exhaustion B) (i : J₀) {Z : H} (P : Base B) (z : Z ⟶ M.T P) : Prop :=
  ∃ t : Z ⟶ M.T (part E P i), t ≫ M.arrow (Filtration.inc E P i) = z

theorem supported_iff {Z : H} (z : Z ⟶ M.T P) :
    SupportedMap M (C₀).exhaustion i P z ↔ z ≫ projectTo M F w i P = 0 :=
  (((Triangles.exactness p (M.map (Filtration.inc (C₀).exhaustion P i))).1 Z).2 z).symm

/-- The equations after projection can be solved simultaneously, with a
single bound on all the resulting errors in the full target spectra. -/
theorem controlled :
    ∃ x : Values M G n,
      (∀ a, x a ≫ projectTo M F w i (G a).base = projected M F w i hi n h (G a)) ∧
      (∀ a, SupportedMap M (C₀).exhaustion i (G a).base
        (defect M F w (G a).base - (show M.T (G a).base ⟶ M.T (G a).base from RelativeTower.inc (layerCone M (G a).base) ⟨n⟩ ≫ x a))) ∧
      (∀ a b (v : Arrow (G a) (G b)), SupportedMap M (C₀).exhaustion i (G b).base
        (gap M G x v)) := by
  choose x hx using fun a => projected_factor M F w i hi n h (G a)
  refine ⟨x,hx,?_,?_⟩
  · intro a
    rw [supported_iff,Preadditive.sub_comp,Category.assoc,hx,projected_inc,sub_self]
  · intro a b v
    rw [supported_iff,gap,Preadditive.sub_comp,Category.assoc,projectTo_natural,
      ← Category.assoc,hx,Category.assoc (coneMap M v n),hx,projected_natural,sub_self]

theorem uniform_target (K : Set B.Space) (hk : IsCompact K) :
    let E := (C₀).exhaustion
    ∃ j : J₀, K ⊆ E.sets j ∧ ∃ x : Values M G n,
      (∀ a, SupportedMap M E j (G a).base
        (defect M F w (G a).base - (show M.T (G a).base ⟶ M.T (G a).base from RelativeTower.inc (layerCone M (G a).base) ⟨n⟩ ≫ x a))) ∧
      (∀ a b (v : Arrow (G a) (G b)), SupportedMap M E j (G b).base (gap M G x v)) := by
  let E := (C₀).exhaustion
  obtain ⟨j,hj⟩ := E.captures _ (hk.union ((compact_patches B n).union (isCompact_singleton (x := B.pt))))
  have h1 : Covered E (point B) j := fun _ => hj (.inr (.inr (Set.mem_singleton _)))
  have h2 : patches B n ⊆ E.sets j := fun _ e => hj (.inr (.inl e))
  obtain ⟨x,_,hx⟩ := controlled M F w j h1 G n h2
  exact ⟨j,fun _ e => hj (.inl e),x,hx⟩


/-- Choose lifts of the relative action before restricting the source.
The same compact part bounds the target of every discrepancy, and each
discrepancy factors first through the complementing cofiber at the source. -/
theorem two_sided :
    let E := (C₀).exhaustion
    ∃ x : Values M G n,
      (∀ a, x a ≫ projectTo M F w i (G a).base = projected M F w i hi n h (G a)) ∧
      (∀ a, ∃ d : quotient M F w i (G a).base ⟶ M.T (G a).base,
        x a = Support.compare M E i n h (G a) ≫ d ∧
        SupportedMap M E i (G a).base
          (defect M F w (G a).base - projectTo M F w i (G a).base ≫ d)) ∧
      ∀ a b (v : Arrow (G a) (G b)),
        ∃ t : quotient M F w i (G a).base ⟶ M.T (part E (G b).base i),
        gap M G x v = Support.compare M E i n h (G a) ≫ t ≫
          M.arrow (Filtration.inc E (G b).base i) := by
  let E := (C₀).exhaustion
  choose d hd using fun a => relativeDefect_factor M F w (G a).base i hi
  change ∀ a, d a ≫ projectTo M F w i (G a).base = _ at hd
  let x : Values M G n := fun a => Support.compare M E i n h (G a) ≫ d a
  refine ⟨x,?_,?_,?_⟩
  · intro a
    unfold x
    rw [Category.assoc,hd]
    rfl
  · intro a
    refine ⟨d a,rfl,?_⟩
    rw [supported_iff,Preadditive.sub_comp,Category.assoc,hd]
    exact sub_eq_zero.mpr (relativeDefect_into M F w (G a).base i hi).symm
  intro a b v
  let k : quotient M F w i (G a).base ⟶ M.T (G b).base :=
    d a ≫ M.arrow v.mor - quotientMap M F w i v.mor ≫ d b
  have hk : SupportedMap M E i (G b).base k := by
    unfold k
    rw [supported_iff,Preadditive.sub_comp,Category.assoc,projectTo_natural,← Category.assoc,
      hd,Category.assoc (quotientMap _ _ _ _ _),hd]
    exact sub_eq_zero.mpr (relativeDefect_natural M F w i hi v.mor).symm
  obtain ⟨t,ht⟩ := hk
  refine ⟨t,?_⟩
  rw [ht]
  unfold gap x k
  rw [Preadditive.comp_sub,Category.assoc,← Category.assoc (coneMap _ _ _),
    Support.compare_natural,Category.assoc]
  rfl


namespace Legs

def legs (i : J₀) : Reedy.Diagram ⥤ Sq Spec₀ where
  obj X := CategoryTheory.Arrow.mk ((c X).ι.app i)
  map f := CategoryTheory.Arrow.homMk' ((node i).map f) (out.map f) (square f i).symm
  map_id X := by
    apply CategoryTheory.Arrow.hom_ext
    · exact (node i).map_id X
    · exact out.map_id X
  map_comp f g := by
    apply CategoryTheory.Arrow.hom_ext
    · exact (node i).map_comp f g
    · exact out.map_comp f g

theorem inverts (i : J₀) : W.IsInvertedBy (legs i ⋙ Joint.Q) := by
  intro X Y f hf
  exact Joint.pointwise.Q_inverts ((legs i).map f)
    ⟨@reflectsOrthWeak _ _ _ (node_iso i f hf),
      @reflectsOrthWeak _ _ _ (total_inverts f hf)⟩

def locLeg (i : J₀) := lift _ (inverts i)

theorem locLeg_map (i : J₀) (f : X ⟶ Y) :
    (locLeg i).map (W.Q.map f) = Joint.Q.map ((legs i).map f) := by
  have e := Functor.congr_hom (fac _ (inverts i)) f
  exact e.trans (by rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]; rfl)

def src (D : DayModel) (i : J₀) :
    W.Q ⋙ locLeg i ⋙ Joint.Left ⟶ W.Q ⋙ evaluate i ⋙ D.e.inverse where
  app X := (sourceIso D X i).hom
  naturality X Y f := by
    change Joint.Left.map ((locLeg i).map (W.Q.map f)) ≫ _ =
      _ ≫ D.e.inverse.map ((evaluate i).map (W.Q.map f))
    rw [locLeg_map,Joint.Left_map,evaluate_map]
    exact sourceIso_nat D i f

def dst (D : DayModel) (i : J₀) :
    W.Q ⋙ realize ⋙ D.e.inverse ⟶ W.Q ⋙ locLeg i ⋙ Joint.Right where
  app X := D.loc.hom.app (total.obj X)
  naturality X Y f := by
    change D.e.inverse.map (realize.map (W.Q.map f)) ≫ _ =
      _ ≫ Joint.Right.map ((locLeg i).map (W.Q.map f))
    rw [locLeg_map,Joint.Right_map,realize_map]
    exact D.loc.hom.naturality (total.map f)

def cof (i : J₀) : W.Q ⋙ locLeg i ⋙ Joint.Cone ⟶ W.Q ⋙ localized i where
  app X := 𝟙 (rel (c X) i)
  naturality X Y f := by
    change Joint.Cone.map ((locLeg i).map (W.Q.map f)) ≫ 𝟙 _ =
      𝟙 _ ≫ (localized i).map (W.Q.map f)
    rw [locLeg_map,Joint.Cone_map,localized_map,Category.comp_id,Category.id_comp]
    rfl

theorem diagram_lift (D : DayModel) (i : J₀) (f g : W.Q.obj X ⟶ W.Q.obj Y)
    (e : (evaluate i).map f = (evaluate i).map g) :
    ∃ t : rel (c X) i ⟶ D.e.inverse.obj (orthQ.obj (total.obj Y)),
      (D.loc.hom.app (total.obj X) ≫ RelativeTower.inc (c X) i) ≫ t =
        D.e.inverse.map (realize.map f) - D.e.inverse.map (realize.map g) ∧
      t ≫ D.loc.hom.app (total.obj Y) ≫ RelativeTower.inc (c Y) i =
        act i f - act i g := by
  have hs (u : W.Q.obj X ⟶ W.Q.obj Y) :
      Joint.Left.map ((locLeg i).map u) ≫ (sourceIso D Y i).hom =
        (sourceIso D X i).hom ≫ D.e.inverse.map ((evaluate i).map u) :=
    natural (src D i) u
  have he : Joint.Left.map ((locLeg i).map f) = Joint.Left.map ((locLeg i).map g) := by
    rw [← cancel_mono (sourceIso D Y i).hom,hs,hs,e]
  obtain ⟨t,ht,kt⟩ := Joint.localized_lift (A := (legs i).obj X) (T := (legs i).obj Y)
    ((locLeg i).map f) ((locLeg i).map g) he
  have hr (u : W.Q.obj X ⟶ W.Q.obj Y) :
      D.e.inverse.map (realize.map u) ≫ D.loc.hom.app (total.obj Y) =
        D.loc.hom.app (total.obj X) ≫ Joint.Right.map ((locLeg i).map u) :=
    natural (dst D i) u
  have hc (u : W.Q.obj X ⟶ W.Q.obj Y) : Joint.Cone.map ((locLeg i).map u) = act i u := by
    have k : Joint.Cone.map ((locLeg i).map u) ≫ 𝟙 _ = 𝟙 _ ≫ act i u := natural (cof i) u
    rwa [Category.comp_id,Category.id_comp] at k
  refine ⟨t ≫ D.loc.inv.app (total.obj Y),?_,?_⟩
  · apply (cancel_mono (D.loc.hom.app (total.obj Y))).mp
    simp only [Category.assoc,Iso.inv_hom_id_app,Preadditive.sub_comp,hr]
    erw [Category.comp_id]
    rw [← Preadditive.comp_sub]
    exact congrArg (_ ≫ ·) ht
  · rw [Category.assoc,Iso.inv_hom_id_app_assoc,← hc,← hc]
    exact kt

end Legs

theorem augmented_lift (D : DayModel) (i : J₀)
    (f g : W.Q.obj A.diagram ⟶ W.Q.obj B'.diagram)
    (e : (evaluate i).map f = (evaluate i).map g) :
    ∃ t : cofib.obj (legOf i A) ⟶ D.e.inverse.obj (orthQ.obj B'.cone.pt),
      (D.loc.hom.app A.cone.pt ≫ into (legOf i A)) ≫ t =
        D.e.inverse.map (Augmented.descend (A := A) (B := B') f) -
        D.e.inverse.map (Augmented.descend (A := A) (B := B') g) ∧
      t ≫ D.loc.hom.app B'.cone.pt ≫ into (legOf i B') =
        transport i (A := A) (B' := B') f - transport i (A := A) (B' := B') g := by
  obtain ⟨t,ht,kt⟩ := Legs.diagram_lift D i f g e
  have := A.iso
  refine ⟨(augIso i A).inv ≫ t ≫ D.e.inverse.map (orthQ.map (augment B'.cone)),?_,?_⟩
  · apply (cancel_epi (D.e.inverse.map (orthQ.map (augment A.cone)))).mp
    rw [← Category.assoc,← Category.assoc (D.e.inverse.map _) (D.loc.hom.app _)]
    change (toTotal D A ≫ _) ≫ _ = _
    rw [toTotal_into,Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc,ht,
      Preadditive.sub_comp,Preadditive.comp_sub]
    simp only [← Functor.map_comp,Augmented.descend,IsIso.hom_inv_id_assoc]
  · rw [Category.assoc,Category.assoc,← Category.assoc (D.e.inverse.map _)]
    change _ ≫ t ≫ toTotal D B' ≫ _ = _
    rw [toTotal_into,← Category.assoc t,kt,Preadditive.sub_comp,Preadditive.comp_sub]
    rfl

/-- Both equations come from the same lift of the two localized arrows. -/
theorem paired_lift :
    let C := C₀
    let z := (unwrap C.day (resolved M C.day P).iso).hom
    let j := legOf i (unary P C)
    ∃ t : cofib.obj j ⟶ M.T P,
      (C.day.loc.hom.app (unary P C).cone.pt ≫ into j) ≫ t = z ≫ defect M F w P ∧
      t ≫ into (original M i C.exhaustion P) =
        (paired M F w P i hi true - paired M F w P i hi false) ≫ (cofiberIso M F w P i).hom := by
  let C := C₀
  let r := (resolved M C.day P).iso
  let z := (unwrap C.day r).hom
  let a := enterArrow P i C hi
  let j := original M i C.exhaustion P
  obtain ⟨t,ht,kt⟩ := augmented_lift C.day i (A := input C P) (B' := unary P C)
    (comparison M F w P true) (comparison M F w P false) (left.canonical_node C w P i)
  have en : (C.day.loc.hom.app (unary P C).cone.pt ≫ into (legOf i (unary P C))) ≫
      cofib.map a = C.day.e.inverse.map (orthQ.map (left.enter C P)) ≫
        (C.day.loc.hom.app (input C P).cone.pt ≫ into (legOf i (input C P))) := by
    rw [Category.assoc,into_map,← Category.assoc,← Category.assoc]
    exact congrArg (· ≫ into (legOf i (input C P))) (C.day.loc.hom.naturality (left.enter C P)).symm
  have comp (b : Bool) :
      (C.day.e.inverse.map (orthQ.map (left.enter C P)) ≫
        C.day.e.inverse.map (Augmented.descend (A := input C P) (B := unary P C)
          (comparison M F w P b))) ≫ z =
        z ≫ leftMap F M w P b ≫ (leftTransport M F w P).hom := by
    rw [← Functor.map_comp]
    exact unwrap_comm C.day r r (computes M F w P b)
  have ex : z ≫ into j =
      (C.day.loc.hom.app (unary P C).cone.pt ≫ into (legOf i (unary P C))) ≫
        (cofiberIso M F w P i).hom := by
    rw [show z = _ from unwrap_eq M F w P,Category.assoc,Category.assoc]
    exact congrArg (_ ≫ ·) (fromDerived_into j).symm
  refine ⟨cofib.map a ≫ t ≫ z,?_,?_⟩
  · rw [← Category.assoc,en,Category.assoc,← Category.assoc _ t,ht,
      Preadditive.sub_comp,Preadditive.comp_sub,← Category.assoc,← Category.assoc _ _ z,
      comp,comp,defect,Preadditive.sub_comp,Preadditive.comp_sub]
  · change (_ ≫ t ≫ z) ≫ into j = _
    rw [Category.assoc,Category.assoc,ex,← Category.assoc t,kt,
      ← Category.assoc,Preadditive.comp_sub]
    rfl

theorem exact_lift :
    ∃ d : quotient M F w i P ⟶ M.T P,
      projectTo M F w i P ≫ d = defect M F w P ∧
      d ≫ projectTo M F w i P = relativeDefect M F w P i hi := by
  obtain ⟨t,ht,kt⟩ := paired_lift M F w P i hi
  let C := C₀
  let z := (unwrap C.day (resolved M C.day P).iso).hom
  let j := original M i C.exhaustion P
  have ex : z ≫ projectTo M F w i P =
      (C.day.loc.hom.app (unary P C).cone.pt ≫ into (legOf i (unary P C))) ≫
        (cofiberIso M F w P i).hom := by
    rw [show z = _ from unwrap_eq M F w P,Category.assoc,Category.assoc]
    exact congrArg (_ ≫ ·) (fromDerived_into j).symm
  refine ⟨(cofiberIso M F w P i).inv ≫ t,?_,?_⟩
  · apply (cancel_epi z).mp
    rw [← Category.assoc,ex,Category.assoc,Iso.hom_inv_id_assoc]
    exact ht
  · unfold projectTo
    rw [Category.assoc,kt,Preadditive.sub_comp,Preadditive.comp_sub]
    rfl
end Transfer
end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DiagramComparison

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec DiagramComparison.Transfer Filtration UnitDescent FilteredTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem joint_lifts (B : BU) (F : BottSystem B) (M : Realization B)
    (w : M.Invariance) [Preadditive H] : Nonempty (JointFamily M F w) := by
  let E := (construction F M w).exhaustion
  have exists_lift (i : Filtration.Index) (hi : Reedy.Covered E (point B) i) (P : Base B) :=
    exact_lift M F w P i hi
  choose d hd kd using exists_lift
  refine ⟨⟨d,hd,?_⟩⟩
  intro i hi P Q u
  change d i hi P ≫ projectTo M F w i P ≫ quotientMap M F w i u =
    quotientMap M F w i u ≫ d i hi Q ≫ projectTo M F w i Q
  rw [← Category.assoc,kd,kd]
  exact (relativeDefect_natural M F w i hi u).symm

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
