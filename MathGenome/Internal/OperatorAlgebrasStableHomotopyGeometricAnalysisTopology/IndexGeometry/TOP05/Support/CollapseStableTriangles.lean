import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CollapseStableTriangles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result2_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CollapseDomination
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.TwistedTriangle
noncomputable section
open CategoryTheory HomotopicalAlgebra MonoidalCategory MonoidalClosed
open JointGeometry.Spectra.Specs
open scoped OnePoint
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapClassData
open SmoothManifolds.EuclideanTubularData SmoothManifolds.EmbeddedData
namespace IndexGeometry.TOP05.CollapseStableTriangles
open OrthogonalComparison ConvolutionSpec OrthogonalSpec LevelSpec DualTestSpec DiagonalSpec
open AtiyahSpec
open CategoryTheory.Limits Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

section Compare
open CofibrantObject.HoCat
variable {C H : Type*} [Category C] [ModelCategory C] [MonoidalCategory C]
  [(cofibrantObjects C).IsMonoidal] [Category H] [MonoidalCategory H]
  (Q : C ⥤ H) [(CofibrantObject.ι ⋙ Q).Monoidal]
  [Q.IsLocalization (weakEquivalences C)]

abbrev res (X : C) := CofibrantObject.mk (resolutionObj X)

lemma pinv (X : C) : IsIso (Q.map (pResolutionObj X)) :=
  Localization.inverts Q _ _ (mem_weakEquivalences _)

attribute [local instance] pinv

/-- The tensorator on cofibrant resolutions followed by the strict tensor of the resolution maps. -/
def tensorComparison (X Y : C) : Q.obj X ⊗ Q.obj Y ⟶ Q.obj (X ⊗ Y) :=
  inv (Q.map (pResolutionObj X) ⊗ₘ Q.map (pResolutionObj Y)) ≫
    μ (CofibrantObject.ι ⋙ Q) (res X) (res Y) ≫
      Q.map (pResolutionObj X ⊗ₘ pResolutionObj Y)

/-- Lifting against both trivial fibrations gives the comparison formula on arbitrary cofibrant inputs. -/
lemma fromCof {X Y : C} (A B : CofibrantObject C) (f : A.obj ⟶ X) (g : B.obj ⟶ Y) :
    (Q.map f ⊗ₘ Q.map g) ≫ tensorComparison Q X Y =
      μ (CofibrantObject.ι ⋙ Q) A B ≫ Q.map (f ⊗ₘ g) := by
  have sa : CommSq (initial.to _) (initial.to A.obj) (pResolutionObj X) f := ⟨by simp⟩
  have sb : CommSq (initial.to _) (initial.to B.obj) (pResolutionObj Y) g := ⟨by simp⟩
  have h := μ_natural (CofibrantObject.ι ⋙ Q)
    (show A ⟶ res X from CofibrantObject.homMk sa.lift)
    (show B ⟶ res Y from CofibrantObject.homMk sb.lift)
  change (Q.map sa.lift ⊗ₘ Q.map sb.lift) ≫ _ = _ ≫ Q.map (sa.lift ⊗ₘ sb.lift) at h
  unfold tensorComparison
  rw [← sa.fac_right, ← sb.fac_right, Q.map_comp,Q.map_comp,← tensorHom_comp_tensorHom,
    Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc,h,Category.assoc,
    ← Q.map_comp,tensorHom_comp_tensorHom]

@[reassoc]
lemma compareNat {X Y Z W : C} (f : X ⟶ Z) (g : Y ⟶ W) :
    (Q.map f ⊗ₘ Q.map g) ≫ tensorComparison Q Z W =
      tensorComparison Q X Y ≫ Q.map (f ⊗ₘ g) := by
  apply (cancel_epi (Q.map (pResolutionObj X) ⊗ₘ Q.map (pResolutionObj Y))).mp
  rw [← Category.assoc, tensorHom_comp_tensorHom, ← Q.map_comp, ← Q.map_comp,
    fromCof Q (res X) (res Y), ← Category.assoc, fromCof Q (res X) (res Y),
    Category.assoc, ← Q.map_comp, tensorHom_comp_tensorHom]

lemma compareCof (A B : CofibrantObject C) :
    tensorComparison Q A.obj B.obj = μ (CofibrantObject.ι ⋙ Q) A B := by
  simpa using fromCof Q A B (𝟙 _) (𝟙 _)

/-- Domination by a cofibrant object suffices if the composite stays invertible after strict whiskering and localization. -/
def Good (X : C) : Prop :=
  ∃ (A : CofibrantObject C) (i : X ⟶ A.obj) (r : A.obj ⟶ X),
    IsIso (Q.map (i ≫ r)) ∧
    (∀ Y, IsIso (Q.map ((i ≫ r) ▷ Y))) ∧ (∀ Y, IsIso (Q.map (Y ◁ (i ≫ r))))

/-- Insert the inverse tensorator between the two domination maps. Both composites are invertible by naturality. -/
lemma compareIso {X Y : C} (hx : Good Q X) (hy : Good Q Y) :
    IsIso (tensorComparison Q X Y) := by
  obtain ⟨A,i,r,hi,hr,_⟩ := hx
  obtain ⟨B,j,s,hj,_,hs⟩ := hy
  let u := Q.map (i ⊗ₘ j) ≫ inv (μ (CofibrantObject.ι ⋙ Q) A B) ≫ (Q.map r ⊗ₘ Q.map s)
  have l : IsIso (tensorComparison Q X Y ≫ u) := by
    unfold u
    rw [← Category.assoc, ← compareNat, compareCof, Category.assoc,
      IsIso.hom_inv_id_assoc, tensorHom_comp_tensorHom, ← Q.map_comp, ← Q.map_comp]
    infer_instance
  have h : IsIso (u ≫ tensorComparison Q X Y) := by
    unfold u
    rw [Category.assoc,Category.assoc,fromCof Q A B,IsIso.inv_hom_id_assoc,
      ← Q.map_comp,tensorHom_comp_tensorHom,MonoidalCategory.tensorHom_def,Q.map_comp]
    infer_instance
  exact ⟨⟨u ≫ inv (tensorComparison Q X Y ≫ u), by rw [← Category.assoc,IsIso.hom_inv_id],
    by
      apply (cancel_epi (u ≫ tensorComparison Q X Y)).mp
      rw [Category.assoc u, ← Category.assoc _ _ (tensorComparison Q X Y),
        ← Category.assoc (tensorComparison Q X Y) u, IsIso.hom_inv_id, Category.id_comp, Category.comp_id]⟩⟩

@[reassoc] lemma compareAssoc (X Y Z : C) :
    tensorComparison Q X Y ▷ Q.obj Z ≫ tensorComparison Q (X ⊗ Y) Z ≫ Q.map (α_ X Y Z).hom =
    (α_ _ _ _).hom ≫ Q.obj X ◁ tensorComparison Q Y Z ≫ tensorComparison Q X (Y ⊗ Z) := by
  let f := pResolutionObj X
  let g := pResolutionObj Y
  let h := pResolutionObj Z
  apply (cancel_epi ((Q.map f ⊗ₘ Q.map g) ⊗ₘ Q.map h)).mp
  rw [associator_naturality_assoc, ← tensorHom_id, ← id_tensorHom,
    ← Category.assoc,tensorHom_comp_tensorHom,Category.comp_id,compareNat,
    ← Category.assoc (Q.map f ⊗ₘ _), tensorHom_comp_tensorHom,Category.comp_id,compareNat]
  rw [← whiskerRight_comp_tensorHom, ← whiskerLeft_comp_tensorHom, Category.assoc, Category.assoc (_ ◁ _),
    compareNat_assoc, compareNat, ← Q.map_comp, associator_naturality,
    Q.map_comp]
  have e := Functor.LaxMonoidal.associativity (CofibrantObject.ι ⋙ Q) (res X) (res Y) (res Z)
  erw [compareCof Q (res X) (res Y),compareCof Q (res Y) (res Z),
    compareCof Q (res X ⊗ res Y) (res Z),compareCof Q (res X) (res Y ⊗ res Z)]
  simpa only [Category.assoc] using! congrArg (fun k => k ≫ Q.map (f ⊗ₘ (g ⊗ₘ h))) e

@[reassoc] lemma leftNat (X : C) {Y Z : C} (f : Y ⟶ Z) :
    Q.obj X ◁ Q.map f ≫ tensorComparison Q X Z =
      tensorComparison Q X Y ≫ Q.map (X ◁ f) := by
  simpa using compareNat Q (𝟙 X) f

@[reassoc] lemma rightNat {Y Z : C} (f : Y ⟶ Z) (X : C) :
    Q.map f ▷ Q.obj X ≫ tensorComparison Q Z X =
      tensorComparison Q Y X ≫ Q.map (f ▷ X) := by
  simpa using compareNat Q f (𝟙 X)

@[reassoc] lemma compareInv (X Y Z : C) :
    (α_ _ _ _).inv ≫ tensorComparison Q X Y ▷ Q.obj Z ≫ tensorComparison Q (X ⊗ Y) Z =
    Q.obj X ◁ tensorComparison Q Y Z ≫ tensorComparison Q X (Y ⊗ Z) ≫ Q.map (α_ X Y Z).inv := by
  rw [Iso.inv_comp_eq,← compareAssoc_assoc,
    ← Q.map_comp,Iso.hom_inv_id,Q.map_id,Category.comp_id]

/-- Transfer the two composites by the comparison. Only the comparisons on pairs of the original objects need to be invertible. -/
lemma transport {X T R : C} (hx : Good Q X) (ht : Good Q T) (hr : Good Q R)
    (e : X ⊗ T ⟶ R) (c : R ⟶ T ⊗ X)
    (a : IsIso (Q.map (X ◁ c ≫ (α_ _ _ _).inv ≫ e ▷ X)))
    (b : IsIso (Q.map (c ▷ T ≫ (α_ _ _ _).hom ≫ T ◁ e))) :
    ∃ k : Q.obj R ⟶ Q.obj T ⊗ Q.obj X,
      IsIso (Q.obj X ◁ k ≫ (α_ _ _ _).inv ≫ (tensorComparison Q X T ≫ Q.map e) ▷ Q.obj X) ∧
      IsIso (k ▷ Q.obj T ≫ (α_ _ _ _).hom ≫ Q.obj T ◁ (tensorComparison Q X T ≫ Q.map e)) := by
  have := compareIso Q ht hx
  have := compareIso Q hx hr
  have := compareIso Q hr hx
  have := compareIso Q ht hr
  have := compareIso Q hr ht
  let k := Q.map c ≫ inv (tensorComparison Q T X)
  have hk : k ≫ tensorComparison Q T X = Q.map c := by unfold k; simp
  refine ⟨k,?_,?_⟩
  · apply (isIso_comp_right_iff _ (tensorComparison Q R X)).mp
    rw [Category.assoc,Category.assoc,comp_whiskerRight,Category.assoc,rightNat,
      compareInv_assoc,← Category.assoc,← whiskerLeft_comp,hk,leftNat_assoc,
      ← Q.map_comp,← Q.map_comp]
    infer_instance
  · apply (isIso_comp_right_iff _ (tensorComparison Q T R)).mp
    rw [Category.assoc,Category.assoc,whiskerLeft_comp,Category.assoc,leftNat,
      ← compareAssoc_assoc,← Category.assoc,← comp_whiskerRight,hk,rightNat_assoc,
      ← Q.map_comp,← Q.map_comp]
    infer_instance
end Compare

open scoped unitInterval
open Enriched SpaceBridge
abbrev atLevel {A B : Sp.{0}} (f : A ⟶ B) (n : ℕ) :=
  (show Map A B from f).level n

lemma atComp {A B C : Sp.{0}} (f : A ⟶ B) (g : B ⟶ C) (n : ℕ) (x : A.val.level n) :
    atLevel (f ≫ g) n x = atLevel g n (atLevel f n x) := rfl

lemma atInverse {A B : Sp.{0}} (e : A ≅ B) {x : A.val.level 0} {y : B.val.level 0}
    (h : atLevel e.hom 0 x = y) : atLevel e.inv 0 y = x := by
  rw [← h,← atComp,e.hom_inv_id]; rfl

def pointIso {K L : Spaces.Objects.{0}} (e : K.val ≃ₜ L.val)
    (h : e K.val.point = L.val.point) : K ≅ L where
  hom := (⟨⟨e,e.continuous⟩,h⟩ : BasedMap K.val L.val)
  inv := (⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr h.symm⟩ : BasedMap L.val K.val)
  hom_inv_id := BasedMap.ext fun x => e.symm_apply_apply x
  inv_hom_id := BasedMap.ext fun x => e.apply_symm_apply x

lemma susp (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] :
    AtiyahSpec.Suspension X := by
  have cg : IsCGWH (based (OnePoint X) ∞) :=
    ⟨inferInstanceAs (UCompactlyGeneratedSpace.{0} (OnePoint X)),
      weakHausdorff_of_t2 (A := OnePoint X)⟩
  exact ⟨cg,freeSpec ⟨_,cg⟩ 0⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [LocallyCompactSpace X] [LocallyCompactSpace Y] [T2Space X] [T2Space Y]

abbrev S (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] :=
  (susp X).sp

def smap (f : OnePoint X → OnePoint Y) (hf : Continuous f) (hb : f ∞ = ∞) :
    S X ⟶ S Y :=
  (freeFunctor 0).map (show (susp X).space ⟶ (susp Y).space from
    (⟨⟨f,hf⟩,hb⟩ : BasedMap (susp X).space.val (susp Y).space.val))

lemma smapGen (f : OnePoint X → OnePoint Y) (hf : Continuous f) (hb : f ∞ = ∞) (x) :
    atLevel (smap f hf hb) 0 ((susp X).gen x) = (susp Y).gen (f x) := rfl

lemma extGen {A : Sp.{0}} {f g : S X ⟶ A}
    (h : ∀ x, atLevel f 0 ((susp X).gen x) = atLevel g 0 ((susp X).gen x)) : f = g :=
  (freeEquiv (K := (susp X).space) (a := 0) (X := A)).injective (BasedMap.ext h)

open private total0 from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched
lemma zeroUnit {j : J 0 0} {x y : V 0} (h : realizes j x y) : j = unit 0 := by
  obtain ⟨p,rfl,hp,_⟩ := h
  exact congrArg OnePoint.some (total0 hp)

section Strict
variable [MonoidalCategory Sp.{0}] (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))

abbrev p {A B : Sp.{0}} (x : A.val.level 0) (y : B.val.level 0) :=
  (d A B).p 0 0 x y

def Products : Prop :=
  ∀ (V W : Type) [TopologicalSpace V] [TopologicalSpace W]
    [LocallyCompactSpace V] [LocallyCompactSpace W] [T2Space V] [T2Space W],
    ∃ e : S V ⊗ S W ≅ S (V × W), ∀ (x : OnePoint V) (y : OnePoint W),
      atLevel e.hom 0 (p d (A := S V) (B := S W) ((susp V).gen x) ((susp W).gen y)) =
        (susp (V × W)).gen (DiagonalSpec.pair (x,y))

lemma productsOf (he : ∀ (V W : Type) [TopologicalSpace V] [TopologicalSpace W]
    [LocallyCompactSpace V] [LocallyCompactSpace W] [T2Space V] [T2Space W],
    ∃ e : smash (based (OnePoint V) ∞) (based (OnePoint W) ∞) ≃ₜ OnePoint (V × W),
      ∀ z : OnePoint V × OnePoint W, e (Quot.mk _ z) = DiagonalSpec.pair z) : Products d := by
  intro V W _ _ _ _ _ _
  obtain ⟨e,eq⟩ := he V W
  let K := (susp V).space
  let L := (susp W).space
  let i := pointIso (K := Convolution.spaceSmash K L) (L := (susp (V × W)).space)
    e (eq (∞,∞))
  let a := Convolution.freeIso (a := 0) (b := 0) (K := K) (N := L) (d (S V) (S W))
  refine ⟨a ≪≫ (freeFunctor 0).mapIso i,?_⟩
  intro x y
  let z := smashPoint K.val L.val x y
  have hh : atLevel a.inv 0 (EnrichedSpec.gen 0 (Convolution.spaceSmash K L) z) =
      p d (A := S V) (B := S W) ((susp V).gen x) ((susp W).gen y) :=
    (S V ⊗ S W).property.identity 0 _
  rw [← hh, Iso.trans_hom,atComp,← atComp a.inv a.hom,a.inv_hom_id]
  change (susp (V × W)).gen (e (Quot.mk _ (x,y))) = _
  rw [eq]

structure Laws : Prop where
  maps : ∀ {A B C D : Sp.{0}} (f : A ⟶ C) (g : B ⟶ D),
    PushoutProductSpec.induced (d A B) (d C D) f g (f ⊗ₘ g)
  assoc : ∀ (A B C : Sp.{0}) x y z,
    atLevel (α_ A B C).hom 0 ((d (A ⊗ B) C).p 0 0 ((d A B).p 0 0 x y) z) =
      (d A (B ⊗ C)).p 0 0 x ((d B C).p 0 0 y z)

variable {d}
lemma leftP (l : Laws d) {A B C : Sp.{0}} (f : B ⟶ C) x y :
    atLevel (A ◁ f) 0 ((d A B).p 0 0 x y) = (d A C).p 0 0 x (atLevel f 0 y) := by
  rw [← id_tensorHom]; exact l.maps (𝟙 A) f 0 0 x y

lemma rightP (l : Laws d) {A B C : Sp.{0}} (f : A ⟶ B) x y :
    atLevel (f ▷ C) 0 ((d A C).p 0 0 x y) = (d B C).p 0 0 (atLevel f 0 x) y := by
  rw [← tensorHom_id]; exact l.maps f (𝟙 C) 0 0 x y

end Strict

abbrev fm {K L : Spaces.Objects.{0}} (f : BasedMap K.val L.val) : F K 0 ⟶ F L 0 :=
  (freeFunctor 0).map (show K ⟶ L from f)

def respects : Prop :=
  ∀ {A B : Sp.{0}} (l : I → (A ⟶ B)),
    (∀ n, Continuous (fun z : I × A.val.level n => atLevel (l z.1) n z.2)) →
    IsIso (l 1) → IsIso (orthQ.map (l 0))

lemma basedPath {K L : Spaces.Objects.{0}} (f g : BasedMap K.val L.val)
    (h : f.hom.HomotopicRel g.hom {K.val.point}) :
    ∃ l : I → BasedMap K.val L.val, l 0 = f ∧ l 1 = g ∧
      Continuous (fun z : I × K.val => l z.1 z.2) := by
  obtain ⟨H⟩ := h
  refine ⟨fun t => ⟨H.toHomotopy.curry t,(H.eq_fst t (Set.mem_singleton _)).trans f.point_eq⟩,
    BasedMap.ext fun x => H.toHomotopy.apply_zero x,
    BasedMap.ext fun x => H.toHomotopy.apply_one x,H.continuous⟩

/-- A continuous family induces equal maps on every stable group. Thus an invertible endpoint suffices for inversion in the localization. -/
lemma stableHomeo (hr : respects) (a : S X ⟶ S Y)
    (e : X ≃ Y) (f g : C(OnePoint X,OnePoint Y))
    (hg : ⇑g = OnePoint.map e) (h : f.HomotopicRel g {∞})
    (ha : ∀ x, atLevel a 0 ((susp X).gen x) = (susp Y).gen (f x)) :
    IsIso (orthQ.map a) := by
  have hb : g ∞ = ∞ := congrFun hg ∞
  have hf : f ∞ = ∞ := (h.fst_eq_snd (Set.mem_singleton _)).trans hb
  let E : OnePoint X ≃ OnePoint Y :=
    { toFun := g
      invFun := OnePoint.map e.symm
      left_inv := by intro x; rw [hg]; cases x <;> simp
      right_inv := by intro x; rw [hg]; cases x <;> simp }
  let i := pointIso (K := (susp X).space) (L := (susp Y).space)
    (E.toHomeomorphOfContinuousClosed g.continuous g.continuous.isClosedMap) hb
  obtain ⟨l,h₀,h₁,hl⟩ := basedPath (K := (susp X).space) (L := (susp Y).space)
    ⟨f,hf⟩ ⟨g,hb⟩ h
  have eq : a = fm (K := (susp X).space) (L := (susp Y).space) (l 0) := by
    rw [h₀]; exact extGen ha
  rw [eq]
  apply hr (fun t => fm (K := (susp X).space) (L := (susp Y).space) (l t))
    (freeFamily (K := (susp X).space) (L := (susp Y).space) 0 (CompHaus.of I) l hl)
  rw [h₁]
  exact ((freeFunctor 0).mapIso i).isIso_hom

section Geometry
variable [MonoidalCategory Sp.{0}] {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
  {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]
  [LocallyCompactSpace Z] [LocallyCompactSpace W] [T2Space Z] [T2Space W]

abbrev pureGen (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)) (x : OnePoint X) (y : OnePoint Y) :=
  (d (S X) (S Y)).p 0 0 ((susp X).gen x) ((susp Y).gen y)

/-- Conjugate by the two smash identifications and check the map on finite generators. The generator at infinity is the basepoint. -/
lemma productTest (hr : respects) (hp : Products d)
    (a : S X ⊗ S Y ⟶ S Z ⊗ S W) (e : (X × Y) ≃ (Z × W))
    (f g : C(OnePoint (X × Y),OnePoint (Z × W)))
    (hg : ⇑g = OnePoint.map e) (h : f.HomotopicRel g {∞})
    (ha : ∀ (b : S Z ⊗ S W ⟶ S (Z × W)),
      (∀ x y, atLevel b 0 (pureGen d x y) = (susp (Z × W)).gen (DiagonalSpec.pair (x,y))) →
      ∀ (x : X) (y : Y), atLevel b 0 (atLevel a 0 (pureGen d ↑x ↑y)) =
        (susp (Z × W)).gen (f ↑(x,y))) :
    IsIso (orthQ.map a) := by
  obtain ⟨i,hi⟩ := hp X Y
  obtain ⟨j,hj⟩ := hp Z W
  apply (isIso_comp_left_iff (orthQ.map i.inv) _).mp
  apply (isIso_comp_right_iff _ (orthQ.map j.hom)).mp
  rw [← orthQ.map_comp,← orthQ.map_comp]
  apply stableHomeo hr _ e f g hg h
  intro z
  induction z using OnePoint.rec with
  | infty =>
    have hf := (h.fst_eq_snd (Set.mem_singleton _)).trans (congrFun hg ∞)
    rw [hf]
    change atLevel _ 0 (generator _ 0 ((susp (X × Y)).space.val.point)) =
      generator _ 0 ((susp (Z × W)).space.val.point)
    rw [BasedMap.point_eq,BasedMap.point_eq,BasedMap.point_eq]
  | coe z =>
    obtain ⟨x,y⟩ := z
    have hi' : atLevel i.inv 0 ((susp (X × Y)).gen ↑(x,y)) = pureGen d ↑x ↑y := atInverse i (hi ↑x ↑y)
    rw [atComp,atComp,hi']
    exact ha j.hom hj x y

lemma assocBack (l : Laws d) (A B C : Sp.{0}) x y z :
    atLevel (α_ A B C).inv 0 ((d A (B ⊗ C)).p 0 0 x ((d B C).p 0 0 y z)) =
    (d (A ⊗ B) C).p 0 0 ((d A B).p 0 0 x y) z := atInverse _ (l.assoc A B C x y z)

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  {U : SmoothManifold n .euclidean M} {j : M → Euclidean q}
  (D : Tubes U j) [LocallyCompactSpace (NormalTotal U j)]

lemma realize (l : Laws d) (hp : Products d) (hr : respects)
    (hc : Continuous (coev D)) (he : Continuous (evalMap D))
    (bc : coev D ∞ = ∞) (be : evalMap D ∞ = ∞)
    (h₁ : ∃ F G : C(OnePoint (M × Euclidean q),OnePoint (Euclidean q × M)),
        ⇑F = triangle D ∧ ⇑G = OnePoint.map Prod.swap ∧ F.HomotopicRel G {∞})
    (h₂ : ∃ F G : C(OnePoint (Euclidean q × NormalTotal U j),OnePoint (NormalTotal U j × Euclidean q)),
        ⇑F = TwistedSpec.composite D ∧ ⇑G = OnePoint.map (fun p => (p.2,-p.1)) ∧
          F.HomotopicRel G {∞}) :
    ∃ (e : S M ⊗ S (NormalTotal U j) ⟶ S (Euclidean q))
      (c : S (Euclidean q) ⟶ S (NormalTotal U j) ⊗ S M),
      (∀ x v, atLevel e 0 (pureGen d x v) =
        (susp (Euclidean q)).gen (evalMap D (DiagonalSpec.pair (x,v)))) ∧
      IsIso (orthQ.map (S M ◁ c ≫ (α_ _ _ _).inv ≫ e ▷ S M)) ∧
      IsIso (orthQ.map (c ▷ S (NormalTotal U j) ≫ (α_ _ _ _).hom ≫ S (NormalTotal U j) ◁ e)) := by
  obtain ⟨i,hi⟩ := hp M (NormalTotal U j)
  obtain ⟨k,hk⟩ := hp (NormalTotal U j) M
  let e := i.hom ≫ smap (evalMap D) he be
  let c := smap (coev D) hc bc ≫ k.inv
  have ev (x : OnePoint M) (v : OnePoint (NormalTotal U j)) :
      atLevel e 0 (pureGen d x v) =
        (susp (Euclidean q)).gen (evalMap D (DiagonalSpec.pair (x,v))) := by
    unfold e pureGen
    rw [atComp,hi,smapGen]
  have kv (v : NormalTotal U j) (y : M) :
      atLevel k.inv 0 ((susp (NormalTotal U j × M)).gen ↑(v,y)) = pureGen d ↑v ↑y :=
    atInverse k (hk ↑v ↑y)
  have kb : atLevel k.inv 0 ((susp (NormalTotal U j × M)).gen ∞) =
      pureGen d (∞ : OnePoint (NormalTotal U j)) (∞ : OnePoint M) :=
    atInverse k (hk ∞ ∞)
  refine ⟨e,c,ev,?_,?_⟩
  · obtain ⟨f,g,hf,hg,h⟩ := h₁
    apply productTest hr hp _ (Equiv.prodComm _ _) f g hg h
    intro b hb x z
    unfold pureGen at ev hb
    unfold c pureGen
    rw [hf,atComp,leftP l,atComp (smap _ hc bc),smapGen]
    unfold DiagonalSpec.triangle; rw [OnePoint.elim_some]
    cases coev D ↑z using OnePoint.rec with
    | infty =>
      rw [kb]
      unfold pureGen
      rw [atComp,assocBack l,rightP l,ev,hb]
      rfl
    | coe vy =>
      obtain ⟨v,y⟩ := vy
      rw [kv]
      unfold pureGen
      rw [atComp,assocBack l,rightP l,ev,hb]
      rfl
  · obtain ⟨f,g,hf,hg,h⟩ := h₂
    let sw : Euclidean q × NormalTotal U j ≃ NormalTotal U j × Euclidean q :=
      ⟨fun p => (p.2,-p.1),fun p => (-p.2,p.1),by intro p; simp,by intro p; simp⟩
    apply productTest hr hp _ sw f g hg h
    intro b hb z w
    unfold pureGen at ev hb
    unfold c pureGen
    rw [hf,atComp,rightP l,atComp (smap _ hc bc),smapGen]
    unfold TwistedSpec.composite; rw [OnePoint.elim_some]
    cases coev D ↑z using OnePoint.rec with
    | infty =>
      rw [kb]
      unfold pureGen
      rw [atComp,l.assoc,leftP l,ev,hb]
      rfl
    | coe vy =>
      obtain ⟨v,y⟩ := vy
      rw [kv]
      unfold pureGen
      rw [atComp,l.assoc,leftP l,ev,hb]
      rfl
end Geometry

/-- A continuous family induces equal maps on every stable group. Thus an invertible endpoint suffices for inversion in the localization. -/
lemma stableHom : respects := by
  intro A B l hl h
  apply Localization.inverts orthQ orthWeak
  intro j
  change IsIso ((OrthogonalSpec.restriction ⋙ Sequential.stableGroupFunctor j).map (l 0))
  rw [StableModel.homotopicMaps (U := OrthogonalSpec.restriction) (l 0) (l 1) l
    (fun n => (hl n).comp continuous_swap) rfl rfl j]
  infer_instance

open private smashQ intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private compactlyGenerated_kification compactlyGenerated_interval_prod
  continuous_from_kification_id from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

section Domination
variable [MonoidalCategory Sp.{0}] {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
/-- Use the levelwise smash description to verify joint continuity after strict whiskering. -/
lemma tensorFamily (l : Laws d) (A : Sp.{0}) (K : Spaces.Objects.{0})
    (f : I → BasedMap K.val K.val) (hf : Continuous (fun z : I × K.val => f z.1 z.2))
    (n : ℕ) :
    Continuous (fun z : I × (A ⊗ F K 0).val.level n =>
      atLevel (A ◁ fm (K := K) (L := K) (f z.1)) n z.2) := by
  obtain ⟨_,ht⟩ := Convolution.tensor A K
  obtain ⟨u,hu⟩ := ht _ (d A (F K 0))
  let V := A.val.level n
  let J := Spaces.product V K.val
  let : UCompactlyGeneratedSpace.{0} J :=
    @compactlyGenerated_kification.{0} (V × K.val) instTopologicalSpaceProd
  let : UCompactlyGeneratedSpace.{0} (I × J) := compactlyGenerated_interval_prod
  have proj : Continuous (X := J) (fun p => ((p.1,p.2) : V × K.val)) :=
    @continuous_from_kification_id.{0} (V × K.val) instTopologicalSpaceProd
  have c : Continuous (fun z : I × smash V K.val =>
      atLevel (A ◁ fm (K := K) (L := K) (f z.1)) n (u n z.2)) := by
    apply (smashQ V K.val).continuous_lift_prod_right
    let g : I × J → J := fun z => (z.2.1,f z.1 z.2.2)
    have cg : Continuous g := by
      apply @intoK.{0} _ (V × K.val) _ instTopologicalSpaceProd _ _
      exact (proj.fst.comp continuous_snd).prodMk
        (hf.comp (continuous_fst.prodMk (proj.snd.comp continuous_snd)))
    refine ((u n).continuous.comp ((smashQ V K.val).continuous.comp cg)).congr ?_
    intro z
    dsimp only [Function.comp_apply,g]
    rw [hu,hu,← id_tensorHom]
    exact (l.maps (𝟙 A) (fm (K := K) (L := K) (f z.1)) n 0 z.2.1
      (EnrichedSpec.gen 0 K z.2.2)).symm
  refine (c.comp (continuous_fst.prodMk ((u n).symm.continuous.comp continuous_snd))).congr ?_
  intro z
  simp only [Function.comp_apply,Homeomorph.apply_symm_apply]

lemma domGood [SymmetricCategory Sp.{0}] [ModelCategory Sp.{0}]
    (l : Laws d) (hc : cofibrations Sp.{0} = cof orth)
    (K : Spaces.Objects.{0}) (h : CollapseDominationSpec.dominated K) :
    Good orthQ (F K 0) := by
  obtain ⟨L,_,hl,i,r,H⟩ := h
  have cofL : IsCofibrant (F L 0) := by
    rw [isCofibrant_iff,cofibration_iff,hc]
    exact hl _ initialIsInitial _
  obtain ⟨f,h₀,h₁,hf⟩ := basedPath (K := K) (L := K) (r.comp i) (BasedMap.id _) H
  let t (s : I) := fm (K := K) (L := K) (f s)
  have t₁ : t 1 = 𝟙 (F K 0) := by
    unfold t; rw [h₁]; exact (freeFunctor 0).map_id K
  have t₀ : t 0 = fm (K := K) (L := L) i ≫ fm (K := L) (L := K) r := by
    unfold t; rw [h₀]; exact (freeFunctor 0).map_comp (show K ⟶ L from i) (show L ⟶ K from r)
  refine ⟨CofibrantObject.mk (F L 0),fm (K := K) (L := L) i,fm (K := L) (L := K) r,?_⟩
  rw [← t₀]
  have left (A : Sp.{0}) : IsIso (orthQ.map (A ◁ t 0)) :=
    stableHom (fun s => A ◁ t s) (tensorFamily l A K f hf) (by rw [t₁,whiskerLeft_id]; infer_instance)
  refine ⟨stableHom t (freeFamily (K := K) (L := K) 0 (CompHaus.of I) f hf)
    (by rw [t₁]; infer_instance),?_,left⟩
  intro A
  apply (isIso_comp_right_iff _ (orthQ.map (β_ (F K 0) A).hom)).mp
  rw [← orthQ.map_comp,BraidedCategory.braiding_naturality_left,orthQ.map_comp]
  infer_instance
end Domination

open DerivedSmash
lemma assemble (dom : CollapseDominationSpec.result)
    (he : ∀ (V W : Type) [TopologicalSpace V] [TopologicalSpace W]
    [LocallyCompactSpace V] [LocallyCompactSpace W] [T2Space V] [T2Space W],
    ∃ e : smash (based (OnePoint V) ∞) (based (OnePoint W) ∞) ≃ₜ OnePoint (V × W),
      ∀ z : OnePoint V × OnePoint W, e (Quot.mk _ z) = DiagonalSpec.pair z) :
    CollapseStableTrianglesSpec.result := by
  obtain ⟨_,_,_,_,_,_,_,_,model,hw,_,hc,hl⟩ := StableModel.both.{0}.2
  obtain ⟨tensor,sym,d,s,b,act,m,assoc,_,_,adj⟩ := Convolution.coherent.{0}
  have law : Laws d := by
    refine ⟨fun {A B C D} f g => m A B C D f g,?_⟩
    obtain ⟨j,hj,w⟩ := assoc 0 0 0
    have eq : j = unit 0 := zeroUnit (hj 0 0 0)
    subst j
    intro A B C x y z
    exact (w A B C x y z).trans ((A ⊗ B ⊗ C).property.identity 0 _)
  let cl : MonoidalClosed Sp.{0} := ⟨fun B =>
    ⟨(adj B).choose, (adj B).choose_spec.choose.ofNatIsoLeft
      (BraidedCategory.tensorLeftIsoTensorRight B).symm⟩⟩
  change weakEquivalences Sp.{0} = orthWeak at hw
  have box : BoxLaw Sp.{0} := boxOfDay hw hc d law.maps
  have cm : (cofibrantObjects Sp.{0}).IsMonoidal := by
    refine { prop_unit := ?_, prop_tensor A B ha hb := leftObj _ (leftTensor box A ha) B hb }
    change IsCofibrant (𝟙_ Sp.{0})
    rw [isCofibrant_iff,cofibration_iff,hc]
    exact PushoutProduct.sphereCofibrant _ s b act _ initialIsInitial _
  obtain ⟨mon,braid,braided,R,a,_,_,_,rep,_⟩ := DerivedSmash.descend orthQ box
  let closedHo : MonoidalClosed Ho.{0} := ⟨fun X =>
    ⟨R (rep X).choose, (a (rep X).choose).ofNatIsoLeft
      ((tensoringLeft _).mapIso (rep X).choose_spec.some)⟩⟩
  refine ⟨model,tensor,sym,cl,cm,d,s,b,act,law.maps,hw,hc,mon,braid,braided,closedHo,?_⟩
  intro n q M _ _ U V hv j hj X D cc ce bc be t₁ t₂
  let _ := U.topologicalManifold.hausdorff
  let _ := D.emb.locallyCompactSpace
  let T := susp (NormalTotal U j)
  let P := susp (Euclidean q)
  obtain ⟨dx,dt,dp⟩ := dom U V hv j hj D X T P
  obtain ⟨e,c,gen,ha,hb⟩ := realize D law (productsOf d he) stableHom cc ce bc be t₁ t₂
  obtain ⟨k,hk,hh⟩ := transport orthQ (X := X.sp) (T := T.sp) (R := P.sp)
    (domGood law hc X.space dx) (domGood law hc T.space dt) (domGood law hc P.space dp)
    e c ha hb
  refine ⟨T,P,tensorComparison orthQ X.sp T.sp ≫ orthQ.map e,k,⟨e,gen,?_⟩,hk,hh⟩
  open CofibrantObject.HoCat in
    refine ⟨res X.sp,res T.sp,pResolutionObj X.sp,pResolutionObj T.sp,?_,?_,?_⟩
  · rw [← hw]; exact mem_weakEquivalences _
  · rw [← hw]; exact mem_weakEquivalences _
  · rw [← Category.assoc,fromCof orthQ (res X.sp) (res T.sp),Category.assoc,orthQ.map_comp]

theorem result : CollapseStableTrianglesSpec.result :=
  assemble CollapseDomination.result Diagonal.smashHomeo

end IndexGeometry.TOP05.CollapseStableTriangles
