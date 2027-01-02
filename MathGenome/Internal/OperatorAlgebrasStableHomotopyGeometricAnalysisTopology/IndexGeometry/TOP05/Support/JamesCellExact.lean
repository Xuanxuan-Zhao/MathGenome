import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Order.Interval.Set.IsoIoo
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesCellExact
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Telescope
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Connectivity

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs
namespace IndexGeometry.TOP05.JamesCellExact
open TriangleSpec TelescopeSpec JamesSplittingSpec
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open JamesCellDisksSpec
open JamesCellExactSpec (spectrum stable)
open Connectivity (E D)
open JointGeometry.StableModels.SuspensionGeometry.Specs
open private shiftedTargetIso from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
open CategoryTheory CategoryTheory.Limits TriangleSpec IndexGeometry.TOP05.Sequential JointGeometry.StableModels.Specs
open JointGeometry.StableModels (suspensionSpectrum_homotopy_iff localized_maps_eq_of_homotopy)

lemma free_eq {X Y : Spaces.Objects.{0}} (f g : suspensionSpectrumOf X ⟶ suspensionSpectrumOf Y)
    (h : (f.hom.level 0).hom.HomotopicRel (g.hom.level 0).hom {X.val.point}) :
    L.map f = L.map g := by
  obtain ⟨H⟩ := (suspensionSpectrum_homotopy_iff (X := X.val)
    (E := suspensionSpectrum Y.val) (f := f.hom) (g := g.hom)).mpr h
  exact localized_maps_eq_of_homotopy H

def Equivalent (X Y : Spaces.Objects.{0}) : Prop :=
  ∃ (f : BasedMap X.val Y.val) (g : BasedMap Y.val X.val),
    (BasedMap.id X.val).hom.HomotopicRel (g.comp f).hom {X.val.point} ∧
    (BasedMap.id Y.val).hom.HomotopicRel (f.comp g).hom {Y.val.point}

lemma equivalent_iso {X Y : Spaces.Objects.{0}} (h : Equivalent X Y) :
    Nonempty (spectrum X ≅ spectrum Y) := by
  obtain ⟨f,g,hx,hy⟩ := h
  refine ⟨⟨L.map (freeMap (X := X) (Y := Y) f),L.map (freeMap (X := Y) (Y := X) g),?_,?_⟩⟩
  · rw [← L.map_comp,← L.map_id]
    exact free_eq (X := X) (Y := X) _ _ hx.symm
  · rw [← L.map_comp,← L.map_id]
    exact free_eq (X := Y) (Y := Y) _ _ hy.symm

variable [a : Preadditive CatSp]
namespace Layers
open private suspensionToStableShift from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

variable {n k : ℕ} {X Y Z : CatSp}

/-- One simultaneous attachment of (k+1)-cells. The attaching source
is a finite wedge, recorded using coordinates of its identity. -/
structure Layer (n k : ℕ) (X Y : CatSp) where
  U : Spc
  V : Spc
  f : U ⟶ V
  src : X ≅ L.obj V
  tgt : Y ≅ L.obj (convenientMappingCofiber f)
  ι : CellIndex n (k+1) → (D k ⟶ L.obj U)
  π : CellIndex n (k+1) → (L.obj U ⟶ D k)
  total : ∑ i, π i ≫ ι i = 𝟙 _

namespace Layer
variable (W : Layer n k X Y)

def inc : X ⟶ Y := W.src.hom ≫ L.map (convenientCofiberInclusion W.f) ≫ W.tgt.inv

def attach (i : CellIndex n (k+1)) : D k ⟶ X := W.ι i ≫ L.map W.f ≫ W.src.inv

def bd : Y ⟶ E.functor.obj (L.obj W.U) :=
  W.tgt.hom ≫ L.map (convenientBoundary W.f) ≫ (suspensionToStableShift.app W.U).hom

def up (k : ℕ) : E.functor.obj (D k) ≅ D ((k+1 : ℕ) : ℤ) := by
  rw [Nat.cast_succ]
  exact shiftedTargetIso Connectivity.S k

def proj (i : CellIndex n (k+1)) : Y ⟶ D ((k+1 : ℕ) : ℤ) :=
  W.bd ≫ E.functor.map (W.π i) ≫ (up k).hom

lemma zero_attach (i : CellIndex n (k+1)) : W.attach i ≫ W.inc = 0 := by
  have h := ((Triangles.exactness a W.f).1 (L.obj W.U)).2 (L.map W.f) |>.mpr
    ⟨𝟙 _,Category.id_comp _⟩
  simp only [attach,inc,Category.assoc,Iso.inv_hom_id_assoc]
  dsimp only at h
  rw [← Category.assoc (L.map W.f),h,zero_comp,comp_zero]

lemma bd_zero : W.bd ≫ E.functor.map (L.map W.f) = 0 := by
  have h := ((Triangles.exactness a W.f).2.2 _).2 (L.map (convenientBoundary W.f)) |>.mpr
    ⟨𝟙 _,Category.id_comp _⟩
  have e : (suspensionToStableShift.app W.U).hom ≫ E.functor.map (L.map W.f) =
      L.map (convenientSuspendedMap W.f) ≫ (suspensionToStableShift.app W.V).hom :=
    (suspensionToStableShift.hom.naturality W.f).symm
  dsimp only at h
  unfold bd
  rw [Category.assoc,Category.assoc,e,← Category.assoc (L.map (convenientBoundary W.f)),
    h,zero_comp,comp_zero]

lemma lift {T : CatSp} (x : T ⟶ Y) (hx : x ≫ W.bd = 0) : ∃ z : T ⟶ X, z ≫ W.inc = x := by
  have e : (x ≫ W.tgt.hom) ≫ L.map (convenientBoundary W.f) = 0 := by
    apply (cancel_mono (suspensionToStableShift.app W.U).hom).mp
    rw [Category.assoc,Category.assoc,zero_comp]
    exact hx
  obtain ⟨b,hb⟩ := (((Triangles.exactness a W.f).2.1 T).2 _).mp e
  dsimp only at hb
  refine ⟨b ≫ W.src.inv,?_⟩
  rw [inc,Category.assoc,Iso.inv_hom_id_assoc,← Category.assoc,hb,Category.assoc,Iso.hom_inv_id,
    Category.comp_id]

lemma expand {T : CatSp} (x : T ⟶ Y) :
    ∑ i, (x ≫ W.proj i) ≫ (up k).inv ≫ E.functor.map (W.ι i) = x ≫ W.bd := by
  have := Telescope.additiveEquiv E.{0}
  simp only [proj,Category.assoc,Iso.hom_inv_id_assoc,← Functor.map_comp]
  rw [← Preadditive.comp_sum,← Preadditive.comp_sum,← Functor.map_sum,W.total,
    E.functor.map_id,Category.comp_id]


def coord {T : CatSp} (x : T ⟶ Y) (j : CellIndex n (k+1)) := x ≫ W.proj j

lemma lift_coord {T : CatSp} (x : T ⟶ Y) (h : W.coord x = 0) :
    ∃ z : T ⟶ X, z ≫ W.inc = x := by
  apply W.lift
  rw [← W.expand]
  exact Finset.sum_eq_zero fun j _ => by
    have hx : x ≫ W.proj j = 0 := congrFun h j
    rw [hx,zero_comp]

lemma cycle_component {T : CatSp} (x : T ⟶ Y) (q : X ⟶ D k)
    (b : CellIndex n (k+1) → ℤ) (h : ∀ i, W.attach i ≫ q = b i • 𝟙 _) :
    ∑ i, b i • W.coord x i = 0 := by
  have := Telescope.additiveEquiv E.{0}
  have e (i : CellIndex n (k+1)) :
      ((x ≫ W.proj i) ≫ (up k).inv ≫ E.functor.map (W.ι i)) ≫
        E.functor.map (L.map W.f) ≫ E.functor.map (W.src.inv ≫ q) ≫ (up k).hom =
        b i • W.coord x i := by
    have e := h i
    unfold attach at e
    simp only [Category.assoc] at e
    have r := congrArg (fun g : D k ⟶ D k => E.functor.map g) e
    rw [Functor.map_comp,Functor.map_comp,Functor.map_zsmul,E.functor.map_id] at r
    simp only [Category.assoc,coord]
    rw [← Category.assoc (E.functor.map (L.map W.f)),← Category.assoc (E.functor.map (W.ι i))]
    rw [r,Preadditive.zsmul_comp,Category.id_comp,
      Preadditive.comp_zsmul,Iso.inv_hom_id,Preadditive.comp_zsmul,Category.comp_id,
      Preadditive.comp_zsmul]
  simp_rw [← e]
  rw [← Preadditive.sum_comp,W.expand,Category.assoc,← Category.assoc W.bd,W.bd_zero,
    zero_comp,comp_zero]

end Layer
end Layers

namespace Attachments
omit a
open scoped unitInterval
open IndexGeometry.TOP05.Sequential
variable {J : Type} {S : J → BasedSpace.{0}} {X Y Z : BasedSpace.{0}}

def Fits (f : BasedMap X Y) (g : BasedMap Y Z) (H : C(I × X,Z)) : Prop :=
  (∀ x, H (0,x) = g (f x)) ∧ (∀ x, H (1,x) = Z.point) ∧
    ∀ t, H (t,X.point) = Z.point

lemma single_extend (f : BasedMap X Y) (g : BasedMap Y Z) (H : C(I × X,Z))
    (h : Fits f g H) :
    ∃ u : BasedMap (mappingCone f) Z,
      (∀ y, u (coneInclusion f y) = g y) ∧ ∀ p, u (coneCylinder f p) = H p := by
  let F : Y ⊕ (I × X) → Z := Sum.elim g H
  have e : ∀ x y, coneRel f x y → F x = F y := by
    intro x y he
    cases he with
    | bottom x => exact h.1 x
    | top x => exact (h.2.1 x).trans g.point_eq.symm
    | base t => exact (h.2.2 t).trans g.point_eq.symm
  exact ⟨⟨⟨Quot.lift F e,continuous_quot_lift _
    (continuous_sum_dom.mpr ⟨g.hom.continuous,H.continuous⟩)⟩,g.point_eq⟩,
    fun _ => rfl,fun _ => rfl⟩

lemma single_ext {f : BasedMap X Y} {u v : BasedMap (mappingCone f) Z}
    (h : ∀ y, u (coneInclusion f y) = v (coneInclusion f y))
    (e : ∀ p, u (coneCylinder f p) = v (coneCylinder f p)) : u = v := by
  ext x
  obtain ⟨x,rfl⟩ := Quot.exists_rep (r := coneRel f) x
  cases x with
  | inl y => exact h y
  | inr p => exact e p

/-- Universal property of a family of reduced cones glued to X.
Cylinder maps outside the given finite set have no constraints. -/
structure Gluing (s : Finset J) (f : ∀ j, BasedMap (S j) X) (Y : BasedSpace.{0}) where
  base : BasedMap X Y
  cyl : ∀ j, C(I × S j,Y)
  fits : ∀ j ∈ s, Fits (f j) base (cyl j)
  extend : ∀ {Z : BasedSpace.{0}} (g : BasedMap X Z) (H : ∀ j, C(I × S j,Z)),
    (∀ j ∈ s, Fits (f j) g (H j)) →
      ∃ u : BasedMap Y Z, (∀ x, u (base x) = g x) ∧ ∀ j ∈ s, ∀ p, u (cyl j p) = H j p
  unique : ∀ {Z : BasedSpace.{0}} (u v : BasedMap Y Z), (∀ x, u (base x) = v (base x)) →
    (∀ j ∈ s, ∀ p, u (cyl j p) = v (cyl j p)) → u = v

variable {s : Finset J} {f : ∀ j, BasedMap (S j) X}

lemma remove [DecidableEq J] {j : J} (hj : j ∉ s) (G : Gluing (insert j s) f Y) :
    Nonempty (Gluing s (fun k => (coneInclusion (f j)).comp (f k)) Y) := by
  obtain ⟨b,hb,hc⟩ := single_extend (f j) G.base (G.cyl j) (G.fits j (by simp))
  refine ⟨⟨b,G.cyl,?_,?_,?_⟩⟩
  · intro k hk
    obtain ⟨e,h⟩ := G.fits k (Finset.mem_insert_of_mem hk)
    exact ⟨fun x => (e x).trans (hb _).symm,h⟩
  · intro Z g H h
    let F : ∀ k, C(I × S k,Z) :=
      Function.update H j (g.hom.comp (coneCylinder (f j)))
    have hf (k) (hk : k ∈ insert j s) : Fits (f k) (g.comp (coneInclusion (f j))) (F k) := by
      rcases Finset.mem_insert.mp hk with rfl|hk
      · rw [show F k = _ from Function.update_self ..]
        refine ⟨fun x => ?_,fun x => ?_,fun t => ?_⟩
        · simp only [ContinuousMap.comp_apply,coneCylinder_zero]; rfl
        · simp only [ContinuousMap.comp_apply,coneCylinder_one,g.point_eq]
        · simp only [ContinuousMap.comp_apply,coneCylinder_point,g.point_eq]
      · rw [show F k = H k from Function.update_of_ne (by rintro rfl; contradiction) _ _]
        exact h k hk
    obtain ⟨u,hu,hv⟩ := G.extend _ _ hf
    refine ⟨u,?_,fun k hk p => (hv k (Finset.mem_insert_of_mem hk) p).trans ?_⟩
    · have e : u.comp b = g := by
        apply single_ext
        · intro x
          change u (b (coneInclusion (f j) x)) = _
          rw [hb]
          exact hu x
        · intro p
          change u (b (coneCylinder (f j) p)) = _
          rw [hc,hv j (by simp),show F j = _ from Function.update_self ..]
          rfl
      exact fun x => congrArg (fun a : BasedMap _ _ => a x) e
    · rw [show F k = H k from Function.update_of_ne (by rintro rfl; contradiction) _ _]
  · intro Z u v hu hv
    apply G.unique
    · intro x
      rw [← hb]
      exact hu _
    · intro k hk p
      rcases Finset.mem_insert.mp hk with rfl|hk
      · rw [← hc]
        exact hu _
      · exact hv _ hk _


lemma empty_iso {A B : Spaces.Objects.{0}} {F : ∀ j, BasedMap (S j) A.val}
    (G : Gluing ∅ F B.val) : Nonempty (spectrum A ≅ spectrum B) := by
  obtain ⟨u,hu,_⟩ := G.extend (BasedMap.id A.val) (fun _ => ContinuousMap.const _ A.val.point)
    (by simp)
  have e₁ : u.comp G.base = BasedMap.id A.val := BasedMap.ext hu
  have e₂ : G.base.comp u = BasedMap.id B.val := by
    apply G.unique
    · intro x
      exact congrArg G.base.hom (hu x)
    · simp
  apply equivalent_iso
  refine ⟨G.base,u,?_,?_⟩
  · rw [e₁]
    exact ContinuousMap.HomotopicRel.refl _
  · rw [e₂]
    exact ContinuousMap.HomotopicRel.refl _

lemma finite {A B : Spaces.Objects.{0}} (R : J → Spaces.Objects.{0})
    (sphere : ∀ j, CompactSpec.Sphere (spectrum (R j)))
    (F : ∀ j, BasedMap (R j).val A.val) (G : Gluing s F B.val)
    (h : CompactSpec.Cell (spectrum A)) : CompactSpec.Cell (spectrum B) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    obtain ⟨e⟩ := empty_iso (A := A) (B := B) G
    exact .iso h e
  | @insert j s hj ih =>
    obtain ⟨K⟩ := remove hj G
    obtain ⟨hc,_,_,_,c,_⟩ := Triangles.freeCofiber (X := R j) (Y := A) (F j)
    apply ih (A := ⟨mappingCone (F j),hc⟩) _ K
    exact .iso (.attach (freeMap (X := R j) (Y := A) (F j)) (sphere j) h) (L.mapIso c).symm

variable [Fintype J]

/-- The suspension spectrum of the cone of a map from a finite wedge of
spheres is obtained by attaching one sphere at a time. -/
def wedgeGluing (F : BasedMap (wedgeSpace S) X) :
    Gluing Finset.univ (fun j => F.comp (wedgeInclusion S j)) (mappingCone F) where
  base := coneInclusion F
  cyl j := ⟨fun p => coneCylinder F (p.1,wedgeInclusion S j p.2),
    (coneCylinder F).continuous.comp
      (continuous_fst.prodMk ((wedgeInclusion S j).hom.continuous.comp continuous_snd))⟩
  fits j _ := by
    refine ⟨fun x => coneCylinder_zero F _,fun x => coneCylinder_one F _,fun t => ?_⟩
    change coneCylinder F (t,wedgeInclusion S j (S j).point) = _
    rw [BasedMap.point_eq,coneCylinder_point]
  extend := by
    intro Z g H h
    let T := PUnit.{1} ⊕ Σ i, S i
    let a : T → C(I,Z) := Sum.elim (fun _ => ContinuousMap.const _ Z.point)
      (fun q => ⟨fun t => H q.1 (t,q.2),
        (H q.1).continuous.comp (continuous_id.prodMk continuous_const)⟩)
    have ha : Continuous a := by
      apply continuous_sum_dom.mpr
      refine ⟨continuous_const,continuous_sigma_iff.mpr fun j => ?_⟩
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact (H j).continuous.comp continuous_swap
    have rel : ∀ x y, wedgeRel S x y → a x = a y := by
      rintro _ _ ⟨j,rfl,rfl⟩
      exact ContinuousMap.ext (h j (Finset.mem_univ _)).2.2
    let t : C(wedgeSpace S,C(I,Z)) := ⟨Quot.lift a rel,continuous_quot_lift _ ha⟩
    let d : C(I × wedgeSpace S,Z) := ⟨fun p => t p.2 p.1,
      (t.continuous.comp continuous_snd).eval continuous_fst⟩
    have fit : Fits F g d := by
      refine ⟨?_,?_,fun _ => rfl⟩
      · intro x
        obtain ⟨x,rfl⟩ := Quot.exists_rep (r := wedgeRel S) x
        rcases x with ⟨⟩|⟨j,y⟩
        · exact (g.comp F).point_eq.symm
        · exact (h j (Finset.mem_univ _)).1 y
      · intro x
        obtain ⟨x,rfl⟩ := Quot.exists_rep (r := wedgeRel S) x
        rcases x with ⟨⟩|⟨j,y⟩
        · rfl
        · exact (h j (Finset.mem_univ _)).2.1 y
    obtain ⟨u,hu,hv⟩ := single_extend F g d fit
    exact ⟨u,hu,fun j _ p => hv (p.1,wedgeInclusion S j p.2)⟩
  unique := by
    intro Z u v hu hv
    apply single_ext hu
    rintro ⟨t,x⟩
    obtain ⟨x,rfl⟩ := Quot.exists_rep (r := wedgeRel S) x
    rcases x with ⟨⟩|⟨j,y⟩
    · change u (coneCylinder F (t,(wedgeSpace S).point)) = v (coneCylinder F (t,(wedgeSpace S).point))
      rw [coneCylinder_point,u.point_eq,v.point_eq]
    · exact hv j (Finset.mem_univ _) (t,y)

end Attachments

namespace Bouquet
omit a
open scoped unitInterval
open JointGeometry.StableModels.Specs IndexGeometry.TOP05.Sequential
variable {J : Type} {S : J → BasedSpace.{0}} {Z : BasedSpace.{0}}

def combine (g : ∀ j, BasedMap (S j) Z) : BasedMap (wedgeSpace S) Z :=
  let b : (PUnit.{1} ⊕ Σ i, S i) → Z :=
    Sum.elim (fun _ => Z.point) (fun q => g q.1 q.2)
  ⟨⟨Quot.lift b (by rintro _ _ ⟨j,rfl,rfl⟩; exact (g j).point_eq),
    continuous_quot_lift _ (continuous_sum_dom.mpr
      ⟨continuous_const,continuous_sigma fun j => (g j).hom.continuous⟩)⟩,rfl⟩

lemma agree (g h : BasedMap (wedgeSpace S) Z)
    (e : ∀ j, (g.comp (wedgeInclusion S j)).hom.HomotopicRel
        (h.comp (wedgeInclusion S j)).hom {(S j).point}) :
    g.hom.HomotopicRel h.hom {(wedgeSpace S).point} := by
  let H := fun j => (e j).some
  let b : (PUnit.{1} ⊕ Σ i, S i) → C(I,Z) := Sum.elim (fun _ => ContinuousMap.const _ Z.point)
    (fun q => ⟨fun t => H q.1 (t,q.2),
      (H q.1).continuous.comp (continuous_id.prodMk continuous_const)⟩)
  have hb : Continuous b := by
    apply continuous_sum_dom.mpr
    refine ⟨continuous_const,continuous_sigma_iff.mpr fun j => ?_⟩
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (H j).continuous.comp continuous_swap
  have rel : ∀ x y, wedgeRel S x y → b x = b y := by
    rintro _ _ ⟨j,rfl,rfl⟩
    apply ContinuousMap.ext
    intro t
    exact ((H j).prop t (S j).point rfl).trans (g.comp (wedgeInclusion S j)).point_eq
  let t : C(wedgeSpace S,C(I,Z)) := ⟨Quot.lift b rel,continuous_quot_lift _ hb⟩
  let d : C(I × wedgeSpace S,Z) := ⟨fun p => t p.2 p.1,
    (t.continuous.comp continuous_snd).eval continuous_fst⟩
  refine ⟨⟨⟨d,?_,?_⟩,?_⟩⟩
  · intro x
    obtain ⟨x,rfl⟩ := Quot.exists_rep (r := wedgeRel S) x
    rcases x with ⟨⟩|⟨j,y⟩
    · exact g.point_eq.symm
    · exact (H j).apply_zero _
  · intro x
    obtain ⟨x,rfl⟩ := Quot.exists_rep (r := wedgeRel S) x
    rcases x with ⟨⟩|⟨j,y⟩
    · exact h.point_eq.symm
    · exact (H j).apply_one _
  · rintro t x (hx : x = _)
    subst x
    exact g.point_eq.symm

variable (R : J → Spaces.Objects.{0}) (w : IsCGWH (wedgeSpace fun j => (R j).val))
abbrev whole : Spaces.Objects.{0} := ⟨wedgeSpace (fun j => (R j).val),w⟩
def leg (j : J) : spectrum (R j) ⟶ spectrum (whole R w) :=
  L.map (freeMap (X := R j) (Y := whole R w) (wedgeInclusion (fun k => (R k).val) j))

def extended (A : Spaces.Objects.{0}) (T : Spc) (f : BasedMap A.val (T.obj.stage 0)) :
    spectrum A ⟶ L.obj T :=
  L.map (show suspensionSpectrumOf A ⟶ T from ⟨suspensionSpectrumExtension f⟩)

lemma extension_leg (T : Spc) (f : BasedMap (whole R w).val (T.obj.stage 0)) (j : J) :
    leg R w j ≫ extended _ T f = extended (R j) T (f.comp (wedgeInclusion (fun k => (R k).val) j)) := by
  unfold leg extended
  rw [← L.map_comp]
  exact congrArg L.map (ObjectProperty.hom_ext _ (Triangles.free_ext fun _ => rfl))

def Good (A : Spaces.Objects.{0}) : Prop :=
  ∀ (T : Spc), isOmegaSpectrum T →
    (∀ x : spectrum A ⟶ L.obj T, ∃ f, extended A T f = x) ∧
    ∀ f g, extended A T f = extended A T g →
      f.hom.HomotopicRel g.hom {A.val.point}

open JointGeometry.StableModels (homotopyClassesFunctor cwOmegaMaps_of_inversion)
open private spectrumMapSetoid mapClass mapClass_surjective replacementMap_stable
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

abbrev U := suspensionSpectrumOf (whole R w)
def restrictClass (T : Spc) : (homotopyClassesFunctor (U R w)).obj T →
    (∀ j, spectrum (R j) ⟶ L.obj T) := fun x => Quotient.liftOn (ULift.down x)
    (fun f j => leg R w j ≫ L.map f) (by
      rintro f g ⟨H⟩
      rw [localized_maps_eq_of_homotopy (f := f) (g := g) H])

lemma rebuild (T : Spc) (f : U R w ⟶ T) :
    L.map f = extended (whole R w) T (f.hom.level 0) :=
  congrArg L.map (ObjectProperty.hom_ext _ (Triangles.free_ext fun _ => rfl))

lemma restrictBij (hr : ∀ j, Good (R j)) (T : Spc) (ht : isOmegaSpectrum T) :
    Function.Bijective (restrictClass R w T) := by
  constructor
  · intro x y h
    obtain ⟨f,rfl⟩ := mapClass_surjective _ _ x
    obtain ⟨g,rfl⟩ := mapClass_surjective _ _ y
    have e : (f.hom.level 0).hom.HomotopicRel (g.hom.level 0).hom {(whole R w).val.point} := by
      apply agree
      intro j
      apply (hr j T ht).2
      rw [← extension_leg R w,← extension_leg R w,← rebuild,← rebuild]
      exact congrFun h j
    exact congrArg ULift.up (Quotient.sound
      ((suspensionSpectrum_homotopy_iff (X := (whole R w).val)
        (E := T.obj) (f := f.hom) (g := g.hom)).mpr e))
  · intro x
    choose f hf using fun j => (hr j T ht).1 (x j)
    refine ⟨mapClass (show U R w ⟶ T from ⟨suspensionSpectrumExtension (combine f)⟩),?_⟩
    funext j
    exact (extension_leg R w T (combine f) j).trans (hf j)

lemma invert (hr : ∀ j, Good (R j)) {A B : Spc} (ha : isOmegaSpectrum A)
    (hb : isOmegaSpectrum B) (t : A ⟶ B) (ht : convenientStableEquivalence t) :
    Function.Bijective ((homotopyClassesFunctor (U R w)).map t) := by
  have : IsIso (L.map t) := convenientStableEquivalence.Q_inverts _ ht
  have e (x : (homotopyClassesFunctor (U R w)).obj A) (j) :
      restrictClass R w B ((homotopyClassesFunctor (U R w)).map t x) j =
        restrictClass R w A x j ≫ L.map t := by
    obtain ⟨f,rfl⟩ := mapClass_surjective _ _ x
    change leg R w j ≫ L.map (f ≫ t) = (leg R w j ≫ L.map f) ≫ L.map t
    rw [Functor.map_comp,Category.assoc]
  constructor
  · intro x y h
    apply (restrictBij R w hr A ha).1
    funext j
    apply (cancel_mono (L.map t)).mp
    rw [← e,← e,h]
  · intro y
    obtain ⟨x,hx⟩ := (restrictBij R w hr A ha).2
      (fun j => restrictClass R w B y j ≫ inv (L.map t))
    refine ⟨x,(restrictBij R w hr B hb).1 ?_⟩
    funext j
    rw [e,hx,Category.assoc,IsIso.inv_hom_id,Category.comp_id]

lemma strict (hr : ∀ j, Good (R j)) (T : Spc) (ht : isOmegaSpectrum T)
    (x : spectrum (whole R w) ⟶ L.obj T) :
    ∃ f, extended (whole R w) T f = x := by
  obtain ⟨Q,u,h⟩ := spectrification.{0}
  have hu := fun A => (h A).2
  have H := cwOmegaMaps_of_inversion (U R w) Q u hu (by
    intro A B f hf
    apply (ConcreteCategory.isIso_iff_bijective _).2
    exact invert R w hr (h A).1 (h B).1 (Q.map f) (replacementMap_stable Q u hu f hf))
    T (invert R w hr ht (h T).1 (u.app T) (hu T))
  obtain ⟨f,rfl⟩ := H.1 x
  exact ⟨_,(rebuild R w _ f).symm⟩
lemma universal (hr : ∀ j, Good (R j))
    (B : CatSp) :
    Function.Bijective (fun f : spectrum (whole R w) ⟶ B => fun j => leg R w j ≫ f) := by
  obtain ⟨T,rfl⟩ := (Localization.Construction.objEquiv convenientStableEquivalence).surjective B
  obtain ⟨Q,u,h⟩ := spectrification.{0}
  let t := L.map (u.app T)
  have : IsIso t := convenientStableEquivalence.Q_inverts _ (h T).2
  constructor
  · intro x y e
    apply (cancel_mono t).mp
    obtain ⟨f,hf⟩ := strict R w hr _ (h T).1 (x ≫ t)
    obtain ⟨g,hg⟩ := strict R w hr _ (h T).1 (y ≫ t)
    rw [← hf,← hg]
    have he : f.hom.HomotopicRel g.hom {(whole R w).val.point} := by
      apply agree
      intro j
      apply (hr j (Q.obj T) (h T).1).2
      rw [← extension_leg R w,← extension_leg R w,hf,hg,← Category.assoc,← Category.assoc]
      exact congrArg (fun a => a ≫ t) (congrFun e j)
    exact JointGeometry.StableModels.localized_maps_eq_of_homotopy
      (JointGeometry.StableModels.suspensionSpectrumExtensionHomotopy he.some)
  · intro x
    choose f hf using fun j => (hr j _ (h T).1).1 (x j ≫ t)
    refine ⟨extended (whole R w) (Q.obj T) (combine f) ≫ inv t,?_⟩
    funext j
    dsimp only
    rw [← Category.assoc,extension_leg]
    change extended (R j) (Q.obj T) (f j) ≫ inv t = _
    rw [hf,Category.assoc,IsIso.hom_inv_id,Category.comp_id]


end Bouquet

open JamesCellExactSpec (layer rim ball X incl into u v A P)
open JointGeometry.StableExact.Biproducts (constantConvenientMap localizationMap_constant)
section Basic
variable {U V W : Spaces.Objects.{0}}
omit a in
lemma compose (f : BasedMap U.val V.val) (g : BasedMap V.val W.val) :
    stable (X := U) (Y := V) f ≫ stable (X := V) (Y := W) g =
      stable (X := U) (Y := W) (g.comp f) := by
  unfold stable
  rw [← L.map_comp]
  exact congrArg L.map (ObjectProperty.hom_ext _ (Triangles.free_ext fun _ => rfl))

omit a in
lemma identity : stable (X := U) (Y := U) (BasedMap.id U.val) = 𝟙 _ := by
  unfold stable
  rw [← L.map_id]
  exact congrArg L.map (ObjectProperty.hom_ext _ (Triangles.free_ext fun _ => rfl))

lemma constant (f : BasedMap U.val V.val) (h : ∀ x, f x = V.val.point) :
    stable (X := U) (Y := V) f = 0 := by
  unfold stable
  refine Eq.trans ?_ (localizationMap_constant _ _)
  exact congrArg L.map (ObjectProperty.hom_ext _ (Triangles.free_ext h))

variable {n : ℕ} {Q : BasedSpace.{0}} (G : Diagram n Q)

lemma first : IsZero (X G 0) := by
  rw [IsZero.iff_id_eq_zero]
  rw [← identity (U := layer G 0)]
  apply constant
  intro x
  exact Subtype.ext (show x.val ∈ ({Q.point} : Set Q) from G.start ▸ x.property)

omit a in
lemma commute (h : IsCGWH Q) (k : ℕ) : u G k ≫ v G h (k+1) = v G h k := by
  rw [u,v,compose]
  rfl

omit a in
lemma last (h : IsCGWH Q) (k : ℕ) (hk : 2*n-1 ≤ k) : IsIso (v G h k) := by
  have hv : ∀ x : Q, x ∈ G.X k := by rw [G.finish k hk]; exact fun _ => Set.mem_univ _
  let g : BasedMap Q (layer G k).val := ⟨⟨fun x => ⟨x,hv x⟩,
    continuous_id.subtype_mk hv⟩,rfl⟩
  let e : X G k ≅ spectrum ⟨Q,h⟩ :=
    ⟨v G h k,stable (X := ⟨Q,h⟩) (Y := layer G k) g,
    (compose (U := layer G k) (V := ⟨Q,h⟩) (W := layer G k) (into G k) g).trans
      (identity (U := layer G k)),
    (compose (U := ⟨Q,h⟩) (V := layer G k) (W := ⟨Q,h⟩) g (into G k)).trans
      (identity (U := ⟨Q,h⟩))⟩
  exact e.isIso_hom
end Basic

namespace Glue
omit a
open Topology
variable {n : ℕ} {Q : BasedSpace.{0}} (G : Diagram n Q)

include G in
lemma cg : IsCGWH Q := by
  let k := 2*n-1
  have hv : ∀ x : Q, x ∈ G.X k := by rw [G.finish k le_rfl]; exact fun _ => Set.mem_univ _
  let g : C(Q,(layer G k).val) := ⟨fun x => ⟨x,hv x⟩, continuous_id.subtype_mk hv⟩
  have : UCompactlyGeneratedSpace.{0} (layer G k).val := (G.cg k).1
  constructor
  · apply uCompactlyGeneratedSpace_of_isClosed
    intro s hs
    have e : IsClosed ((into G k).hom ⁻¹' s) :=
      UCompactlyGeneratedSpace.isClosed fun T f => hs T ((into G k).hom.comp f)
    exact e.preimage g.continuous
  · intro T f b
    convert (G.cg k).2 T (g.comp f) (g.comp b) using 1
    ext t
    exact ⟨fun he => congrArg g he,fun he => congrArg Subtype.val he⟩

lemma closed_image {Z : BasedSpace.{0}} (h : IsCGWH Z)
    {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (f : C(K,Z)) {s : Set K} (hs : IsClosed s) : IsClosed (f '' s) := by
  have := h.1
  apply UCompactlyGeneratedSpace.isClosed
  intro T g
  have e := h.2 (CompHaus.of (T × K)) (g.comp ⟨Prod.fst,continuous_fst⟩)
    (f.comp ⟨Prod.snd,continuous_snd⟩)
  have r : g ⁻¹' (f '' s) = Prod.fst '' ({z : T × K | g z.1 = f z.2} ∩ Prod.snd ⁻¹' s) := by
    ext t
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨(t,x),⟨he.symm,hx⟩,rfl⟩
    · rintro ⟨⟨y,x⟩,⟨he,hx⟩,rfl⟩
      exact ⟨x,hx,he.symm⟩
  rw [r]
  exact ((e.inter (hs.preimage continuous_snd)).isCompact.image continuous_fst).isClosed

variable (k : ℕ)
local instance idxTop (m d : ℕ) : TopologicalSpace (CellIndex m d) := ⊥
abbrev Pieces := (G.X k) ⊕ (CellIndex n (k+1) × Disk (k+1))
def glue : Pieces G k → G.X (k+1) :=
  Sum.elim (incl G k) fun z => G.cell k z.1 z.2

lemma surj : Function.Surjective (glue G k) := by
  intro y
  by_cases hy : y.val ∈ G.X k
  · exact ⟨.inl ⟨_,hy⟩,rfl⟩
  obtain ⟨z,_,hz⟩ := (G.interiors k).2.2 (show y.val ∈ G.X (k+1) \ G.X k from ⟨y.property,hy⟩)
  exact ⟨.inr z,Subtype.ext hz⟩

lemma quotient : IsQuotientMap (glue G k) := by
  apply IsClosedMap.isQuotientMap _ _ (surj G k)
  · intro s hs
    have e : glue G k '' s = {y : G.X (k+1) | y.val ∈
        Subtype.val '' (Sum.inl ⁻¹' s : Set (G.X k))} ∪
        ⋃ i, G.cell k i '' {x | Sum.inr (i,x) ∈ s} := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        cases x with
        | inl x => exact .inl ⟨x,hx,rfl⟩
        | inr z => exact .inr (Set.mem_iUnion.mpr ⟨z.1,z.2,hx,rfl⟩)
      · rintro (⟨x,hx,he⟩|h)
        · exact ⟨.inl x,hx,Subtype.ext he⟩
        · obtain ⟨i,x,hx,rfl⟩ := Set.mem_iUnion.mp h
          exact ⟨.inr (i,x),hx,rfl⟩
    rw [e]
    refine IsClosed.union (((G.closed k).isClosedEmbedding_subtypeVal.isClosedMap _ (hs.preimage continuous_inl)).preimage
      continuous_subtype_val) (isClosed_iUnion_of_finite fun i => ?_)
    have : CompactSpace (Disk (k+1)) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact closed_image (G.cg (k+1)) (G.cell k i)
      (hs.preimage (continuous_inr.comp (continuous_const.prodMk continuous_id)))
  · apply continuous_sum_dom.mpr
    refine ⟨(incl G k).hom.continuous,?_⟩
    let : TopologicalSpace (CellIndex n (k+1)) := ⊥
    have : DiscreteTopology (CellIndex n (k+1)) := ⟨rfl⟩
    exact (continuous_of_discreteTopology (f := G.cell k) |>.comp continuous_fst).eval continuous_snd

lemma cell_edge (j : CellIndex n (k+1)) (x : edge (k+1)) :
    G.cell k j x.val = incl G k (G.a k j x) := Subtype.ext (G.attach k j x)

lemma ext {Z : Type} {f g : G.X (k+1) → Z} (h : ∀ x, f (incl G k x) = g (incl G k x))
    (b : ∀ i x, f (G.cell k i x) = g (G.cell k i x)) : ∀ x, f x = g x := by
  intro x
  obtain ⟨x,rfl⟩ := surj G k x
  cases x with
  | inl y => exact h y
  | inr z => exact b _ _

lemma extend {Z : Type} [TopologicalSpace Z] (f : C(G.X k,Z))
    (b : CellIndex n (k+1) → C(Disk (k+1),Z))
    (e : ∀ i (x : edge (k+1)), b i x.val = f (G.a k i x)) :
    ∃ g : C(G.X (k+1),Z), (∀ x, g (incl G k x) = f x) ∧
      ∀ i x, g (G.cell k i x) = b i x := by
  have : DiscreteTopology (CellIndex n (k+1)) := ⟨rfl⟩
  let F : C(Pieces G k,Z) := ⟨Sum.elim f (fun z => b z.1 z.2),
    continuous_sum_dom.mpr ⟨f.continuous,
      ((continuous_of_discreteTopology (f := b)).comp continuous_fst).eval continuous_snd⟩⟩
  have old (z : Pieces G k) (y : G.X k) (hy : glue G k z = incl G k y) : F z = f y := by
    rcases z with x|⟨i,x⟩
    · exact congrArg f (Subtype.ext (congrArg (fun z : G.X (k+1) => z.val) hy))
    · have hx : x ∈ edge (k+1) := by
        by_contra hn
        have H := (G.interiors k).1 (show (i,x) ∈ {z : CellIndex n (k+1) × Disk (k+1) | z.2 ∉ edge (k+1)} from hn)
        apply H.2
        change (glue G k (.inr (i,x))).val ∈ _
        rw [hy]
        exact y.property
      exact (e i ⟨x,hx⟩).trans (congrArg f (Subtype.ext
        ((G.attach k i ⟨x,hx⟩).symm.trans (congrArg Subtype.val hy))))
  have he : Function.FactorsThrough F (glue G k) := by
    intro x y h
    by_cases hx : (glue G k x).val ∈ G.X k
    · exact (old x ⟨_,hx⟩ rfl).trans (old y _ h.symm).symm
    have hy : (glue G k y).val ∉ G.X k := by rwa [← h]
    have new (z : Pieces G k) (hz : (glue G k z).val ∉ G.X k) :
        ∃ w : CellIndex n (k+1) × Disk (k+1), z = .inr w ∧ w.2 ∉ edge (k+1) := by
      rcases z with u|⟨i,u⟩
      · exact (hz u.property).elim
      refine ⟨(i,u),rfl,fun hu => hz ?_⟩
      change (G.cell k i u).val ∈ _
      rw [G.attach k i ⟨u,hu⟩]
      exact (G.a k i _).property
    obtain ⟨v,rfl,hv⟩ := new x hx
    obtain ⟨w,rfl,hw⟩ := new y hy
    have eq : v = w := (G.interiors k).2.1 hv hw (congrArg Subtype.val h)
    rw [eq]
  let q : C(Pieces G k,G.X (k+1)) := ⟨glue G k,(quotient G k).continuous⟩
  have hq : IsQuotientMap q := quotient G k
  have fac (x) : hq.lift F he (q x) = F x := DFunLike.congr_fun (hq.lift_comp F he) x
  exact ⟨hq.lift F he,fun x => fac (.inl x),fun i x => fac (.inr (i,x))⟩
end Glue

namespace Polar
omit a
open scoped unitInterval
open Topology
variable (d : ℕ) [NeZero d]
omit [NeZero d] in
lemma bound (x : Disk d) : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property

def ray : C(I × Rim d,Disk d) :=
  ⟨fun z => ⟨(1-(z.1 : ℝ)) • z.2.val.val,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr z.1.property.2),
      show ‖z.2.val.val‖ = 1 from z.2.property,mul_one]
    exact sub_le_self _ z.1.property.1⟩,by
      apply Continuous.subtype_mk
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))⟩

lemma ray_zero (x : Rim d) : ray d (0,x) = x.val := Subtype.ext (by simp [ray])
lemma size (t : I) (x : Rim d) : ‖(ray d (t,x)).val‖ = 1-(t : ℝ) := by
  change ‖(1-(t : ℝ)) • x.val.val‖ = _
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.property.2),
    show ‖x.val.val‖ = 1 from x.property,mul_one]
lemma onto : Function.Surjective (ray d) := by
  intro x
  by_cases h : x.val = 0
  · exact ⟨(1,corner d),Subtype.ext (by simp [ray,h])⟩
  have h' := norm_ne_zero_iff.mpr h
  have e : ‖‖x.val‖⁻¹ • x.val‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h']
  let y : Rim d := ⟨⟨_,by rw [Metric.mem_closedBall,dist_zero_right]; exact e.le⟩,e⟩
  let t : I := ⟨1-‖x.val‖,sub_nonneg.mpr (bound d x),sub_le_self _ (norm_nonneg _)⟩
  refine ⟨(t,y),Subtype.ext ?_⟩
  change (1-(1-‖x.val‖)) • ‖x.val‖⁻¹ • x.val = _
  rw [sub_sub_cancel,smul_inv_smul₀ h']

lemma descend {Z : Type} [TopologicalSpace Z] (f : C(I × Rim d,Z))
    (h : ∀ x y, f (1,x) = f (1,y)) :
    ∃ g : C(Disk d,Z), ∀ z, g (ray d z) = f z := by
  have : CompactSpace (Disk d) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace (Rim d) := isCompact_iff_compactSpace.mp
    (show IsCompact (edge d) from (isClosed_eq continuous_subtype_val.norm continuous_const).isCompact)
  have q := (ray d).continuous.isClosedMap.isQuotientMap (ray d).continuous (onto d)
  have e : Function.FactorsThrough f (ray d) := by
    rintro ⟨t,x⟩ ⟨s,y⟩ he
    have r := congrArg (fun z : Disk d => ‖z.val‖) he
    change ‖(ray d (t,x)).val‖ = ‖(ray d (s,y)).val‖ at r
    rw [size,size] at r
    have et : t = s := Subtype.ext (by linarith)
    subst s
    by_cases ht : (1:ℝ) - t = 0
    · have ht' : t = 1 := Subtype.ext (sub_eq_zero.mp ht).symm
      subst t
      exact h x y
    have eq : x = y := Subtype.ext (Subtype.ext
      (smul_right_injective _ ht (congrArg (fun z : Disk d => z.val) he)))
    rw [eq]
  exact ⟨q.lift f e,fun z => DFunLike.congr_fun (q.lift_comp f e) z⟩

def slide : C(Disk d × I,Disk d) :=
  ⟨fun z => ⟨z.1.val + (z.2.val * (1-‖z.1.val‖)) • (1 : Fin d → ℝ),by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (norm_add_le _ _).trans
    have h := sub_nonneg.mpr (bound d z.1)
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg z.2.property.1 h),norm_one,mul_one]
    linarith [mul_le_of_le_one_left h z.2.property.2]⟩,by
    apply Continuous.subtype_mk
    fun_prop⟩

lemma start (x : Disk d) : slide d (x,0) = x := Subtype.ext (by simp [slide])
lemma fixed (x : Rim d) (t : I) : slide d (x.val,t) = x.val :=
  Subtype.ext (by simp [slide,show ‖x.val.val‖ = 1 from x.property])

lemma on_base (u t : I) :
    slide d (ray d (u,corner d),t) = ray d (⟨(1-t.val)*u.val,
      mul_nonneg (sub_nonneg.mpr t.property.2) u.property.1,
      (mul_le_of_le_one_left u.property.1 (sub_le_self _ t.property.1)).trans u.property.2⟩,corner d) := by
  apply Subtype.ext
  change (1-u.val) • (1 : Fin d → ℝ) + (t.val * (1-‖(ray d (u,corner d)).val‖)) • 1 =
    (1-(1-t.val)*u.val) • (1 : Fin d → ℝ)
  rw [size,← add_smul]
  congr 1
  ring

def cone : C(I × Rim d,Disk d) :=
  ⟨fun z => slide d (ray d z,1),(slide d).continuous.comp ((ray d).continuous.prodMk continuous_const)⟩
lemma bottom (x : Rim d) : cone d (0,x) = x.val := by
  change slide d (ray d (0,x),1) = _
  rw [ray_zero,fixed]
lemma top (x : Rim d) : cone d (1,x) = (corner d).val := by
  apply Subtype.ext
  simp [cone,slide,ray,corner]
lemma base (t : I) : cone d (t,corner d) = (corner d).val := by
  change slide d (ray d (t,corner d),1) = _
  rw [on_base]
  simp [ray]
end Polar

namespace Models
omit a
open scoped unitInterval
open Polar
variable {J : Type} {d : ℕ} [NeZero d] {R Y Z : BasedSpace.{0}}
abbrev paths (T : BasedSpace.{0}) := based C(I,T) (ContinuousMap.const I T.point)

def Pins (r : Prop) (b : C(Disk d,Y)) : Prop :=
  r → ∀ t, b (ray d (t,corner d)) = Y.point

structure Model (f : J → BasedMap (Rim d) R) (Y : BasedSpace.{0}) (r : Prop) where
  old : BasedMap R Y
  disk : J → C(Disk d,Y)
  edge_eq : ∀ j (x : Rim d), disk j x.val = old (f j x)
  pin : ∀ j, Pins r (disk j)
  extend : ∀ {Z : BasedSpace.{0}} (g : BasedMap R Z) (b : J → C(Disk d,Z)),
    (∀ j (x : Rim d), b j x.val = g (f j x)) → (∀ j, Pins r (b j)) →
    ∃ u : BasedMap Y Z, (∀ x, u (old x) = g x) ∧ ∀ j x, u (disk j x) = b j x
  cover : ∀ y : Y, (∃ x, old x = y) ∨ ∃ j x, disk j x = y

variable {f : J → BasedMap (Rim d) R} {r s : Prop}

lemma deform (M : Model f Y r) (u : BasedMap Y Y)
    (hu : ∀ x, u (M.old x) = M.old x)
    (hb : ∀ j x, u (M.disk j x) = M.disk j (slide d (x,1))) :
    (BasedMap.id Y).hom.HomotopicRel u.hom {Y.point} := by
  let g : BasedMap R (paths Y) :=
    ⟨⟨fun x => ContinuousMap.const _ (M.old x),by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact M.old.hom.continuous.comp continuous_fst⟩,
      ContinuousMap.ext fun _ => M.old.point_eq⟩
  let b : J → C(Disk d,paths Y) := fun j => ((M.disk j).comp (slide d)).curry
  have he (j) (x : Rim d) : b j x.val = g (f j x) := by
    apply ContinuousMap.ext
    intro t
    change M.disk j (slide d (x.val,t)) = M.old (f j x)
    rw [fixed,M.edge_eq]
  have hp (j) : Pins r (b j) := by
    intro hr t
    apply ContinuousMap.ext
    intro l
    change M.disk j (slide d (ray d (t,corner d),l)) = Y.point
    rw [on_base]
    exact M.pin j hr _
  obtain ⟨w,hw,hc⟩ := M.extend g b he hp
  let ev : paths Y → I → Y := fun p => (show C(I,Y) from p)
  have cw : Continuous (fun x : Y => (show C(I,Y) from w x)) := w.hom.continuous
  let H : C(I × Y,Y) := ⟨fun p => ev (w p.2) p.1,(cw.comp continuous_snd).eval continuous_fst⟩
  refine ⟨⟨⟨H,?_,?_⟩,?_⟩⟩
  · intro y
    change ev (w y) 0 = y
    rcases M.cover y with ⟨x,rfl⟩|⟨j,x,rfl⟩
    · rw [hw]; rfl
    · rw [hc]
      exact congrArg (M.disk j) (start d x)
  · intro y
    change ev (w y) 1 = u y
    rcases M.cover y with ⟨x,rfl⟩|⟨j,x,rfl⟩
    · rw [hw,hu]; rfl
    · rw [hc,hb]; rfl
  · rintro t y (hy : y = _)
    subst y
    change ev (w Y.point) t = _
    rw [w.point_eq]
    rfl

lemma compare {U V : Spaces.Objects.{0}} (M : Model f U.val False) (N : Model f V.val True) :
    ∃ e : spectrum U ≅ spectrum V, ∃ g : BasedMap V.val U.val,
      (∀ x, g (N.old x) = M.old x) ∧
      (∀ j z, g (N.disk j (ray d z)) = M.disk j (cone d z)) ∧
      e.inv = stable (X := V) (Y := U) g := by
  obtain ⟨p,hp,hd⟩ := M.extend N.old N.disk N.edge_eq (fun _ h => h.elim)
  let b : J → C(Disk d,U.val) := fun j =>
    (M.disk j).comp ⟨fun x => slide d (x,1),(slide d).continuous.comp (continuous_id.prodMk continuous_const)⟩
  have he (j) (x : Rim d) : b j x.val = M.old (f j x) := by
    change M.disk j (slide d (x.val,1)) = _
    rw [fixed,M.edge_eq]
  have ht (j) : Pins True (b j) := by
    intro _ t
    change M.disk j (cone d (t,corner d)) = _
    rw [base,M.edge_eq]
    exact (M.old.comp (f j)).point_eq
  obtain ⟨g,hg,hb⟩ := N.extend M.old b he ht
  have h₁ := deform M (g.comp p) (fun x => (congrArg g.hom (hp x)).trans (hg x))
    (fun j x => (congrArg g.hom (hd j x)).trans (hb j x))
  have h₂ := deform N (p.comp g) (fun x => (congrArg p.hom (hg x)).trans (hp x))
    (fun j x => (congrArg p.hom (hb j x)).trans (hd j (slide d (x,1))))
  refine ⟨⟨stable (X := U) (Y := V) p,stable (X := V) (Y := U) g,?_,?_⟩,g,hg,
    fun j z => hb j (ray d z),rfl⟩
  · unfold stable
    rw [← L.map_comp,← L.map_id]
    exact free_eq (X := U) (Y := U) _ _ h₁.symm
  · unfold stable
    rw [← L.map_comp,← L.map_id]
    exact free_eq (X := V) (Y := V) _ _ h₂.symm

lemma reduced (o : BasedMap R Y) (c : J → C(I × Rim d,Y))
    (fit : ∀ j, Attachments.Fits (f j) o (c j))
    (cov : ∀ y : Y, (∃ x, o x = y) ∨ ∃ j x, c j x = y)
    (extend : ∀ {Z : BasedSpace.{0}} (g : BasedMap R Z) (H : J → C(I × Rim d,Z)),
      (∀ j, Attachments.Fits (f j) g (H j)) →
        ∃ u : BasedMap Y Z, (∀ x, u (o x) = g x) ∧ ∀ j p, u (c j p) = H j p) :
    ∃ N : Model f Y True, N.old = o ∧ ∀ j z, N.disk j (ray d z) = c j z := by
  choose b hb using fun j => descend d (c j) fun x y =>
    ((fit j).2.1 x).trans ((fit j).2.1 y).symm
  refine ⟨⟨o,b,?_,?_,?_,?_⟩,rfl,hb⟩
  · intro j x
    rw [← ray_zero d x,hb]
    exact (fit j).1 x
  · intro j _ t
    rw [hb]
    exact (fit j).2.2 t
  · intro Z g a ha hp
    obtain ⟨u,hu,hc⟩ := extend g (fun j => (a j).comp (ray d)) (by
      intro j
      refine ⟨fun x => ?_,fun x => ?_,fun t => hp j trivial t⟩
      · rw [ContinuousMap.comp_apply,ray_zero,ha]
      · have eq : ray d (1,x) = ray d (1,corner d) := Subtype.ext (by simp [ray])
        rw [ContinuousMap.comp_apply,eq]
        exact hp j trivial 1)
    refine ⟨u,hu,fun j x => ?_⟩
    obtain ⟨z,rfl⟩ := onto d x
    rw [hb]
    exact hc _ _
  · intro y
    rcases cov y with h|⟨j,x,rfl⟩
    · exact .inl h
    exact .inr ⟨j,_,hb j x⟩

variable {n : ℕ} {Q : BasedSpace.{0}} (G : Diagram n Q) (k : ℕ)
def ordinary : Model (G.a k) (layer G (k+1)).val False where
  old := incl G k
  disk := G.cell k
  edge_eq := Glue.cell_edge G k
  pin _ h := h.elim
  extend := by
    intro Z g b he _
    obtain ⟨u,hu,hb⟩ := Glue.extend G k g.hom b he
    exact ⟨⟨u,(hu (layer G k).val.point).trans g.point_eq⟩,hu,hb⟩
  cover y := by
    obtain ⟨x,rfl⟩ := Glue.surj G k y
    rcases x with x|⟨j,x⟩
    · exact .inl ⟨x,rfl⟩
    · exact .inr ⟨j,x,rfl⟩

abbrev W := wedgeSpace (fun _ : CellIndex n (k+1) => Rim (k+1))
abbrev F : BasedMap (W (n := n) k) (layer G k).val := Bouquet.combine (G.a k)

lemma coneModel :
    ∃ N : Model (G.a k) (mappingCone (F G k)) True, N.old = coneInclusion (F G k) ∧
      ∀ j z, N.disk j (ray (k+1) z) =
        coneCylinder (F G k) (z.1,wedgeInclusion (fun _ => Rim (k+1)) j z.2) := by
  let T := Attachments.wedgeGluing (F G k)
  apply reduced T.base T.cyl (fun j => T.fits j (Finset.mem_univ _))
  · intro y
    obtain ⟨x,rfl⟩ := Quot.exists_rep (r := coneRel (F G k)) y
    rcases x with x|⟨t,w⟩
    · exact .inl ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := Quot.exists_rep (r := wedgeRel
      (fun _ : CellIndex n (k+1) => Rim (k+1))) w
    rcases x with ⟨⟩|⟨j,x⟩
    · exact .inl ⟨_,(coneCylinder_point (F G k) t).symm⟩
    · exact .inr ⟨j,(t,x),rfl⟩
  · intro Z g H h
    obtain ⟨u,hu,hc⟩ := T.extend g H (fun j _ => h j)
    exact ⟨u,hu,fun j => hc j (Finset.mem_univ _)⟩

abbrev pt := based Unit ()
abbrev triv (d : ℕ) [NeZero d] : Unit → BasedMap (Rim d) pt := fun _ => BasedMap.const _ _

def quotientModel (d : ℕ) [NeZero d] : Model (triv d) (BallSphere d) False where
  old := BasedMap.const _ _
  disk _ := diskMap d
  edge_eq _ x := Quotient.sound (.inr ⟨x.property,(corner d).property⟩)
  pin _ h := h.elim
  extend := by
    intro Z g b he _
    have h : ∀ x y, (collapse d).r x y → b () x = b () y := by
      rintro x y (rfl|⟨hx,hy⟩)
      · rfl
      exact (he () ⟨x,hx⟩).trans (he () ⟨y,hy⟩).symm
    let u : C(BallSphere d,Z) :=
      ⟨Quotient.lift (b ()) h,continuous_quot_lift _ (b ()).continuous⟩
    exact ⟨⟨u,(he () (corner d)).trans g.point_eq⟩,fun _ => he () (corner d),fun _ _ => rfl⟩
  cover y := by
    obtain ⟨x,rfl⟩ := Quotient.exists_rep (s := collapse d) y
    exact .inr ⟨(),x,rfl⟩

lemma suspensionModel (d : ℕ) [NeZero d] :
    ∃ N : Model (triv d) (suspension (Rim d)) True,
      ∀ j z, N.disk j (ray d z) = suspMk (Rim d) z.1 z.2 := by
  let c : Unit → C(I × Rim d,suspension (Rim d)) := fun _ => ⟨_,continuous_suspMk _⟩
  have h : ∀ j, Attachments.Fits (triv d j) (BasedMap.const _ _) (c j) :=
    fun _ => ⟨Cofiber.susZero _,Cofiber.susOne _,Cofiber.susPt _⟩
  have cov : ∀ y : suspension (Rim d), (∃ x, (BasedMap.const pt (suspension (Rim d))) x = y) ∨
      ∃ j x, c j x = y := Cofiber.susInd _ fun t x => .inr ⟨(),(t,x),rfl⟩
  suffices e : ∀ {Z : BasedSpace.{0}} (g : BasedMap pt Z) (H : Unit → C(I × Rim d,Z)),
      (∀ j, Attachments.Fits (triv d j) g (H j)) →
        ∃ u : BasedMap (suspension (Rim d)) Z, (∀ _ : pt, u (suspension (Rim d)).point = g ()) ∧
          ∀ j p, u (c j p) = H j p by
    obtain ⟨N,_,hn⟩ := reduced _ c h cov e
    exact ⟨N,hn⟩
  intro Z g H he
  have b : ∀ p : I × Rim d, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = (Rim d).point → H () p = Z.point := by
    rintro ⟨t,x⟩ (ht|ht|hx)
    · change t = 0 at ht
      subst t
      exact ((he ()).1 x).trans g.point_eq
    · change t = 1 at ht
      subst t
      exact (he ()).2.1 x
    · change x = _ at hx
      rw [hx]
      exact (he ()).2.2 t
  exact ⟨suspDesc (H ()) b,fun _ => ((suspDesc (H ()) b).point_eq.trans g.point_eq.symm),
    fun _ _ => rfl⟩

abbrev sus (U : Spaces.Objects.{0}) : Spaces.Objects.{0} :=
  ⟨suspension U.val,suspension_isCGWH _ U.property⟩

lemma ballIso :
    ∃ (e : spectrum (ball G k) ≅ spectrum (sus (rim G k)))
      (g : BasedMap (suspension (Rim (k+1))) (BallSphere (k+1))),
      (∀ t x, g (suspMk _ t x) = diskMap (k+1) (cone (k+1) (t,x))) ∧
      e.inv = stable (X := sus (rim G k)) (Y := ball G k) g := by
  obtain ⟨N,hN⟩ := suspensionModel (k+1)
  obtain ⟨e,g,_,hc,hg⟩ := compare (U := ball G k) (V := sus (rim G k)) (quotientModel _) N
  refine ⟨e,g,fun t x => ?_,hg⟩
  exact (congrArg g.hom (hN () (t,x)).symm).trans (hc () (t,x))

abbrev bouquet (w : IsCGWH (W (n := n) k)) : Spaces.Objects.{0} := ⟨W (n := n) k,w⟩
abbrev Cobj (h : IsCGWH (mappingCone (F G k))) : Spaces.Objects.{0} := ⟨_,h⟩

lemma stageIso (h : IsCGWH (mappingCone (F G k))) :
    ∃ (e : X G (k+1) ≅ spectrum (Cobj G k h)) (g : BasedMap (mappingCone (F G k)) (layer G (k+1)).val),
      (∀ x, g (coneInclusion (F G k) x) = incl G k x) ∧
      (∀ j t x, g (coneCylinder (F G k) (t,wedgeInclusion (fun _ => Rim (k+1)) j x)) =
        G.cell k j (cone (k+1) (t,x))) ∧
      e.inv = stable (X := Cobj G k h) (Y := layer G (k+1)) g := by
  obtain ⟨N,ho,hN⟩ := coneModel G k
  obtain ⟨e,g,ha,hc,hg⟩ := compare (U := layer G (k+1)) (V := Cobj G k h) (ordinary G k) N
  rw [ho] at ha
  exact ⟨e,g,ha,fun j t x => (congrArg g.hom (hN j (t,x)).symm).trans (hc j (t,x)),hg⟩
end Models

namespace Round
omit a
open scoped unitInterval OnePoint
open Topology JointGeometry.StableExact
open private sphereStageCW sphereStageCW_space sphereIdentityLoop_eq_point
  sphereIdentityLoop_fibers sphereIdentityLoop_surj_or_point
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
open private wedgeSpace_isCGWH from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges
open Set
abbrev Interval := Ioo (0 : ℝ) 1
def param : ℝ ≃ₜ Interval :=
  (orderIsoIooNegOneOne ℝ).toHomeomorph.trans
    { toFun := fun x => ⟨(x.val+1)/2,by constructor <;> linarith [x.property.1,x.property.2]⟩
      invFun := fun x => ⟨2*x.val-1,by constructor <;> linarith [x.property.1,x.property.2]⟩
      left_inv := fun x => Subtype.ext (by dsimp; ring)
      right_inv := fun x => Subtype.ext (by dsimp; ring)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

abbrev innerI (x : Interval) : I := ⟨x.val,x.property.1.le,x.property.2.le⟩
lemma innerOpen : IsOpenEmbedding innerI := by
  apply (isOpenEmbedding_iff _).mpr
  refine ⟨IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
    IsEmbedding.subtypeVal,?_⟩
  have h : range innerI = (Subtype.val : I → ℝ) ⁻¹' Interval := by
    ext t
    exact ⟨by rintro ⟨x,rfl⟩; exact x.property,fun hx => ⟨⟨_,hx⟩,rfl⟩⟩
  rw [h]
  exact isOpen_Ioo.preimage continuous_subtype_val

abbrev Stage (k : ℕ) := sphereSpectrum.{0}.stage k
abbrev V (k : ℕ) := Fin k → ℝ

lemma compactStage (k : ℕ) : CompactSpace (Stage k) := by
  have h : (univ : Set (Stage k)) = insert (Stage k).point (range (sphereIdentityLoop k).val) := by
    ext x
    exact iff_of_true (mem_univ x) (sphereIdentityLoop_surj_or_point k x)
  exact isCompact_univ_iff.mp (by rw [h]; exact
    (isCompact_range (sphereIdentityLoop k).val.continuous).insert _)

lemma stageOne (k : ℕ) : ∃ e : OnePoint (V k) ≃ₜ Stage k, e ∞ = (Stage k).point := by
  have : T2Space (Stage k) := by
    unfold Stage
    rw [← sphereStageCW_space]
    exact (sphereStageCW k).hausdorff
  have := compactStage k
  let b := (sphereIdentityLoop.{0} k).val
  let p := (Stage k).point
  let i : (Fin k → Interval) → (Fin k → I) := Pi.map fun _ => innerI
  have hi : IsOpenEmbedding i := IsOpenEmbedding.piMap fun _ => innerOpen
  have hn (x : Fin k → Interval) : i x ∉ Cube.boundary (Fin k) := by
    rintro ⟨j,h|h⟩
    · exact (x j).property.1.ne (congrArg Subtype.val h.symm)
    · exact (x j).property.2.ne (congrArg Subtype.val h)
  have hne (x) : b (i x) ≠ p := fun h => hn x (sphereIdentityLoop_eq_point k _ h)
  have inj (x y) (h : b (i x) = b y) : i x = y :=
    (sphereIdentityLoop_fibers k _ _ h).resolve_right fun r => hn x r.1
  have onto (y : Stage k) (hy : y ≠ p) : ∃ x, b (i x) = y := by
    obtain ⟨z,rfl⟩ := (sphereIdentityLoop_surj_or_point k y).resolve_left hy
    have h : z ∉ Cube.boundary (Fin k) := fun h => hy (GenLoop.boundary (sphereIdentityLoop k) z h)
    have hz (j) : (z j).val ∈ Interval := by
      refine ⟨(z j).property.1.lt_of_ne fun e => h ⟨j,.inl (Subtype.ext e.symm)⟩,
        (z j).property.2.lt_of_ne fun e => h ⟨j,.inr (Subtype.ext e)⟩⟩
    exact ⟨fun j => ⟨_,hz j⟩,rfl⟩
  have op : IsOpenMap (b ∘ i) := by
    intro s hs
    have e : (b ∘ i) '' s = (insert p (b '' (i '' s)ᶜ))ᶜ := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩ (h|⟨z,hz,h⟩)
        · exact hne x h
        · exact hz ⟨x,hx,inj x z h.symm⟩
      · intro h
        obtain ⟨x,rfl⟩ := onto y (fun he => h (.inl he))
        by_cases hx : i x ∈ i '' s
        · obtain ⟨z,hz,hz'⟩ := hx
          exact ⟨z,hz,congrArg b hz'⟩
        exact (h (.inr ⟨_,hx,rfl⟩)).elim
    rw [e]
    rw [Set.insert_eq]
    exact (isClosed_singleton.union (b.continuous.isClosedMap _ (hi.isOpenMap _ hs).isClosed_compl)).isOpen_compl
  have he : IsEmbedding (b ∘ i) := (IsOpenEmbedding.of_continuous_injective_isOpenMap
    (b.continuous.comp hi.continuous) (fun x y h => hi.injective (inj x (i y) h)) op).toIsEmbedding
  have hr : range (b ∘ i) = {p}ᶜ := by
    ext y
    exact ⟨by rintro ⟨x,rfl⟩; exact hne x,onto y⟩
  exact ⟨(Homeomorph.piCongrRight (fun _ : Fin k => param)).onePointCongr.trans
    (OnePoint.equivOfIsEmbeddingOfRangeEq p _ he hr),rfl⟩

open NormedSpace Submodule Module
abbrev Eu (k : ℕ) := EuclideanSpace ℝ (Fin (k+1))
abbrev UnitS (k : ℕ) := Metric.sphere (0 : Eu k) 1
lemma euclid (k : ℕ) : Nonempty (Rim (k+1) ≃ₜ UnitS k) := by
  let l := EuclideanSpace.equiv (Fin (k+1)) ℝ
  have h (x : Rim (k+1)) : ‖x.val.val‖ = 1 := x.property
  have hn (x : Rim (k+1)) : l.symm x.val.val ≠ 0 := by
    rw [map_ne_zero_iff _ l.symm.injective]
    exact norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
  have s (x : UnitS k) : ‖x.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using x.property
  have sn (x : UnitS k) : l x.val ≠ 0 := by
    rw [map_ne_zero_iff _ l.injective]
    exact norm_ne_zero_iff.mp (by rw [s]; exact one_ne_zero)
  let f : Rim (k+1) → UnitS k := fun x => ⟨normalize (l.symm x.val.val),by
    rw [Metric.mem_sphere,dist_zero_right]; exact norm_normalize (hn x)⟩
  let g : UnitS k → Rim (k+1) := fun y => ⟨⟨normalize (l y.val),by
    rw [Metric.mem_closedBall,dist_zero_right]; exact (norm_normalize (sn y)).le⟩,norm_normalize (sn y)⟩
  refine ⟨⟨⟨f,g,?_,?_⟩,?_,?_⟩⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    change normalize (l (‖l.symm x.val.val‖⁻¹ • l.symm x.val.val)) = x.val.val
    rw [map_smul,l.apply_symm_apply,normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hn x))),
      normalize_eq_self_of_norm_eq_one (h x)]
  · intro x
    apply Subtype.ext
    change normalize (l.symm (‖l x.val‖⁻¹ • l x.val)) = x.val
    rw [map_smul,l.symm_apply_apply,normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr (sn x))),
      normalize_eq_self_of_norm_eq_one (s x)]
  · have c : Continuous (fun x : Rim (k+1) => l.symm x.val.val) :=
      l.symm.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact ((c.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hn x)).smul c).subtype_mk _
  · have c : Continuous (fun x : UnitS k => l x.val) := l.continuous.comp continuous_subtype_val
    exact (((c.norm.inv₀ fun x => norm_ne_zero_iff.mpr (sn x)).smul c).subtype_mk _).subtype_mk _

lemma homeo (k : ℕ) : ∃ e : Rim (k+1) ≃ₜ Stage k, e (corner _) = (Stage k).point := by
  obtain ⟨f⟩ := euclid k
  let z := f (corner (k+1))
  have hv : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using z.property
  have hn := norm_ne_zero_iff.mp (show ‖z.val‖ ≠ 0 by rw [hv]; exact one_ne_zero)
  have : Fact (finrank ℝ (Eu k) = finrank ℝ (V k) + 1) := ⟨by simp [Eu,V]⟩
  have h : finrank ℝ (V k) = finrank ℝ (ℝ ∙ z.val)ᗮ := (finrank_orthogonal_span_singleton hn).symm
  let g : V k ≃ₜ (ℝ ∙ z.val)ᗮ :=
    (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq h).some.toHomeomorph
  let b := g.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere hv)
  obtain ⟨e,he⟩ := stageOne k
  refine ⟨f.trans (b.symm.trans e),?_⟩
  change e (b.symm (b ∞)) = _
  rw [b.symm_apply_apply,he]
lemma shifted_succ (n : ℕ) (X : Spc) :
    convenientShift ((n+1 : ℕ) : ℤ) X = forwardShiftFunctor.obj (convenientShift n X) := by
  have ext (U V : Spc) (h : U.obj = V.obj) : U = V := by cases U; cases V; congr
  apply ext
  exact Function.iterate_succ_apply' forwardShift n X.obj

lemma shifted_free (X : Spaces.Objects.{0}) (n : ℕ) :
    let E := (convenientShift n (suspensionSpectrumOf X)).obj
    E.stage 0 = (suspensionSpectrum X.val).stage n ∧ ∀ j, Triangles.invertible (E.structureMap j) := by
  have all (m j : ℕ) :
      let E := (convenientShift m (suspensionSpectrumOf X)).obj
      E.stage j = (suspensionSpectrum X.val).stage (j+m) ∧
        Triangles.invertible (E.structureMap j) := by
    induction m generalizing j with
    | zero => exact ⟨rfl,BasedMap.id _,fun _ => rfl,fun _ => rfl⟩
    | succ m ih =>
      rw [shifted_succ]
      have eq : j+(m+1) = j+1+m := by omega
      rw [eq]
      exact ih (j+1)
  exact ⟨(all n 0).1.trans (by rw [zero_add]),fun j => (all n j).2⟩

open Bouquet
variable {n : ℕ} {Q : BasedSpace.{0}} (G : Diagram n Q) (k : ℕ)

lemma sphereIso : Nonempty (spectrum (rim G k) ≅ D k) := by
  let T := convenientShift k Connectivity.S.{0}
  obtain ⟨h,hs⟩ := shifted_free ⟨Triangles.S0,Connectivity.S.property 0⟩ k
  obtain ⟨e,he⟩ := homeo k
  have w : ∃ b : BasedMap (Rim (k+1)) (T.obj.stage 0), Triangles.invertible b := by
    change T.obj.stage 0 = Stage k at h
    rw [h]
    exact ⟨⟨⟨e,e.continuous⟩,he⟩,⟨⟨e.symm,e.symm.continuous⟩,
      by rw [← he]; exact e.symm_apply_apply _⟩,e.left_inv,e.right_inv⟩
  obtain ⟨b,hb⟩ := w
  let f := suspensionSpectrumExtension (E := T.obj) b
  have hf : IsIso f := Triangles.free_iso b hb hs
  exact ⟨L.mapIso (Triangles.liftIso (A := suspensionSpectrumOf (rim G k)) (B := T) f hf)⟩

lemma goodCW (B : BasedCW.{0}) : Good ⟨B.toBasedSpace,basedCW_isCGWH B⟩ := by
  intro T ht
  obtain ⟨e,he⟩ := JointGeometry.StableModels.suspensionSpectrumAdjunctionOmega B T ht
  constructor
  · intro x
    obtain ⟨q,rfl⟩ := e.surjective x
    induction q using Quotient.inductionOn with
    | _ f => exact ⟨f,(he f).symm⟩
  · intro f g h
    exact Quotient.exact (e.injective ((he f).trans (h.trans (he g).symm)))

lemma goodHomeo {U V : Spaces.Objects.{0}} (e : U.val ≃ₜ V.val)
    (he : e U.val.point = V.val.point) (h : Good V) : Good U := by
  let i : BasedMap U.val V.val := ⟨⟨e,e.continuous⟩,he⟩
  let j : BasedMap V.val U.val := ⟨⟨e.symm,e.symm.continuous⟩,by rw [← he]; exact e.symm_apply_apply _⟩
  intro T ht
  have comp {X Y : Spaces.Objects.{0}} (p : BasedMap X.val Y.val) (g : BasedMap Y.val (T.obj.stage 0)) :
      extended X T (g.comp p) = stable (X := X) (Y := Y) p ≫ extended Y T g := by
    unfold stable extended
    rw [← L.map_comp]
    exact congrArg L.map (ObjectProperty.hom_ext _ (Triangles.free_ext fun _ => rfl))
  constructor
  · intro x
    obtain ⟨f,hf⟩ := (h T ht).1 (stable (X := V) (Y := U) j ≫ x)
    refine ⟨f.comp i,?_⟩
    have hi : j.comp i = BasedMap.id U.val := BasedMap.ext e.left_inv
    rw [comp (Y := V),hf,← Category.assoc,compose,hi,identity,Category.id_comp]
  · intro f g eq
    obtain ⟨H⟩ := (h T ht).2 (f.comp j) (g.comp j)
      (by rw [comp (Y := U),comp (Y := U),eq])
    let K : C(I × U.val,T.obj.stage 0) := ⟨fun z => H (z.1,i z.2),
      H.continuous.comp (continuous_fst.prodMk (i.hom.continuous.comp continuous_snd))⟩
    refine ⟨⟨⟨K,fun x => (H.apply_zero _).trans (congrArg f.hom (e.left_inv x)),
      fun x => (H.apply_one _).trans (congrArg g.hom (e.left_inv x))⟩,?_⟩⟩
    rintro t x (hx : x = _)
    subst x
    exact (H.prop t (i U.val.point) i.point_eq).trans (congrArg f.hom (e.left_inv _))

lemma goodRim : Good (rim G k) := by
  obtain ⟨e,he⟩ := homeo k
  have H : ∃ h : IsCGWH (Stage k), Good ⟨Stage k,h⟩ := by
    unfold Stage
    rw [← sphereStageCW_space]
    exact ⟨_,goodCW _⟩
  obtain ⟨h,hh⟩ := H
  exact goodHomeo (V := ⟨Stage k,h⟩) e he hh

include G in
theorem wedgeCG : IsCGWH (Models.W (n := n) k) :=
  wedgeSpace_isCGWH _ (fun _ => G.rimCG k)
end Round

namespace Bridge
open Models Bouquet Layers
open private suspensionToStableShift from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
open scoped unitInterval
variable {n : ℕ} {Q : BasedSpace.{0}} (G : Diagram n Q) (k : ℕ)
abbrev R (_ : CellIndex n (k+1)) := rim G k
abbrev wedge := whole (R G k) (Round.wedgeCG G k)
abbrev legMap := leg (R G k) (Round.wedgeCG G k)
abbrev inj (j : CellIndex n (k+1)) := wedgeInclusion (fun _ => Rim (k+1)) j

def prune (i : CellIndex n (k+1)) : BasedMap (W (n := n) k) (Rim (k+1)) := by
  classical
  exact combine (fun j => if j = i then BasedMap.id _ else BasedMap.const _ _)

omit a in
lemma own (i : CellIndex n (k+1)) (x) : prune k i (inj k i x) = x := by
  classical
  change (if i = i then BasedMap.id (Rim (k+1)) else BasedMap.const _ _) x = _
  rw [ite_eq_left rfl]
  rfl

omit a in
lemma other (i j : CellIndex n (k+1)) (h : i ≠ j) (x) :
    prune k i (inj k j x) = (Rim (k+1)).point := by
  classical
  change (if j = i then BasedMap.id (Rim (k+1)) else BasedMap.const _ _) x = _
  rw [ite_eq_right h.symm]
  rfl

abbrev pr (i : CellIndex n (k+1)) :=
  stable (X := wedge G k) (Y := rim G k) (prune k i)

lemma total (α : spectrum (rim G k) ≅ D k) :
    ∑ i, (pr G k i ≫ α.hom) ≫ α.inv ≫ legMap G k i = 𝟙 _ := by
  classical
  apply (universal (R G k) (Round.wedgeCG G k) (fun _ => Round.goodRim G k) _).1
  funext j
  dsimp only
  simp only [Category.assoc,Iso.hom_inv_id_assoc,Category.comp_id]
  rw [Preadditive.comp_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · have e : legMap G k j ≫ pr G k j = 𝟙 _ := by
      rw [show legMap G k j = stable (X := rim G k) (Y := wedge G k) (inj k j) from rfl,
        pr,compose,show (prune k j).comp (inj k j) = BasedMap.id _ from BasedMap.ext (own k j),identity]
    rw [← Category.assoc,e,Category.id_comp]
  · intro i _ h
    have e : legMap G k j ≫ pr G k i = 0 := by
      rw [show legMap G k j = stable (X := rim G k) (Y := wedge G k) (inj k j) from rfl,
        pr,compose]
      exact constant (U := rim G k) (V := rim G k) _ (other k i j h)
    rw [← Category.assoc,e,zero_comp]

omit a in
lemma geometry (hc : IsCGWH (mappingCone (F G k)))
    (p : BasedMap (mappingCone (F G k)) (suspension (W (n := n) k)))
    (hp : CofiberSpec.Boundary (F G k) p) :
    ∃ (e : X G (k+1) ≅ spectrum (Cobj G k hc))
      (b : spectrum (ball G k) ≅ spectrum (sus (rim G k))),
      stable (X := layer G k) (Y := Cobj G k hc) (coneInclusion (F G k)) ≫ e.inv = u G k ∧
      ∀ i, stable (X := layer G (k+1)) (Y := ball G k) (G.p k i) ≫ b.hom =
        e.hom ≫ stable (X := Cobj G k hc) (Y := sus (wedge G k)) p ≫
          stable (X := sus (wedge G k)) (Y := sus (rim G k)) (suspMap (prune k i)) := by
  obtain ⟨e,g,go,gc,ge⟩ := stageIso G k hc
  obtain ⟨b,l,hl,bl⟩ := ballIso G k
  refine ⟨e,b,?_,fun i => ?_⟩
  · rw [ge,compose,show g.comp (coneInclusion (F G k)) = incl G k from BasedMap.ext go]
  have eq : (G.p k i).comp g = l.comp ((suspMap (prune k i)).comp p) := by
    apply Attachments.single_ext
    · intro x
      change G.p k i (g (coneInclusion (F G k) x)) =
        (l.comp (suspMap (prune k i))) (p (coneInclusion (F G k) x))
      rw [go,hp.1,BasedMap.point_eq]
      exact G.old k i _ x.property
    · rintro ⟨t,z⟩
      obtain ⟨x,rfl⟩ := Quot.exists_rep (r := wedgeRel
        (fun _ : CellIndex n (k+1) => Rim (k+1))) z
      rcases x with ⟨⟩|⟨j,x⟩
      · change ((G.p k i).comp g) (coneCylinder (F G k) (t,(W (n := n) k).point)) =
          (l.comp ((suspMap (prune k i)).comp p)) (coneCylinder (F G k) (t,(W (n := n) k).point))
        rw [coneCylinder_point,BasedMap.point_eq,BasedMap.point_eq]
      · change G.p k i (g (coneCylinder (F G k) (t,inj k j x))) =
          l (suspMap (prune k i) (p (coneCylinder (F G k) (t,inj k j x))))
        rw [hp.2]
        change G.p k i (g (coneCylinder (F G k) (t,wedgeInclusion (fun _ => Rim (k+1)) j x))) =
          l (suspMk _ t (prune k i (inj k j x)))
        rw [gc]
        by_cases h : i = j
        · subst j
          rw [own,G.own,hl]
        · rw [other k i j h,Cofiber.susPt,l.point_eq,G.other k i j h]
  apply (cancel_epi e.inv).mp
  apply (cancel_mono b.inv).mp
  simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id,Category.comp_id]
  rw [ge,bl,compose,eq,← Category.assoc,compose,compose]

abbrev suspIso (U : Spaces.Objects.{0}) :=
  suspensionSpectrumOf (sus U) ≅ convenientSuspension (suspensionSpectrumOf U)

omit a in
lemma natural {U V : Spaces.Objects.{0}} (s : suspIso U) (t : suspIso V)
    (hs : ∀ x, s.hom.hom.level 0 x = x) (ht : ∀ x, t.hom.hom.level 0 x = x)
    (f : BasedMap U.val V.val) :
    stable (X := sus U) (Y := sus V) (suspMap f) ≫ (L.mapIso t).hom ≫
      (suspensionToStableShift.app (suspensionSpectrumOf V)).hom =
      (L.mapIso s).hom ≫ (suspensionToStableShift.app (suspensionSpectrumOf U)).hom ≫
        E.functor.map (stable (X := U) (Y := V) f) := by
  let g := freeMap (X := U) (Y := V) f
  have e : freeMap (X := sus U) (Y := sus V) (suspMap f) ≫ t.hom =
      s.hom ≫ convenientSuspendedMap g := by
    apply ObjectProperty.hom_ext _
    apply Triangles.free_ext
    intro x
    change t.hom.hom.level 0 (suspMap f x) = suspMap f (s.hom.hom.level 0 x)
    rw [hs,ht]
  have h : (suspensionToStableShift.app (suspensionSpectrumOf U)).hom ≫ E.functor.map (L.map g) =
      L.map (convenientSuspendedMap g) ≫ (suspensionToStableShift.app (suspensionSpectrumOf V)).hom :=
    (suspensionToStableShift.hom.naturality g).symm
  simp only [stable,Functor.mapIso_hom]
  rw [h,← Category.assoc,← Category.assoc,← L.map_comp,e,L.map_comp]

abbrev mapF := freeMap (X := wedge G k) (Y := layer G k) (F G k)

lemma step (α : spectrum (rim G k) ≅ D k) :
    (CompactSpec.Cell (X G k) → CompactSpec.Cell (X G (k+1))) ∧
    ∃ (β : spectrum (ball G k) ≅ D ((k+1 : ℕ) : ℤ))
      (T : Layer n k (X G k) (X G (k+1))),
      T.inc = u G k ∧ (∀ i, T.attach i = A G k α i) ∧ ∀ i, T.proj i = P G k β i := by
  obtain ⟨hc,p,hp,s,c,hs,hi,hb⟩ := Triangles.freeCofiber (X := wedge G k) (Y := layer G k) (F G k)
  obtain ⟨e,b,he,hb'⟩ := geometry G k hc p hp
  constructor
  · intro h
    refine .iso ?_ e.symm
    exact Attachments.finite (A := layer G k) (B := Cobj G k hc) (R G k)
      (fun _ => ⟨Connectivity.S,k,rfl,⟨α⟩⟩) _
      (Attachments.wedgeGluing (S := fun j => (R G k j).val) (F G k)) h
  obtain ⟨_,_,_,t,_,ht,_,_⟩ := Triangles.freeCofiber (X := rim G k) (Y := rim G k)
    (BasedMap.id _)
  let β := b ≪≫ L.mapIso t ≪≫ suspensionToStableShift.app (suspensionSpectrumOf (rim G k)) ≪≫
    E.functor.mapIso α ≪≫ Layer.up k
  let T : Layer n k (X G k) (X G (k+1)) :=
    { U := suspensionSpectrumOf (wedge G k)
      V := suspensionSpectrumOf (layer G k)
      f := mapF G k
      src := Iso.refl _
      tgt := e ≪≫ L.mapIso c
      ι := fun i => α.inv ≫ legMap G k i
      π := fun i => pr G k i ≫ α.hom
      total := total G k α }
  refine ⟨β,T,?_,?_,?_⟩
  · change 𝟙 _ ≫ L.map (convenientCofiberInclusion (mapF G k)) ≫
      (L.mapIso c).inv ≫ e.inv = _
    rw [Category.id_comp,← hi,L.map_comp,Category.assoc]
    exact (congrArg (fun l => stable (X := layer G k) (Y := Cobj G k hc)
      (coneInclusion (F G k)) ≫ l) ((L.mapIso c).hom_inv_id_assoc e.inv)).trans he
  · intro i
    change (α.inv ≫ stable (X := rim G k) (Y := wedge G k) (inj k i)) ≫
      stable (X := wedge G k) (Y := layer G k) (F G k) ≫ 𝟙 _ = _
    rw [Category.comp_id,Category.assoc,compose]
    rfl
  · intro i
    have H : L.map c.hom ≫ L.map (convenientBoundary (mapF G k)) =
        stable (X := Cobj G k hc) (Y := sus (wedge G k)) p ≫ (L.mapIso s).hom := by
      rw [← L.map_comp,← hb,L.map_comp]
      rfl
    have N := natural (U := wedge G k) (V := rim G k) s t hs ht (prune k i)
    change ((e.hom ≫ L.map c.hom) ≫ L.map (convenientBoundary (mapF G k)) ≫
      (suspensionToStableShift.app (suspensionSpectrumOf (wedge G k))).hom) ≫
      E.functor.map (pr G k i ≫ α.hom) ≫ (Layer.up k).hom =
        stable (X := layer G (k+1)) (Y := ball G k) (G.p k i) ≫ b.hom ≫
          (L.mapIso t).hom ≫ (suspensionToStableShift.app (suspensionSpectrumOf (rim G k))).hom ≫
            E.functor.map α.hom ≫ (Layer.up k).hom
    rw [← Category.assoc (stable (X := layer G (k+1)) (Y := ball G k) _),hb',
      E.functor.map_comp]
    simp only [Category.assoc]
    rw [← Category.assoc (L.map c.hom),H]
    simp only [Category.assoc]
    rw [← Category.assoc (L.mapIso t).hom,← Category.assoc
      (stable (X := sus (wedge G k)) (Y := sus (rim G k)) _),N]
    simp only [pr,Category.assoc]
end Bridge

omit a in
theorem result : JamesCellExactSpec.result := by
  intro a S hS n _ Q G
  have eq : S = Connectivity.S := by
    have ext (U V : Spc) (h : U.obj = V.obj) : U = V := by cases U; cases V; congr
    exact ext _ _ hS
  subst S
  let α := fun k => (Round.sphereIso G k).some
  have steps := fun k => Bridge.step G k (α k)
  have finite (k : ℕ) : CompactSpec.Cell (X G k) := by
    induction k with
    | zero => exact .zero (first G)
    | succ k ih => exact (steps k).1 ih
  let h := Glue.cg G
  have hi := last G h (2*n-1) le_rfl
  choose β T hu ha hp using fun k => (steps k).2
  refine ⟨h,.iso (finite _) (asIso (v G h (2*n-1))),first G,commute G h,hi,α,β,?_⟩
  intro k
  constructor
  · intro i
    rw [← ha,← hu]
    exact (T k).zero_attach i
  intro B x
  constructor
  · intro hx
    rw [← hu]
    apply (T k).lift_coord
    funext i
    change x ≫ (T k).proj i = 0
    rw [hp,hx]
  · intro _ q b hb
    have t := (T k).cycle_component x q b (fun i => by rw [ha,hb])
    simpa only [Layers.Layer.coord,hp] using t

end IndexGeometry.TOP05.JamesCellExact
