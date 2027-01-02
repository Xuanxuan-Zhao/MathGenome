import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.TowerRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealizationFiber
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealizationOverlap
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Adams
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Triangles
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import Mathlib.CategoryTheory.Preadditive.Transfer

/-!
# Pairing the unit resolutions

The input to the lifting argument is a filtered smash. Its degree n is the union
of the cells of total degree n along their common faces. The construction uses
successively longer cofibrant replacements. This permits lifting maps of finite
towers while retaining a single map on every stage in the homotopy category.

The strict fiber in degree one fixes the first product on quotients. Above it,
multiplication splits the unit on E-layers and gives the extensions used by
`Diagonal.extendsLayer`. Cone naturality calibrates all finite replacements
against one system of connecting maps. The comparison of adjacent windows
then fixes a single product on each pair of layers.
-/

noncomputable section
open CategoryTheory MonoidalCategory Limits HomotopicalAlgebra
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
namespace IndexGeometry.TOP05.TowerRealization
open TheoriesSpec AdamsSpec TowerSpec TowerRealizationSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec IndexGeometry.TOP05.Sequential
universe u
set_option maxHeartbeats 1200000

section
variable {C : Type*} [Category* C] [MonoidalCategory C] (E : C) [MonObj E]

def η (X : C) : X ⟶ E ⊗ X := (λ_ X).inv ≫ MonObj.one ▷ X

lemma η_natural {X Y : C} (x : X ⟶ Y) : x ≫ η E Y = η E X ≫ E ◁ x := by
  unfold η
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange, Category.assoc]

lemma η_whisker (X Y : C) : η E X ▷ Y ≫ (α_ E X Y).hom = η E (X ⊗ Y) := by
  unfold η
  rw [comp_whiskerRight, Category.assoc, associator_naturality_left]
  simp

lemma retract (X : C) :
    η E (E ⊗ X) ≫ (α_ E E X).inv ≫ MonObj.mul ▷ X = 𝟙 _ := by
  rw [← η_whisker, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight]
  simp [η]

lemma extend {X Y : C} (f : X ⟶ E ⊗ Y) : ∃ g, η E X ≫ g = f := by
  refine ⟨E ◁ f ≫ (α_ E E Y).inv ≫ MonObj.mul ▷ Y, ?_⟩
  rw [← Category.assoc, ← η_natural, Category.assoc, retract, Category.comp_id]

lemma extendRight {X Y Z : C} (f : X ⊗ Y ⟶ E ⊗ Z) :
    ∃ g, η E X ▷ Y ≫ g = f := by
  obtain ⟨g,hg⟩ := extend E f
  exact ⟨(α_ E X Y).hom ≫ g, by rw [← Category.assoc, η_whisker,hg]⟩

lemma extendLeft [SymmetricCategory C] {X Y Z : C} (f : X ⊗ Y ⟶ E ⊗ Z) :
    ∃ g, X ◁ η E Y ≫ g = f := by
  obtain ⟨g,hg⟩ := extendRight E ((β_ Y X).hom ≫ f)
  refine ⟨(β_ X (E ⊗ Y)).hom ≫ g, ?_⟩
  rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc, hg]
  simp

lemma extendBoth [SymmetricCategory C] {X Y Z : C} (f : X ⊗ Y ⟶ E ⊗ Z) :
    ∃ g, (η E X ⊗ₘ η E Y) ≫ g = f := by
  obtain ⟨a,ha⟩ := extendRight E f
  obtain ⟨b,hb⟩ := extendLeft E a
  exact ⟨b, by rw [MonoidalCategory.tensorHom_def, Category.assoc,hb,ha]⟩
end

open RealizationFiber (strictLift localZero modelSquare)

section
variable {C H : Type*} [Category* C] [Category* H] [Preadditive C] [Preadditive H]
    (J : C ⥤ H) [J.Full] [J.Faithful]

private lemma reflectsNull {A B : C} (x : A ⟶ B) (hx : J.map x = 0) : x = 0 := by
  apply J.map_injective
  rw [hx]
  have e := J.map_comp (0 : A ⟶ B) (J.preimage (0 : J.obj B ⟶ J.obj B))
  rwa [zero_comp, J.map_preimage, comp_zero, eq_comm] at e

lemma transportExtensions {A B C' : C} {f : A ⟶ B} {g : B ⟶ C'}
    {U V W T : H} (a : U ≅ J.obj A) (b : V ≅ J.obj B) (c : W ≅ J.obj C')
    {i : U ⟶ V} {q : V ⟶ W}
    (hi : i ≫ b.hom = a.hom ≫ J.map f) (hq : q ≫ c.hom = b.hom ≫ J.map g)
    {S : C} (e : T ≅ J.obj S)
    (ex : Function.Exact (fun x : C' ⟶ S => g ≫ x) (fun y : B ⟶ S => f ≫ y))
    (y : V ⟶ T) (hy : i ≫ y = 0) : ∃ x, q ≫ x = y := by
  let z := J.preimage (b.inv ≫ y ≫ e.hom)
  have hz : f ≫ z = 0 := by
    apply reflectsNull J
    unfold z
    rw [J.map_comp, J.map_preimage]
    apply (cancel_epi a.hom).mp
    rw [← Category.assoc, ← hi, Category.assoc, b.hom_inv_id_assoc,
      ← Category.assoc, hy, zero_comp, comp_zero]
  obtain ⟨x,hx⟩ := (ex z).mp hz
  change g ≫ x = z at hx
  refine ⟨c.hom ≫ J.map x ≫ e.inv, ?_⟩
  rw [← Category.assoc, hq, Category.assoc, ← Category.assoc (J.map g),
    ← J.map_comp, hx]
  unfold z
  rw [J.map_preimage, ← Category.assoc, b.hom_inv_id_assoc, Category.assoc,
    e.hom_inv_id, Category.comp_id]
end

variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {X Y W : Ho.{u}}

lemma extendTriangle [Preadditive Ho.{u}] {A B C : Ho.{u}}
    {i : A ⟶ B} {q : B ⟶ C} (h : Triangle P i q)
    (y : B ⟶ X) (hy : i ≫ y = 0) : ∃ x, q ≫ x = y := by
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let := p
  obtain ⟨U,V,w,a,b,c,l,r⟩ := h
  exact transportExtensions P.comparison.functor a b c l r
    (P.comparison.counitIso.app X).symm ((Triangles.exactness p w).1 _).1 y hy

/-- Extend off one summand of the filtered smash. After subtracting its
extension the remaining map factors through the relative cofiber. -/
lemma extendUnion [Preadditive Ho.{u}] {A B C Q : Ho.{u}} {i : A ⟶ B} {q : B ⟶ C}
    (h : Triangle P i q) (p : B ⟶ Q)
    (old : ∀ f : A ⟶ X, ∃ g, (i ≫ p) ≫ g = f)
    (new : ∀ f : C ⟶ X, ∃ g, p ≫ g = q ≫ f) :
    ∀ f : B ⟶ X, ∃ g, p ≫ g = f := by
  intro f
  obtain ⟨u,hu⟩ := old (i ≫ f)
  obtain ⟨v,hv⟩ := extendTriangle h (f - p ≫ u) (by
    rw [Preadditive.comp_sub, ← Category.assoc, hu, sub_self])
  obtain ⟨w,hw⟩ := new v
  exact ⟨w + u, by rw [Preadditive.comp_add, hw, hv, sub_add_cancel]⟩

lemma liftTriangle [Preadditive Ho.{u}] {A B C : Ho.{u}}
    {i : A ⟶ B} {q : B ⟶ C} (h : Triangle P i q)
    (y : X ⟶ B) (hy : y ≫ q = 0) : ∃ x, x ≫ i = y := by
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let := p
  obtain ⟨U,V,w,a,b,c,l,r⟩ := h
  let J := P.comparison.functor
  let e := (P.comparison.counitIso.app X).symm
  let z := J.preimage (e.inv ≫ y ≫ b.hom)
  have hz : z ≫ TriangleSpec.L.map (convenientCofiberInclusion w) = 0 := by
    apply reflectsNull J
    unfold z
    rw [J.map_comp, J.map_preimage, Category.assoc, Category.assoc]
    change e.inv ≫ y ≫ b.hom ≫ (seq P).map (convenientCofiberInclusion w) = _
    rw [← r, ← Category.assoc y, hy, zero_comp, comp_zero]
  obtain ⟨x,hx⟩ := (((Triangles.exactness p w).1 _).2 z).mp hz
  change x ≫ TriangleSpec.L.map w = z at hx
  refine ⟨e.hom ≫ J.map x ≫ a.inv, ?_⟩
  apply (cancel_mono b.hom).mp
  rw [Category.assoc, Category.assoc, Category.assoc, l, a.inv_hom_id_assoc]
  change e.hom ≫ J.map x ≫ J.map (TriangleSpec.L.map w) = _
  rw [← J.map_comp, hx]
  unfold z
  rw [J.map_preimage, e.hom_inv_id_assoc]

def Extends (P : Presentation.{u}) (E : Ho.{u}) {A B : Ho.{u}} (p : A ⟶ B) : Prop :=
  ∀ (T : Ho.{u}) (f : A ⟶ smash P E T), ∃ g, p ≫ g = f

lemma layersExtend (P : Presentation.{u}) {E : Ho.{u}} (R : StableRing P E)
    (X Y : Ho.{u}) : letI := P.derived
                     Extends P E (insert P R X ⊗ₘ insert P R Y) := by
  let := P.derived
  let := P.braiding
  let : MonObj E := R
  exact fun _ f => extendBoth E f

lemma relativeExtend (P : Presentation.{u}) {E : Ho.{u}} (R : StableRing P E)
    (X Y : Ho.{u}) : letI := P.derived
                     Extends P E (X ◁ insert P R Y) := by
  let := P.derived
  let := P.braiding
  let : MonObj E := R
  exact fun _ f => extendLeft E f

lemma liftStage [Preadditive Ho.{u}] (H : Resolution F W) (n : ℕ)
    {A B C : Ho.{u}} {i : A ⟶ B} {p : B ⟶ C}
    (zero : i ≫ p = 0) (ext : Extends P E p) (f : B ⟶ stage F W n) :
    ∃ g, g ≫ down H n = i ≫ f := by
  obtain ⟨v,hv⟩ := ext _ (f ≫ insert P R (stage F W n))
  exact liftTriangle (H.triangles n) _ (by rw [Category.assoc, ← hv,
    ← Category.assoc, zero, zero_comp])

private lemma thread {A : ℕ → Type*} (x : A 0)
    (r : ∀ n, A n → A (n+1) → Prop) (h : ∀ n a, ∃ b, r n a b) :
    ∃ f : ∀ n, A n, f 0 = x ∧ ∀ n, r n (f n) (f (n+1)) := by
  let f : ∀ n, A n := Nat.rec x (fun n a => (h n a).choose)
  exact ⟨f, rfl, fun n => (h n (f n)).choose_spec⟩

section
variable {C H : Type*} [Category* C] [Category* H] [ModelCategory C]
    (J : C ⥤ H) [J.IsLocalization (weakEquivalences C)] [J.EssSurj]

structure Replacement (X : H) where
  obj : C
  fib : IsFibrant obj
  iso : J.obj obj ≅ X

lemma start (X : H) : Nonempty (Replacement J X) := by
  obtain ⟨V,hV,j,_,hj⟩ := FibrantObject.HoCat.exists_resolution (J.objPreimage X)
  have := Localization.inverts J (weakEquivalences C) j ((weakEquivalence_iff _).mp hj)
  exact ⟨⟨V,hV,(asIso (J.map j)).symm ≪≫ J.objObjPreimageIso X⟩⟩

lemma previous {X Y : H} (f : X ⟶ Y) (B : Replacement J Y) :
    ∃ (A : Replacement J X) (p : A.obj ⟶ B.obj), Fibration p ∧
      J.map p ≫ B.iso.hom = A.iso.hom ≫ f := by
  have := B.fib
  obtain ⟨V,hV,q,_,hq⟩ := CofibrantObject.HoCat.exists_resolution (J.objPreimage X)
  have := Localization.inverts J (weakEquivalences C) q ((weakEquivalence_iff _).mp hq)
  let e := asIso (J.map q) ≪≫ J.objObjPreimageIso X
  obtain ⟨v,hv⟩ := map_surjective_of_isLocalization J V B.obj (e.hom ≫ f ≫ B.iso.inv)
  let d := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C) v
  have := Localization.inverts J (weakEquivalences C) d.i d.hi.2
  have hp := (fibration_iff _).mpr d.hp
  refine ⟨⟨d.Z,isFibrant_of_fibration d.p,(asIso (J.map d.i)).symm ≪≫ e⟩,d.p,hp,?_⟩
  change J.map d.p ≫ B.iso.hom = (inv (J.map d.i) ≫ e.hom) ≫ f
  apply (cancel_epi (J.map d.i)).mp
  rw [← Category.assoc, ← J.map_comp, d.fac, hv, Category.assoc, Category.assoc,
    B.iso.inv_hom_id, Category.comp_id, Category.assoc (inv _), IsIso.hom_inv_id_assoc]

lemma replaceTower (X : ℕ → H) (i : ∀ n, X (n+1) ⟶ X n) :
    ∃ (B : ∀ n, Replacement J (X n)) (p : ∀ n, (B (n+1)).obj ⟶ (B n).obj),
      ∀ n, Fibration (p n) ∧ J.map (p n) ≫ (B n).iso.hom = (B (n+1)).iso.hom ≫ i n := by
  obtain ⟨B,_,hB⟩ := thread (A := fun n => Replacement J (X n)) (start J (X 0)).some
    (fun n b a => ∃ p : a.obj ⟶ b.obj, Fibration p ∧ J.map p ≫ b.iso.hom = a.iso.hom ≫ i n)
    (fun n b => previous J (i n) b)
  exact ⟨B, fun n => (hB n).choose, fun n => (hB n).choose_spec⟩
end

/-- Simultaneous strict lift, at all heights, for a source with
E-injective quotient projections. -/
theorem mapTower [Preadditive Ho.{u}] (H : Resolution F W)
    (C : ℕ → Sp.{u}) (d : ∀ n, C (n+1) ⟶ C n) (hc : ∀ n, cofObj P (C n))
    (ext : ∀ n, ∃ (Q : Ho.{u}) (p : orthQ.obj (C n) ⟶ Q),
      orthQ.map (d n) ≫ p = 0 ∧ Extends P E p) (m : orthQ.obj (C 0) ⟶ W) :
    letI := P.model
    ∃ (B : ∀ n, Replacement orthQ (stage F W n)) (p : ∀ n, (B (n+1)).obj ⟶ (B n).obj)
      (f : ∀ n, C n ⟶ (B n).obj), orthQ.map (f 0) ≫ (B 0).iso.hom = m ∧
      ∀ n, Fibration (p n) ∧ orthQ.map (p n) ≫ (B n).iso.hom =
        (B (n+1)).iso.hom ≫ down H n ∧ d n ≫ f n = f (n+1) ≫ p n := by
  let := P.model
  have : orthQ.IsLocalization (weakEquivalences Sp.{u}) := by
    rw [P.weak_eq]
    exact inferInstanceAs (orthWeak.Q.IsLocalization orthWeak)
  obtain ⟨B,p,hp⟩ := replaceTower orthQ (stage F W) (down H)
  have hC (n : ℕ) : IsCofibrant (C n) := hc n
  have hB (n : ℕ) : IsFibrant (B n).obj := (B n).fib
  have hP (n : ℕ) : Fibration (p n) := (hp n).1
  change orthQ.obj (C 0) ⟶ stage F W 0 at m
  obtain ⟨v,hv⟩ := map_surjective_of_isLocalization orthQ (C 0) (B 0).obj (m ≫ (B 0).iso.inv)
  have next (n : ℕ) (f : C n ⟶ (B n).obj) : ∃ g, d n ≫ f = g ≫ p n := by
    obtain ⟨Q,q,hq,he⟩ := ext n
    obtain ⟨g,hg⟩ := liftStage H n hq he (orthQ.map f ≫ (B n).iso.hom)
    have eq : (g ≫ (B (n+1)).iso.inv) ≫ orthQ.map (p n) = orthQ.map (d n ≫ f) := by
      apply (cancel_mono (B n).iso.hom).mp
      rw [Category.assoc, (hp n).2, Category.assoc, Iso.inv_hom_id_assoc, hg,
        orthQ.map_comp, Category.assoc]
    obtain ⟨k,hk,_⟩ := strictLift orthQ (p n) _ _ eq
    exact ⟨k,hk.symm⟩
  obtain ⟨f,hf,hs⟩ := thread (A := fun n => C n ⟶ (B n).obj) v
    (fun n a b => d n ≫ a = b ≫ p n) next
  refine ⟨B,p,f,?_,fun n => ⟨(hp n).1,(hp n).2,hs n⟩⟩
  rw [hf,hv,Category.assoc,Iso.inv_hom_id,Category.comp_id]

/-- A finite filtration of a diagonal of the filtered smash, recorded
by its successive cofibers. The first piece is a smash of stages, and
each additional relative piece has one factor already quotiented. -/
inductive Diagonal [Preadditive Ho.{u}] (D : Resolution F X) (G : Resolution F Y) :
    {B Q : Ho.{u}} → (B ⟶ Q) → Prop where
  | start (s t : ℕ) : letI := P.derived
      Diagonal D G (insert P R (stage F X s) ⊗ₘ insert P R (stage F Y t))
  | iso {A B Q T : Ho.{u}} (a : A ≅ B) (p : A ⟶ Q) (q : B ⟶ T)
      (old : Diagonal D G q) (v : Q ⟶ T) (h : p ≫ v = a.hom ≫ q) : Diagonal D G p
  | attach {A B Q Q' : Ho.{u}} (s t : ℕ) (i : A ⟶ B)
      (q : B ⟶ smash P (layer F X s) (stage F Y t)) (tri : Triangle P i q)
      (p : B ⟶ Q) (p' : A ⟶ Q') (old : Diagonal D G p')
      (r : Q ⟶ Q') (hr : i ≫ p ≫ r = p')
      (v : Q ⟶ smash P (layer F X s) (layer F Y t))
      (hv : letI := P.derived
            p ≫ v = q ≫ (layer F X s ◁ insert P R (stage F Y t))) : Diagonal D G p

lemma Diagonal.extendsLayer [Preadditive Ho.{u}] {D : Resolution F X} {G : Resolution F Y}
    {B Q : Ho.{u}} {p : B ⟶ Q} (h : Diagonal D G p) : Extends P E p := by
  induction h with
  | start s t => exact layersExtend P R _ _
  | iso a p q old v h ih =>
    intro T f
    obtain ⟨g,hg⟩ := ih T (a.inv ≫ f)
    exact ⟨v ≫ g, by rw [← Category.assoc, h, Category.assoc, hg, a.hom_inv_id_assoc]⟩
  | attach s t i q tri p p' old r hr v hv ih =>
    let := P.derived
    intro T
    apply extendUnion tri p
    · intro f
      obtain ⟨g,hg⟩ := ih T f
      exact ⟨r ≫ g, by rw [← Category.assoc, Category.assoc i p r, hr, hg]⟩
    · intro f
      obtain ⟨g,hg⟩ := relativeExtend P R (layer F X s) (stage F Y t) T f
      exact ⟨v ≫ g, by erw [← Category.assoc, hv, Category.assoc, hg]⟩

/-- A strict source tower together with the geometric decomposition of
each filtration quotient. No maps to the output resolution are required. -/
structure FilteredSource [Preadditive Ho.{u}] (D : Resolution F X) (G : Resolution F Y) where
  C : ℕ → Sp.{u}
  d : ∀ n, C (n+1) ⟶ C n
  cof : ∀ n, cofObj P (C n)
  aug : orthQ.obj (C 0) ≅ smash P X Y
  Q : ℕ → Ho.{u}
  p : ∀ n, orthQ.obj (C n) ⟶ Q n
  zero : ∀ n, orthQ.map (d n) ≫ p n = 0
  filt : ∀ n, Diagonal D G (p n)

theorem filteredLift [Preadditive Ho.{u}] {D : Resolution F X} {G : Resolution F Y}
    (S : FilteredSource D G) (H : Resolution F W) (m : smash P X Y ⟶ W) :
    letI := P.model
    ∃ (B : ∀ n, Replacement orthQ (stage F W n)) (p : ∀ n, (B (n+1)).obj ⟶ (B n).obj)
      (f : ∀ n, S.C n ⟶ (B n).obj), orthQ.map (f 0) ≫ (B 0).iso.hom = S.aug.hom ≫ m ∧
      ∀ n, Fibration (p n) ∧ orthQ.map (p n) ≫ (B n).iso.hom =
        (B (n+1)).iso.hom ≫ down H n ∧ S.d n ≫ f n = f (n+1) ≫ p n :=
  mapTower H S.C S.d S.cof
    (fun n => ⟨_,S.p n,S.zero n,(S.filt n).extendsLayer⟩) (S.aug.hom ≫ m)

section Initial
variable {C L : Type*} [Category* C] [Category* L] [ModelCategory C]
    (J : C ⥤ L) [J.IsLocalization (weakEquivalences C)]

/-- Strictify the bottom map together with a prescribed map of quotients.
Use a strict fiber on the target side and a strict quotient on the source. -/
lemma firstSquare {A B Q T V Z O : C}
    [IsCofibrant B] [IsCofibrant Q] [IsFibrant V] [IsFibrant Z]
    {i : A ⟶ B} {q : B ⟶ Q} {j : T ⟶ V} {p : V ⟶ Z} [Fibration p]
    {x : A ⟶ O} {u : O ⟶ Q} {y : T ⟶ O} {v : O ⟶ Z}
    (hO : IsInitial O) (sq : IsPushout i x q u) (pb : IsPullback j y p v)
    (m : J.obj B ⟶ J.obj V) (μ : J.obj Q ⟶ J.obj Z)
    (h : J.map q ≫ μ = m ≫ J.map p) :
    ∃ (a : A ⟶ T) (b : B ⟶ V) (c : Q ⟶ Z),
      i ≫ b = a ≫ j ∧ q ≫ c = b ≫ p ∧ J.map b = m ∧ J.map c = μ := by
  obtain ⟨c,hc⟩ := map_surjective_of_isLocalization J Q Z μ
  obtain ⟨b,hb,hm⟩ := strictLift J p (q ≫ c) m (by rw [J.map_comp,hc,h])
  have e : (i ≫ b) ≫ p = x ≫ v := by
    rw [Category.assoc,hb,← Category.assoc,sq.w,Category.assoc,hO.hom_ext (u ≫ c) v]
  exact ⟨pb.lift _ _ e,b,c,(pb.lift_fst _ _ e).symm,hb.symm,hm,hc⟩
end Initial

/-- Keep an already realized first square and construct the rest of
a strict map. Only the target transitions above that square have to be
fibrations. -/
theorem extendFromFirst [Preadditive Ho.{u}] {D : Resolution F X} {G : Resolution F Y}
    (S : FilteredSource D G) (H : Resolution F W) :
    letI := P.model
    ∀ (B : ∀ n, Replacement orthQ (stage F W n)) (p : ∀ n, (B (n+1)).obj ⟶ (B n).obj),
      (∀ n, Fibration (p (n+1))) →
      (∀ n, orthQ.map (p n) ≫ (B n).iso.hom = (B (n+1)).iso.hom ≫ down H n) →
      ∀ (f₀ : S.C 0 ⟶ (B 0).obj) (f₁ : S.C 1 ⟶ (B 1).obj), S.d 0 ≫ f₀ = f₁ ≫ p 0 →
      ∃ f : ∀ n, S.C n ⟶ (B n).obj, f 0 = f₀ ∧ f 1 = f₁ ∧
        ∀ n, S.d n ≫ f n = f (n+1) ≫ p n := by
  let := P.model
  intro B p hp he f₀ f₁ h₀
  have : orthQ.IsLocalization (weakEquivalences Sp.{u}) := by
    rw [P.weak_eq]
    exact inferInstanceAs (orthWeak.Q.IsLocalization orthWeak)
  have hC (n : ℕ) : IsCofibrant (S.C n) := S.cof n
  have hB (n : ℕ) : IsFibrant (B n).obj := (B n).fib
  have aux (n : ℕ) (f : S.C n ⟶ (B n).obj) (fib : Fibration (p n)) :
      ∃ g, S.d n ≫ f = g ≫ p n := by
    obtain ⟨g,hg⟩ := liftStage H n (S.zero n) (S.filt n).extendsLayer
      (orthQ.map f ≫ (B n).iso.hom)
    have eq : (g ≫ (B (n+1)).iso.inv) ≫ orthQ.map (p n) = orthQ.map (S.d n ≫ f) := by
      apply (cancel_mono (B n).iso.hom).mp
      rw [Category.assoc, he n, Category.assoc, Iso.inv_hom_id_assoc, hg,
        orthQ.map_comp, Category.assoc]
    obtain ⟨k,hk,_⟩ := strictLift orthQ (p n) _ _ eq
    exact ⟨k,hk.symm⟩
  obtain ⟨g,hg,hs⟩ := thread (A := fun n => S.C (n+1) ⟶ (B (n+1)).obj) f₁
    (fun n a b => S.d (n+1) ≫ a = b ≫ p (n+1)) (fun n a => aux _ a (hp n))
  let f : ∀ n, S.C n ⟶ (B n).obj
    | 0 => f₀
    | n+1 => g n
  refine ⟨f,rfl,hg,?_⟩
  rintro (_|n)
  · change S.d 0 ≫ f₀ = g 0 ≫ p 0
    rw [hg,h₀]
  · exact hs n

section Finite
variable {C : Type*} [Category* C] [ModelCategory C]

lemma downward {A : ℕ → Type*} (a : ∀ n, A n)
    (r : ∀ n, A (n+1) → A n → Prop) (h : ∀ n x, ∃ y, r n x y) (N : ℕ) :
    ∃ f : ∀ n, A n, (∀ n, N ≤ n → f n = a n) ∧ ∀ n, n < N → r n (f (n+1)) (f n) := by
  induction N generalizing A with
  | zero => exact ⟨a,fun _ _ => rfl,fun n hn => by omega⟩
  | succ N ih =>
    obtain ⟨g,ht,hs⟩ := ih (A := fun n => A (n+1)) (fun n => a (n+1))
      (fun n => r (n+1)) (fun n => h (n+1))
    obtain ⟨x,hx⟩ := h 0 (g 0)
    let f : ∀ n, A n
      | 0 => x
      | n+1 => g n
    refine ⟨f,?_,?_⟩
    · rintro (_|n) hn
      · omega
      · exact ht n (by omega)
    · rintro (_|n) hn
      · exact hx
      · exact hs n (by omega)

structure Cover (X : C) where
  obj : C
  cof : IsCofibrant obj
  π : obj ⟶ X
  triv : trivialFibrations C π

lemma cover (X : C) : Nonempty (Cover X) := by
  obtain ⟨A,ha,p,hp,hw⟩ := CofibrantObject.HoCat.exists_resolution X
  exact ⟨⟨A,ha,p,(fibration_iff _).mp hp,(weakEquivalence_iff _).mp hw⟩⟩

lemma factorCover {X Y : C} (i : X ⟶ Y) (A : Cover X) :
    ∃ (B : Cover Y) (j : A.obj ⟶ B.obj), Cofibration j ∧ j ≫ B.π = A.π ≫ i := by
  have := A.cof
  let d := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) (A.π ≫ i)
  have hi := (cofibration_iff _).mpr d.hi
  exact ⟨⟨d.Z,isCofibrant_of_cofibration d.i,d.p,d.hp⟩,d.i,hi,d.fac⟩

/-- Strict towers with cofibrant terms and cofibrations through height N. -/
structure Segment (C : Type*) [Category* C] [ModelCategory C] (N : ℕ) where
  obj : ℕ → C
  d : ∀ n, obj (n+1) ⟶ obj n
  cof : ∀ n, IsCofibrant (obj n)
  arrow : ∀ n, n < N → Cofibration (d n)

structure Refinement {N : ℕ} (S : Segment C N) (X : ℕ → C) (i : ∀ n, X (n+1) ⟶ X n) where
  π : ∀ n, S.obj n ⟶ X n
  triv : ∀ n, trivialFibrations C (π n)
  comm : ∀ n, S.d n ≫ π n = π (n+1) ≫ i n

/-- Above the cutoff lift each transition against a trivial fibration.
Below it, factor successively from the top down. -/
lemma finiteReplacement (X : ℕ → C) (i : ∀ n, X (n+1) ⟶ X n) (N : ℕ) :
    ∃ S : Segment C N, Nonempty (Refinement S X i) := by
  obtain ⟨B,_,hB⟩ := downward (A := fun n => Cover (X n)) (fun n => (cover (X n)).some)
    (fun n a b => ∃ j : a.obj ⟶ b.obj, Cofibration j ∧ j ≫ b.π = a.π ≫ i n)
    (fun n a => factorCover (i n) a) N
  have aux (n : ℕ) : ∃ j : (B (n+1)).obj ⟶ (B n).obj,
      (n < N → Cofibration j) ∧ j ≫ (B n).π = (B (n+1)).π ≫ i n := by
    by_cases hn : n < N
    · obtain ⟨j,hj,e⟩ := hB n hn
      exact ⟨j,fun _ => hj,e⟩
    · have := (B (n+1)).cof
      have hf := (fibration_iff _).mpr (B n).triv.1
      have hw := (weakEquivalence_iff _).mpr (B n).triv.2
      let sq : CommSq (initial.to _) (initial.to (B (n+1)).obj) (B n).π
          ((B (n+1)).π ≫ i n) := ⟨initial.hom_ext _ _⟩
      exact ⟨sq.lift,fun h => (hn h).elim,sq.fac_right⟩
  choose j hj he using aux
  exact ⟨⟨_,j,fun n => (B n).cof,hj⟩,⟨⟨fun n => (B n).π,fun n => (B n).triv,he⟩⟩⟩

lemma refiningSystem (X : ℕ → C) (i : ∀ n, X (n+1) ⟶ X n) :
    ∃ S : ∀ n, Segment C n, Nonempty (Refinement (S 0) X i) ∧
      ∀ n, Nonempty (Refinement (S (n+1)) (S n).obj (S n).d) := by
  obtain ⟨Z,hZ⟩ := finiteReplacement X i 0
  obtain ⟨S,hS,hs⟩ := thread (A := Segment C) Z
    (fun _ A B => Nonempty (Refinement B A.obj A.d))
    (fun n A => finiteReplacement A.obj A.d (n+1))
  exact ⟨S, hS.symm ▸ hZ,hs⟩

/-- Lift a filtered map through a pointwise trivial fibration of targets.
The filtration equations are required only through the given height. -/
lemma liftSegment {N : ℕ} {X : ℕ → C} {i : ∀ n, X (n+1) ⟶ X n}
    {S : Segment C N} (r : Refinement S X i) (T : Segment C N)
    (f : ∀ n, T.obj n ⟶ X n) (hf : ∀ n, n < N → T.d n ≫ f n = f (n+1) ≫ i n) :
    ∃ g : ∀ n, T.obj n ⟶ S.obj n, (∀ n, g n ≫ r.π n = f n) ∧
      ∀ n, n < N → T.d n ≫ g n = g (n+1) ≫ S.d n := by
  let A := fun n => {g : T.obj n ⟶ S.obj n // g ≫ r.π n = f n}
  have fib (n : ℕ) : Fibration (r.π n) := (fibration_iff _).mpr (r.triv n).1
  have weak (n : ℕ) : WeakEquivalence (r.π n) := (weakEquivalence_iff _).mpr (r.triv n).2
  have a (n : ℕ) : Nonempty (A n) := by
    have := T.cof n
    let sq : CommSq (initial.to _) (initial.to (T.obj n)) (r.π n) (f n) :=
      ⟨initial.hom_ext _ _⟩
    exact ⟨⟨sq.lift,sq.fac_right⟩⟩
  have stepL (n : ℕ) (x : A (n+1)) :
      ∃ y : A n, n < N → T.d n ≫ y.val = x.val ≫ S.d n := by
    by_cases hn : n < N
    · have := T.arrow n hn
      let sq : CommSq (x.val ≫ S.d n) (T.d n) (r.π n) (f n) :=
        ⟨by rw [Category.assoc,r.comm,← Category.assoc,x.property,hf n hn]⟩
      exact ⟨⟨sq.lift,sq.fac_right⟩,fun _ => sq.fac_left⟩
    · exact ⟨(a n).some,fun h => (hn h).elim⟩
  obtain ⟨g,_,hg⟩ := downward (A := A) (fun n => (a n).some)
    (fun n x y => n < N → T.d n ≫ y.val = x.val ≫ S.d n) stepL N
  exact ⟨fun n => (g n).val,fun n => (g n).property,fun n hn => hg n hn hn⟩

end Finite

namespace FilteredSmash
open DerivedSmash
open RealizationFiber (coZero coDesc coCof coExists strictZeros coTriangle cf strictSq rawMap cm cm_boundary)
variable {C : Type*} [Category* C] [ModelCategory C] [MonoidalCategory C]
  {N : ℕ} (A B : Segment C N)

/-- A cocone on the part of the nth diagonal starting at horizontal index k. -/
structure Family (k n : ℕ) (Z : C) where
  atCell : ∀ s t, k ≤ s → s+t = n → (A.obj s ⊗ B.obj t ⟶ Z)
  glue : ∀ s t (l : k ≤ s) (h : s+t+1 = n),
    A.d s ▷ B.obj (t+1) ≫ atCell s (t+1) l (by omega) =
      A.obj (s+1) ◁ B.d t ≫ atCell (s+1) t (by omega) (by omega)

/-- A universal union, with a map for each cell on the diagonal. -/
structure Patch (k n : ℕ) where
  obj : C
  inc : Family A B k n obj
  factor : ∀ {Z : C} (a : Family A B k n Z),
    ∃ f : obj ⟶ Z, ∀ s t l h, inc.atCell s t l h ≫ f = a.atCell s t l h
  unique : ∀ {Z : C} (f g : obj ⟶ Z),
    (∀ s t l h, inc.atCell s t l h ≫ f = inc.atCell s t l h ≫ g) → f = g

variable {A B} {k n : ℕ}

def Patch.ι (U : Patch A B k n) := U.inc.atCell

def Patch.desc (U : Patch A B k n) {Z : C} (a : Family A B k n Z) :=
  (U.factor a).choose

@[reassoc] lemma Patch.ι_desc (U : Patch A B k n) {Z : C} (a : Family A B k n Z)
    (s t l h) : U.ι s t l h ≫ U.desc a = a.atCell s t l h :=
  (U.factor a).choose_spec s t l h

lemma Patch.ext (U : Patch A B k n) {Z : C} (f g : U.obj ⟶ Z)
    (h : ∀ s t l e, U.ι s t l e ≫ f = U.ι s t l e ≫ g) : f = g :=
  U.unique f g h

@[reassoc] lemma Patch.glue (U : Patch A B k n) (s t : ℕ) (l : k ≤ s) (h : s+t+1 = n) :
    A.d s ▷ B.obj (t+1) ≫ U.ι s (t+1) l (by omega) =
      A.obj (s+1) ◁ B.d t ≫ U.ι (s+1) t (by omega) (by omega) :=
  U.inc.glue s t l h

variable (A B) in
def singleton (n : ℕ) : Patch A B n n where
  obj := A.obj n ⊗ B.obj 0
  inc := {
    atCell := fun s t l h => eqToHom (by rw [show s = n by omega, show t = 0 by omega])
    glue := by intros; omega }
  factor := by
    intro Z a
    refine ⟨a.atCell n 0 le_rfl rfl, ?_⟩
    intro s t l h
    obtain rfl : t = 0 := by omega
    obtain rfl : s = n := by omega
    exact Category.id_comp _
  unique := by
    intro Z f g h
    exact (Category.id_comp f).symm.trans ((h n 0 le_rfl rfl).trans (Category.id_comp g))

def Family.tail {Z : C} (a : Family A B k n Z) : Family A B (k+1) n Z where
  atCell s t l h := a.atCell s t (by omega) h
  glue s t l h := a.glue s t (by omega) h

variable {t : ℕ}

def headFamily (U : Patch A B (k+1) n) (e : k+t+1 = n)
    {Z : C} (x : A.obj k ⊗ B.obj (t+1) ⟶ Z) (y : U.obj ⟶ Z)
    (w : A.d k ▷ B.obj (t+1) ≫ x =
      (A.obj (k+1) ◁ B.d t ≫ U.ι (k+1) t le_rfl (by omega)) ≫ y) :
    Family A B k n Z where
  atCell s j l h :=
    if hs : s = k then eqToHom (by rw [hs, show j = t+1 by omega]) ≫ x
    else U.ι s j (by omega) h ≫ y
  glue := by
    intro s j l h
    split
    · subst s
      obtain rfl : j = t := by omega
      simp only [show ¬ k+1 = k by omega, ↓reduceDIte, eqToHom_refl, Category.id_comp]
      exact w.trans (Category.assoc _ _ _)
    · rename_i hs
      rw [dite_eq_right (show s+1 ≠ k by omega)]
      exact U.glue_assoc s j (by omega) h y

/-- Adjoin the next cell along its overlap with the old union. -/
lemma adjoin (U : Patch A B (k+1) n) (e : k+t+1 = n) :
    ∃ (V : Patch A B k n) (j : U.obj ⟶ V.obj),
      IsPushout (A.d k ▷ B.obj (t+1))
        (A.obj (k+1) ◁ B.d t ≫ U.ι (k+1) t le_rfl (by omega))
        (V.ι k (t+1) le_rfl (by omega)) j ∧
      ∀ s b l h, U.ι s b l h ≫ j = V.ι s b (by omega) h := by
  let i := A.d k ▷ B.obj (t+1)
  let g := A.obj (k+1) ◁ B.d t ≫ U.ι (k+1) t le_rfl (by omega)
  let x := pushout.inl i g
  let y := pushout.inr i g
  let a := headFamily U e x y (pushout.condition (f := i) (g := g))
  have h₀ : a.atCell k (t+1) le_rfl (by omega) = x := by simp [a,headFamily]
  have h₁ (s b : ℕ) (l : k+1 ≤ s) (h : s+b = n) :
      U.ι s b l h ≫ y = a.atCell s b (by omega) h := by
    simp only [a, headFamily, dite_eq_right (show s ≠ k by omega)]
  have fac : ∀ {Z : C} (d : Family A B k n Z), ∃ f : pushout i g ⟶ Z,
      ∀ s b l h, a.atCell s b l h ≫ f = d.atCell s b l h := by
    intro Z d
    let z := d.atCell k (t+1) le_rfl (by omega)
    have w : i ≫ z = g ≫ U.desc d.tail := by
      unfold g
      rw [Category.assoc, Patch.ι_desc]
      exact d.glue k t le_rfl e
    refine ⟨pushout.desc _ _ w, ?_⟩
    intro s b l h
    by_cases hs : s = k
    · subst s
      obtain rfl : b = t+1 := by omega
      rw [h₀]
      exact pushout.inl_desc _ _ w
    · rw [← h₁ s b (by omega) h, Category.assoc]
      unfold y
      rw [pushout.inr_desc, Patch.ι_desc]
      rfl
  have uniq : ∀ {Z : C} (f g' : pushout i g ⟶ Z),
      (∀ s b l h, a.atCell s b l h ≫ f = a.atCell s b l h ≫ g') → f = g' := by
    intro Z f g' hf
    apply pushout.hom_ext
    · change x ≫ f = x ≫ g'
      rw [← h₀]
      exact hf _ _ _ _
    · apply U.ext
      intro s b l h
      change U.ι s b l h ≫ y ≫ f = U.ι s b l h ≫ y ≫ g'
      rw [← Category.assoc, ← Category.assoc, h₁]
      exact hf _ _ _ _
  refine ⟨⟨_,a,fac,uniq⟩,y,?_,h₁⟩
  change IsPushout i g (a.atCell _ _ _ _) y
  rw [h₀]
  exact IsPushout.of_hasPushout _ _

inductive Built (A B : Segment C N) (n : ℕ) : ∀ {k : ℕ}, Patch A B k n → Prop where
  | base : Built A B n (singleton A B n)
  | add {k t : ℕ} {U : Patch A B (k+1) n} {V : Patch A B k n}
      (e : k+t+1 = n) (old : Built A B n U) (j : U.obj ⟶ V.obj)
      (sq : IsPushout (A.d k ▷ B.obj (t+1))
        (A.obj (k+1) ◁ B.d t ≫ U.ι (k+1) t le_rfl (by omega))
        (V.ι k (t+1) le_rfl (by omega)) j)
      (rest : ∀ s b l h, U.ι s b l h ≫ j = V.ι s b (by omega) h) : Built A B n V

variable (A B) in
lemma build (n k : ℕ) (hk : k ≤ n) : ∃ U : Patch A B k n, Built A B n U := by
  induction hk using Nat.decreasingInduction with
  | self => exact ⟨_, .base⟩
  | of_succ k h ih =>
    obtain ⟨U,hU⟩ := ih
    obtain ⟨V,j,sq,r⟩ := adjoin (t := n-k-1) U (by omega)
    exact ⟨V,.add (by omega) hU j sq r⟩

variable (A B) in
def union (n : ℕ) := (build A B n 0 (by omega)).choose

variable (A B) in
lemma union_built (n : ℕ) : Built A B n (union A B n) :=
  (build A B n 0 (by omega)).choose_spec

/-- A map on the next diagonal determined by its two faces. -/
def face (U : Patch A B 0 n) (s t : ℕ) (h : s+t = n+1) :
    A.obj s ⊗ B.obj t ⟶ U.obj := by
  cases s with
  | zero =>
    cases t with
    | zero => omega
    | succ t => exact A.obj 0 ◁ B.d t ≫ U.ι 0 t (by omega) (by omega)
  | succ s => exact A.d s ▷ B.obj t ≫ U.ι s t (by omega) (by omega)

@[reassoc] lemma face_fst (U : Patch A B 0 n) (s t : ℕ) (h : s+t = n) :
    face U (s+1) t (by omega) = A.d s ▷ B.obj t ≫ U.ι s t (by omega) h := rfl

@[reassoc] lemma face_snd (U : Patch A B 0 n) (s t : ℕ) (h : s+t = n) :
    face U s (t+1) (by omega) = A.obj s ◁ B.d t ≫ U.ι s t (by omega) h := by
  cases s with
  | zero => rfl
  | succ s => exact U.glue s t (by omega) (by omega)

def faces (U : Patch A B 0 n) : Family A B 0 (n+1) U.obj where
  atCell s t _ h := face U s t h
  glue s t _ h := by
    rw [face_snd U s t (by omega), face_fst U s t (by omega), whisker_exchange_assoc]

def lowerMap (V : Patch A B 0 (n+1)) (U : Patch A B 0 n) := V.desc (faces U)

@[reassoc] lemma lower_fst (V : Patch A B 0 (n+1)) (U : Patch A B 0 n)
    (s t : ℕ) (h : s+t = n) : V.ι (s+1) t (by omega) (by omega) ≫ lowerMap V U =
    A.d s ▷ B.obj t ≫ U.ι s t (by omega) h := by
  rw [lowerMap, Patch.ι_desc]
  exact face_fst U s t h

@[reassoc] lemma lower_snd (V : Patch A B 0 (n+1)) (U : Patch A B 0 n)
    (s t : ℕ) (h : s+t = n) : V.ι s (t+1) (by omega) (by omega) ≫ lowerMap V U =
    A.obj s ◁ B.d t ≫ U.ι s t (by omega) h := by
  rw [lowerMap, Patch.ι_desc]
  exact face_snd U s t h

section Closed
variable [SymmetricCategory C] [MonoidalClosed C]
lemma Built.cof (box : BoxLaw C) (hn : n ≤ N) {U : Patch A B k n}
    (h : Built A B n U) : IsCofibrant U.obj := by
  induction h with
  | base =>
    change IsCofibrant (A.obj n ⊗ B.obj 0)
    have a := A.cof n
    have b := B.cof 0
    have ht := leftTensor box _ a (initial.to (B.obj 0)) b
    exact (isCofibrant_iff_of_isInitial _ (IsInitial.isInitialObj (tensorLeft (A.obj n)) _
      initialIsInitial)).mpr ht.1
  | @add k t U V e old j sq rest ih =>
    have hj : Cofibration j := (cofibration_iff _).mpr
      ((cofibrations C).of_isPushout sq.flip ((cofibration_iff _).mp
        (rightTensor box _ (B.cof (t+1)) _ (A.arrow k (by omega))).1))
    exact isCofibrant_of_cofibration j
end Closed

lemma boxLift (box : BoxLaw C) {P Q R S X Y : C}
    (i : P ⟶ Q) (j : R ⟶ S) (hi : Cofibration i) (hj : Cofibration j)
    (p : X ⟶ Y) [Fibration p] [WeakEquivalence p]
    (l : Q ⊗ R ⟶ X) (r : P ⊗ S ⟶ X) (b : Q ⊗ S ⟶ Y)
    (w : i ▷ R ≫ l = P ◁ j ≫ r)
    (wl : l ≫ p = Q ◁ j ≫ b) (wr : r ≫ p = i ▷ S ≫ b) :
    ∃ a : Q ⊗ S ⟶ X, Q ◁ j ≫ a = l ∧ i ▷ S ≫ a = r ∧ a ≫ p = b := by
  let z : (curriedTensor C).PushoutObjObj i j := .ofHasPushout ..
  have hc := (box i j hi hj z).1
  let u := z.isPushout.desc l r w
  have ul : z.inl ≫ u = l := z.isPushout.inl_desc _ _ _
  have ur : z.inr ≫ u = r := z.isPushout.inr_desc _ _ _
  have sq : CommSq u z.ι p b := by
    constructor
    apply z.hom_ext
    · rw [← Category.assoc,ul,← Category.assoc,z.inl_ι]
      exact wl
    · rw [← Category.assoc,ur,← Category.assoc,z.inr_ι]
      exact wr
  refine ⟨sq.lift,?_,?_,sq.fac_right⟩
  · exact (congrArg (fun x => x ≫ sq.lift) z.inl_ι.symm).trans
      ((Category.assoc _ _ _).trans (by rw [sq.fac_left,ul]))
  · exact (congrArg (fun x => x ≫ sq.lift) z.inr_ι.symm).trans
      ((Category.assoc _ _ _).trans (by rw [sq.fac_left,ur]))

lemma lower_cof (box : BoxLaw C) (hn : n < N)
    (V : Patch A B 0 (n+1)) (U : Patch A B 0 n) : Cofibration (lowerMap V U) := by
  rw [cofibration_iff, ← trivialFibrations_llp]
  intro X Y p hp
  obtain ⟨hp,hw⟩ := (mem_trivialFibrations_iff p).mp hp
  constructor
  intro a b sq
  have cells (s t : ℕ) (h : s+t = n) :
      ∃ f : A.obj s ⊗ B.obj t ⟶ X,
        A.obj s ◁ B.d t ≫ f = V.ι s (t+1) (by omega) (by omega) ≫ a ∧
        A.d s ▷ B.obj t ≫ f = V.ι (s+1) t (by omega) (by omega) ≫ a ∧
        f ≫ p = U.ι s t (by omega) h ≫ b := by
    apply boxLift box _ _ (A.arrow s (by omega)) (B.arrow t (by omega))
    · exact V.glue_assoc s t (by omega) (by omega) a
    · rw [Category.assoc, sq.w, lower_snd_assoc V U s t h]
    · rw [Category.assoc, sq.w, lower_fst_assoc V U s t h]
  choose f hf using cells
  let d : Family A B 0 n X := {
    atCell := fun s t _ h => f s t h
    glue := by
      intro s t _ h
      exact (hf s (t+1) (by omega)).2.1.trans (hf (s+1) t (by omega)).1.symm }
  refine ⟨⟨⟨U.desc d,?_,?_⟩⟩⟩
  · apply V.ext
    rintro (_|s) t l h
    · cases t with
      | zero => omega
      | succ t =>
        rw [lower_snd_assoc V U 0 t (by omega), Patch.ι_desc]
        exact (hf 0 t (by omega)).1
    · rw [lower_fst_assoc V U s t (by omega), Patch.ι_desc]
      exact (hf s t (by omega)).2.1
  · apply U.ext
    intro s t l h
    rw [Patch.ι_desc_assoc]
    exact (hf s t h).2.2

section Change
variable {M : ℕ} {A' B' : Segment C M}
  (a : Refinement A A'.obj A'.d) (b : Refinement B B'.obj B'.d)

def changeFamily (V : Patch A' B' k n) : Family A B k n V.obj where
  atCell s t l h := (a.π s ⊗ₘ b.π t) ≫ V.ι s t l h
  glue s t l h := by
    rw [whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc,
      a.comm,b.comm, ← tensorHom_comp_whiskerRight_assoc,
      ← tensorHom_comp_whiskerLeft_assoc, V.glue s t l h]

def change (U : Patch A B k n) (V : Patch A' B' k n) :=
  U.desc (changeFamily a b V)

@[reassoc] lemma ι_change (U : Patch A B k n) (V : Patch A' B' k n)
    (s t l h) : U.ι s t l h ≫ change a b U V = (a.π s ⊗ₘ b.π t) ≫ V.ι s t l h :=
  U.ι_desc _ s t l h

lemma lower_change (V : Patch A B 0 (n+1)) (U : Patch A B 0 n)
    (V' : Patch A' B' 0 (n+1)) (U' : Patch A' B' 0 n) :
    lowerMap V U ≫ change a b U U' = change a b V V' ≫ lowerMap V' U' := by
  apply V.ext
  rintro (_|s) t l h
  · cases t with
    | zero => omega
    | succ t =>
      rw [lower_snd_assoc V U 0 t (by omega), ι_change, ι_change_assoc,
        lower_snd V' U' 0 t (by omega), whiskerLeft_comp_tensorHom_assoc, b.comm,
        tensorHom_comp_whiskerLeft_assoc]
  · rw [lower_fst_assoc V U s t (by omega), ι_change, ι_change_assoc,
      lower_fst V' U' s t (by omega), whiskerRight_comp_tensorHom_assoc, a.comm,
      tensorHom_comp_whiskerRight_assoc]

end Change

section System
variable (A B : ∀ i : ℕ, Segment C (i+1))
    (a : ∀ i, Refinement (A (i+1)) (A i).obj (A i).d)
    (b : ∀ i, Refinement (B (i+1)) (B i).obj (B i).d)

/-- Increase the cutoff together with the filtration degree. -/
abbrev total (n : ℕ) := (union (A n) (B n) n).obj

def transition (n : ℕ) : total A B (n+1) ⟶ total A B n :=
  lowerMap (union (A (n+1)) (B (n+1)) (n+1)) (union (A (n+1)) (B (n+1)) n) ≫
    change (a n) (b n) _ (union (A n) (B n) n)

lemma total_cof [SymmetricCategory C] [MonoidalClosed C] (box : BoxLaw C) (n : ℕ) :
    IsCofibrant (total A B n) := (union_built (A n) (B n) n).cof box (by omega)

def projectTo (n : ℕ) : ∀ m, n ≤ m →
    ((union (A m) (B m) n).obj ⟶ total A B n) :=
  fun _ h => Nat.leRecOn h (fun {i} p =>
    change (a i) (b i) (union (A (i+1)) (B (i+1)) n) (union (A i) (B i) n) ≫ p) (𝟙 (total A B n))

lemma projectTo_succ (n m : ℕ) (h : n ≤ m) :
    projectTo A B a b n (m+1) (by omega) =
    change (a m) (b m) (union (A (m+1)) (B (m+1)) n) (union (A m) (B m) n) ≫
      projectTo A B a b n m h := by
  unfold projectTo
  rw [Nat.leRecOn_succ h]

lemma project_lower (n m : ℕ) (h : n+1 ≤ m) :
    lowerMap (union (A m) (B m) (n+1)) (union (A m) (B m) n) ≫
      projectTo A B a b n m (by omega) =
    projectTo A B a b (n+1) m h ≫ transition A B a b n := by
  induction h with
  | refl =>
    rw [projectTo_succ A B a b n n le_rfl]
    simp [projectTo,transition,Nat.leRecOn_self]
  | @step m h ih =>
    change n+1 ≤ m at h
    rw [projectTo_succ A B a b n m (by omega), projectTo_succ A B a b (n+1) m h,
      ← Category.assoc,lower_change _ _ _ _ (union (A m) (B m) (n+1)),Category.assoc, ih,
      Category.assoc]
end System

section Quotients
variable [HasZeroMorphisms C]

/-- A cell map vanishing on the two incoming faces extends by zero on
the rest of the diagonal. -/
def singleFamily (s t : ℕ) (h : s+t = n) {Z : C} (x : A.obj s ⊗ B.obj t ⟶ Z)
    (l : A.d s ▷ B.obj t ≫ x = 0) (r : A.obj s ◁ B.d t ≫ x = 0) :
    Family A B 0 n Z where
  atCell i j _ e :=
    if hi : i = s then eqToHom (by rw [hi, show j = t by omega]) ≫ x else 0
  glue := by
    intro i j _ e
    apply Eq.trans (b := 0)
    · split
      · subst i
        obtain rfl : t = j+1 := by omega
        simpa using l
      · rw [comp_zero]
    · split
      · rename_i hi
        subst s
        obtain rfl : t = j := by omega
        simpa using r.symm
      · rw [comp_zero]

lemma kills_lower (U : Patch A B 0 n) (V : Patch A B 0 (n+1)) {Z : C}
    (s t : ℕ) (h : s+t = n) (x : A.obj s ⊗ B.obj t ⟶ Z)
    (l : A.d s ▷ B.obj t ≫ x = 0) (r : A.obj s ◁ B.d t ≫ x = 0) :
    lowerMap V U ≫ U.desc (singleFamily s t h x l r) = 0 := by
  apply V.ext
  rintro (_|i) j _ e
  · cases j with
    | zero => omega
    | succ j =>
      rw [lower_snd_assoc V U 0 j (by omega), Patch.ι_desc,comp_zero]
      simp only [singleFamily]
      split
      · rename_i hi
        subst s
        obtain rfl : t = j := by omega
        simpa using r
      · rw [comp_zero]
  · rw [lower_fst_assoc V U i j (by omega), Patch.ι_desc,comp_zero]
    simp only [singleFamily]
    split
    · rename_i hi
      subst s
      obtain rfl : t = j := by omega
      simpa using l
    · rw [comp_zero]

/-- A map from the union detects each individual product of quotients. -/
def Detects (U : Patch A B k n) {Z : C} (p : U.obj ⟶ Z) : Prop :=
  ∀ (s t : ℕ) (l : k ≤ s) (h : s+t = n) {T : C} (x : A.obj s ⊗ B.obj t ⟶ T),
    A.d s ▷ B.obj t ≫ x = 0 → A.obj s ◁ B.d t ≫ x = 0 →
    ∃ v : Z ⟶ T, U.ι s t l h ≫ p ≫ v = x ∧
      ∀ i j a b, i ≠ s → U.ι i j a b ≫ p ≫ v = 0

lemma detects_quotient (U : Patch A B 0 n) (V : Patch A B 0 (n+1)) {Z : C}
    (p : U.obj ⟶ Z) (fac : ∀ {T : C} (f : U.obj ⟶ T), lowerMap V U ≫ f = 0 →
      ∃ v, p ≫ v = f) : Detects U p := by
  intro s t a h T x l r
  obtain ⟨v,hv⟩ := fac _ (kills_lower U V s t h x l r)
  refine ⟨v,?_,?_⟩
  · rw [hv, Patch.ι_desc]
    simp [singleFamily]
  · intro i j a b hi
    rw [hv, Patch.ι_desc]
    simp [singleFamily,hi]

lemma Detects.restrict {U : Patch A B (k+1) n} {V : Patch A B k n}
    {Z : C} {p : V.obj ⟶ Z} (hp : Detects V p) (u : U.obj ⟶ V.obj)
    (rest : ∀ s b l h, U.ι s b l h ≫ u = V.ι s b (by omega) h) : Detects U (u ≫ p) := by
  intro s t a h T x l r
  obtain ⟨v,hv,ho⟩ := hp s t (by omega) h x l r
  refine ⟨v,?_,?_⟩
  · rw [Category.assoc, ← Category.assoc,rest,hv]
  · intro i j a b hi
    rw [Category.assoc, ← Category.assoc,rest, ho _ _ _ _ hi]

lemma Detects.head {U : Patch A B (k+1) n} {V : Patch A B k n}
    {Z : C} {p : V.obj ⟶ Z} (hp : Detects V p) (u : U.obj ⟶ V.obj)
    (rest : ∀ s b l h, U.ι s b l h ≫ u = V.ι s b (by omega) h)
    (h : k+t = n) {T : C} (x : A.obj k ⊗ B.obj t ⟶ T)
    (l : A.d k ▷ B.obj t ≫ x = 0) (r : A.obj k ◁ B.d t ≫ x = 0) :
    ∃ v : Z ⟶ T, V.ι k t le_rfl h ≫ p ≫ v = x ∧ u ≫ p ≫ v = 0 := by
  obtain ⟨v,hv,ho⟩ := hp k t le_rfl h x l r
  refine ⟨v,hv,U.ext _ _ ?_⟩
  intro i j a b
  rw [← Category.assoc,rest,ho _ _ _ _ (by omega),comp_zero]

end Quotients

section Co
variable {C : Type*} [Category* C] [ModelCategory C] [HasZeroMorphisms C]
  {A B D : C} {i : A ⟶ B} {q : B ⟶ D}

lemma relative {U V : C} {g : A ⟶ U} {x : B ⟶ V} {j : U ⟶ V}
    (s : IsPushout i g x j) (hu : IsCofibrant U) (hq : SmashSpec.cofiber i q) :
    ∃ y : V ⟶ D, SmashSpec.cofiber j y ∧ x ≫ y = q ∧ j ≫ y = 0 := by
  have e : i ≫ q = g ≫ (0 : U ⟶ D) := by rw [coZero hq,comp_zero]
  let y := s.desc _ _ e
  have l : x ≫ y = q := s.inl_desc ..
  have r : j ≫ y = 0 := s.inr_desc ..
  obtain ⟨_,hi,O,z,f,w,h⟩ := hq
  have hj := (cofibration_iff _).mpr ((cofibrations C).of_isPushout s.flip
    ((cofibration_iff _).mp hi))
  refine ⟨y,⟨hu,hj,O,z,0,w,?_⟩,l,r⟩
  apply IsPushout.of_top _ (by rw [r,zero_comp]) s
  rw [l,comp_zero,← show f = 0 from by
    rw [← Category.comp_id f,z.hom_ext (𝟙 O) 0,comp_zero]]
  exact h

variable [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]

lemma bothZero (box : BoxLaw C) {R S T : C} {j : R ⟶ S} {p : S ⟶ T}
    (h : SmashSpec.cofiber i q) (h' : SmashSpec.cofiber j p) :
    i ▷ S ≫ (q ⊗ₘ p) = 0 ∧ B ◁ j ≫ (q ⊗ₘ p) = 0 := by
  have := h'.2.1
  have := h.2.1
  have hs := isCofibrant_of_cofibration j (hX := h'.1)
  have hb := isCofibrant_of_cofibration i (hX := h.1)
  constructor
  · rw [MonoidalCategory.tensorHom_def, ← Category.assoc,
      coZero (((DerivedSmash.exactness box).1 S hs _ _ h).2), zero_comp]
  · rw [tensorHom_def', ← Category.assoc,
      coZero (((DerivedSmash.exactness box).1 B hb _ _ h').1), zero_comp]
end Co

section Presentation
open IndexGeometry.TOP05.Convolution

@[instance_reducible] def closedSmash (P : Presentation.{u}) :
    letI := P.strict
    letI := P.sym
    MonoidalClosed Sp.{u} := by
  letI := P.strict
  letI := P.sym
  constructor
  intro B
  let e := fun A Z : Sp.{u} => (dayEquiv (C := Z) (P.d A B)).trans (endEquiv (internal B Z)).symm
  refine ⟨_,(Adjunction.adjunctionOfEquivRight (F := tensorRight B)
    (G_obj := fun Z => obj (internal B Z)) e ?_).ofNatIsoLeft
    (BraidedCategory.tensorLeftIsoTensorRight B).symm⟩
  intro A X Z f g
  apply Map.ext
  funext n
  apply BasedMap.ext
  intro x
  apply sectionExt
  intro b y
  have h := P.maps f (𝟙 B)
  rw [tensorHom_id] at h
  exact congrArg ((show Map (X ⊗ B) Z from g).level _) (h n b x y)
end Presentation

lemma orthZero (P : Presentation.{u}) [Preadditive Ho.{u}] :
    letI := strictZeros.{u}
    ∀ A B : Sp.{u}, orthQ.map (0 : A ⟶ B) = 0 := by
  let := strictZeros.{u}
  let := P.model
  have : orthQ.IsLocalization (weakEquivalences Sp.{u}) := by
    rw [P.weak_eq]
    exact inferInstanceAs (orthWeak.Q.IsLocalization orthWeak)
  exact localZero orthQ

lemma tensorNat (P : Presentation.{u}) {A B D T : Sp.{u}}
    (a : cofObj P A) (b : cofObj P B) (d : cofObj P D) (w : cofObj P T)
    (f : A ⟶ D) (g : B ⟶ T) :
    letI := P.strict
    letI := P.derived
    (orthQ.map f ⊗ₘ orthQ.map g) ≫ (tensorComparison P d w).hom =
    (tensorComparison P a b).hom ≫ orthQ.map (f ⊗ₘ g) := by
  let := P.model
  let := P.strict
  let := P.sym
  let := P.closedCof
  let := P.derived
  let := P.braiding
  let := P.descent
  exact Functor.LaxMonoidal.μ_natural (CofibrantObject.ι ⋙ orthQ)
    (show (⟨A,a⟩ : CofibrantObject Sp) ⟶ ⟨D,d⟩ from ⟨f⟩)
    (show (⟨B,b⟩ : CofibrantObject Sp) ⟶ ⟨T,w⟩ from ⟨g⟩)

/-- The child comparison uses its own record for the collapse of a cone.
Its point-set map and all three properties give the required window data. -/
lemma collapseExists (P : Presentation.{u}) {A B D : Sp.{u}} {i : A ⟶ B} {p : B ⟶ D}
    (hp : letI := P.model; SmashSpec.cofiber i p) : Nonempty (Collapse i p) := by
  obtain ⟨c⟩ := RealizationFiber.collapseExists P hp
  exact ⟨⟨c.c,c.inc,c.cyl,c.iso⟩⟩

def restrictIso (P : Presentation.{u}) : orthQ ≅ restriction ⋙ seq P :=
  RealizationFiber.restrictIso P ≪≫ Functor.associator _ _ _

section Resolution
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E} {F : Fiber P R}
    {X Y : Ho.{u}} {D : Resolution F X} {G : Resolution F Y}

structure Row (D : Resolution F X) (s : ℕ) {A B : Sp.{u}} (i : A ⟶ B) where
  a : orthQ.obj B ≅ stage F X s
  L : Sp.{u}
  p : B ⟶ L
  b : orthQ.obj L ≅ layer F X s
  co : letI := P.model; SmashSpec.cofiber i p
  proj : orthQ.map p ≫ b.hom = a.hom ≫ insert P R (stage F X s)

def productIso {A B : Sp.{u}} (P : Presentation.{u}) (ha : cofObj P A) (hb : cofObj P B)
    (a : orthQ.obj A ≅ X) (b : orthQ.obj B ≅ Y) :
    orthQ.obj (letI := P.strict; A ⊗ B) ≅ smash P X Y :=
  letI := P.derived
  (tensorComparison P ha hb).symm ≪≫ tensorIso a b

lemma productNat {A B A' B' : Sp.{u}} {X' Y' : Ho.{u}} (P : Presentation.{u})
    (ha : cofObj P A) (hb : cofObj P B) (hc : cofObj P A') (hd : cofObj P B')
    {a : orthQ.obj A ≅ X} {b : orthQ.obj B ≅ Y}
    {c : orthQ.obj A' ≅ X'} {d : orthQ.obj B' ≅ Y'}
    {f : A ⟶ A'} {g : B ⟶ B'} {i : X ⟶ X'} {j : Y ⟶ Y'}
    (l : orthQ.map f ≫ c.hom = a.hom ≫ i) (r : orthQ.map g ≫ d.hom = b.hom ≫ j) :
    letI := P.strict
    letI := P.derived
    orthQ.map (f ⊗ₘ g) ≫ (productIso P hc hd c d).hom =
      (productIso P ha hb a b).hom ≫ (i ⊗ₘ j) := by
  let := P.strict
  let := P.derived
  apply (cancel_epi (tensorComparison P ha hb).hom).mp
  change _ ≫ _ ≫ (tensorComparison P hc hd).inv ≫ (c.hom ⊗ₘ d.hom) =
    _ ≫ ((tensorComparison P ha hb).inv ≫ (a.hom ⊗ₘ b.hom)) ≫ _
  erw [← Category.assoc,← tensorNat P ha hb hc hd,Category.assoc,Iso.hom_inv_id_assoc,
    Category.assoc (tensorComparison P ha hb).inv, Iso.hom_inv_id_assoc,
    tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,l,r]

lemma changeThird {A B C C' : Ho.{u}} {f : A ⟶ B} {p : B ⟶ C}
    (tri : Triangle P f p) (e : C ≅ C') : Triangle P f (p ≫ e.hom) := by
  obtain ⟨U,V,w,a,b,c,l,r⟩ := tri
  exact ⟨U,V,w,a,b,e.symm ≪≫ c,l,by simp [r]⟩

lemma idSquare {A : Sp.{u}} {X : Ho.{u}} (a : orthQ.obj A ≅ X) :
    orthQ.map (𝟙 A) ≫ a.hom = a.hom ≫ 𝟙 X := by simp

theorem diagonal [Preadditive Ho.{u}] (D : Resolution F X) (G : Resolution F Y) :
    letI := P.model
    letI := P.strict
    letI := strictZeros.{u}
    ∀ {N n k : ℕ} {A B : Segment Sp.{u} N} {U : Patch A B k n},
    n < N → Built A B n U →
    (∀ s, s < N → Row D s (A.d s)) → (∀ t, t < N → Row G t (B.d t)) →
    ∀ {Z : Sp.{u}} (p : U.obj ⟶ Z), Detects U p → Diagonal D G (orthQ.map p) := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  let := P.derived
  let := strictZeros.{u}
  intro N n k A B U hn h x y
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  induction h with
  | base =>
    intro Z p hp
    let a := x n hn
    let b := y 0 (by omega)
    obtain ⟨l,r⟩ := bothZero box a.co b.co
    obtain ⟨v,hv,_⟩ := hp n 0 le_rfl rfl _ l r
    have eq : p ≫ v = a.p ⊗ₘ b.p := (Category.id_comp _).symm.trans hv
    let u := productIso P (A.cof n) (B.cof 0) a.a b.a
    let w := productIso P (coCof a.co) (coCof b.co) a.b b.b
    refine Diagonal.iso u _ _ (.start n 0) (orthQ.map v ≫ w.hom) ?_
    erw [← Category.assoc, ← orthQ.map_comp,eq]
    exact productNat P _ _ _ _ a.proj b.proj
  | @add k t U V e old j sq rest ih =>
    intro Z p hp
    let a := x k (by omega)
    let b := y (t+1) (by omega)
    obtain ⟨l,r⟩ := bothZero box a.co b.co
    obtain ⟨v,hv,hz⟩ := hp.head j rest (by omega) _ l r
    have co := ((DerivedSmash.exactness box).1 _ (B.cof (t+1)) _ _ a.co).2
    obtain ⟨q,hq,hl,hr⟩ := relative sq (old.cof box (by omega)) co
    let u := productIso P (coCof a.co) (B.cof (t+1)) a.b b.a
    let w := productIso P (coCof a.co) (coCof b.co) a.b b.b
    have he : p ≫ v = q ≫ (a.L ◁ b.p) := by
      apply sq.hom_ext
      · erw [hv, ← Category.assoc,hl]
        exact MonoidalCategory.tensorHom_def _ _
      · rw [hz,← Category.assoc,hr,zero_comp]
    refine Diagonal.attach k (t+1) (orthQ.map j) _
      (changeThird (coTriangle P hq) u) _ _ (ih _ (hp.restrict j rest))
      (𝟙 _) (by rw [Category.comp_id,orthQ.map_comp]) (orthQ.map v ≫ w.hom) ?_
    have hn' := productNat P (coCof a.co) (B.cof (t+1)) (coCof a.co) (coCof b.co)
      (idSquare a.b) b.proj
    erw [id_tensorHom,id_tensorHom] at hn'
    erw [← Category.assoc,← orthQ.map_comp,he,orthQ.map_comp,Category.assoc,hn',Category.assoc (orthQ.map q) u.hom]
    rfl
end Resolution

section Assemble
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E} {F : Fiber P R}
    {X Y : Ho.{u}}

def singleIso {C : Type*} [Category* C] [ModelCategory C] [MonoidalCategory C]
    {N n : ℕ} {A B : Segment C N} (U : Patch A B n n) :
    U.obj ≅ A.obj n ⊗ B.obj 0 where
  hom := U.desc (singleton A B n).inc
  inv := U.ι n 0 le_rfl rfl
  hom_inv_id := by
    apply U.ext
    intro s t a b
    obtain rfl : t = 0 := by omega
    obtain rfl : s = n := by omega
    erw [Patch.ι_desc_assoc,Category.comp_id]
    exact Category.id_comp _
  inv_hom_id := U.ι_desc _ _ _ _ _

def assemble [Preadditive Ho.{u}] (D : Resolution F X) (G : Resolution F Y) :
    letI := P.model
    letI := P.strict
    letI := strictZeros.{u}
    ∀ (A B : ∀ i : ℕ, Segment Sp.{u} (i+1))
      (_a : ∀ i, Refinement (A (i+1)) (A i).obj (A i).d)
      (_b : ∀ i, Refinement (B (i+1)) (B i).obj (B i).d),
      (∀ n s, s < n+1 → Row D s ((A n).d s)) →
      (∀ n t, t < n+1 → Row G t ((B n).d t)) →
      ∀ (Z : ℕ → Sp.{u}) (p : ∀ n, total A B n ⟶ Z n),
      (∀ n, SmashSpec.cofiber (lowerMap (union (A n) (B n) (n+1))
        (union (A n) (B n) n)) (p n)) → FilteredSource D G := by
  letI := P.model
  letI := P.strict
  letI := P.sym
  letI := closedSmash P
  letI := strictZeros.{u}
  intro A B a b x y Z p hp
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  let j := singleIso (union (A 0) (B 0) 0)
  let e := productIso P ((A 0).cof 0) ((B 0).cof 0)
    (x 0 0 (by omega)).a (y 0 0 (by omega)).a
  refine ⟨total A B,transition A B a b,total_cof A B box,
    orthQ.mapIso j ≪≫ e, fun n => orthQ.obj (Z n),fun n => orthQ.map (p n),?_,?_⟩
  · intro n
    rw [← orthQ.map_comp]
    unfold transition
    rw [lower_change _ _ _ _ (union (A n) (B n) (n+1)),Category.assoc,coZero (hp n),
      comp_zero,orthZero P]
  · intro n
    exact diagonal D G (Nat.lt_succ_self n) (union_built _ _ _) (x n) (y n) _
      (detects_quotient _ _ _ (fun _ h => coDesc (hp n) _ h))

theorem sourceExists [Preadditive Ho.{u}] (D : Resolution F X) (G : Resolution F Y) :
    letI := P.model
    letI := P.strict
    ∀ (A B : ∀ i : ℕ, Segment Sp.{u} (i+1))
      (a : ∀ i, Refinement (A (i+1)) (A i).obj (A i).d)
      (b : ∀ i, Refinement (B (i+1)) (B i).obj (B i).d),
      (∀ n s, s < n+1 → Row D s ((A n).d s)) →
      (∀ n t, t < n+1 → Row G t ((B n).d t)) →
      ∃ S : FilteredSource D G, ∃ _e : S.C = total A B, HEq S.d (transition A B a b) := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  let := strictZeros.{u}
  intro A B a b x y
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  choose Z p hp using fun n : ℕ =>
    coExists (lowerMap (union (A n) (B n) (n+1)) (union (A n) (B n) n))
      ((union_built _ _ _).cof box le_rfl) (lower_cof box (by omega) _ _)
  exact ⟨assemble D G A B a b x y Z p hp,rfl,HEq.rfl⟩
end Assemble

open private onSequential from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Adams

lemma detectsSeq (P : Presentation.{u}) {A B : SequentialSpectrum.{u}} (f : A ⟶ B)
    (hf : IsIso ((seq P).map f)) : stableEquivalences f := by
  intro j
  let e := onSequential P j
  have h : IsIso ((seq P ⋙ homotopy j).map f) :=
    inferInstanceAs (IsIso ((homotopy j).map ((seq P).map f)))
  change IsIso ((stableGroupFunctor j).map f)
  have eq : (stableGroupFunctor j).map f = e.inv.app A ≫ (seq P ⋙ homotopy j).map f ≫ e.hom.app B := by
    erw [e.hom.naturality, Iso.inv_hom_id_assoc (e.app A)]
  rw [eq]
  infer_instance

lemma compareStrict (P : Presentation.{u}) {A B X Y : SequentialSpectrum.{u}}
    {i : A ⟶ B} {j : X ⟶ Y} {x : A ⟶ X} {y : B ⟶ Y} (w : i ≫ y = x ≫ j)
    (hx : stableEquivalences x) (hy : stableEquivalences y) :
    ∃ c : (seq P).obj (convenientMappingCofiber i) ≅ (seq P).obj (convenientMappingCofiber j),
      (seq P).map (convenientCofiberInclusion i) ≫ c.hom =
        (seq P).map y ≫ (seq P).map (convenientCofiberInclusion j) := by
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let := p
  obtain ⟨c,hc,l,_⟩ := Triangles.coneMapExists x y w
  have : IsIso (localizeSpectrum.map c) := stableEquivalences.Q_inverts _ (hc hx hy)
  refine ⟨P.comparison.functor.mapIso (asIso (localizeSpectrum.map c)),?_⟩
  exact ((seq P).map_comp _ _).symm.trans
    ((congrArg (seq P).map l).trans ((seq P).map_comp _ _))

lemma compareCone (P : Presentation.{u}) {A B X Y : SequentialSpectrum.{u}}
    {i : A ⟶ B} {j : X ⟶ Y} (a : (seq P).obj A ≅ (seq P).obj X)
    (b : (seq P).obj B ≅ (seq P).obj Y)
    (w : (seq P).map i ≫ b.hom = a.hom ≫ (seq P).map j) :
    ∃ c : (seq P).obj (convenientMappingCofiber i) ≅ (seq P).obj (convenientMappingCofiber j),
      (seq P).map (convenientCofiberInclusion i) ≫ c.hom =
        b.hom ≫ (seq P).map (convenientCofiberInclusion j) := by
  obtain ⟨_,_,_,_,_,_,_,_,M,hw,_,_,hl⟩ := StableModel.both.{u}.1
  let := M
  have : (seq P).IsLocalization (weakEquivalences SequentialSpectrum.{u}) :=
    Functor.IsLocalization.of_equivalence_target localizeSpectrum _ _ P.comparison (Iso.refl _)
  obtain ⟨_,_,_,_,s,t,p,q,r,u,x,y,wp,wq,wr,wu,h₁,h₂,h₃,hx,hy⟩ :=
    modelSquare (seq P) i j a b w
  have inv {U V : SequentialSpectrum.{u}} {f : U ⟶ V} (h : WeakEquivalence f) :
      IsIso ((seq P).map f) := Localization.inverts (seq P) _ _ ((weakEquivalence_iff _).mp h)
  have := inv wp
  have := inv wq
  have := inv wr
  have := inv wu
  obtain ⟨l,hl⟩ := compareStrict P h₁ (detectsSeq P p inferInstance) (detectsSeq P q inferInstance)
  obtain ⟨m,hm⟩ := compareStrict P h₂ (detectsSeq P r inferInstance) (detectsSeq P u inferInstance)
  obtain ⟨v,hv⟩ := compareStrict P h₃ (detectsSeq P x (by rw [hx]; infer_instance))
    (detectsSeq P y (by rw [hy]; infer_instance))
  refine ⟨l.symm ≪≫ v ≪≫ m.symm,?_⟩
  apply (cancel_epi ((seq P).map q)).mp
  apply (cancel_mono m.hom).mp
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc, Iso.inv_hom_id,
    Category.comp_id,hm]
  rw [← Category.assoc, ← hl, Category.assoc, l.hom_inv_id_assoc, hv,hy]
  simp only [Category.assoc]

section Rows
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X Y : Ho.{u}} (D : Resolution F X)

/-- Match a strict tower arrow to a chosen row of the resolution. -/
lemma matchTriangle {A B D' A' B' D'' : Ho.{u}} {i : A ⟶ B} {q : B ⟶ D'}
    {j : A' ⟶ B'} {p : B' ⟶ D''} (h : Triangle P i q) (h' : Triangle P j p)
    (a : A ≅ A') (b : B ≅ B') (e : i ≫ b.hom = a.hom ≫ j) :
    ∃ c : D' ≅ D'', q ≫ c.hom = b.hom ≫ p := by
  obtain ⟨U,V,f,x,y,z,l,r⟩ := h
  obtain ⟨U',V',g,x',y',z',l',r'⟩ := h'
  have w : (seq P).map f ≫ (y.symm ≪≫ b ≪≫ y').hom =
      (x.symm ≪≫ a ≪≫ x').hom ≫ (seq P).map g := by
    apply (cancel_epi x.hom).mp
    simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc]
    rw [← Category.assoc, ← l,Category.assoc,y.hom_inv_id_assoc,← Category.assoc,e,
      Category.assoc,l']
  obtain ⟨k,hk⟩ := compareCone P _ _ w
  refine ⟨z ≪≫ k ≪≫ z'.symm,?_⟩
  apply (cancel_mono z'.hom).mp
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id,Category.comp_id,r']
  rw [← Category.assoc,r,Category.assoc,hk]
  simp

structure Identified (D : Resolution F X) (A : ℕ → Sp.{u}) (i : ∀ s, A (s+1) ⟶ A s) where
  a : ∀ n, orthQ.obj (A n) ≅ stage F X n
  comm : ∀ n, orthQ.map (i n) ≫ (a n).hom = (a (n+1)).hom ≫ down D n

lemma identifiedExists : ∃ (A : ℕ → Sp.{u}) (i : ∀ s, A (s+1) ⟶ A s),
    Nonempty (Identified D A i) := by
  let := P.model
  have : orthQ.IsLocalization (weakEquivalences Sp.{u}) := by
    rw [P.weak_eq]
    exact inferInstanceAs (orthWeak.Q.IsLocalization orthWeak)
  obtain ⟨B,p,hp⟩ := replaceTower orthQ (stage F X) (down D)
  exact ⟨_,p,⟨⟨fun n => (B n).iso,fun n => (hp n).2⟩⟩⟩

variable {D}
def Identified.pull {A : ℕ → Sp.{u}} {i : ∀ s, A (s+1) ⟶ A s}
    (a : Identified D A i) : letI := P.model
    ∀ {N : ℕ} (B : Segment Sp.{u} N), Refinement B A i → Identified D B.obj B.d := by
  letI := P.model
  intro N B r
  have w (n : ℕ) : IsIso (orthQ.map (r.π n)) := orthWeak.Q_inverts _
    (by rw [← P.weak_eq]; exact (r.triv n).2)
  refine ⟨fun n => asIso (orthQ.map (r.π n)) ≪≫ a.a n,?_⟩
  intro n
  simp only [Iso.trans_hom,asIso_hom]
  rw [← Category.assoc,← orthQ.map_comp,r.comm,orthQ.map_comp,Category.assoc,a.comm,
    Category.assoc]

lemma rows (D : Resolution F X) : letI := P.model
    ∀ {N : ℕ} {A : Segment Sp.{u} N} (_a : Identified D A.obj A.d)
      (s : ℕ), s < N → Nonempty (Row D s (A.d s)) := by
  let := P.model
  let := strictZeros.{u}
  intro N A a s h
  obtain ⟨L,p,hp⟩ := coExists _ (A.cof (s+1)) (A.arrow s h)
  obtain ⟨b,hb⟩ := matchTriangle (coTriangle P hp) (D.triangles s)
    (a.a (s+1)) (a.a s) (a.comm s)
  exact ⟨⟨a.a s,L,p,b,hp,hb⟩⟩

lemma inputSystem (D : Resolution F X) : letI := P.model
    ∃ (A : ∀ n : ℕ, Segment Sp.{u} (n+1))
      (_ : ∀ i, Refinement (A (i+1)) (A i).obj (A i).d),
      ∀ n, Nonempty (Identified D (A n).obj (A n).d) := by
  let := P.model
  obtain ⟨X,i,⟨x⟩⟩ := identifiedExists D
  obtain ⟨A,⟨z⟩,r⟩ := refiningSystem X i
  have h (n : ℕ) : Nonempty (Identified D (A n).obj (A n).d) := by
    induction n with
    | zero => exact ⟨x.pull _ z⟩
    | succ n ih => exact ⟨ih.some.pull _ (r n).some⟩
  exact ⟨fun n => A (n+1),fun n => (r (n+1)).some,fun n => h (n+1)⟩

theorem filteredSourceExists [Preadditive Ho.{u}] (D : Resolution F X) (G : Resolution F Y) :
    Nonempty (FilteredSource D G) := by
  let := P.model
  let := P.strict
  obtain ⟨A,a,x⟩ := inputSystem D
  obtain ⟨B,b,y⟩ := inputSystem G
  obtain ⟨S,_⟩ := sourceExists D G A B a b
    (fun n s h => (rows D (x n).some s h).some)
    (fun n t h => (rows G (y n).some t h).some)
  exact ⟨S⟩
end Rows

section Frames
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X Y W : Ho.{u}} {D : Resolution F X} {G : Resolution F Y}

structure Frame (D : Resolution F X) where
  terms : letI := P.model; ∀ n : ℕ, Segment Sp.{u} (n+1)
  refineAt : letI := P.model; ∀ i, Refinement (terms (i+1)) (terms i).obj (terms i).d
  idAt : letI := P.model; ∀ n, Identified D (terms n).obj (terms n).d
  compat : letI := P.model; ∀ n s, orthQ.map ((refineAt n).π s) ≫ ((idAt n).a s).hom =
    ((idAt (n+1)).a s).hom

lemma frameExists (D : Resolution F X) : Nonempty (Frame D) := by
  let := P.model
  obtain ⟨X,i,⟨x⟩⟩ := identifiedExists D
  obtain ⟨A,⟨z⟩,r⟩ := refiningSystem X i
  let y : ∀ n, Identified D (A n).obj (A n).d :=
    Nat.rec (x.pull _ z) (fun n t => t.pull _ (r n).some)
  exact ⟨⟨fun n => A (n+1),fun n => (r (n+1)).some,fun n => y (n+1),fun _ _ => rfl⟩⟩

variable (A : Frame D) (B : Frame G)

def Frame.row (n s : ℕ) (h : s < n+1) : letI := P.model; Row D s ((A.terms n).d s) :=
  letI := P.model
  (rows D (A.idAt n) s h).some

def Frame.cell (m s t : ℕ) :
    orthQ.obj (letI := P.model; letI := P.strict; (A.terms m).obj s ⊗ (B.terms m).obj t) ≅
    smash P (stage F X s) (stage F Y t) :=
  letI := P.model
  productIso P ((A.terms m).cof s) ((B.terms m).cof t) ((A.idAt m).a s) ((B.idAt m).a t)

def Frame.diag (n : ℕ) : Sp.{u} :=
  letI := P.model
  letI := P.strict
  total A.terms B.terms n

def Frame.d (n : ℕ) : A.diag B (n+1) ⟶ A.diag B n :=
  letI := P.model
  letI := P.strict
  transition _ _ A.refineAt B.refineAt n

def Frame.enter (n s t : ℕ) (e : s+t = n) :
    smash P (stage F X s) (stage F Y t) ⟶ orthQ.obj (A.diag B n) :=
  letI := P.model
  letI := P.strict
  (A.cell B n s t).inv ≫ orthQ.map ((union (A.terms n) (B.terms n) n).ι s t (by omega) e)

lemma Frame.project (n m : ℕ) (h : n ≤ m) (s t : ℕ) (e : s+t = n) :
    letI := P.model
    letI := P.strict
    orthQ.map ((union (A.terms m) (B.terms m) n).ι s t (by omega) e ≫
      projectTo _ _ A.refineAt B.refineAt n m h) =
      (A.cell B m s t).hom ≫ A.enter B n s t e := by
  let := P.model
  let := P.strict
  let := P.derived
  induction h with
  | refl =>
    simp only [projectTo,Nat.leRecOn_self,Category.comp_id, Frame.enter]
    erw [Iso.hom_inv_id_assoc]; rfl
  | @step m h ih =>
    have eq := productNat P ((A.terms (m+1)).cof s) ((B.terms (m+1)).cof t)
      ((A.terms m).cof s) ((B.terms m).cof t)
      (a := (A.idAt (m+1)).a s) (b := (B.idAt (m+1)).a t)
      (i := 𝟙 _) (j := 𝟙 _) ((A.compat m s).trans (Category.comp_id _).symm)
      ((B.compat m t).trans (Category.comp_id _).symm)
    erw [id_tensorHom_id,Category.comp_id] at eq
    erw [projectTo_succ _ _ _ _ n m h,ι_change_assoc,orthQ.map_comp,ih,
      ← Category.assoc]
    exact congrArg (fun f => f ≫ A.enter B n s t e) eq

lemma Frame.left (n s t : ℕ) (h : s+t = n) :
    letI := P.derived
    A.enter B (n+1) (s+1) t (by omega) ≫ orthQ.map (A.d B n) =
      down D s ▷ stage F Y t ≫ A.enter B n s t h := by
  let := P.model
  let := P.strict
  let := P.derived
  apply (cancel_epi (A.cell B (n+1) (s+1) t).hom).mp
  let U := union (A.terms (n+1)) (B.terms (n+1)) n
  let V := union (A.terms (n+1)) (B.terms (n+1)) (n+1)
  have z := productNat P ((A.terms (n+1)).cof (s+1)) ((B.terms (n+1)).cof t)
    ((A.terms (n+1)).cof s) ((B.terms (n+1)).cof t)
    ((A.idAt (n+1)).comm s) (idSquare ((B.idAt (n+1)).a t))
  erw [tensorHom_id,tensorHom_id] at z
  have r := A.project B n (n+1) (by omega) s t h
  rw [projectTo_succ _ _ _ _ n n le_rfl] at r
  simp only [projectTo,Nat.leRecOn_self,Category.comp_id] at r
  unfold Frame.enter Frame.d transition
  erw [Category.assoc _ _ (orthQ.map _), Iso.hom_inv_id_assoc]
  erw [← orthQ.map_comp, lower_fst_assoc V U s t h,
    orthQ.map_comp, r, ← Category.assoc, z, Category.assoc]
  rfl

lemma Frame.right (n s t : ℕ) (h : s+t = n) :
    letI := P.derived
    A.enter B (n+1) s (t+1) (by omega) ≫ orthQ.map (A.d B n) =
      stage F X s ◁ down G t ≫ A.enter B n s t h := by
  let := P.model
  let := P.strict
  let := P.derived
  apply (cancel_epi (A.cell B (n+1) s (t+1)).hom).mp
  let U := union (A.terms (n+1)) (B.terms (n+1)) n
  let V := union (A.terms (n+1)) (B.terms (n+1)) (n+1)
  have z := productNat P ((A.terms (n+1)).cof s) ((B.terms (n+1)).cof (t+1))
    ((A.terms (n+1)).cof s) ((B.terms (n+1)).cof t)
    (idSquare ((A.idAt (n+1)).a s)) ((B.idAt (n+1)).comm t)
  erw [id_tensorHom,id_tensorHom] at z
  have r := A.project B n (n+1) (by omega) s t h
  rw [projectTo_succ _ _ _ _ n n le_rfl] at r
  simp only [projectTo,Nat.leRecOn_self,Category.comp_id] at r
  unfold Frame.enter Frame.d transition
  erw [Category.assoc _ _ (orthQ.map _), Iso.hom_inv_id_assoc]
  erw [← orthQ.map_comp, lower_snd_assoc V U s t h,
    orthQ.map_comp, r, ← Category.assoc, z, Category.assoc]
  rfl

def Frame.aug : orthQ.obj (A.diag B 0) ≅ smash P X Y :=
  letI := P.model
  letI := P.strict
  orthQ.mapIso (singleIso (union (A.terms 0) (B.terms 0) 0)) ≪≫ A.cell B 0 0 0

lemma Frame.zero : A.enter B 0 0 0 rfl = (A.aug B).inv := rfl

lemma Frame.extension [Preadditive Ho.{u}] (n : ℕ) :
    ∃ (Q : Ho.{u}) (p : orthQ.obj (A.diag B n) ⟶ Q),
      orthQ.map (A.d B n) ≫ p = 0 ∧ Extends P E p := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  let := strictZeros.{u}
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  obtain ⟨Z,p,hp⟩ := coExists (lowerMap (union (A.terms n) (B.terms n) (n+1))
    (union (A.terms n) (B.terms n) n)) ((union_built _ _ _).cof box le_rfl)
    (lower_cof box (by omega) _ _)
  refine ⟨_,orthQ.map p,?_,(diagonal D G (Nat.lt_succ_self n) (union_built _ _ _)
    (A.row n) (B.row n) _ (detects_quotient _ _ p (fun _ h => coDesc hp _ h))).extendsLayer⟩
  erw [← orthQ.map_comp]
  unfold Frame.d transition
  erw [lower_change _ _ _ _ (union (A.terms n) (B.terms n) (n+1)),
    Category.assoc,coZero hp,comp_zero,orthZero P]

structure Lift (A : Frame D) (B : Frame G) (H : Resolution F W) (m : smash P X Y ⟶ W) where
  obj : ℕ → Sp.{u}
  i : ∀ n, obj (n+1) ⟶ obj n
  idAt : Identified H obj i
  f : ∀ n, A.diag B n ⟶ obj n
  input : orthQ.map (f 0) ≫ (idAt.a 0).hom = (A.aug B).hom ≫ m
  comm : ∀ n, A.d B n ≫ f n = f (n+1) ≫ i n

lemma liftExists (H : Resolution F W) (m : smash P X Y ⟶ W) :
    Nonempty (Lift A B H m) := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let := p
  let : Preadditive Ho.{u} := Preadditive.ofFullyFaithful P.comparison.fullyFaithfulInverse
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  obtain ⟨T,d,f,hf,h⟩ := mapTower H (A.diag B) (A.d B) (total_cof _ _ box)
    (A.extension B) ((A.aug B).hom ≫ m)
  exact ⟨⟨_,d,⟨fun n => (T n).iso,fun n => (h n).2.1⟩,f,hf,fun n => (h n).2.2⟩⟩

variable {A B} {H : Resolution F W} {m : smash P X Y ⟶ W} (L : Lift A B H m)
def Lift.out (n : ℕ) : orthQ.obj (A.diag B n) ⟶ stage F W n :=
  orthQ.map (L.f n) ≫ (L.idAt.a n).hom

lemma Lift.square (n : ℕ) :
    L.out (n+1) ≫ down H n = orthQ.map (A.d B n) ≫ L.out n := by
  unfold Lift.out
  rw [← Category.assoc (orthQ.map (A.d B n)), ← orthQ.map_comp,L.comm,
    orthQ.map_comp,Category.assoc _ (orthQ.map (L.i n)),L.idAt.comm,Category.assoc]

def Lift.w (s t : ℕ) :
    smash P (stage F X s) (stage F Y t) ⟶ stage F W (s+t) :=
  A.enter B (s+t) s t rfl ≫ L.out (s+t)

lemma Lift.left (s t : ℕ) :
    letI := P.derived
    down D s ▷ stage F Y t ≫ L.w s t =
      L.w (s+1) t ≫ eqToHom (by rw [Nat.succ_add]) ≫ down H (s+t) := by
  let := P.derived
  have cast (n : ℕ) (h : (s+1)+t = n) :
      L.w (s+1) t ≫ eqToHom (congrArg (stage F W) h) =
      A.enter B n (s+1) t h ≫ L.out n := by
    subst n
    rw [eqToHom_refl,Category.comp_id]; rfl
  rw [← Category.assoc,cast _ (Nat.succ_add s t),Category.assoc,L.square,
    ← Category.assoc,A.left _ _ _ _ rfl]
  erw [Category.assoc]
  rfl

lemma Lift.right (s t : ℕ) :
    letI := P.derived
    stage F X s ◁ down G t ≫ L.w s t = L.w s (t+1) ≫ down H (s+t) := by
  let := P.derived
  unfold Lift.w
  erw [Category.assoc _ (L.out _), L.square (s+t), ← Category.assoc _ (orthQ.map (A.d B (s+t))),
    A.right _ _ _ _ rfl]
  exact (Category.assoc _ _ _).symm

lemma Lift.base : L.w 0 0 = m := by
  unfold Lift.w Lift.out
  erw [L.input, Frame.zero, Iso.inv_hom_id_assoc]

lemma Lift.toInput_eq (s t : ℕ) :
    letI := P.derived
    L.w s t ≫ toInput H (s+t) = (toInput D s ⊗ₘ toInput G t) ≫ m := by
  let := P.derived
  induction t with
  | succ t ih =>
    erw [show toInput H (s+(t+1)) = down H (s+t) ≫ toInput H (s+t) from rfl,
      ← Category.assoc,← L.right,Category.assoc,ih,whiskerLeft_comp_tensorHom_assoc]
    rfl
  | zero =>
    induction s with
    | zero =>
      erw [L.base,toInput,toInput,toInput,id_tensorHom_id,Category.id_comp,Category.comp_id]
    | succ s ih =>
      have h := L.left s 0
      erw [eqToHom_refl,Category.id_comp] at h
      erw [show toInput H (s+1+0) = down H (s+0) ≫ toInput H (s+0) from rfl,
        ← Category.assoc,← h,Category.assoc,ih,whiskerRight_comp_tensorHom_assoc]
      rfl

end Frames

section Bounded
variable {C : Type*} [Category* C] [ModelCategory C] [HasZeroMorphisms C]

lemma liftOn {N : ℕ} {X : ℕ → C} {i : ∀ n, X (n+1) ⟶ X n}
    {S : Segment C N} (r : Refinement S X i) (Y : ℕ → C)
    (j : ∀ n, Y (n+1) ⟶ Y n)
    (hc : ∀ n, n ≤ N → IsCofibrant (Y n)) (hj : ∀ n, n < N → Cofibration (j n))
    (f : ∀ n, n ≤ N → (Y n ⟶ X n))
    (hf : ∀ n (h : n < N), j n ≫ f n (by omega) = f (n+1) h ≫ i n) :
    ∃ g : ∀ n, Y n ⟶ S.obj n, (∀ n (h : n ≤ N), g n ≫ r.π n = f n h) ∧
      ∀ n, n < N → j n ≫ g n = g (n+1) ≫ S.d n := by
  let T := fun n => {g : Y n ⟶ S.obj n // ∀ h, g ≫ r.π n = f n h}
  have fib (n : ℕ) : Fibration (r.π n) := (fibration_iff _).mpr (r.triv n).1
  have weak (n : ℕ) : WeakEquivalence (r.π n) := (weakEquivalence_iff _).mpr (r.triv n).2
  have startT (n : ℕ) : Nonempty (T n) := by
    by_cases h : n ≤ N
    · have := hc n h
      let sq : CommSq (initial.to _) (initial.to (Y n)) (r.π n) (f n h) :=
        ⟨initial.hom_ext _ _⟩
      exact ⟨⟨sq.lift,fun _ => sq.fac_right⟩⟩
    · exact ⟨⟨0,fun hn => (h hn).elim⟩⟩
  have stepT (n : ℕ) (x : T (n+1)) :
      ∃ y : T n, n < N → j n ≫ y.val = x.val ≫ S.d n := by
    by_cases h : n < N
    · have := hj n h
      let sq : CommSq (x.val ≫ S.d n) (j n) (r.π n) (f n (by omega)) :=
        ⟨by rw [Category.assoc,r.comm,← Category.assoc,x.property h,hf n h]⟩
      exact ⟨⟨sq.lift,fun _ => sq.fac_right⟩,fun _ => sq.fac_left⟩
    · exact ⟨(startT n).some,fun hn => (h hn).elim⟩
  obtain ⟨g,_,hg⟩ := downward (A := T) (fun n => (startT n).some)
    (fun n x y => n < N → j n ≫ y.val = x.val ≫ S.d n) stepT N
  exact ⟨fun n => (g n).val,fun n => (g n).property,fun n hn => hg n hn hn⟩
end Bounded

section Realization
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X Y W : Ho.{u}} {D : Resolution F X} {G : Resolution F Y}
    {H : Resolution F W} {m : smash P X Y ⟶ W} {A : Frame D} {B : Frame G}
    (L : Lift A B H m)

lemma Lift.onWindow (N : ℕ) : letI := P.model
    letI := P.strict
    ∀ (S : Segment Sp.{u} N) (r : Refinement S L.obj L.i),
    let U := union (A.terms N) (B.terms N)
    ∃ g : ∀ n, (U n).obj ⟶ S.obj n,
      (∀ n (h : n ≤ N), g n ≫ r.π n =
        projectTo _ _ A.refineAt B.refineAt n N h ≫ L.f n) ∧
      ∀ n, n < N → lowerMap (U (n+1)) (U n) ≫ g n = g (n+1) ≫ S.d n := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  let := strictZeros.{u}
  intro S r U
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  refine liftOn r (fun n => (U n).obj) (fun n => lowerMap (U (n+1)) (U n))
    (fun n h => (union_built _ _ _).cof box (by omega))
    (fun n h => lower_cof box (by omega) _ _)
    (fun n h => projectTo _ _ A.refineAt B.refineAt n N h ≫ L.f n) ?_
  intro n h
  erw [← Category.assoc,project_lower _ _ A.refineAt B.refineAt n N h,
    Category.assoc, L.comm,Category.assoc]
  rfl

lemma Lift.onCells (N : ℕ) : letI := P.model
    letI := P.strict
    ∀ (S : Segment Sp.{u} N) (r : Refinement S L.obj L.i),
    ∃ f : ∀ s t, (A.terms N).obj s ⊗ (B.terms N).obj t ⟶ S.obj (s+t),
      (∀ s t, s+t < N → ((A.terms N).d s ▷ (B.terms N).obj t) ≫ f s t =
          f (s+1) t ≫ eqToHom (by rw [Nat.succ_add]) ≫ S.d (s+t)) ∧
      (∀ s t, s+t < N → ((A.terms N).obj s ◁ (B.terms N).d t) ≫ f s t =
          f s (t+1) ≫ S.d (s+t)) ∧
      ∀ s t, s+t ≤ N → orthQ.map (f s t) ≫ ((L.idAt.pull S r).a (s+t)).hom =
        (A.cell B N s t).hom ≫ L.w s t := by
  let := P.model
  let := P.strict
  intro S r
  let U := union (A.terms N) (B.terms N)
  obtain ⟨g,hg,hc⟩ := L.onWindow N S r
  let f := fun s t => (U (s+t)).ι s t (by omega) rfl ≫ g (s+t)
  refine ⟨f,?_,?_,?_⟩
  · intro s t h
    have shift (n : ℕ) (e : (s+1)+t = n) :
        f (s+1) t ≫ eqToHom (congrArg S.obj e) =
          (U n).ι (s+1) t (by omega) e ≫ g n := by
      subst n
      rw [eqToHom_refl,Category.comp_id]
    rw [← Category.assoc (f (s+1) t),shift _ (Nat.succ_add s t),Category.assoc, ← hc _ h,
      lower_fst_assoc _ _ s t rfl]
  · intro s t h
    unfold f
    erw [Category.assoc _ (g _),← hc _ h,lower_snd_assoc _ _ s t rfl]
  · intro s t h
    change orthQ.map (f s t) ≫ orthQ.map (r.π (s+t)) ≫ (L.idAt.a (s+t)).hom = _
    unfold f
    erw [← Category.assoc,← orthQ.map_comp,Category.assoc,hg _ h,
      ← Category.assoc,orthQ.map_comp,A.project B _ _ h _ _ rfl]
    erw [Category.assoc,Category.assoc]
    rfl
end Realization

open private epiQ from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealizationOverlap

section QuotientPair
variable {C : Type*} [Category* C] [ModelCategory C] [HasZeroMorphisms C]
  [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
  {A B D R S T : C} {i : A ⟶ B} {q : B ⟶ D} {j : R ⟶ S} {p : S ⟶ T}

omit [HasZeroMorphisms C] in
lemma tensorEpi (box : BoxLaw C) (h : SmashSpec.cofiber i q) (h' : SmashSpec.cofiber j p) :
    Epi (q ⊗ₘ p) := by
  have := h'.2.1
  have hs := isCofibrant_of_cofibration j (hX := h'.1)
  have := epiQ (((DerivedSmash.exactness box).1 S hs _ _ h).2)
  have := epiQ (((DerivedSmash.exactness box).1 D (coCof h) _ _ h').1)
  rw [MonoidalCategory.tensorHom_def]
  infer_instance

lemma bothDesc (box : BoxLaw C) (h : SmashSpec.cofiber i q) (h' : SmashSpec.cofiber j p)
    {Z : C} (f : B ⊗ S ⟶ Z) (l : i ▷ S ≫ f = 0) (r : B ◁ j ≫ f = 0) :
    ∃ g, (q ⊗ₘ p) ≫ g = f := by
  have := h'.2.1
  have hs := isCofibrant_of_cofibration j (hX := h'.1)
  obtain ⟨v,hv⟩ := coDesc (((DerivedSmash.exactness box).1 S hs _ _ h).2) f l
  have e : D ◁ j ≫ v = 0 := by
    have := epiQ (((DerivedSmash.exactness box).1 R h'.1 _ _ h).2)
    apply (cancel_epi (q ▷ R)).mp
    rw [← whisker_exchange_assoc, hv,r,comp_zero]
  obtain ⟨g,hg⟩ := coDesc (((DerivedSmash.exactness box).1 D (coCof h) _ _ h').1) v e
  exact ⟨g,by rw [MonoidalCategory.tensorHom_def,Category.assoc,hg,hv]⟩

lemma coBox (box : BoxLaw C) (h : SmashSpec.cofiber i q) (h' : SmashSpec.cofiber j p)
    (z : (curriedTensor C).PushoutObjObj i j) : SmashSpec.cofiber z.ι (q ⊗ₘ p) := by
  have := h.2.1
  have := h'.2.1
  have hs := isCofibrant_of_cofibration j (hX := h'.1)
  have hb := isCofibrant_of_cofibration i (hX := h.1)
  have co : Cofibration z.inl := (cofibration_iff _).mpr
    ((cofibrations C).of_isPushout z.isPushout ((cofibration_iff _).mp
      (leftTensor box A h.1 j h'.2.1).1))
  have a := leftObj _ (leftTensor box B hb) R h'.1
  have hz := isCofibrant_of_cofibration z.inl (hX := a)
  have zero : z.ι ≫ (q ⊗ₘ p) = 0 := by
    apply z.hom_ext
    · rw [← Category.assoc,z.inl_ι,comp_zero]
      exact (bothZero box h h').2
    · rw [← Category.assoc,z.inr_ι,comp_zero]
      exact (bothZero box h h').1
  refine ⟨hz,(box i j h.2.1 h'.2.1 z).1,⊥_ C,initialIsInitial,0,0,?_⟩
  have := tensorEpi box h h'
  refine IsPushout.mk ⟨by rw [zero,zero_comp]⟩ ?_
  have aux (s : PushoutCocone z.ι (0 : z.pt ⟶ ⊥_ C)) :
      ∃ g, (q ⊗ₘ p) ≫ g = s.inl := by
    have e : z.ι ≫ s.inl = 0 := s.condition.trans (by rw [zero_comp])
    apply bothDesc box h h'
    · change ((curriedTensor C).map i).app S ≫ s.inl = _
      rw [← z.inr_ι, Category.assoc,e,comp_zero]
    · change ((curriedTensor C).obj B).map j ≫ s.inl = _
      rw [← z.inl_ι, Category.assoc,e,comp_zero]
  exact ⟨PushoutCocone.IsColimit.mk _ (fun s => (aux s).choose)
    (fun s => (aux s).choose_spec) (fun _ => initial.hom_ext _ _)
    (fun s _ l _ => (cancel_epi (q ⊗ₘ p)).mp (l.trans (aux s).choose_spec.symm))⟩

/-- The strict quotient pairing for one cell of a pairing of towers. -/
lemma descendCell (box : BoxLaw C) (h : SmashSpec.cofiber i q) (h' : SmashSpec.cofiber j p)
    {X Y Z : C} {k : X ⟶ Y} {w : Y ⟶ Z} (hw : SmashSpec.cofiber k w)
    (f : B ⊗ S ⟶ Y) (a : A ⊗ S ⟶ X) (b : B ⊗ R ⟶ X)
    (l : i ▷ S ≫ f = a ≫ k) (r : B ◁ j ≫ f = b ≫ k) :
    ∃! g, (q ⊗ₘ p) ≫ g = f ≫ w := by
  have := tensorEpi box h h'
  obtain ⟨g,hg⟩ := bothDesc box h h' (f ≫ w)
    (by rw [← Category.assoc,l,Category.assoc,coZero hw,comp_zero])
    (by rw [← Category.assoc,r,Category.assoc,coZero hw,comp_zero])
  exact ⟨g,hg,fun _ he => (cancel_epi _).mp (he.trans hg.symm)⟩
end QuotientPair

open private onSequential transportExact from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Adams
open AdvancedHomologicalAlgebra Couples

section Calibration
lemma calibrated (P : Presentation.{u}) (j : ℤ) (A : Sp.{u}) :
    (homotopy j).map ((restrictIso P).hom.app A) ≫
      (onSequential P j).hom.app (restriction.obj A) = (piIso j).hom.app A := by
  simp only [restrictIso, RealizationFiber.restrictIso, onSequential, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom,Functor.isoWhiskerRight_hom,Functor.whiskerLeft_app,
    Functor.whiskerRight_app,Functor.associator_hom_app,Functor.associator_inv_app,
    Functor.rightUnitor_inv_app,Functor.leftUnitor_hom_app,Category.id_comp,
    Category.comp_id,Functor.map_comp]
  erw [Category.assoc, NatTrans.naturality_assoc, NatTrans.naturality_assoc,
    Localization.liftNatIso_hom,Localization.liftNatTrans_app]
  simp only [Localization.Lifting.iso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv,Functor.isoWhiskerRight_inv,Functor.whiskerLeft_app,
    Functor.whiskerRight_app,Functor.associator_hom_app,Functor.associator_inv_app,
    Category.id_comp, Category.comp_id,Functor.comp_map,Iso.refl_hom,NatTrans.id_app,Category.assoc]
  erw [Category.id_comp,← Functor.map_comp_assoc,← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc]
  simp only [Category.assoc]
  erw [P.comparison.unitInv_naturality,
    P.comparison.inverse_counitInv_comp_assoc,Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id,Category.id_comp,Iso.inv_hom_id_app,Category.comp_id]
  rfl

variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E} {F : Fiber P R}
    {X : Ho.{u}} {D : Resolution F X}

lemma exactPairOfExact {A B C : Ab.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (h : Function.Exact f g) : ExactPair f g := by
  have hz : f ≫ g = 0 := by
    ext x
    exact (h _).mpr ⟨x,rfl⟩
  exact ⟨hz,(ShortComplex.ab_exact_iff_function_exact _).mpr h⟩

lemma naturalIso {U V : SequentialSpectrum.{u}} {A B : Ho.{u}} {f : A ⟶ B} {g : U ⟶ V}
    {a : A ≅ (seq P).obj U} {b : B ≅ (seq P).obj V}
    (e : f ≫ b.hom = a.hom ≫ (seq P).map g)
    (j : ℤ) (i : seq P ⋙ homotopy j ≅ stableGroupFunctor j) :
    (homotopy j).map f ≫ ((homotopy j).mapIso b ≪≫ i.app V).hom =
      ((homotopy j).mapIso a ≪≫ i.app U).hom ≫ (stableGroupFunctor j).map g := by
  simp only [Iso.trans_hom,Functor.mapIso_hom,Iso.app_hom,Category.assoc]
  rw [← Category.assoc, ← Functor.map_comp, e, Functor.map_comp, Category.assoc]
  exact congrArg (fun k => (homotopy j).map a.hom ≫ k) (i.hom.naturality g)

lemma positive (M : Models D) (s : ℕ) (n : ℤ)
    (h : StableConesSpec.sequence M.hs (M.cone s).w) :
    ExactPair (project F X (.ofNat s) n) (connect M (.ofNat s) n) ∧
    ExactPair (connect M (.ofNat s) n) (lower D (.ofNat s) (n+1)) := by
  let K := M.cone s
  suffices ∀ (l j : ℤ) (e : l = j+1),
      ExactPair ((homotopy l).map (insert P R (stage F X s))) (delta K M.hs M.e l j e) ∧
      ExactPair (delta K M.hs M.e l j e) ((homotopy j).map (down D s)) from
    this (-n) (-(n+1)) (by omega)
  rintro _ j rfl
  let a := (homotopy j).mapIso K.a ≪≫ (M.e j).app _
  let c := (homotopy (j+1)).mapIso K.c ≪≫ (M.e (j+1)).app _
  let d := stablePiMap (convenientBoundary K.w).hom (j+1) ≫ (M.hs.choose K.U.obj j).inv
  have eq : delta K M.hs M.e (j+1) j rfl ≫ a.hom = c.hom ≫ d := by
    change (c.hom ≫ d ≫ a.inv) ≫ a.hom = _
    erw [Category.assoc c.hom,Category.assoc d,a.inv_hom_id,Category.comp_id]
    rfl
  exact ⟨exactPairOfExact _ _ (transportExact _ _ _ _ _ c a (naturalIso K.right _ (M.e _))
    eq ((h.2 j).2.1)), exactPairOfExact _ _ (transportExact _ _ _ _ c a _
      eq (naturalIso K.left _ (M.e _)) ((h.2 j).2.2))⟩

lemma modelLaws (make : TowerSpec.construction.{u}) (M : Models D)
    (h : ∀ s, StableConesSpec.sequence M.hs (M.cone s).w) : Laws M := by
  obtain ⟨U,hu,_⟩ := make D
  refine ⟨hu.ij,?_,?_⟩
  · rintro (s|s) n
    · exact (positive M s n (h s)).1
    · exact hu.jk (.negSucc s) n
  · rintro (s|s) n
    · exact (positive M s n (h s)).2
    · exact hu.ki (.negSucc s) n

def inc {A B : Sp.{u}} (i : A ⟶ B) := convenientCofiberInclusion (restriction.map i)

lemma identifiedCone {T : ℕ → Sp.{u}} {i : ∀ n, T (n+1) ⟶ T n}
    (v : Identified D T i) (s : ℕ) :
    ∃ c : (seq P).obj (cf (i s)) ≅ layer F X s,
      (seq P).map (inc (i s)) ≫ c.hom =
        ((restrictIso P).app (T s)).inv ≫ (v.a s).hom ≫ insert P R (stage F X s) := by
  let a := ((restrictIso P).app (T (s+1))).symm ≪≫ v.a (s+1)
  let b := ((restrictIso P).app (T s)).symm ≪≫ v.a s
  have e : (seq P).map (restriction.map (i s)) ≫ b.hom = a.hom ≫ down D s := by
    change (restriction ⋙ seq P).map (i s) ≫ (restrictIso P).inv.app _ ≫ (v.a s).hom =
      ((restrictIso P).inv.app _ ≫ (v.a (s+1)).hom) ≫ _
    rw [← Category.assoc,(restrictIso P).inv.naturality,Category.assoc,v.comm,Category.assoc]
  have h : Triangle P ((seq P).map (restriction.map (i s))) ((seq P).map (inc (i s))) :=
    ⟨_,_,restriction.map (i s),Iso.refl _,Iso.refl _,Iso.refl _, by simp [seq],
      by simp [seq,inc]⟩
  obtain ⟨c,hc⟩ := matchTriangle h (D.triangles s) a b e
  exact ⟨c,hc.trans (Category.assoc _ _ _)⟩

structure Calibration (D : Resolution F X) where
  T : ℕ → Sp.{u}
  i : ∀ n, T (n+1) ⟶ T n
  v : Identified D T i
  c : ∀ s, (seq P).obj (cf (i s)) ≅ layer F X s
  proj : ∀ s, (seq P).map (inc (i s)) ≫ (c s).hom =
    ((restrictIso P).app (T s)).inv ≫ (v.a s).hom ≫ insert P R (stage F X s)

lemma calibrationExists (D : Resolution F X) : Nonempty (Calibration D) := by
  obtain ⟨T,i,⟨v⟩⟩ := identifiedExists D
  choose c h using identifiedCone v
  exact ⟨⟨T,i,v,c,h⟩⟩

variable (K : Calibration D)
def Calibration.cone (s : ℕ) : TowerSpec.Cone P (down D s) (insert P R (stage F X s)) where
  U := restriction.obj (K.T (s+1))
  V := restriction.obj (K.T s)
  w := restriction.map (K.i s)
  a := (K.v.a (s+1)).symm ≪≫ (restrictIso P).app _
  b := (K.v.a s).symm ≪≫ (restrictIso P).app _
  c := (K.c s).symm
  left := by
    apply (cancel_epi (K.v.a (s+1)).hom).mp
    simp only [Iso.trans_hom,Iso.symm_hom,Iso.app_hom,Category.assoc]
    rw [← Category.assoc,← K.v.comm,Category.assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id_assoc]
    exact (restrictIso P).hom.naturality _
  right := by
    apply (cancel_mono (K.c s).hom).mp
    change (_ ≫ (K.c s).inv) ≫ _ =
      (((K.v.a s).inv ≫ (restrictIso P).hom.app _) ≫ (seq P).map (inc (K.i s))) ≫ _
    erw [Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.assoc _ ((seq P).map _),
      K.proj,Category.assoc,Iso.hom_inv_id_assoc ((restrictIso P).app _),Iso.inv_hom_id_assoc]

def Calibration.model : Models D :=
  ⟨StableCones.exactness.choose,onSequential P,K.cone⟩

lemma Calibration.laws (make : TowerSpec.construction.{u}) : Laws K.model :=
  modelLaws make _ (fun _ => StableCones.exactness.choose_spec.1 _)
end Calibration

section Functorial
open JointGeometry.StableExcision.Specs LevelModel

variable {A B X Y : Sp.{u}} {i : A ⟶ B} {j : X ⟶ Y} {x : A ⟶ X} {y : B ⟶ Y}
  (h : i ≫ y = x ≫ j)

lemma cm_inc : inc i ≫ cm h = restriction.map y ≫ inc j := by
  have fac : inc i = Triangles.inc (restriction.map i) ≫
      (Triangles.reflCone (restriction.map i)).hom := rfl
  unfold cm
  erw [fac,Category.assoc,Iso.hom_inv_id_assoc]
  exact seqConcrete.ext (fun _ _ => rfl)

lemma cm_comp {X' Y' : Sp.{u}} {j' : X' ⟶ Y'} {x' : X ⟶ X'} {y' : Y ⟶ Y'}
    (e : j ≫ y' = x' ≫ j') :
    cm h ≫ cm e = cm (show i ≫ (y ≫ y') = (x ≫ x') ≫ j' by
      rw [← Category.assoc,h,Category.assoc,e,Category.assoc]) := by
  unfold cm
  erw [Category.assoc,Category.assoc,Iso.hom_inv_id_assoc]
  congr 1
  erw [← Category.assoc (rawMap h)]
  congr 1
  apply seqConcrete.ext
  intro n z
  refine Quot.inductionOn z ?_
  rintro (b|⟨t,a⟩) <;> rfl

lemma cm_weak (hx : orthWeak x) (hy : orthWeak y) : stableEquivalences (cm h) := by
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let := p
  intro n
  have : IsIso ((stableGroupFunctor n).map (rawMap h)) :=
    Triangles.coneEquivalence (restriction.map x) (restriction.map y) (strictSq h) hx hy n
  change IsIso ((stableGroupFunctor n).map (cm h))
  unfold cm
  erw [Functor.map_comp,Functor.map_comp]
  exact (show IsIso (((stableGroupFunctor n).mapIso (Triangles.reflCone (restriction.map i))).inv ≫
    (stableGroupFunctor n).map (rawMap h) ≫ ((stableGroupFunctor n).mapIso (Triangles.reflCone (restriction.map j))).hom) from inferInstance)

lemma cm_collapse {D E : Sp.{u}} {p : B ⟶ D} {q : Y ⟶ E}
    (a : Collapse i p) (b : Collapse j q) (v : D ⟶ E) (w : p ≫ v = y ≫ q) :
    cm h ≫ b.c = a.c ≫ restriction.map v := by
  exact RealizationFiber.cm_collapse h ⟨a.c,a.inc,a.cyl,a.iso⟩ ⟨b.c,b.inc,b.cyl,b.iso⟩ v w

end Functorial

open private onSequential from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Adams
section Boundary
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E} {F : Fiber P R}
    {X : Ho.{u}} {D : Resolution F X} (K : Calibration D)
    {A B C : Sp.{u}} {i : A ⟶ B} {p : B ⟶ C} {s : ℕ}
    {x : A ⟶ K.T (s+1)} {y : B ⟶ K.T s} (w : i ≫ y = x ≫ K.i s)

lemma transportIso (P : Presentation.{u}) {Z : Ho.{u}} {U V : SequentialSpectrum.{u}}
    (q : U ⟶ restriction.obj C) (a : orthQ.obj C ≅ Z) (b : Z ≅ (seq P).obj V)
    (g : U ⟶ V) (h : (seq P).map q ≫ (restrictIso P).inv.app C ≫ a.hom ≫ b.hom =
      (seq P).map g) (j : ℤ) :
    (stableGroupFunctor j).map q ≫ ((piIso j).app C).inv ≫ (homotopy j).map a.hom ≫
      ((homotopy j).mapIso b ≪≫ (onSequential P j).app V).hom =
      (stableGroupFunctor j).map g := by
  let e := onSequential P j
  have eq : ((piIso j).app C).inv =
      e.inv.app (restriction.obj C) ≫ (homotopy j).map ((restrictIso P).inv.app C) := by
    apply (cancel_mono ((piIso j).app C).hom).mp
    erw [Iso.inv_hom_id,Iso.app_hom,← calibrated P,Category.assoc,← Category.assoc
      ((homotopy j).map _),← Functor.map_comp,Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id,Category.id_comp,Iso.inv_hom_id_app]
    rfl
  simp only [eq,Iso.trans_hom,Functor.mapIso_hom,Iso.app_hom,Category.assoc]
  erw [e.inv.naturality_assoc q,Functor.comp_map,← Functor.map_comp_assoc,← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, Category.assoc ((seq P).map q), Category.assoc ((seq P).map q), Category.assoc ((restrictIso P).inv.app C), h,e.hom.naturality,
    Iso.inv_hom_id_app_assoc]

def connecting (hs : HS.{u}) (i : A ⟶ B) (j : ℤ) :=
  stablePiMap (convenientBoundary (restriction.map i)).hom (j+1) ≫
    (hs.choose (restriction.obj A).obj j).inv

lemma cm_delta (hs : HS.{u}) {A' B' : Sp.{u}} {i' : A' ⟶ B'} {u : A ⟶ A'} {v : B ⟶ B'}
    (e : i ≫ v = u ≫ i') (j : ℤ) :
    (stableGroupFunctor (j+1)).map (cm e) ≫ connecting hs i' j =
      connecting hs i j ≫ (stableGroupFunctor j).map (restriction.map u) := by
  have nat := hs.choose_spec.1 (restriction.map u).hom j
  let r := hs.choose (restriction.obj A).obj j
  let r' := hs.choose (restriction.obj A').obj j
  have h : (stableGroupFunctor (j+1)).map (convenientSuspendedMap (restriction.map u)) ≫ r'.inv =
      r.inv ≫ (stableGroupFunctor j).map (restriction.map u) := by
    apply (cancel_epi r.hom).mp
    erw [r.hom_inv_id_assoc,← Category.assoc,← nat,Category.assoc,r'.hom_inv_id,Category.comp_id]
    rfl
  change _ ≫ (stableGroupFunctor (j+1)).map (convenientBoundary (restriction.map i')) ≫ r'.inv =
    ((stableGroupFunctor (j+1)).map (convenientBoundary (restriction.map i)) ≫ r.inv) ≫ _
  erw [← Category.assoc,← Functor.map_comp,cm_boundary e,Functor.map_comp,Category.assoc,h,
    Category.assoc]
  rfl

private lemma transportBoundary {C : Type*} [Category* C]
    {U V W X Y A B D E : C} (a : U ⟶ V) (b : V ⟶ W) (c : W ⟶ X)
    (v : X ≅ Y) (d : Y ⟶ A) (u : B ≅ A)
    (e : U ⟶ D) (f : D ⟶ E) (g : E ⟶ B) (m : U ⟶ Y) (n : D ⟶ A)
    (h : a ≫ b ≫ c ≫ v.hom = m) (k : f ≫ g ≫ u.hom = n) (r : m ≫ d = e ≫ n) :
    a ≫ b ≫ c ≫ v.hom ≫ d ≫ u.inv = e ≫ f ≫ g := by
  subst m n
  apply (cancel_mono u.hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id] at r ⊢
  exact r

include w in
lemma calibratedBoundary (c : Collapse i p)
    (a : orthQ.obj A ≅ stage F X (s+1)) (b : orthQ.obj C ≅ layer F X s)
    (ha : a.hom = orthQ.map x ≫ (K.v.a (s+1)).hom)
    (hb : (seq P).map c.c ≫ (restrictIso P).inv.app C ≫ b.hom =
      (seq P).map (cm w) ≫ (K.c s).hom) (j : ℤ) :
    stablePiMap c.c.hom (j+1) ≫ ((piIso (j+1)).app C).inv ≫
      (homotopy (j+1)).map b.hom ≫
        delta (K.model.cone s) K.model.hs K.model.e (j+1) j rfl =
    stablePiMap (convenientBoundary (restriction.map i)).hom (j+1) ≫
      (K.model.hs.choose (restriction.obj A).obj j).inv ≫
      ((piIso j).app A).inv ≫ (homotopy j).map a.hom := by
  let u := ((homotopy j).mapIso (K.cone s).a ≪≫ (onSequential P j).app _)
  let v := ((homotopy (j+1)).mapIso (K.cone s).c ≪≫ (onSequential P (j+1)).app _)
  have he : (seq P).map c.c ≫ (restrictIso P).inv.app C ≫ b.hom ≫ (K.cone s).c.hom =
      (seq P).map (cm w) := by
    change _ ≫ _ ≫ _ ≫ (K.c s).inv = _
    apply (cancel_mono (K.c s).hom).mp
    erw [Category.assoc ((seq P).map c.c),Category.assoc ((restrictIso P).inv.app C),
      Category.assoc b.hom,Iso.inv_hom_id,Category.comp_id]
    exact hb
  have hx : (seq P).map (𝟙 (restriction.obj A)) ≫ (restrictIso P).inv.app A ≫
      a.hom ≫ (K.cone s).a.hom = (seq P).map (restriction.map x) := by
    change _ ≫ _ ≫ _ ≫ (K.v.a (s+1)).inv ≫ (restrictIso P).hom.app _ = _
    erw [CategoryTheory.Functor.map_id, Category.id_comp,ha,Category.assoc (orthQ.map x),
      Iso.hom_inv_id_assoc,← Category.assoc ((restrictIso P).inv.app A), ← (restrictIso P).inv.naturality,
      Category.assoc ((restriction ⋙ seq P).map _),Iso.inv_hom_id_app,Category.comp_id]
    rfl
  have H := transportIso P _ _ _ _ he (j+1)
  have G := transportIso P _ _ _ _ hx j
  erw [CategoryTheory.Functor.map_id,Category.id_comp] at G
  exact transportBoundary ((stableGroupFunctor (j+1)).map c.c) ((piIso (j+1)).app C).inv
    ((homotopy (j+1)).map b.hom) v (connecting K.model.hs (K.i s) j) u
    (connecting K.model.hs i j) ((piIso j).app A).inv ((homotopy j).map a.hom)
    _ _ H G (cm_delta K.model.hs w j)
end Boundary

section Windows
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E} {F : Fiber P R}
    {X : Ho.{u}} {D : Resolution F X} (K : Calibration D)
    {A B C : Sp.{u}} {i : A ⟶ B} {p : B ⟶ C} {s : ℕ}
    {x : A ⟶ K.T (s+1)} {y : B ⟶ K.T s} (w : i ≫ y = x ≫ K.i s)

lemma seqInverts (P : Presentation.{u}) {U V : SequentialSpectrum.{u}} {f : U ⟶ V}
    (h : stableEquivalences f) : IsIso ((seq P).map f) := by
  have := stableEquivalences.Q_inverts f h
  exact inferInstanceAs (IsIso (P.comparison.functor.map (stableEquivalences.Q.map f)))

include w in
lemma layerIso (c : Collapse i p) (hx : orthWeak x) (hy : orthWeak y) :
    ∃ b : orthQ.obj C ≅ layer F X s,
      (seq P).map c.c ≫ (restrictIso P).inv.app C ≫ b.hom =
        (seq P).map (cm w) ≫ (K.c s).hom := by
  have : IsIso ((seq P).map c.c) := seqInverts P (f := c.c) c.iso
  have : IsIso ((seq P).map (cm w)) := seqInverts P (f := cm w) (cm_weak w hx hy)
  let k := asIso ((seq P).map (cm w))
  refine ⟨(restrictIso P).app C ≪≫ (asIso ((seq P).map c.c)).symm ≪≫
    k ≪≫ K.c s,?_⟩
  simp only [k,Iso.trans_hom,Iso.symm_hom,Iso.app_hom,asIso_inv]
  erw [Iso.inv_hom_id_app_assoc,IsIso.hom_inv_id_assoc]
  rfl

include w in
lemma layerProj (c : Collapse i p) (b : orthQ.obj C ≅ layer F X s)
    (hb : (seq P).map c.c ≫ (restrictIso P).inv.app C ≫ b.hom =
      (seq P).map (cm w) ≫ (K.c s).hom) :
    orthQ.map p ≫ b.hom = (orthQ.map y ≫ (K.v.a s).hom) ≫ insert P R (stage F X s) := by
  apply (cancel_epi ((restrictIso P).inv.app B)).mp
  rw [← Category.assoc,← (restrictIso P).inv.naturality,Category.assoc]
  change (seq P).map (restriction.map p) ≫ _ ≫ _ = _
  erw [← c.inc,Functor.map_comp,Category.assoc ((seq P).map _),hb,
    ← Category.assoc,← Functor.map_comp,cm_inc w,Functor.map_comp,Category.assoc ((seq P).map _),
    K.proj,← Category.assoc ((seq P).map (restriction.map y))]
  erw [(restrictIso P).inv.naturality y,Category.assoc ((restrictIso P).inv.app B),
    Category.assoc (orthQ.map y)]
  rfl

lemma cofRepresentative (P : Presentation.{u}) (Z : Ho.{u}) :
    ∃ Y : Sp.{u}, cofObj P Y ∧ Nonempty (orthQ.obj Y ≅ Z) := by
  let := P.model
  let Y := orthQ.objPreimage Z
  obtain ⟨V,hV,q,_,hq⟩ := CofibrantObject.HoCat.exists_resolution Y
  have : IsIso (orthQ.map q) := orthWeak.Q_inverts _
    (by rw [← P.weak_eq]; exact (weakEquivalence_iff _).mp hq)
  exact ⟨V,hV,⟨asIso (orthQ.map q) ≪≫ orthQ.objObjPreimageIso Z⟩⟩

/-- A cofibrant replacement on a finite interval, with all quotient
identifications pulled back from the same infinite tower. -/
structure Chart (K : Calibration D) (N : ℕ) where
  S : letI := P.model; Segment Sp.{u} N
  r : letI := P.model; Refinement S K.T K.i
  B : ℕ → Sp.{u}
  p : letI := P.model; ∀ n, S.obj n ⟶ B n
  b : ∀ n, orthQ.obj (B n) ≅ layer F X n
  cof : ∀ n, cofObj P (B n)
  co : letI := P.model; ∀ n, n < N → SmashSpec.cofiber (S.d n) (p n)
  c : letI := P.model; ∀ n, n < N → Collapse (S.d n) (p n)
  eqn : letI := P.model
        ∀ n (h : n < N), (seq P).map (c n h).c ≫ (restrictIso P).inv.app (B n) ≫ (b n).hom =
          (seq P).map (cm (r.comm n)) ≫ (K.c n).hom

lemma pieces {N : ℕ} : letI := P.model
    ∀ (S : Segment Sp.{u} N) (r : Refinement S K.T K.i) (n : ℕ),
      ∃ (Z : Sp.{u}) (q : S.obj n ⟶ Z) (b : orthQ.obj Z ≅ layer F X n),
        cofObj P Z ∧ ∀ _ : n < N, SmashSpec.cofiber (S.d n) q ∧
        ∃ c : Collapse (S.d n) q,
          (seq P).map c.c ≫ (restrictIso P).inv.app Z ≫ b.hom =
            (seq P).map (cm (r.comm n)) ≫ (K.c n).hom := by
  let := P.model
  let := strictZeros.{u}
  intro S r n
  by_cases h : n < N
  · obtain ⟨Z,q,hq⟩ := coExists _ (S.cof (n+1)) (S.arrow n h)
    obtain ⟨c⟩ := collapseExists P hq
    have weak (j : ℕ) : orthWeak (r.π j) := by rw [← P.weak_eq]; exact (r.triv j).2
    obtain ⟨b,hb⟩ := layerIso K (r.comm n) c (weak _) (weak _)
    exact ⟨Z,q,b,coCof hq,fun _ => ⟨hq,c,hb⟩⟩
  · obtain ⟨Z,hZ,⟨b⟩⟩ := cofRepresentative P (layer F X n)
    exact ⟨Z,0,b,hZ,fun e => (h e).elim⟩

def chart {N : ℕ} : letI := P.model
    ∀ (S : Segment Sp.{u} N), Refinement S K.T K.i → Chart K N := by
  letI := P.model
  intro S r
  choose Z q b h using pieces K S r
  exact ⟨S,r,Z,q,b,fun n => (h n).1,fun n hn => ((h n).2 hn).1,
    fun n hn => ((h n).2 hn).2.choose,fun n hn => ((h n).2 hn).2.choose_spec⟩

variable {K} {N : ℕ} (U : Chart K N)

def Chart.idAt : letI := P.model; Identified D U.S.obj U.S.d :=
  letI := P.model
  K.v.pull U.S U.r

lemma Chart.proj (n : ℕ) (h : n < N) : letI := P.model
    orthQ.map (U.p n) ≫ (U.b n).hom = (U.idAt.a n).hom ≫ insert P R (stage F X n) :=
  letI := P.model
  layerProj K (U.r.comm n) (U.c n h) (U.b n) (U.eqn n h)

def Chart.window {m : ℕ} (e : m ≤ N) : Window K.model m :=
  letI := P.model
  { A := U.S.obj
    i := U.S.d
    a := U.idAt.a
    cof := U.S.cof
    arrow := fun n _ => U.idAt.comm n
    B := U.B
    p := U.p
    b := U.b
    cofB := U.cof
    quotient := fun n hn => U.co n (hn.trans_le e)
    proj := fun n hn => U.proj n (hn.trans_le e)
    collapse := fun n hn => U.c n (hn.trans_le e)
    boundary := fun n hn => calibratedBoundary K (U.r.comm n) (U.c n (hn.trans_le e))
      _ _ rfl (U.eqn n (hn.trans_le e)) }

end Windows

section CompareQuotients
variable {P : Presentation.{u}} {A B C U V T J S : Sp.{u}} {i : A ⟶ B} {p : B ⟶ C}
  {j : U ⟶ V} {q : V ⟶ T} {k : J ⟶ S} {a : A ⟶ U} {b : B ⟶ V} {u : U ⟶ J} {v : V ⟶ S}

/-- Naturality of the quotient identification under a strict square over a fixed arrow. -/
lemma transportQuotient (P : Presentation.{u}) (w : i ≫ b = a ≫ j) (e : j ≫ v = u ≫ k)
    (c : Collapse i p) (d : Collapse j q) (g : C ⟶ T) (hg : p ≫ g = b ≫ q)
    {Z : Ho.{u}} (t : orthQ.obj T ≅ Z) (z : (seq P).obj (cf k) ≅ Z)
    (ht : (seq P).map d.c ≫ (restrictIso P).inv.app T ≫ t.hom =
      (seq P).map (cm e) ≫ z.hom) {x : A ⟶ J} {y : B ⟶ S}
    (f : i ≫ y = x ≫ k) (hx : a ≫ u = x) (hy : b ≫ v = y) :
    (seq P).map c.c ≫ (restrictIso P).inv.app C ≫ orthQ.map g ≫ t.hom =
      (seq P).map (cm f) ≫ z.hom := by
  subst x y
  rw [← Category.assoc ((restrictIso P).inv.app C),← (restrictIso P).inv.naturality,
    Category.assoc ((restriction ⋙ seq P).map g)]
  change (seq P).map c.c ≫ (seq P).map (restriction.map g) ≫ _ = _
  erw [← Category.assoc,← Functor.map_comp,← cm_collapse w c d g hg,Functor.map_comp,
    Category.assoc ((seq P).map (cm w)),ht,← Category.assoc,← Functor.map_comp,cm_comp]

lemma quotientEq (P : Presentation.{u}) (c : Collapse i p) {Z : Ho.{u}} {l r : orthQ.obj C ⟶ Z}
    (h : (seq P).map c.c ≫ (restrictIso P).inv.app C ≫ l =
      (seq P).map c.c ≫ (restrictIso P).inv.app C ≫ r) : l = r := by
  have : IsIso ((seq P).map c.c) := seqInverts P (f := c.c) c.iso
  exact (cancel_epi ((restrictIso P).inv.app C)).mp ((cancel_epi ((seq P).map c.c)).mp h)
end CompareQuotients

section Systems
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E} {F : Fiber P R}
    {X : Ho.{u}} {D : Resolution F X} {K : Calibration D} {N : ℕ}

/-- Each window extends one step beyond its index so that the last
diagonal used in the extension argument also has a quotient. -/
structure System (K : Calibration D) where
  win : ∀ n, Chart K (n+1)
  next : letI := P.model; ∀ n, Refinement (win (n+1)).S (win n).S.obj (win n).S.d
  comp : letI := P.model; ∀ n s, (next n).π s ≫ (win n).r.π s = (win (n+1)).r.π s

lemma systemExists (K : Calibration D) : Nonempty (System K) := by
  let := P.model
  obtain ⟨S,⟨r⟩⟩ := finiteReplacement K.T K.i 1
  have more (n : ℕ) (U : Chart K (n+1)) :
      ∃ V : Chart K (n+2), ∃ t : Refinement V.S U.S.obj U.S.d,
        ∀ s, t.π s ≫ U.r.π s = V.r.π s := by
    obtain ⟨T,⟨t⟩⟩ := finiteReplacement U.S.obj U.S.d (n+2)
    let v : Refinement T K.T K.i := {
      π := fun s => t.π s ≫ U.r.π s
      triv := fun s => (trivialFibrations Sp).comp_mem _ _ (t.triv s) (U.r.triv s)
      comm := fun s => by
        rw [← Category.assoc,t.comm,Category.assoc,U.r.comm,Category.assoc] }
    exact ⟨chart K T v,t,fun _ => rfl⟩
  obtain ⟨U,_,h⟩ := thread (A := fun n => Chart K (n+1)) (chart K S r)
    (fun _ A B => ∃ t : Refinement B.S A.S.obj A.S.d, ∀ s, t.π s ≫ A.r.π s = B.r.π s) more
  exact ⟨⟨U,fun n => (h n).choose,fun n => (h n).choose_spec⟩⟩

variable (A : System K)
def System.frame : Frame D :=
  letI := P.model
  ⟨fun n => (A.win n).S, A.next,fun n => (A.win n).idAt,fun n s => by
    change orthQ.map ((A.next n).π s) ≫ orthQ.map ((A.win n).r.π s) ≫ (K.v.a s).hom =
      orthQ.map ((A.win (n+1)).r.π s) ≫ (K.v.a s).hom
    rw [← Category.assoc,← orthQ.map_comp,A.comp]⟩

lemma System.compare (n s : ℕ) (h : s < n+1) : letI := P.model
    ∃ g : (A.win (n+1)).B s ⟶ (A.win n).B s,
      (A.win (n+1)).p s ≫ g = (A.next n).π s ≫ (A.win n).p s ∧
      orthQ.map g ≫ ((A.win n).b s).hom = ((A.win (n+1)).b s).hom := by
  let := P.model
  let U := A.win (n+1)
  let V := A.win n
  let t := A.next n
  obtain ⟨g,hg⟩ := RealizationOverlap.descend P (U.co s (by omega)) (V.co s h)
    _ _ (t.comm s)
  refine ⟨g,hg,quotientEq P (U.c s (by omega)) ?_⟩
  exact (transportQuotient P (t.comm s) (V.r.comm s) (U.c s (by omega)) (V.c s h)
    g hg (V.b s) (K.c s) (V.eqn s h) (U.r.comm s) (A.comp n _) (A.comp n _)).trans
    (U.eqn s (by omega)).symm
end Systems

section FirstCone
variable {P : Presentation.{u}} {A B C V Y Z : Sp.{u}} {j : V ⟶ Y} {p : Y ⟶ Z}
    {T : Ho.{u}} (z : orthQ.obj Z ≅ T)

/-- The chosen first cone compares to a strict fibration, including the
induced maps from strict cofibers over this fiber arrow. -/
def Normalized (P : Presentation.{u}) (j : V ⟶ Y) (p : Y ⟶ Z)
    (z : orthQ.obj Z ≅ T) (c : (seq P).obj (cf j) ≅ T) : Prop := letI := P.model
  ∀ {A B C : Sp.{u}} {i : A ⟶ B} {q : B ⟶ C} (_h : SmashSpec.cofiber i q)
    (d : Collapse i q) (a : A ⟶ V) (b : B ⟶ Y) (w : i ≫ b = a ≫ j)
    (g : C ⟶ Z), q ≫ g = b ≫ p →
      (seq P).map d.c ≫ (restrictIso P).inv.app C ≫ orthQ.map g ≫ z.hom =
        (seq P).map (cm w) ≫ c.hom

lemma firstCone (P : Presentation.{u}) (h : letI := P.model; SmashSpec.fiber j p)
    (z : orthQ.obj Z ≅ T) :
    ∃ c : (seq P).obj (cf j) ≅ T,
      (seq P).map (inc j) ≫ c.hom =
        (restrictIso P).inv.app Y ≫ orthQ.map p ≫ z.hom ∧ Normalized P j p z c := by
  let := P.model
  let := strictZeros.{u}
  obtain ⟨U⟩ := cover V
  obtain ⟨W,i,hi,w⟩ := factorCover j U
  obtain ⟨D,q,hq⟩ := coExists i U.cof hi
  obtain ⟨d⟩ := collapseExists P hq
  obtain ⟨g,hg,wg⟩ := RealizationFiber.quotient P h hq _ _ U.triv W.triv w
  have hu : orthWeak U.π := by rw [← P.weak_eq]; exact U.triv.2
  have hw : orthWeak W.π := by rw [← P.weak_eq]; exact W.triv.2
  have : IsIso (orthQ.map g) := orthWeak.Q_inverts _ wg
  have : IsIso ((seq P).map d.c) := seqInverts P (f := d.c) d.iso
  have : IsIso ((seq P).map (cm w)) := seqInverts P (f := cm w) (cm_weak w hu hw)
  let r := asIso (orthQ.map g) ≪≫ z
  let wIso := asIso ((seq P).map (cm w))
  let dIso := asIso ((seq P).map d.c)
  let c := wIso.symm ≪≫ dIso ≪≫
    ((restrictIso P).app D).symm ≪≫ r
  have e : (seq P).map d.c ≫ (restrictIso P).inv.app D ≫ r.hom =
      (seq P).map (cm w) ≫ c.hom := by
    simp only [c,wIso,dIso,Iso.trans_hom,Iso.symm_hom,asIso_inv]
    erw [IsIso.hom_inv_id_assoc]
    rfl
  refine ⟨c,?_,?_⟩
  · have : IsIso ((seq P).map (restriction.map W.π)) :=
      seqInverts P (f := restriction.map W.π) hw
    apply (cancel_epi ((seq P).map (restriction.map W.π))).mp
    erw [← Category.assoc,← Functor.map_comp,← cm_inc w,Functor.map_comp,
      Category.assoc ((seq P).map (inc i)),← e,← Category.assoc,← Functor.map_comp,d.inc]
    change (restriction ⋙ seq P).map q ≫ (restrictIso P).inv.app D ≫
      orthQ.map g ≫ z.hom = (restriction ⋙ seq P).map W.π ≫ _ ≫ _ ≫ _
    rw [← Category.assoc,(restrictIso P).inv.naturality,Category.assoc,
      ← Category.assoc ((restriction ⋙ seq P).map W.π),(restrictIso P).inv.naturality,
      Category.assoc,← orthQ.map_comp_assoc,hg,orthQ.map_comp,Category.assoc]
  · intro A B C l t ht a x y u k hk
    obtain ⟨b,v,e',eb,ev⟩ := RealizationOverlap.lift P ht hq j U.π W.π U.triv W.triv w x y u
    obtain ⟨s,hs⟩ := RealizationOverlap.descend P ht hq b v e'
    have := epiQ ht
    have eq : k = s ≫ g := by
      apply (cancel_epi t).mp
      rw [hk,← Category.assoc,hs,Category.assoc,hg,← Category.assoc,ev]
    rw [eq,orthQ.map_comp,Category.assoc (orthQ.map s)]
    exact transportQuotient P e' w a d s hs r c e u eb ev

end FirstCone

section NormalModels
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E} {F : Fiber P R}
    {X : Ho.{u}} {D : Resolution F X}

structure Prepared (D : Resolution F X) where
  K : Calibration D
  fibrant : letI := P.model; ∀ s, IsFibrant (K.T s)
  above : letI := P.model; ∀ s, Fibration (K.i (s+1))
  Z : Sp.{u}
  p : K.T 0 ⟶ Z
  z : orthQ.obj Z ≅ layer F X 0
  fib : letI := P.model; SmashSpec.fiber (K.i 0) p
  proj : orthQ.map p ≫ z.hom = (K.v.a 0).hom ≫ insert P R (stage F X 0)
  norm : Normalized P (K.i 0) p z (K.c 0)

lemma prepareCone {T : ℕ → Sp.{u}} {i : ∀ n, T (n+1) ⟶ T n} (v : Identified D T i)
    (hf : letI := P.model; ∀ n, IsFibrant (T n))
    (hi : letI := P.model; ∀ n, Fibration (i (n+1)))
    {Z : Sp.{u}} {p : T 0 ⟶ Z} (z : orthQ.obj Z ≅ layer F X 0)
    (h : letI := P.model; SmashSpec.fiber (i 0) p)
    (hp : orthQ.map p ≫ z.hom = (v.a 0).hom ≫ insert P R (stage F X 0)) :
    Nonempty (Prepared D) := by
  obtain ⟨c,hc,e⟩ := firstCone P h z
  let b : ∀ s, (seq P).obj (cf (i s)) ≅ layer F X s :=
    fun s => Nat.casesOn s c (fun n => (identifiedCone v (n+1)).choose)
  have hb : ∀ s, (seq P).map (inc (i s)) ≫ (b s).hom =
      ((restrictIso P).app (T s)).inv ≫ (v.a s).hom ≫ insert P R (stage F X s) := by
    rintro (_|n)
    · erw [← hp]; exact hc
    · exact (identifiedCone v (n+1)).choose_spec
  exact ⟨⟨⟨T,i,v,b,hb⟩,hf,hi,Z,p,z,h,hp,e⟩⟩

/-- Use a strict fiber only at the bottom. The arrows above it are
fibrations so the higher lifts can be made strict one by one. -/
lemma preparedExists (D : Resolution F X) : Nonempty (Prepared D) := by
  let := P.model
  let := strictZeros.{u}
  have : orthQ.IsLocalization (weakEquivalences Sp.{u}) := by
    rw [P.weak_eq]
    exact inferInstanceAs (orthWeak.Q.IsLocalization orthWeak)
  obtain ⟨Z⟩ := start orthQ (layer F X 0)
  obtain ⟨Y,p,hp,he⟩ := previous orthQ (insert P R (stage F X 0)) Z
  let o : ⊤_ Sp.{u} ⟶ Z.obj := 0
  let j := pullback.fst p o
  have h : SmashSpec.fiber j p :=
    ⟨Z.fib,hp,_,terminalIsTerminal,_,o,IsPullback.of_hasPullback p o⟩
  obtain ⟨x,hx⟩ := RealizationFiber.identify P h (D.triangles 0) Y.iso Z.iso he
  let A : Replacement orthQ (stage F X 1) := ⟨_,RealizationFiber.fibFibrant h,x⟩
  let U : ∀ n, Replacement orthQ (stage F X (n+1)) :=
    Nat.rec A (fun n b => (previous orthQ (down D (n+1)) b).choose)
  let B : ∀ n, Replacement orthQ (stage F X n) := fun n => Nat.casesOn n Y U
  let k : ∀ n, (B (n+1)).obj ⟶ (B n).obj := fun n => Nat.casesOn n j
    (fun s => (previous orthQ (down D (s+1)) (U s)).choose_spec.choose)
  have hk (n : ℕ) : Fibration (k (n+1)) ∧
      orthQ.map (k (n+1)) ≫ (B (n+1)).iso.hom = (B (n+2)).iso.hom ≫ down D (n+1) :=
    (previous orthQ (down D (n+1)) (U n)).choose_spec.choose_spec
  let v : Identified D (fun n => (B n).obj) k :=
    ⟨fun n => (B n).iso,by rintro (_|n); exact hx; exact (hk n).2⟩
  exact prepareCone v (fun s => (B s).fib) (fun s => (hk s).1) Z.iso h he

variable (K : Prepared D)
lemma Prepared.quotient {N : ℕ} (U : Chart K.K N) (h : 0 < N) : letI := P.model
    ∃ g : U.B 0 ⟶ K.Z, U.p 0 ≫ g = U.r.π 0 ≫ K.p ∧
      orthQ.map g ≫ K.z.hom = (U.b 0).hom := by
  let := P.model
  obtain ⟨g,hg,_⟩ := RealizationFiber.quotient P K.fib (U.co 0 h) _ _
    (U.r.triv 1) (U.r.triv 0) (U.r.comm 0)
  exact ⟨g,hg,quotientEq P (U.c 0 h)
    ((K.norm (U.co 0 h) (U.c 0 h) _ _ (U.r.comm 0) g hg).trans (U.eqn 0 h).symm)⟩

end NormalModels

section Bottom
variable {C : Type*} [Category* C] [ModelCategory C] [HasZeroMorphisms C]
    [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
    {M N : ℕ} {X Y : Segment C M} {A B : Segment C N}

lemma bottomZero (box : BoxLaw C) (a : Refinement X A.obj A.d) (b : Refinement Y B.obj B.d)
    {R S : C} {q : A.obj 0 ⟶ R} {p : B.obj 0 ⟶ S}
    (h : SmashSpec.cofiber (A.d 0) q) (h' : SmashSpec.cofiber (B.d 0) p) :
    (lowerMap (union X Y 1) (union X Y 0) ≫ change a b _ (union A B 0)) ≫
      (singleIso (union A B 0)).hom ≫ (q ⊗ₘ p) = 0 := by
  let U := union A B 0
  let V := union A B 1
  have e : U.ι 0 0 le_rfl rfl ≫ (singleIso U).hom = 𝟙 _ := (singleIso U).inv_hom_id
  have w : lowerMap V U ≫ (singleIso U).hom ≫ (q ⊗ₘ p) = 0 := by
    apply V.ext
    intro s t l k
    have : s = 1 ∧ t = 0 ∨ s = 0 ∧ t = 1 := by omega
    rcases this with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rw [lower_fst_assoc V U 0 0 rfl,← Category.assoc (U.ι ..),e,Category.id_comp,
        (bothZero box h h').1,comp_zero]
    · rw [lower_snd_assoc V U 0 0 rfl,← Category.assoc (U.ι ..),e,Category.id_comp,
        (bothZero box h h').2,comp_zero]
  rw [lower_change _ _ _ _ V, Category.assoc,w,comp_zero]
end Bottom

section PrescribedLift
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E} {F : Fiber P R}
    {X Y W : Ho.{u}} {D : Resolution F X} {G : Resolution F Y} {H : Resolution F W}
    {I : Calibration D} {J : Calibration G} (A : System I) (B : System J)
    (K : Prepared H) (m : smash P X Y ⟶ W)

def System.layers (N s t : ℕ) :
    orthQ.obj (letI := P.strict; (A.win N).B s ⊗ (B.win N).B t) ≅
      smash P (layer F X s) (layer F Y t) :=
  productIso P ((A.win N).cof s) ((B.win N).cof t) ((A.win N).b s) ((B.win N).b t)

lemma System.projectCell (N s t : ℕ) (hs : s < N+1) (ht : t < N+1) :
    letI := P.model
    letI := P.strict
    letI := P.derived
    orthQ.map ((A.win N).p s ⊗ₘ (B.win N).p t) ≫ (A.layers B N s t).hom =
      (A.frame.cell B.frame N s t).hom ≫
        (insert P R (stage F X s) ⊗ₘ insert P R (stage F Y t)) :=
  letI := P.model
  productNat P ((A.win N).S.cof s) ((B.win N).S.cof t) ((A.win N).cof s)
    ((B.win N).cof t) ((A.win N).proj s hs) ((B.win N).proj t ht)

lemma leadingZero (lead : leadingPairing.{u}) (D : Resolution F X) (G : Resolution F Y)
    (H : Resolution F W) (m : smash P X Y ⟶ W) :
    letI := P.derived
    (insert P R X ⊗ₘ insert P R Y) ≫ multiplyLayers R (A := X) (B := Y) m =
      m ≫ insert P R W := by
  let := P.derived
  obtain ⟨w,hw,e⟩ := lead D G H m 0 0
  erw [toInput,toInput,toInput,Category.comp_id,id_tensorHom_id,Category.id_comp] at hw
  rw [hw] at e
  exact e

def System.quot0 : A.frame.diag B.frame 0 ⟶
    (letI := P.strict; (A.win 0).B 0 ⊗ (B.win 0).B 0) :=
  letI := P.model
  letI := P.strict
  (singleIso (union (A.win 0).S (B.win 0).S 0)).hom ≫ ((A.win 0).p 0 ⊗ₘ (B.win 0).p 0)

lemma System.quot0_eq : letI := P.derived
    orthQ.map (A.quot0 B) ≫ (A.layers B 0 0 0).hom =
      (A.frame.aug B.frame).hom ≫ (insert P R X ⊗ₘ insert P R Y) := by
  let := P.derived
  unfold System.quot0
  erw [orthQ.map_comp,Category.assoc,A.projectCell B 0 0 0 (by decide) (by decide),
    ← Category.assoc]
  rfl

structure Prescribed (A : System I) (B : System J) (K : Prepared H)
    (m : smash P X Y ⟶ W) where
  f : ∀ n, A.frame.diag B.frame n ⟶ K.K.T n
  input : orthQ.map (f 0) ≫ (K.K.v.a 0).hom = (A.frame.aug B.frame).hom ≫ m
  comm : ∀ n, A.frame.d B.frame n ≫ f n = f (n+1) ≫ K.K.i n
  c : (letI := P.strict; (A.win 0).B 0 ⊗ (B.win 0).B 0) ⟶ K.Z
  base : A.quot0 B ≫ c = f 0 ≫ K.p
  initial : orthQ.map c ≫ K.z.hom =
    (A.layers B 0 0 0).hom ≫ multiplyLayers R (A := X) (B := Y) m

lemma extendPrescribed (f₀ : A.frame.diag B.frame 0 ⟶ K.K.T 0)
    (f₁ : A.frame.diag B.frame 1 ⟶ K.K.T 1)
    (h : A.frame.d B.frame 0 ≫ f₀ = f₁ ≫ K.K.i 0) :
    ∃ f : ∀ n, A.frame.diag B.frame n ⟶ K.K.T n, f 0 = f₀ ∧
      ∀ n, A.frame.d B.frame n ≫ f n = f (n+1) ≫ K.K.i n := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  let := strictZeros.{u}
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let := p
  let : Preadditive Ho.{u} := Preadditive.ofFullyFaithful P.comparison.fullyFaithfulInverse
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  choose Z q hq using fun n : ℕ =>
    coExists (lowerMap (union (A.frame.terms n) (B.frame.terms n) (n+1))
      (union (A.frame.terms n) (B.frame.terms n) n))
      ((union_built _ _ _).cof box le_rfl) (lower_cof box (by omega) _ _)
  let T := assemble D G A.frame.terms B.frame.terms A.frame.refineAt B.frame.refineAt
    A.frame.row B.frame.row Z q hq
  let V : ∀ n, Replacement orthQ (stage F W n) :=
    fun n => ⟨K.K.T n,K.fibrant n,K.K.v.a n⟩
  obtain ⟨f,hf,_,he⟩ := extendFromFirst T H V K.K.i K.above K.K.v.comm f₀ f₁ h
  exact ⟨f,hf,he⟩

lemma mapIsoTarget {C : Type*} [Category* C] {X Y Z W : C} (u : X ⟶ Y) (v : Y ⟶ Z)
    (w : W ≅ Z) (f : X ⟶ W) (h : f = u ≫ v ≫ w.inv) :
    f ≫ w.hom = u ≫ v := by
  rw [h,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]

lemma squareIsoTarget {C : Type*} [Category* C] {A B U V X Y Z W : C}
    (a : A ≅ X) (b : B ≅ Y) (u : U ≅ Z) (v : V ≅ W) (f : A ⟶ B) (g : U ⟶ V)
    (i : X ⟶ Y) (j : Z ⟶ W) (m : X ⟶ Z) (t : Y ⟶ W) (c : B ⟶ V)
    (hf : f ≫ b.hom = a.hom ≫ i) (hg : g ≫ v.hom = u.hom ≫ j)
    (hc : c ≫ v.hom = b.hom ≫ t) (h : i ≫ t = m ≫ j) :
    (a.hom ≫ m ≫ u.inv) ≫ g = f ≫ c := by
  apply (cancel_mono v.hom).mp
  rw [Category.assoc _ g,hg,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,
    Category.assoc f,hc,← Category.assoc f,hf,Category.assoc,h]

/-- First realize the layer product by a strict map to the base of the
fibration. Lift the input map over it and factor the first transition through
the strict fiber. The extension keeps that square fixed. -/
lemma prescribedExists (lead : leadingPairing.{u}) : Nonempty (Prescribed A B K m) := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  let := strictZeros.{u}
  let := P.derived
  have : orthQ.IsLocalization (weakEquivalences Sp.{u}) := by
    rw [P.weak_eq]
    exact inferInstanceAs (orthWeak.Q.IsLocalization orthWeak)
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  have : IsCofibrant (A.frame.diag B.frame 0) := total_cof _ _ box _
  have : IsCofibrant ((A.win 0).B 0 ⊗ (B.win 0).B 0) :=
    leftObj _ (leftTensor box _ ((A.win 0).cof 0)) _ ((B.win 0).cof 0)
  have : IsFibrant K.Z := K.fib.1
  have : Fibration K.p := K.fib.2.1
  have : IsFibrant (K.K.T 0) := K.fibrant 0
  let μ := multiplyLayers R (A := X) (B := Y) m
  obtain ⟨c,hc⟩ := map_surjective_of_isLocalization orthQ _ K.Z
    ((A.layers B 0 0 0).hom ≫ μ ≫ K.z.inv)
  have hc' : orthQ.map c ≫ K.z.hom = (A.layers B 0 0 0).hom ≫ μ := by
    exact mapIsoTarget (A.layers B 0 0 0).hom μ K.z _ hc
  let v := (A.frame.aug B.frame).hom ≫ m ≫ (K.K.v.a 0).inv
  have hv : v ≫ orthQ.map K.p = orthQ.map (A.quot0 B ≫ c) := by
    rw [orthQ.map_comp]
    exact squareIsoTarget (A.frame.aug B.frame) (A.layers B 0 0 0) (K.K.v.a 0) K.z
      _ _ _ _ m μ _ (A.quot0_eq B) K.proj hc' (leadingZero lead D G H m)
  obtain ⟨f,hf,hv'⟩ := strictLift orthQ K.p _ v hv
  have hk : A.frame.d B.frame 0 ≫ A.quot0 B = 0 :=
    bottomZero box (A.next 0) (B.next 0) ((A.win 0).co 0 (by decide))
      ((B.win 0).co 0 (by decide))
  obtain ⟨g,hg⟩ := RealizationFiber.fibLift K.fib (A.frame.d B.frame 0 ≫ f)
    (by rw [Category.assoc,hf,← Category.assoc,hk,zero_comp])
  obtain ⟨t,ht,he⟩ := extendPrescribed A B K f g hg.symm
  refine ⟨⟨t,?_,he,c,by rw [ht,hf],hc'⟩⟩
  rw [ht]
  exact mapIsoTarget (A.frame.aug B.frame).hom m (K.K.v.a 0) _ hv'

variable {A B K m}
def Prescribed.lift (L : Prescribed A B K m) : Lift A.frame B.frame H m :=
  ⟨_,_,K.K.v,L.f,L.input,L.comm⟩
end PrescribedLift

section Overlap
variable {P : Presentation.{u}}

/-- Compare the maps on one quotient using the two adjacent diagonal
levels. The two maps agree after projection on both levels. -/
lemma agreeOnCell (P : Presentation.{u}) : letI := P.model
    letI := P.strict
    ∀ {M n : ℕ} {A B : Segment Sp.{u} M} (V : Patch A B 0 (n+1)) (U : Patch A B 0 n)
      (s t : ℕ) (h : s+t = n) {D E T X Y W Z : Sp.{u}}
      {q : A.obj s ⟶ D} {p : B.obj t ⟶ E}
      (_hq : SmashSpec.cofiber (A.d s) q) (_hp : SmashSpec.cofiber (B.d t) p)
      {l : X ⟶ Y} {r : Y ⟶ T} (_hl : SmashSpec.cofiber l r)
      (j : W ⟶ Z) (u : X ⟶ W) (v : Y ⟶ Z)
      (_hu : trivialFibrations Sp u) (_hv : trivialFibrations Sp v) (_e : l ≫ v = u ≫ j)
      {a a' : V.obj ⟶ X} {f f' : U.obj ⟶ Y}
      (_w : lowerMap V U ≫ f = a ≫ l) (_w' : lowerMap V U ≫ f' = a' ≫ l)
      (_ea : a ≫ u = a' ≫ u) (_ef : f ≫ v = f' ≫ v)
      (d d' : D ⊗ E ⟶ T)
      (_hd : (q ⊗ₘ p) ≫ d = U.ι s t (by omega) h ≫ f ≫ r)
      (_hd' : (q ⊗ₘ p) ≫ d' = U.ι s t (by omega) h ≫ f' ≫ r),
      orthQ.map d = orthQ.map d' := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  let := strictZeros.{u}
  intro M n A B V U s t h D E T X Y W Z q p hq hp l r hl j u v hu hv e a a' f f' w w' ea ef d d' hd hd'
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  let z : (curriedTensor Sp.{u}).PushoutObjObj (A.d s) (B.d t) := .ofHasPushout ..
  let b := z.isPushout.desc _ _ (V.glue s t (Nat.zero_le _) (by omega))
  let i := U.ι s t (Nat.zero_le s) h
  have be : z.ι ≫ i = b ≫ lowerMap V U := by
    apply z.hom_ext
    · rw [← Category.assoc,z.inl_ι,← Category.assoc z.inl]
      unfold b
      rw [IsPushout.inl_desc,lower_snd V U s t h]
      rfl
    · rw [← Category.assoc,z.inr_ι,← Category.assoc z.inr]
      unfold b
      rw [IsPushout.inr_desc,lower_fst V U s t h]
      rfl
  refine RealizationOverlap.agree P (coBox box hq hp z) hl j u v hu hv e
    (b ≫ a) (i ≫ f) ?_ (b ≫ a') (i ≫ f') ?_ ?_ ?_ d d' ?_ ?_
  · rw [← Category.assoc,be,Category.assoc,w,Category.assoc]
  · rw [← Category.assoc,be,Category.assoc,w',Category.assoc]
  · rw [Category.assoc,ea,Category.assoc]
  · rw [Category.assoc,ef,Category.assoc]
  · rw [Category.assoc]; exact hd
  · rw [Category.assoc]; exact hd'
end Overlap

section FiniteProducts
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E} {F : Fiber P R}
    {X Y W : Ho.{u}} {D : Resolution F X} {G : Resolution F Y} {H : Resolution F W}
    {I : Calibration D} {J : Calibration G} {A : System I} {B : System J}
    {K : Prepared H} {m : smash P X Y ⟶ W}

def System.diagonalAt (A : System I) (B : System J) (N n : ℕ) : letI := P.model
    letI := P.strict
    Patch (A.win N).S (B.win N).S 0 n :=
  letI := P.model
  letI := P.strict
  union _ _ n

/-- One strict lift of every finite restriction. Projection to the fixed
infinite target is prescribed even before passage to the homotopy category. -/
structure Windows (L : Prescribed A B K m) (C : System K.K) where
  g : letI := P.model
      letI := P.strict
      ∀ N n, (A.diagonalAt B N n).obj ⟶ (C.win N).S.obj n
  proj : letI := P.model
         letI := P.strict
         ∀ N n (h : n ≤ N), g N n ≫ (C.win N).r.π n =
           projectTo _ _ A.frame.refineAt B.frame.refineAt n N h ≫ L.f n
  comm : letI := P.model
         letI := P.strict
         ∀ N n, n < N → lowerMap (A.diagonalAt B N (n+1)) (A.diagonalAt B N n) ≫ g N n =
           g N (n+1) ≫ (C.win N).S.d n

lemma windowsExist (L : Prescribed A B K m) (C : System K.K) : Nonempty (Windows L C) := by
  let := P.model
  let := P.strict
  have aux (N : ℕ) : ∃ g : ∀ n, (A.diagonalAt B N n).obj ⟶ (C.win N).S.obj n,
      (∀ n (h : n ≤ N), g n ≫ (C.win N).r.π n =
        projectTo _ _ A.frame.refineAt B.frame.refineAt n N h ≫ L.f n) ∧
      ∀ n, n < N → lowerMap (A.diagonalAt B N (n+1)) (A.diagonalAt B N n) ≫ g n =
        g (n+1) ≫ (C.win N).S.d n := by
    let S := (C.win N).S
    let T : Segment Sp.{u} N := ⟨S.obj,S.d,S.cof,fun n h => S.arrow n (by omega)⟩
    let r : Refinement T L.lift.obj L.lift.i :=
      ⟨(C.win N).r.π, (C.win N).r.triv, (C.win N).r.comm⟩
    exact L.lift.onWindow N T r
  choose g hg using aux
  exact ⟨⟨g,fun N => (hg N).1, fun N => (hg N).2⟩⟩

variable {L : Prescribed A B K m} {C : System K.K} (V : Windows L C)

def Windows.cell (N s t : ℕ) : letI := P.model
    letI := P.strict
    (A.win N).S.obj s ⊗ (B.win N).S.obj t ⟶ (C.win N).S.obj (s+t) :=
  letI := P.model
  letI := P.strict
  (A.diagonalAt B N (s+t)).ι s t (by omega) rfl ≫ V.g N (s+t)

lemma Windows.left (N s t : ℕ) (h : s+t < N) : letI := P.model
    letI := P.strict
    ((A.win N).S.d s ▷ (B.win N).S.obj t) ≫ V.cell N s t =
      V.cell N (s+1) t ≫ eqToHom (by rw [Nat.succ_add]) ≫ (C.win N).S.d (s+t) := by
  let := P.model
  let := P.strict
  have shift (n : ℕ) (e : s+1+t = n) :
      V.cell N (s+1) t ≫ eqToHom (congrArg (C.win N).S.obj e) =
        (A.diagonalAt B N n).ι (s+1) t (by omega) e ≫ V.g N n := by
    subst n
    rw [eqToHom_refl,Category.comp_id]; rfl
  rw [← Category.assoc (V.cell N (s+1) t),shift _ (Nat.succ_add s t),
    Category.assoc, ← V.comm _ _ h,lower_fst_assoc _ _ s t rfl]
  rfl

lemma Windows.right (N s t : ℕ) (h : s+t < N) : letI := P.model
    letI := P.strict
    ((A.win N).S.obj s ◁ (B.win N).S.d t) ≫ V.cell N s t =
      V.cell N s (t+1) ≫ (C.win N).S.d (s+t) := by
  let := P.model
  let := P.strict
  unfold Windows.cell
  erw [Category.assoc _ (V.g _ _),← V.comm _ _ h,lower_snd_assoc _ _ s t rfl]

lemma Windows.stage (N s t : ℕ) (h : s+t ≤ N) : letI := P.model
    orthQ.map (V.cell N s t) ≫ ((C.win N).idAt.a (s+t)).hom =
      (A.frame.cell B.frame N s t).hom ≫ L.lift.w s t := by
  let := P.model
  let := P.strict
  change orthQ.map (V.cell N s t) ≫ orthQ.map ((C.win N).r.π (s+t)) ≫
    (K.K.v.a (s+t)).hom = _
  unfold Windows.cell
  erw [← Category.assoc,← orthQ.map_comp,Category.assoc,V.proj _ _ h,
    ← Category.assoc,orthQ.map_comp,A.frame.project B.frame _ _ h s t rfl]
  erw [Category.assoc,Category.assoc]
  rfl

lemma Windows.quotients (N s t : ℕ) : letI := P.model
    letI := P.strict
    ∃ d : (A.win N).B s ⊗ (B.win N).B t ⟶ (C.win N).B (s+t),
      s+t < N → ((A.win N).p s ⊗ₘ (B.win N).p t) ≫ d =
        V.cell N s t ≫ (C.win N).p (s+t) := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  let := strictZeros.{u}
  by_cases h : s+t < N
  · have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
    obtain ⟨d,hd,_⟩ := descendCell box ((A.win N).co s (by omega))
      ((B.win N).co t (by omega)) ((C.win N).co (s+t) (by omega))
      (V.cell N s t) (V.cell N (s+1) t ≫ eqToHom (by rw [Nat.succ_add]))
      (V.cell N s (t+1)) (by rw [Category.assoc]; exact V.left N s t h) (V.right N s t h)
    exact ⟨d,fun _ => hd⟩
  · exact ⟨0,fun e => (h e).elim⟩

def Windows.d (N s t : ℕ) := (V.quotients N s t).choose

lemma Windows.quot (N s t : ℕ) (h : s+t < N) : letI := P.model
    letI := P.strict
    ((A.win N).p s ⊗ₘ (B.win N).p t) ≫ V.d N s t = V.cell N s t ≫ (C.win N).p (s+t) :=
  (V.quotients N s t).choose_spec h

def Windows.value (N s t : ℕ) :
    smash P (layer F X s) (layer F Y t) ⟶ layer F W (s+t) :=
  (A.layers B N s t).inv ≫ orthQ.map (V.d N s t) ≫ ((C.win N).b (s+t)).hom

lemma Windows.value_eq (N s t : ℕ) : (A.layers B N s t).hom ≫ V.value N s t =
    orthQ.map (V.d N s t) ≫ ((C.win N).b (s+t)).hom := by
  unfold Windows.value
  rw [Iso.hom_inv_id_assoc]

end FiniteProducts

section Independence
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E} {F : Fiber P R}
    {X Y W : Ho.{u}} {D : Resolution F X} {G : Resolution F Y} {H : Resolution F W}
    {I : Calibration D} {J : Calibration G} {A : System I} {B : System J}
    {K : Prepared H} {m : smash P X Y ⟶ W}
    {L : Prescribed A B K m} {C : System K.K} (V : Windows L C)

lemma System.compareProduct (A : System I) (B : System J)
    (N s t : ℕ) (hs : s < N+1) (ht : t < N+1) :
    letI := P.model
    letI := P.strict
    ∃ d : (A.win (N+1)).B s ⊗ (B.win (N+1)).B t ⟶ (A.win N).B s ⊗ (B.win N).B t,
      ((A.win (N+1)).p s ⊗ₘ (B.win (N+1)).p t) ≫ d =
        ((A.next N).π s ⊗ₘ (B.next N).π t) ≫ ((A.win N).p s ⊗ₘ (B.win N).p t) ∧
      orthQ.map d ≫ (A.layers B N s t).hom = (A.layers B (N+1) s t).hom := by
  let := P.model
  let := P.strict
  let := P.derived
  obtain ⟨x,hx,ex⟩ := A.compare N s hs
  obtain ⟨y,hy,ey⟩ := B.compare N t ht
  refine ⟨x ⊗ₘ y, by rw [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,hx,hy],?_⟩
  have w := productNat P ((A.win (N+1)).cof s) ((B.win (N+1)).cof t)
    ((A.win N).cof s) ((B.win N).cof t)
    (a := (A.win (N+1)).b s) (b := (B.win (N+1)).b t)
    (i := 𝟙 _) (j := 𝟙 _) (ex.trans (Category.comp_id _).symm)
    (ey.trans (Category.comp_id _).symm)
  erw [id_tensorHom_id,Category.comp_id] at w
  exact w

def System.reduce (A : System I) (B : System J) (N n : ℕ) : letI := P.model
    letI := P.strict
    (A.diagonalAt B (N+1) n).obj ⟶ (A.diagonalAt B N n).obj :=
  letI := P.model
  letI := P.strict
  change (A.next N) (B.next N) _ _

lemma Windows.same (N n : ℕ) (h : n ≤ N) : letI := P.model
    letI := P.strict
    (V.g (N+1) n ≫ (C.next N).π n) ≫ (C.win N).r.π n =
      (A.reduce B N n ≫ V.g N n) ≫ (C.win N).r.π n := by
  let := P.model
  let := P.strict
  rw [Category.assoc,C.comp,V.proj (N+1) n (by omega),Category.assoc,V.proj _ _ h,
    projectTo_succ _ _ _ _ n N h]
  erw [Category.assoc (change ..) _ (L.f n)]

/-- Use the finer inputs and the coarser output. Both products now lift
the same square on two adjacent diagonals. Their maps on the quotient
of each pushout product therefore coincide in the localization. -/
lemma Windows.value_next (N s t : ℕ) (h : s+t < N) :
    V.value (N+1) s t = V.value N s t := by
  let := P.model
  let := P.strict
  obtain ⟨x,hx,ex⟩ := A.compareProduct B N s t (by omega) (by omega)
  obtain ⟨y,hy,ey⟩ := C.compare N (s+t) (by omega)
  let U := A.diagonalAt B (N+1)
  let T := A.diagonalAt B N
  let f := fun n => V.g (N+1) n ≫ (C.next N).π n
  let g := fun n => A.reduce B N n ≫ V.g N n
  have w : lowerMap (U (s+t+1)) (U (s+t)) ≫ f (s+t) =
      f (s+t+1) ≫ (C.win N).S.d (s+t) := by
    unfold f U
    rw [← Category.assoc,V.comm _ _ (by omega),Category.assoc,(C.next N).comm,Category.assoc]
  have w' : lowerMap (U (s+t+1)) (U (s+t)) ≫ g (s+t) =
      g (s+t+1) ≫ (C.win N).S.d (s+t) := by
    unfold g System.reduce
    rw [← Category.assoc,lower_change _ _ _ _ (T (s+t+1)),Category.assoc,
      V.comm N _ h,Category.assoc]
  have e : orthQ.map (V.d (N+1) s t ≫ y) = orthQ.map (x ≫ V.d N s t) := by
    refine agreeOnCell P (U (s+t+1)) (U (s+t)) s t rfl
      ((A.win (N+1)).co s (by omega)) ((B.win (N+1)).co t (by omega))
      ((C.win N).co (s+t) (by omega)) _ _ _ ((C.win N).r.triv (s+t+1))
      ((C.win N).r.triv (s+t)) ((C.win N).r.comm (s+t))
      w w' (V.same _ _ h) (V.same _ _ h.le) _ _ ?_ ?_
    · rw [← Category.assoc,V.quot _ _ _ (by omega),Category.assoc,hy]
      unfold f Windows.cell
      rw [Category.assoc,Category.assoc]
    · rw [← Category.assoc,hx,Category.assoc,V.quot _ _ _ h]
      unfold g System.reduce Windows.cell
      rw [Category.assoc (change ..), ι_change_assoc,Category.assoc (Patch.ι ..)]
  apply (cancel_epi (A.layers B (N+1) s t).hom).mp
  rw [V.value_eq,← ey,← Category.assoc,← orthQ.map_comp,e,orthQ.map_comp,Category.assoc,
    ← V.value_eq,← Category.assoc,ex]

/-- The smallest window containing the outgoing quotient suffices.
`Windows.layer` transports its value to every longer window. -/
def Windows.q (s t : ℕ) := V.value (s+t+1) s t

lemma Windows.layer (N s t : ℕ) (h : s+t < N) :
    orthQ.map (V.d N s t) ≫ ((C.win N).b (s+t)).hom =
      (A.layers B N s t).hom ≫ V.q s t := by
  have eq : V.value N s t = V.q s t := by
    change s+t+1 ≤ N at h
    induction h with
    | refl => rfl
    | step h ih => exact (V.value_next _ _ _ h).trans ih
  rw [← eq,V.value_eq]

lemma descendSquare {D : Type*} [Category* D] {A B C T X Y Z W : D}
    (a : A ≅ X) (b : B ≅ Y) (c : C ≅ Z) (d : T ≅ W)
    (p : A ⟶ B) (r : C ⟶ T) (f : A ⟶ C) (g : B ⟶ T)
    (i : X ⟶ Y) (j : Z ⟶ W) (w : X ⟶ Z) (q : Y ⟶ W)
    (hp : p ≫ b.hom = a.hom ≫ i) (hr : r ≫ d.hom = c.hom ≫ j)
    (hf : f ≫ c.hom = a.hom ≫ w) (hg : g ≫ d.hom = b.hom ≫ q)
    (e : p ≫ g = f ≫ r) : i ≫ q = w ≫ j := by
  apply (cancel_epi a.hom).mp
  rw [← Category.assoc,← hp,Category.assoc,← hg,← Category.assoc,e,Category.assoc,
    hr,← Category.assoc,hf,Category.assoc]

lemma Windows.square (s t : ℕ) :
    letI := P.derived
    (insert P R (AdamsSpec.stage F X s) ⊗ₘ insert P R (AdamsSpec.stage F Y t)) ≫ V.q s t =
      L.lift.w s t ≫ insert P R (AdamsSpec.stage F W (s+t)) := by
  let := P.model
  let := P.strict
  let := P.derived
  let N := s+t+1
  have h : s+t < N := by unfold N; omega
  exact descendSquare (A.frame.cell B.frame N s t) (A.layers B N s t)
    ((C.win N).idAt.a (s+t)) ((C.win N).b (s+t))
    (orthQ.map ((A.win N).p s ⊗ₘ (B.win N).p t)) (orthQ.map ((C.win N).p (s+t)))
    (orthQ.map (V.cell N s t)) (orthQ.map (V.d N s t)) _ _ _ _
    (A.projectCell B N s t (by omega) (by omega)) ((C.win N).proj _ (by omega))
    (V.stage N s t h.le) (V.layer N s t h)
    (by erw [← orthQ.map_comp,V.quot N s t h,orthQ.map_comp])

lemma Windows.zeroCell : letI := P.model
    letI := P.strict
    V.cell 1 0 0 ≫ (C.win 1).r.π 0 =
      ((A.next 0).π 0 ⊗ₘ (B.next 0).π 0) ≫
        (singleIso (A.diagonalAt B 0 0)).inv ≫ L.f 0 := by
  let := P.model
  let := P.strict
  unfold Windows.cell
  erw [Category.assoc,V.proj 1 0 (by decide),projectTo_succ _ _ _ _ 0 0 le_rfl]
  simp only [projectTo,Nat.leRecOn_self,Category.comp_id]
  erw [ι_change_assoc]
  rfl

lemma Windows.initial : V.q 0 0 = multiplyLayers R (A := X) (B := Y) m := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  let := strictZeros.{u}
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  obtain ⟨x,hx,ex⟩ := A.compareProduct B 0 0 0 (by decide) (by decide)
  obtain ⟨y,hy,ey⟩ := K.quotient (C.win 1) (by decide)
  have := tensorEpi box ((A.win 1).co 0 (by decide)) ((B.win 1).co 0 (by decide))
  have e : V.d 1 0 0 ≫ y = x ≫ L.c := by
    apply (cancel_epi ((A.win 1).p 0 ⊗ₘ (B.win 1).p 0)).mp
    erw [← Category.assoc,V.quot 1 0 0 (by decide),Category.assoc,hy,
      ← Category.assoc,V.zeroCell,Category.assoc,Category.assoc,← L.base,
      ← Category.assoc _ x,hx,Category.assoc]
    change _ ≫ (singleIso (A.diagonalAt B 0 0)).inv ≫
      ((singleIso (A.diagonalAt B 0 0)).hom ≫ _) ≫ _ = _
    rw [Category.assoc (singleIso _).hom,Iso.inv_hom_id_assoc,Category.assoc]
  apply (cancel_epi (A.layers B 1 0 0).hom).mp
  erw [← V.layer 1 0 0 (by decide),← ey,← Category.assoc,← orthQ.map_comp,e,orthQ.map_comp,
    Category.assoc,L.initial,← Category.assoc,ex]

end Independence

section AssemblePairing
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E} {F : Fiber P R}
    {X Y W : Ho.{u}} {D : Resolution F X} {G : Resolution F Y} {H : Resolution F W}
    {I : Calibration D} {J : Calibration G} {A : System I} {B : System J}
    {K : Prepared H} {m : smash P X Y ⟶ W}
    {L : Prescribed A B K m} {C : System K.K} (V : Windows L C)

def Windows.pair : Pair D G H m where
  w := L.lift.w
  q := V.q
  «over» := L.lift.toInput_eq
  left := L.lift.left
  right := L.lift.right
  square := V.square
  initial := V.initial

lemma tensorEquation (P : Presentation.{u}) {U V T : Sp.{u}} {W : Ho.{u}}
    (hu : cofObj P U) (hv : cofObj P V)
    (a : orthQ.obj U ≅ X) (b : orthQ.obj V ≅ Y) (c : orthQ.obj T ≅ W)
    (f : (letI := P.strict; U ⊗ V) ⟶ T) (w : smash P X Y ⟶ W)
    (e : orthQ.map f ≫ c.hom = (productIso P hu hv a b).hom ≫ w) :
    letI := P.derived
    (tensorComparison P hu hv).hom ≫ orthQ.map f ≫ c.hom = (a.hom ⊗ₘ b.hom) ≫ w := by
  rw [e]
  unfold productIso
  erw [Iso.trans_hom,Iso.symm_hom,Category.assoc (tensorComparison P _ _).inv,
    Iso.hom_inv_id_assoc]
  rfl

def Windows.strict (N : ℕ) : Strict V.pair N ((A.win N).window (Nat.le_succ N))
    ((B.win N).window (Nat.le_succ N)) ((C.win N).window (Nat.le_succ N)) := by
  letI := P.model
  letI := P.strict
  refine ⟨V.cell N,V.d N,V.left N,V.right N,V.quot N,?_,?_⟩
  · intro s t h
    exact tensorEquation P ((A.win N).S.cof s) ((B.win N).S.cof t)
      ((A.win N).idAt.a s) ((B.win N).idAt.a t) ((C.win N).idAt.a (s+t))
      (V.cell N s t) (L.lift.w s t) (V.stage N s t h)
  · intro s t h
    exact tensorEquation P ((A.win N).cof s) ((B.win N).cof t)
      ((A.win N).b s) ((B.win N).b t) ((C.win N).b (s+t))
      (V.d N s t) (V.q s t) (V.layer N s t h)

def Windows.realized : RealizedPairing I.model J.model K.K.model m where
  toPair := V.pair
  windows N := ⟨_,_,_,⟨V.strict N⟩⟩

end AssemblePairing
end FilteredSmash

open FilteredSmash

/-- Choose the cone models once per resolution. All pairings, including
self-pairings, are realized relative to those same choices. -/
theorem realization : TowerRealizationSpec.realization.{u} := by
  intro make _ lead _ P E R F
  let K := fun (X : Ho.{u}) (D : Resolution F X) => (preparedExists D).some
  let A := fun (X : Ho.{u}) (D : Resolution F X) => (systemExists (K X D).K).some
  refine ⟨fun X D => (K X D).K.model,fun X D => (K X D).K.laws make,?_⟩
  intro X Y W D G H m
  obtain ⟨L⟩ := prescribedExists (A X D) (A Y G) (K W H) m lead
  obtain ⟨V⟩ := windowsExist L (A W H)
  exact ⟨V.realized⟩

end IndexGeometry.TOP05.TowerRealization
