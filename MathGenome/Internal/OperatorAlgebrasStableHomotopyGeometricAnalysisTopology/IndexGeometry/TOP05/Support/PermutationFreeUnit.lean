import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
import Mathlib.CategoryTheory.Localization.StructuredArrow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationRestriction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationFreeUnit

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.PermutationUnit
open OrthogonalSpec ConvolutionSpec PermutationSpec PermutationUnitSpec
universe u

variable {P : SimSpec.{u} ⥤ Sp.{u}} (adj : P ⊣ U)

def constant (X Y : SimSpec.{u}) : X ⟶ Y :=
  (show Hom X Y from
    { app := fun n => {
        app := fun q => TypeCat.ofHom fun _ => (Y.level n).pt q
        naturality := by
          intro p q f
          ext x
          exact ((Y.level n).nat f).symm }
      pt := by intros; rfl
      nat := by intros; exact (Y.base _).symm })

theorem initialUnit (O : SimSpec.{u}) (h : IsInitial O) :
    stable (adj.unit.app O) := by
  let A := P.obj O
  let z : A ⟶ A := (show Map A A from
    ⟨fun _ => BasedMap.const _ _, fun j _ => (A.property.based j).symm⟩)
  have ez : z = 𝟙 A := (adj.homEquiv O A).injective (h.hom_ext _ _)
  let r := constant (U.obj A) O
  have e : r ≫ adj.unit.app O = U.map z := by
    apply Hom.ext
    funext n
    ext q x
    exact (show Hom _ _ from adj.unit.app O).pt n q
  rw [ez, U.map_id] at e
  let i : O ≅ U.obj A := ⟨adj.unit.app O,r,h.hom_ext _ _,e⟩
  intro Z _
  simpa [Iso.homCongr, i] using (Iso.homCongr (levelWeak.Q.mapIso i).symm (Iso.refl (levelWeak.Q.obj Z))).bijective

theorem retractUnit {X Y : SimSpec.{u}} (s : X ⟶ Y) (r : Y ⟶ X) (e : s ≫ r = 𝟙 X)
    (h : stable (adj.unit.app Y)) : stable (adj.unit.app X) := by
  let L := levelWeak.{u}.Q
  let D := P ⋙ U
  have nat {A B : SimSpec.{u}} (f : A ⟶ B) :
      L.map (adj.unit.app A) ≫ L.map (D.map f) = L.map f ≫ L.map (adj.unit.app B) := by
    rw [← L.map_comp, ← L.map_comp, ← adj.unit.naturality]
    rfl
  intro Z hz
  constructor
  · intro a b hab
    change L.map (adj.unit.app X) ≫ a = L.map (adj.unit.app X) ≫ b at hab
    have eq : L.map (D.map r) ≫ a = L.map (D.map r) ≫ b := by
      apply (h Z hz).1
      change L.map (adj.unit.app Y) ≫ L.map (D.map r) ≫ a = L.map (adj.unit.app Y) ≫ L.map (D.map r) ≫ b
      rw [← Category.assoc, ← Category.assoc, nat r, Category.assoc, Category.assoc, hab]
    have er : L.map (D.map s) ≫ L.map (D.map r) = 𝟙 _ := by
      rw [← L.map_comp, ← D.map_comp, e, D.map_id, L.map_id]
    simpa only [← Category.assoc, er, Category.id_comp] using
      congrArg (fun t => L.map (D.map s) ≫ t) eq
  · intro a
    obtain ⟨b,hb⟩ := (h Z hz).2 (L.map r ≫ a)
    change L.map (adj.unit.app Y) ≫ b = _ at hb
    refine ⟨L.map (D.map s) ≫ b, ?_⟩
    change L.map (adj.unit.app X) ≫ L.map (D.map s) ≫ b = a
    rw [← Category.assoc, nat s, Category.assoc, hb, ← Category.assoc, ← L.map_comp,
      e, L.map_id]
    exact Category.id_comp a

namespace Realization
open PermutationRestriction PermutationRestriction.Realize PermutationRestriction.ParameterAction
open KTheoryFoundations.Topology JointTopology.Homotopy
open private realizationChart from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
variable (X : SimSpec.{u})

abbrev V (n : ℕ) := space (X.level n)

/-- Singular complex of the level realization, retaining the symmetric action. -/
def replacement : SimSpec.{u} where
  level n := singularLevel (V X n)
  act := fun {q m n} i x => pack (A := V X n)
    ⟨fun t => act X i t (ev (A := V X m) x t),
      (actCont X i).comp (continuous_id.prodMk (ev (A := V X m) x).continuous)⟩
  nat := by
    intro p q m n f i x
    apply (TopCat.toSSetObjEquiv (TopCat.of (V X n)) q).injective
    ext t
    exact (actPull X i f t (ev (A := V X m) x (t.map f.unop))).symm
  zero := by
    intro q m n x
    apply (TopCat.toSSetObjEquiv (TopCat.of (V X n)) q).injective
    ext t
    exact actZero X t (ev (A := V X m) x t)
  base := by
    intro q m n i
    apply (TopCat.toSSetObjEquiv (TopCat.of (V X n)) q).injective
    ext t
    exact actBase X i t
  ident := by
    intro q n x
    apply (TopCat.toSSetObjEquiv (TopCat.of (V X n)) q).injective
    ext t
    exact actIdent X t (ev (A := V X n) x t)
  comp := by
    intro q a b c i j k h x
    apply (TopCat.toSSetObjEquiv (TopCat.of (V X c)) q).injective
    ext t
    exact actComp X i j k h t (ev (A := V X a) x t)

lemma unitEval (n : ℕ) {q : Deg} (x : (X.level n).obj.obj q) (t : D q) :
    ev (A := V X n) ((sSetTopAdj.unit.app (X.level n).obj).app q x) t =
      realizationChart x t := by
  change ((show SimplexCategory.toTop.{u}.obj q.unop ⟶ SSet.toTop.obj (X.level n).obj from
    ((sSetTopAdj.unit.app (X.level n).obj).app q x).down) ⟨t⟩) = _
  rw [sSetTopAdj_unit_app_app_down]
  rfl

def η : X ⟶ replacement X := (show Hom X (replacement X) from
  { app := fun n => sSetTopAdj.unit.app (X.level n).obj
    pt := by
      intro n q
      apply (TopCat.toSSetObjEquiv (TopCat.of (V X n)) q).injective
      ext t
      exact (unitEval X n _ t).trans (chart_pt _ _ _)
    nat := by
      intro q m n i x
      apply (TopCat.toSSetObjEquiv (TopCat.of (V X n)) q).injective
      ext t
      exact (unitEval X n _ t).trans ((actSelf X i t x).symm.trans
        (congrArg (act X i t) (unitEval X m x t).symm)) })

theorem ηWeak : levelWeak (η X) := by
  intro n
  change weak (sSetTopAdj.unit.app (X.level n).obj)
  apply (HWeakLaws.twoOfThree _ _).2.1
    (Cellular.singularCounit.1 (SSet.toTop.obj (X.level n).obj)).2
  erw [← TopCat.hom_comp, sSetTopAdj.left_triangle_components]
  exact HWeakLaws.ofHomotopyInverse ⟨ContinuousMap.id _, .refl _, .refl _⟩

variable {X} {A : Sp.{u}} (f : X ⟶ U.obj A)

def extend (n : ℕ) : BasedMap (V X n) (A.val.level n) :=
  (counitLevel (A.val.level n)).comp (levelMap f n)

lemma extendChart (n : ℕ) {q : Deg} (x : (X.level n).obj.obj q) (t : D q) :
    extend f n (realizationChart x t) =
      ev (A := A.val.level n) (((show Hom _ _ from f).app n).app q x) t := by
  change counitLevel _ (levelMap f n _) = _
  rw [level_chart]
  exact counit_chart _ _ _

lemma extendAct {q : Deg} {m n : ℕ} (i : PermutationSpec.Arrow q m n)
    (t : D q) (x : V X m) :
    extend f n (act X i t x) = A.val.act (i.val t) (extend f m x) := by
  obtain ⟨p,g,u,y,rfl,rfl⟩ := jointCover _ t x
  rw [actChart, extendChart, extendChart, (show Hom _ _ from f).nat]
  rfl

def comparison : replacement X ⟶ U.obj A := (show Hom _ _ from
  { app := fun n => TopCat.toSSet.map (TopCat.ofHom (extend f n).hom)
    pt := by
      intro n q
      apply (TopCat.toSSetObjEquiv (TopCat.of (A.val.level n)) q).injective
      ext t
      exact (extend f n).point_eq
    nat := by
      intro q m n i x
      apply (TopCat.toSSetObjEquiv (TopCat.of (A.val.level n)) q).injective
      ext t
      exact extendAct f i t (ev (A := V X m) x t) })

theorem factor : η X ≫ comparison f = f := by
  apply Hom.ext
  funext n
  ext q x
  apply (TopCat.toSSetObjEquiv (TopCat.of (A.val.level n)) q).injective
  ext t
  exact (congrArg (extend f n) (unitEval X n x t)).trans (extendChart f n x t)

theorem stable_iff : stable f ↔ stable (comparison f) := by
  have hi : stable (η X) := by
    intro Z _
    have := levelWeak.Q_inverts _ (ηWeak X)
    simpa [Iso.homCongr] using
      (Iso.homCongr (asIso (levelWeak.Q.map (η X))).symm (Iso.refl (levelWeak.Q.obj Z))).bijective
  have hid : stable (𝟙 (U.obj A)) := by
    intro Z _
    simp
    exact Function.bijective_id
  exact stableSquare ((Category.comp_id f).trans (factor f).symm) hi hid

variable {Y : SimSpec.{u}}

def map (g : X ⟶ Y) : replacement X ⟶ replacement Y :=
  (show Hom _ _ from
    { app := fun n => TopCat.toSSet.map (TopCat.ofHom (levelMap g n).hom)
      pt := by
        intro n q
        apply (TopCat.toSSetObjEquiv (TopCat.of (V Y n)) q).injective
        ext t
        exact (levelMap g n).point_eq
      nat := by
        intro q m n i x
        apply (TopCat.toSSetObjEquiv (TopCat.of (V Y n)) q).injective
        ext t
        exact actNatural X g i t (ev (A := V X m) x t) })

def functor : SimSpec.{u} ⥤ SimSpec.{u} where
  obj := replacement
  map := map
  map_id X := by
    apply Hom.ext
    funext n
    change TopCat.toSSet.map ((realizationAt n).map (𝟙 X)) = 𝟙 _
    rw [(realizationAt n).map_id, TopCat.toSSet.map_id]
  map_comp f g := by
    apply Hom.ext
    funext n
    change TopCat.toSSet.map ((realizationAt n).map (f ≫ g)) =
      TopCat.toSSet.map ((realizationAt n).map f) ≫ TopCat.toSSet.map ((realizationAt n).map g)
    rw [Functor.map_comp, Functor.map_comp]

def inclusion : 𝟭 SimSpec.{u} ⟶ functor where
  app := η
  naturality X Y g := by
    apply Hom.ext
    funext n
    exact sSetTopAdj.unit.naturality ((show Hom _ _ from g).app n)

lemma extendNatural (g : X ⟶ Y) (n : ℕ) (x : V X n) :
    extend (adj.unit.app Y) n (levelMap g n x) =
      (show Map _ _ from P.map g).level n (extend (adj.unit.app X) n x) := by
  have eq : R.map g ≫ R.map (adj.unit.app Y) ≫ counit (P.obj Y) =
      (R.map (adj.unit.app X) ≫ counit (P.obj X)) ≫ restriction.map (P.map g) := by
    have e : g ≫ adj.unit.app Y = adj.unit.app X ≫ U.map (P.map g) :=
      adj.unit.naturality g
    rw [← Category.assoc, ← R.map_comp, e, R.map_comp, Category.assoc,
      counit_natural, Category.assoc]
  exact congrArg (fun k : R.obj X ⟶ restriction.obj (P.obj Y) => k.hom.level n x) eq

def prolongationMap : functor ⟶ P ⋙ U where
  app X := comparison (adj.unit.app X)
  naturality X Y g := by
    apply Hom.ext
    funext n
    ext q x
    apply (TopCat.toSSetObjEquiv (TopCat.of ((P.obj Y).val.level n)) q).injective
    ext t
    exact extendNatural adj g n (ev (A := V X n) x t)

theorem unit_eq : adj.unit = inclusion ≫ prolongationMap adj := by
  apply NatTrans.ext
  funext X
  exact (factor (adj.unit.app X)).symm

end Realization

/-- The naturality square used for the stabilizing maps of free spectra. -/
theorem unitAcross (kan : ∀ A : Sp.{u}, ∀ n, SSet.KanComplex ((singular A).level n).obj)
    {X Y : SimSpec.{u}} (g : X ⟶ Y) (hg : stable g) (hp : W (P.map g)) :
    stable (adj.unit.app X) ↔ stable (adj.unit.app Y) :=
  PermutationRestriction.stableSquare (adj.unit.naturality g).symm hg
    ((PermutationRestriction.creates kan (P.map g)).mp hp)

namespace Derived
open Localization
universe v w z
variable {C : Type v} [Category.{w} C] {W : MorphismProperty C} {H : C ⥤ Type z}
    (hw : W.IsInvertedBy H) {E : C} (e : H.obj E)

def read {Y : C} (g : W.Q.obj E ⟶ W.Q.obj Y) : H.obj Y :=
  (Construction.lift H hw).map g e

lemma read_map {Y : C} (f : E ⟶ Y) :
    read hw e (W.Q.map f) = H.map f e := by
  have h := Functor.congr_hom (Construction.fac H hw) f
  change (Construction.lift H hw).map (W.Q.map f) = H.map f at h
  exact ConcreteCategory.congr_hom h e

lemma read_comp {Y Z : C} (g : W.Q.obj E ⟶ W.Q.obj Y) (f : Y ⟶ Z) :
    read hw e (g ≫ W.Q.map f) = H.map f (read hw e g) := by
  unfold read
  rw [Functor.map_comp]
  exact read_map hw _ f

variable {R : C ⥤ C} (η : 𝟭 C ⟶ R) (hη : ∀ Y, W (η.app Y))
    (surj : ∀ Y, ∀ y : H.obj Y, ∃ f : E ⟶ R.obj Y, H.map f e = H.map (η.app Y) y)
    (sep : ∀ Y, ∀ f g : E ⟶ R.obj Y, H.map f e = H.map g e → W.Q.map f = W.Q.map g)

include hw hη surj sep in
lemma represent {Y : C} (g : W.Q.obj E ⟶ W.Q.obj Y) :
    ∃ f : E ⟶ R.obj Y, W.Q.map f = g ≫ W.Q.map (η.app Y) := by
  let T : StructuredArrow (W.Q.obj E) W.Q → Prop := fun a =>
    ∃ f : E ⟶ R.obj a.right, W.Q.map f = a.hom ≫ W.Q.map (η.app a.right)
  apply induction_structuredArrow W.Q W T _ _ _ (StructuredArrow.mk g)
  · exact ⟨η.app E, (Category.id_comp _).symm⟩
  · intro A B f a ha
    obtain ⟨k,hk⟩ := ha
    refine ⟨k ≫ R.map f, ?_⟩
    change W.Q.map k = a ≫ W.Q.map (η.app A) at hk
    change W.Q.map _ = (a ≫ W.Q.map f) ≫ W.Q.map (η.app B)
    rw [Functor.map_comp, hk, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, ← η.naturality]
    rfl
  · intro A B f hf a ha
    obtain ⟨k,hk⟩ := ha
    change W.Q.map k = a ≫ W.Q.map (η.app B) at hk
    let b := a ≫ (isoOfHom W.Q W f hf).inv
    have hb : b ≫ W.Q.map f = a := by simp [b]
    obtain ⟨l,hl⟩ := surj A (read hw e b)
    refine ⟨l, ?_⟩
    change W.Q.map l = b ≫ W.Q.map (η.app A)
    have hi : IsIso (W.Q.map (R.map f)) := by
      have := W.Q_inverts _ (hη A)
      have := W.Q_inverts _ (hη B)
      have := W.Q_inverts _ hf
      rw [← isIso_comp_left_iff (W.Q.map (η.app A)), ← Functor.map_comp, ← η.naturality,
        Functor.map_comp]
      exact inferInstanceAs (IsIso (W.Q.map f ≫ W.Q.map (η.app B)))
    rw [← cancel_mono (W.Q.map (R.map f)), Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, ← η.naturality, W.Q.map_comp ((𝟭 C).map f), ← Category.assoc]
    change W.Q.map _ = (b ≫ W.Q.map f) ≫ W.Q.map (η.app B)
    rw [hb, ← hk]
    apply sep B
    have he := congrArg (read hw e) hk
    rw [read_map, read_comp, ← hb, read_comp] at he
    rw [he, H.map_comp, ConcreteCategory.comp_apply, hl]
    have hn := congrArg H.map (η.naturality f)
    rw [H.map_comp, H.map_comp] at hn
    exact ConcreteCategory.congr_hom hn.symm (read hw e b)

include hη surj sep in
theorem bijective (Y : C) :
    Function.Bijective (read hw e (Y := Y)) := by
  have := W.Q_inverts _ (hη Y)
  constructor
  · intro a b hab
    obtain ⟨f,hf⟩ := represent hw e η hη surj sep a
    obtain ⟨g,hg⟩ := represent hw e η hη surj sep b
    rw [← cancel_mono (W.Q.map (η.app Y)), ← hf, ← hg]
    apply sep Y
    rw [← read_map hw e f, ← read_map hw e g, hf, hg, read_comp, read_comp, hab]
  · intro y
    obtain ⟨f,hf⟩ := surj Y y
    refine ⟨W.Q.map f ≫ inv (W.Q.map (η.app Y)), ?_⟩
    apply ((isIso_iff_bijective _).mp (hw _ (hη Y))).1
    rw [← read_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id, read_map, hf]

end Derived
namespace Realization
open PermutationRestriction PermutationRestriction.Realize PermutationRestriction.ParameterAction
open JointTopology.Homotopy
open scoped unitInterval
variable (X : SimSpec.{u})

abbrev pathLevel (n : ℕ) : BasedSpace.{u} :=
  ⟨TopCat.of C(I, V X n), ContinuousMap.const _ (V X n).point⟩

def pathAct {q : Deg} {m n : ℕ} (i : PermutationSpec.Arrow q m n)
    (x : (sing (pathLevel X m)).obj q) : (sing (pathLevel X n)).obj q :=
  pack (A := pathLevel X n)
    (ContinuousMap.curry (⟨fun z : D q × I =>
      act X i z.1 (ev (A := pathLevel X m) x z.1 z.2),
      (actCont X i).comp (continuous_fst.prodMk (by
        have h : Continuous (fun t => (ev (A := pathLevel X m) x t : C(I,V X m))) :=
          (ev (A := pathLevel X m) x).continuous
        exact (h.comp continuous_fst).eval continuous_snd))⟩ : C(D q × I, V X n)))

def paths : SimSpec.{u} where
  level n := singularLevel (pathLevel X n)
  act := pathAct X
  nat := by
    intro p q m n f i x
    apply (TopCat.toSSetObjEquiv (TopCat.of (pathLevel X n)) q).injective
    ext t s
    exact (actPull X i f t (ev (A := pathLevel X m) x (t.map f.unop) s)).symm
  zero := by
    intro q m n x
    apply (TopCat.toSSetObjEquiv (TopCat.of (pathLevel X n)) q).injective
    ext t s
    exact actZero X t (ev (A := pathLevel X m) x t s)
  base := by
    intro q m n i
    apply (TopCat.toSSetObjEquiv (TopCat.of (pathLevel X n)) q).injective
    ext t s
    exact actBase X i t
  ident := by
    intro q n x
    apply (TopCat.toSSetObjEquiv (TopCat.of (pathLevel X n)) q).injective
    ext t s
    exact actIdent X t (ev (A := pathLevel X n) x t s)
  comp := by
    intro q a b c i j k h x
    apply (TopCat.toSSetObjEquiv (TopCat.of (pathLevel X c)) q).injective
    ext t s
    exact actComp X i j k h t (ev (A := pathLevel X a) x t s)

def atTime (n : ℕ) (t : I) : (pathLevel X n).space ⟶ (V X n).space :=
  TopCat.ofHom (⟨fun f : C(I,V X n) => f t, continuous_eval_const t⟩ : C(C(I,V X n),V X n))

def stationary (n : ℕ) : (V X n).space ⟶ (pathLevel X n).space :=
  TopCat.ofHom (⟨fun x => ContinuousMap.const I x, ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst⟩ : C(V X n,C(I,V X n)))

def endpoint (t : I) : paths X ⟶ replacement X :=
  (show Hom _ _ from
    { app := fun n => TopCat.toSSet.map (atTime X n t)
      pt := by intros; rfl
      nat := by intros; rfl })

def constPaths : replacement X ⟶ paths X :=
  (show Hom _ _ from
    { app := fun n => TopCat.toSSet.map (stationary X n)
      pt := by intros; rfl
      nat := by intros; rfl })

theorem constWeak : levelWeak (constPaths X) := by
  intro n
  apply (singularWeak (stationary X n)).mpr
  apply HWeakLaws.ofHomotopyInverse
  refine ⟨(atTime X n 0).hom, .refl _, ⟨?_⟩⟩
  refine { toFun := fun z => (⟨fun t => z.2 (z.1 * t), by fun_prop⟩ : C(I,V X n))
           continuous_toFun := ?_
           map_zero_left := ?_
           map_one_left := ?_ }
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_snd.comp continuous_fst).eval
      ((continuous_fst.comp continuous_fst).mul continuous_snd)
  · intro z
    ext t
    exact congrArg z (zero_mul t)
  · intro z
    ext t
    exact congrArg z (one_mul t)

theorem endpoints (s t : I) :
    levelWeak.Q.map (endpoint X s) = levelWeak.Q.map (endpoint X t) := by
  have := levelWeak.Q_inverts _ (constWeak X)
  rw [← cancel_epi (levelWeak.Q.map (constPaths X)), ← Functor.map_comp, ← Functor.map_comp]
  rfl
end Realization

namespace Free
open PermutationRestriction Realization
variable {m : ℕ} {G : SSet.{u} ⥤ SimSpec.{u}} (a : G ⊣ evaluate m) (K : SSet.{u})

abbrev test (m : ℕ) (K : SSet.{u}) :=
  realizationAt.{u} m ⋙ classes (SSet.toTop.obj K)

theorem inverts (m : ℕ) (K : SSet.{u}) : levelWeak.IsInvertedBy (test m K) := by
  intro X Y g hg
  let _ : P202.Cellular.CWStructure ((realizationAt m).obj X) :=
    KTheoryFoundations.Topology.realizationCWStructure (X.level m).obj
  let _ : P202.Cellular.CWStructure ((realizationAt m).obj Y) :=
    KTheoryFoundations.Topology.realizationCWStructure (Y.level m).obj
  exact inverseClasses ((realizationAt m).map g) (JointTopology.Homotopy.C2_3.whitehead _ (hg m)) _

def generator : (test m K).obj (G.obj K) :=
  Quotient.mk _ (SSet.toTop.map (a.unit.app K)).hom

def transpose (X : SimSpec.{u}) :
    (G.obj K ⟶ replacement X) ≃ (SSet.toTop.obj K ⟶ (V X m).space) :=
  (a.homEquiv K (replacement X)).trans (sSetTopAdj.homEquiv K (V X m).space).symm

def project (X : SimSpec.{u}) :
    (test m K).obj (replacement X) ⟶ (test m K).obj X :=
  (classes (SSet.toTop.obj K)).map (sSetTopAdj.counit.app (V X m).space)

lemma project_map (X : SimSpec.{u}) (f : G.obj K ⟶ replacement X) :
    project (m := m) K X ((test m K).map f (generator a K)) =
      Quotient.mk _ (transpose a K X f).hom := by
  change _ = Quotient.mk _ ((sSetTopAdj.homEquiv K (V X m).space).symm
    (a.homEquiv K (replacement X) f)).hom
  erw [sSetTopAdj.homEquiv_counit, a.homEquiv_unit, SSet.toTop.map_comp]
  rfl

lemma project_unit (X : SimSpec.{u}) (y : (test m K).obj X) :
    project (m := m) K X ((test m K).map (η X) y) = y := by
  let B := (X.level m).obj
  have h := congrArg (classes (SSet.toTop.obj K)).map
    (sSetTopAdj.left_triangle_components B)
  rw [Functor.map_comp, (classes _).map_id] at h
  exact ConcreteCategory.congr_hom h y

include a in
theorem realize (X : SimSpec.{u}) (y : (test m K).obj X) :
    ∃ f : G.obj K ⟶ replacement X,
      (test m K).map f (generator a K) = (test m K).map (η X) y := by
  have bi := (isIso_iff_bijective _).mp (inverts m K _ (ηWeak X))
  obtain ⟨g,rfl⟩ := Quotient.exists_rep y
  let f := (transpose a K X).symm (TopCat.ofHom g)
  refine ⟨f, ?_⟩
  obtain ⟨z,hz⟩ := bi.2 ((test m K).map f (generator a K))
  have hz' := congrArg (project (m := m) K X) hz
  rw [project_unit, project_map, show transpose a K X f = TopCat.ofHom g from
    Equiv.apply_symm_apply _ _] at hz'
  rw [← hz, hz']
  rfl


open scoped unitInterval
theorem separate (X : SimSpec.{u}) (f g : G.obj K ⟶ replacement X)
    (h : (test m K).map f (generator a K) = (test m K).map g (generator a K)) :
    levelWeak.Q.map f = levelWeak.Q.map g := by
  have he := congrArg (project (m := m) K X) h
  rw [project_map, project_map] at he
  have hh : (transpose a K X f).hom.Homotopic (transpose a K X g).hom := Quotient.exact he
  obtain ⟨H⟩ := hh
  let l : SSet.toTop.obj K ⟶ (pathLevel X m).space :=
    TopCat.ofHom (ContinuousMap.curry
      (⟨fun z => H (z.2,z.1), H.continuous.comp continuous_swap⟩ :
        C(SSet.toTop.obj K × I,V X m)))
  let k : G.obj K ⟶ paths X :=
    (a.homEquiv K (paths X)).symm (sSetTopAdj.homEquiv K _ l)
  have ht (t : I) : transpose a K X (k ≫ endpoint X t) = l ≫ atTime X m t := by
    change (sSetTopAdj.homEquiv K _).symm (a.homEquiv K _ (k ≫ endpoint X t)) = _
    rw [a.homEquiv_naturality_right]
    unfold k
    erw [Equiv.apply_symm_apply]
    exact (sSetTopAdj.homEquiv K _).symm_apply_eq.mpr
      (sSetTopAdj.homEquiv_naturality_right l (atTime X m t)).symm
  have left : k ≫ endpoint X 0 = f := by
    apply (transpose a K X).injective
    rw [ht]
    ext x
    exact H.apply_zero x
  have right : k ≫ endpoint X 1 = g := by
    apply (transpose a K X).injective
    rw [ht]
    ext x
    exact H.apply_one x
  rw [← left, ← right, Functor.map_comp, Functor.map_comp, endpoints X 0 1]

/-- Evaluation on the free generator computes the derived level maps. -/
def derivedEquiv (X : SimSpec.{u}) :
    (levelWeak.Q.obj (G.obj K) ⟶ levelWeak.Q.obj X) ≃ (test m K).obj X :=
  Equiv.ofBijective (Derived.read (inverts m K) (generator a K))
    (Derived.bijective _ _ inclusion ηWeak (realize a K) (separate a K) X)

end Free
namespace Pointed
open PermutationRestriction PermutationRestriction.Realize Realization
open KTheoryFoundations.Topology Opposite
open scoped Simplicial unitInterval
open private vertex_cell from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Cellular

def post {T A B : BasedSpace.{u}} (f : BasedMap A B) :
    basedHomotopyClasses T A → basedHomotopyClasses T B :=
  Quotient.map (fun g => f.comp g)
    (fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h f.hom)

lemma retractPost {T A B : BasedSpace.{u}} {f : BasedMap A B} {g : BasedMap B A}
    (h : (g.hom.comp f.hom).HomotopicRel (ContinuousMap.id A) {A.point})
    (x : basedHomotopyClasses T A) : post g (post f x) = x := by
  obtain ⟨k,rfl⟩ := Quotient.exists_rep x
  obtain ⟨H⟩ := h
  apply Quotient.sound
  exact ⟨{ toHomotopy := H.toHomotopy.compContinuousMap k.hom
           prop' := by
             intro t z hz
             obtain rfl : z = T.point := hz
             exact H.eq_fst t (x := k.hom T.point) k.point_eq }⟩

variable (m : ℕ) (B : Based.{u})
def test : SimSpec.{u} ⥤ Type u where
  obj X := basedHomotopyClasses (space B) (V X m)
  map g := TypeCat.ofHom (post (levelMap g m))
  map_id X := by
    ext x
    obtain ⟨k,rfl⟩ := Quotient.exists_rep x
    apply Quotient.sound
    change ((SSet.toTop.map (𝟙 _)).hom.comp k.hom).HomotopicRel k.hom _
    rw [SSet.toTop.map_id]
    exact .refl _
  map_comp f g := by
    ext x
    obtain ⟨k,rfl⟩ := Quotient.exists_rep x
    change Quotient.mk _ ((levelMap (f ≫ g) m).comp k) =
      Quotient.mk _ ((levelMap g m).comp ((levelMap f m).comp k))
    congr 1
    apply BasedMap.ext
    intro t
    exact ConcreteCategory.congr_hom ((realizationAt m).map_comp f g) (k t)

def cells (A : Based.{u}) : Spaces.basedCells (space A) :=
  ⟨realizationCWStructure A.obj, vertex_cell A.obj (A.pt (op ⦋0⦌))⟩

theorem inverts : levelWeak.IsInvertedBy (test m B) := by
  intro X Y f hf
  obtain ⟨g,l,r⟩ := Cellular.basedWhitehead _ _ (cells _) (cells _) (levelMap f m) (hf m)
  refine ⟨⟨TypeCat.ofHom (post (T := space B) g), ?_, ?_⟩⟩
  · ext x
    exact retractPost l x
  · ext x
    exact retractPost r x

/-- Free spectrum on a pointed simplicial set, specified by evaluation. -/
structure Free where
  obj : SimSpec.{u}
  gen : B.obj ⟶ (obj.level m).obj
  pt : ∀ q, gen.app q (B.pt q) = (obj.level m).pt q
  unique : ∀ {X : SimSpec.{u}} (f g : obj ⟶ X),
    gen ≫ (evaluate m).map f = gen ≫ (evaluate m).map g → f = g
  exists_map : ∀ (X : SimSpec.{u}) (f : B.obj ⟶ (X.level m).obj),
    (∀ q, f.app q (B.pt q) = (X.level m).pt q) →
    ∃ g : obj ⟶ X, gen ≫ (evaluate m).map g = f

def collapse : B.obj ⟶ B.obj where
  app q := TypeCat.ofHom fun _ => B.pt q
  naturality := by
    intro p q f
    ext x
    exact (B.nat f).symm

variable {m B}
theorem nonemptyFree [HasColimitsOfSize.{u,u} SimSpec.{u}]
    {G : SSet.{u} ⥤ SimSpec.{u}} (a : G ⊣ evaluate m) (B : Based.{u}) :
    Nonempty (Free m B) := by
  let A := G.obj B.obj
  let l := G.map (collapse B)
  let r := constant A A
  let E := coequalizer l r
  let π := coequalizer.π l r
  have hr {X : SimSpec.{u}} (k : A ⟶ X) (q : Deg) (x : B.obj.obj q) :
      (a.homEquiv B.obj X (r ≫ k)).app q x = (X.level m).pt q := by
    rw [a.homEquiv_unit]
    exact (show Hom _ _ from k).pt m q
  refine ⟨⟨E, a.homEquiv B.obj E π, ?_, ?_, ?_⟩⟩
  · intro q
    have h := hr π q (B.pt q)
    rw [← show l ≫ π = r ≫ π from coequalizer.condition l r] at h
    unfold l at h
    rw [a.homEquiv_naturality_left] at h
    exact h
  · intro X f g h
    apply (cancel_epi π).mp
    apply (a.homEquiv B.obj X).injective
    rw [a.homEquiv_naturality_right, a.homEquiv_naturality_right]
    exact h
  · intro X f hf
    let k := (a.homEquiv B.obj X).symm f
    have e : l ≫ k = r ≫ k := by
      apply (a.homEquiv B.obj X).injective
      unfold l
      rw [a.homEquiv_naturality_left, show a.homEquiv B.obj X k = f from
        Equiv.apply_symm_apply _ _]
      ext q x
      exact (hf q).trans (hr k q x).symm
    refine ⟨coequalizer.desc k e, ?_⟩
    erw [← a.homEquiv_naturality_right]
    unfold π
    rw [coequalizer.π_desc]
    exact Equiv.apply_symm_apply _ _


variable (D : Free m B)

def genMap : BasedMap (space B) (Realization.V D.obj m) where
  hom := (SSet.toTop.map D.gen).hom
  point_eq := by
    change realization.map _ (vertex _) = vertex _
    rw [vertexNaturality, D.pt]

def generator : (test m B).obj D.obj := Quotient.mk _ (genMap D)

def transpose (X : SimSpec.{u}) (f : D.obj ⟶ replacement X) :
    BasedMap (space B) (Realization.V X m) :=
  (counitLevel (Realization.V X m)).comp ((levelMap f m).comp (genMap D))

lemma transpose_eq (X : SimSpec.{u}) (f : D.obj ⟶ replacement X) :
    TopCat.ofHom (transpose D X f).hom =
      (sSetTopAdj.homEquiv B.obj (Realization.V X m).space).symm
        (D.gen ≫ (evaluate m).map f) := by
  erw [sSetTopAdj.homEquiv_counit, SSet.toTop.map_comp]
  rfl

theorem liftBased (X : SimSpec.{u}) (A : BasedSpace.{u}) (h : X.level m = singularLevel A)
    (g : BasedMap (space B) A) :
    ∃ f : D.obj ⟶ X, HEq (D.gen ≫ (evaluate m).map f)
      (sSetTopAdj.homEquiv B.obj A.space (TopCat.ofHom g.hom)) := by
  suffices ∀ (Y : Based.{u}), Y = singularLevel A →
      ∃ k : B.obj ⟶ Y.obj, (∀ q, k.app q (B.pt q) = Y.pt q) ∧
        HEq k (sSetTopAdj.homEquiv B.obj A.space (TopCat.ofHom g.hom)) by
    obtain ⟨k,hk,he⟩ := this _ h
    obtain ⟨f,hf⟩ := D.exists_map X k hk
    exact ⟨f, (heq_of_eq hf).trans he⟩
  rintro _ rfl
  refine ⟨_, ?_, HEq.rfl⟩
  intro q
  rw [sSetTopAdj.homEquiv_unit]
  apply (TopCat.toSSetObjEquiv A.space q).injective
  ext t
  change g.hom ((show SimplexCategory.toTop.{u}.obj q.unop ⟶ SSet.toTop.obj B.obj from
    ((sSetTopAdj.unit.app B.obj).app q (B.pt q)).down) ⟨t⟩) = A.point
  rw [sSetTopAdj_unit_app_app_down]
  exact (congrArg g.hom (chart_pt B q t)).trans g.point_eq

lemma project_map (X : SimSpec.{u}) (f : D.obj ⟶ replacement X) :
    post (counitLevel (Realization.V X m)) ((test m B).map f (generator D)) =
      Quotient.mk _ (transpose D X f) := rfl

lemma project_unit (X : SimSpec.{u}) (y : (test m B).obj X) :
    post (counitLevel (Realization.V X m)) ((test m B).map (η X) y) = y := by
  obtain ⟨k,rfl⟩ := Quotient.exists_rep y
  change Quotient.mk _ ((counitLevel (Realization.V X m)).comp ((levelMap (η X) m).comp k)) =
    Quotient.mk _ k
  congr 1
  apply BasedMap.ext
  intro x
  exact ConcreteCategory.congr_hom (sSetTopAdj.left_triangle_components (X.level m).obj) (k x)

theorem realize (X : SimSpec.{u}) (y : (test m B).obj X) :
    ∃ f : D.obj ⟶ replacement X,
      (test m B).map f (generator D) = (test m B).map (η X) y := by
  have bi := (isIso_iff_bijective _).mp (inverts m B _ (ηWeak X))
  obtain ⟨g,rfl⟩ := Quotient.exists_rep y
  obtain ⟨f,hf⟩ := liftBased D (replacement X) (Realization.V X m) rfl g
  have eq : transpose D X f = g := by
    have hh := transpose_eq D X f
    erw [eq_of_heq hf, Equiv.symm_apply_apply] at hh
    apply BasedMap.ext
    exact fun t => ConcreteCategory.congr_hom hh t
  refine ⟨f, ?_⟩
  obtain ⟨z,hz⟩ := bi.2 ((test m B).map f (generator D))
  have hz' := congrArg (post (T := space B) (counitLevel (Realization.V X m))) hz
  rw [project_unit, project_map, eq] at hz'
  rw [← hz, hz']

theorem separate (X : SimSpec.{u}) (f g : D.obj ⟶ replacement X)
    (h : (test m B).map f (generator D) = (test m B).map g (generator D)) :
    levelWeak.Q.map f = levelWeak.Q.map g := by
  have he := congrArg (post (T := space B) (counitLevel (Realization.V X m))) h
  rw [project_map, project_map] at he
  have hh : (transpose D X f).hom.HomotopicRel (transpose D X g).hom {(space B).point} :=
    Quotient.exact he
  obtain ⟨H⟩ := hh
  let l : BasedMap (space B) (pathLevel X m) :=
    { hom := ContinuousMap.curry (⟨fun z => H (z.2,z.1), H.continuous.comp continuous_swap⟩ :
        C(space B × I,Realization.V X m))
      point_eq := by
        ext t
        exact (H.eq_fst t (x := (space B).point) rfl).trans (transpose D X f).point_eq }
  obtain ⟨k,hk⟩ := liftBased D (Realization.paths X) (pathLevel X m) rfl l
  have ht (t : I) : TopCat.ofHom (transpose D X (k ≫ endpoint X t)).hom =
      TopCat.ofHom l.hom ≫ atTime X m t := by
    rw [transpose_eq]
    erw [(evaluate m).map_comp, ← Category.assoc, eq_of_heq hk]
    exact (sSetTopAdj.homEquiv B.obj _).symm_apply_eq.mpr
      (sSetTopAdj.homEquiv_naturality_right (TopCat.ofHom l.hom) (atTime X m t)).symm
  have eq (a b : D.obj ⟶ replacement X)
      (he : TopCat.ofHom (transpose D X a).hom = TopCat.ofHom (transpose D X b).hom) : a = b := by
    rw [transpose_eq, transpose_eq] at he
    exact D.unique _ _ ((sSetTopAdj.homEquiv B.obj _).symm.injective he)
  have left : k ≫ endpoint X 0 = f := by
    apply eq
    rw [ht]
    ext x
    exact H.apply_zero x
  have right : k ≫ endpoint X 1 = g := by
    apply eq
    rw [ht]
    ext x
    exact H.apply_one x
  rw [← left, ← right, Functor.map_comp, Functor.map_comp, endpoints X 0 1]

def derivedEquiv (X : SimSpec.{u}) :
    (levelWeak.Q.obj D.obj ⟶ levelWeak.Q.obj X) ≃ (test m B).obj X :=
  Equiv.ofBijective (Derived.read (inverts m B) (generator D))
    (Derived.bijective _ _ inclusion ηWeak (realize D) (separate D) X)


open JointTopology.Homotopy JointGeometry.CWReplacement.Specs
open private unadjoint adjoint_homotopic unadjoint_homotopic unadjoint_adjoint from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

theorem postWeak {A T : BasedSpace.{u}} (p : BasedMap A T) (h : HPi.Spec.weakEquivalence p.hom)
    (B : Based.{u}) : Function.Bijective (post (T := space B) p) := by
  let : P202.Cellular.CWStructure (space B) := (cells B).val
  obtain ⟨S,hS⟩ := C2_3.vertexPair (space B).point (Cellular.point_mem_zero _ (cells B))
  constructor
  · intro x y he
    obtain ⟨a,rfl⟩ := Quotient.exists_rep x
    obtain ⟨b,rfl⟩ := Quotient.exists_rep y
    have H : (p.hom.comp a.hom).HomotopicRel (p.hom.comp b.hom) {(space B).point} :=
      Quotient.exact he
    apply Quotient.sound
    change a.hom.HomotopicRel b.hom {(space B).point}
    rw [← hS] at H ⊢
    apply HWeakLift.reflectRel p.hom h S _ H
    rw [hS]
    rintro _ rfl
    exact a.point_eq.trans b.point_eq.symm
  · intro y
    obtain ⟨a,rfl⟩ := Quotient.exists_rep y
    have hs (z : S) : z.val = (space B).point := hS.le z.property
    obtain ⟨g,hg,H⟩ := HWeakLift.lift p.hom h (space B) S a.hom (ContinuousMap.const S A.point)
      (fun z => p.point_eq.trans (a.point_eq.symm.trans (congrArg a.hom (hs z).symm)))
    rw [hS] at H
    exact ⟨Quotient.mk _ ⟨g,hg ⟨_,hS.ge (Set.mem_singleton _)⟩⟩,Quotient.sound H.symm⟩

def suspensionEquiv (A T : BasedSpace.{u}) :
    basedHomotopyClasses (suspension A) T ≃ basedHomotopyClasses A (loops T) where
  toFun := Quotient.map adjoint (fun _ _ h => adjoint_homotopic h)
  invFun := Quotient.map unadjoint (fun _ _ h => unadjoint_homotopic h)
  left_inv x := by
    obtain ⟨a,rfl⟩ := Quotient.exists_rep x
    exact congrArg (Quotient.mk _) (unadjoint_adjoint a)
  right_inv x := by
    obtain ⟨a,rfl⟩ := Quotient.exists_rep x
    apply congrArg (Quotient.mk _)
    apply BasedMap.ext
    intro y
    exact loop_ext fun _ => rfl

def pre {A T C : BasedSpace.{u}} (i : BasedMap A T) :
    basedHomotopyClasses T C → basedHomotopyClasses A C :=
  Quotient.map (fun f => f.comp i) (by
    rintro f g ⟨H⟩
    exact ⟨{ toHomotopy := H.toHomotopy.compContinuousMap i.hom
             prop' := by
               rintro t x hx
               obtain rfl : x = A.point := hx
               exact H.eq_fst t (x := i.hom A.point) i.point_eq }⟩)

def preEquiv {A T : BasedSpace.{u}} (e : A ≃ₜ T) (h : e A.point = T.point)
    (C : BasedSpace.{u}) : basedHomotopyClasses T C ≃ basedHomotopyClasses A C where
  toFun := pre (A := A) (T := T) ⟨⟨e,e.continuous⟩,h⟩
  invFun := pre (A := T) (T := A) ⟨⟨e.symm,e.symm.continuous⟩, e.symm_apply_eq.mpr h.symm⟩
  left_inv x := by
    obtain ⟨a,rfl⟩ := Quotient.exists_rep x
    apply congrArg (Quotient.mk _)
    apply BasedMap.ext
    exact fun z => congrArg a (e.apply_symm_apply z)
  right_inv x := by
    obtain ⟨a,rfl⟩ := Quotient.exists_rep x
    apply congrArg (Quotient.mk _)
    apply BasedMap.ext
    exact fun z => congrArg a (e.symm_apply_apply z)


variable {n : ℕ} {C : Based.{u}} (E : Free n C)

/-- Test a map between pointed free spectra by a natural operation on
the representing homotopy classes. -/
theorem stableOfOperation (f : E.obj ⟶ D.obj) (op : test m B ⟶ test n C)
    (gen : op.app D.obj (generator D) = (test n C).map f (generator E))
    (bi : ∀ X, omega X → Function.Bijective (op.app X)) : stable f := by
  intro X hx
  have eq (a : levelWeak.Q.obj D.obj ⟶ levelWeak.Q.obj X) :
      derivedEquiv E X (levelWeak.Q.map f ≫ a) = op.app X (derivedEquiv D X a) := by
    obtain ⟨k,hk⟩ := Derived.represent (inverts m B) (generator D) inclusion ηWeak
      (realize D) (separate D) a
    change levelWeak.Q.map k = a ≫ levelWeak.Q.map (η X) at hk
    apply ((isIso_iff_bijective _).mp (inverts n C _ (ηWeak X))).1
    change (test n C).map (η X) (Derived.read (inverts n C) (generator E)
      (levelWeak.Q.map f ≫ a)) =
      (test n C).map (η X) (op.app X (Derived.read (inverts m B) (generator D) a))
    have nat {A T : SimSpec.{u}} (g : A ⟶ T) (z : (test m B).obj A) :
        (test n C).map g (op.app A z) = op.app T ((test m B).map g z) :=
      ConcreteCategory.congr_hom (op.naturality g).symm z
    erw [nat, ← Derived.read_comp, ← Derived.read_comp, Category.assoc, ← hk,
      ← Functor.map_comp, Derived.read_map, Derived.read_map, Functor.map_comp,
      ConcreteCategory.comp_apply, ← gen, nat]
  exact (Function.Bijective.of_comp_iff' (derivedEquiv E X).bijective _).mp (by
    change Function.Bijective (fun a => derivedEquiv E X (levelWeak.Q.map f ≫ a))
    simp_rw [eq]
    exact (bi X hx).comp (derivedEquiv D X).bijective)

variable (e : space C ≃ₜ suspension (space B)) (he : e (space C).point = (suspension (space B)).point)
include he in
def shiftTest (m : ℕ) : test m B ⟶ test (m+1) C where
  app X := TypeCat.ofHom ((preEquiv (A := space C) (T := suspension (space B)) e he
    (Realization.V X (m+1))) ∘ (suspensionEquiv _ _).symm ∘
    post (adjoint (structureMap X m)))
  naturality X Y g := by
    ext y
    obtain ⟨k,rfl⟩ := Quotient.exists_rep y
    apply congrArg (Quotient.mk _)
    apply BasedMap.ext
    intro z
    change unadjoint ((adjoint (structureMap Y m)).comp ((levelMap g m).comp k)) (e z) =
      levelMap g (m+1) (unadjoint ((adjoint (structureMap X m)).comp k) (e z))
    generalize hz : e z = u
    induction u using Quot.ind with
    | mk p => exact ((R.map g).hom.commute m p.1 (k p.2)).symm

theorem shiftTestBijective (m : ℕ) (X : SimSpec.{u}) (hx : omega X) :
    Function.Bijective ((shiftTest e he m).app X) := by
  have hw := omegaRealization LoopProof.loopComparison X hx m
  exact (preEquiv (A := space C) (T := suspension (space B)) e he
    (Realization.V X (m+1))).bijective.comp ((suspensionEquiv _ _).symm.bijective.comp
      (postWeak (adjoint (structureMap X m)) hw B))

include he in
/-- Stabilization at the level of free spectra. The generator equation
uses the realized suspension coordinate in the same order as Realize.R. -/
theorem stableShift (T : Free (m+1) C) (f : T.obj ⟶ D.obj)
    (h : ∀ t x, levelMap f (m+1) (genMap T (e.symm (suspMk (space B) t x))) =
      structureMap D.obj m (suspMk _ t (genMap D x))) :
    stable f := by
  apply stableOfOperation D T f (shiftTest e he m) _ (shiftTestBijective e he m)
  apply congrArg (Quotient.mk _)
  apply BasedMap.ext
  intro z
  obtain ⟨w,rfl⟩ := e.symm.surjective z
  induction w using Quot.ind with
  | mk p =>
    change unadjoint ((adjoint (structureMap D.obj m)).comp (genMap D)) (e (e.symm (suspMk _ p.1 p.2))) = _
    rw [e.apply_symm_apply]
    exact (h p.1 p.2).symm


namespace Orth
open LevelModel
abbrev WL := LevelSpec.weak LevelSpec.orth.{u}

def pathConst (X : Sp.{u}) : X ⟶ orthPower X I :=
  (show Map _ _ from
    ⟨fun n => LevelModel.liftBased (X.property.convenient n) (fun _ : I => BasedMap.id _)
      continuous_fst, fun _ _ => rfl⟩)

lemma pathConstWeak (X : Sp.{u}) : WL (pathConst X) := by
  intro k
  let A := X.val.level k
  let _ := (powerCG (K := I) (X.property.convenient k)).1
  let _ := compactLeft I (powerSpace I A)
  let H : C(I × powerSpace I A, powerSpace I A) :=
    curryK (fun z t => value z.2 (z.1 * t))
      ((valueContinuous.comp (continuous_snd.comp continuous_fst)).eval
        ((continuous_fst.comp continuous_fst).mul continuous_snd))
  apply HWeakLaws.ofHomotopyInverse
  refine ⟨(evalBased (A := A) (0 : I)).hom, .refl _, ⟨?_⟩⟩
  refine { toContinuousMap := H
           map_zero_left := ?_
           map_one_left := ?_ }
  · intro z
    exact ContinuousMap.ext fun t => congrArg (value z) (zero_mul t)
  · intro z
    exact ContinuousMap.ext fun t => congrArg (value z) (one_mul t)

lemma endpoints (X : Sp.{u}) (t s : I) :
    WL.Q.map ((orthPowers X I).ev t) = WL.Q.map ((orthPowers X I).ev s) := by
  have := WL.Q_inverts _ (pathConstWeak X)
  erw [← cancel_epi (WL.Q.map (pathConst X)), ← Functor.map_comp, ← Functor.map_comp]
  rfl

variable {X Y : Sp.{u}}
def eval (f : D.obj ⟶ U.obj X) : BasedMap (space B) (X.val.level m) :=
  (counitLevel (X.val.level m)).comp ((levelMap f m).comp (genMap D))

lemma eval_eq (f : D.obj ⟶ U.obj X) :
    TopCat.ofHom (eval D f).hom =
      (sSetTopAdj.homEquiv B.obj (X.val.level m).space).symm
        (D.gen ≫ (evaluate m).map f) := by
  erw [sSetTopAdj.homEquiv_counit, SSet.toTop.map_comp]
  rfl

theorem evalBijective (X : Sp.{u}) : Function.Bijective (eval D (X := X)) := by
  constructor
  · intro f g h
    have he := congrArg (fun k : BasedMap (space B) (X.val.level m) => TopCat.ofHom k.hom) h
    change TopCat.ofHom (eval D f).hom = TopCat.ofHom (eval D g).hom at he
    rw [eval_eq, eval_eq] at he
    exact D.unique _ _ ((sSetTopAdj.homEquiv B.obj _).symm.injective he)
  · intro g
    obtain ⟨f,hf⟩ := Pointed.liftBased D (U.obj X) (X.val.level m) rfl g
    refine ⟨f, ?_⟩
    have hh := eval_eq D f
    erw [eq_of_heq hf, Equiv.symm_apply_apply] at hh
    exact BasedMap.ext fun t => ConcreteCategory.congr_hom hh t

lemma evalNat (f : D.obj ⟶ U.obj X) (g : X ⟶ Y) :
    eval D (f ≫ U.map g) = ((show Map _ _ from g).level m).comp (eval D f) := by
  have h := sSetTopAdj.homEquiv_naturality_right_symm
    (show B.obj ⟶ sing (X.val.level m) from D.gen ≫ (evaluate m).map f)
    (TopCat.ofHom ((show Map _ _ from g).level m).hom)
  have he : TopCat.ofHom (eval D (f ≫ U.map g)).hom =
      TopCat.ofHom (eval D f).hom ≫ TopCat.ofHom ((show Map _ _ from g).level m).hom := by
    rw [eval_eq,eval_eq]
    erw [(evaluate m).map_comp, ← Category.assoc]
    exact h
  exact BasedMap.ext fun t => ConcreteCategory.congr_hom he t

def equiv (X : Sp.{u}) : (P.obj D.obj ⟶ X) ≃ BasedMap (space B) (X.val.level m) :=
  (adj.homEquiv D.obj X).trans (Equiv.ofBijective _ (evalBijective D X))

lemma equivNat (f : P.obj D.obj ⟶ X) (g : X ⟶ Y) :
    equiv adj D Y (f ≫ g) = ((show Map _ _ from g).level m).comp (equiv adj D X f) := by
  change eval D (adj.homEquiv _ _ _) = _
  rw [adj.homEquiv_naturality_right, evalNat]
  rfl

theorem equalOfHomotopy (f g : P.obj D.obj ⟶ X)
    (h : (equiv adj D X f).hom.HomotopicRel (equiv adj D X g).hom {(space B).point}) :
    WL.Q.map f = WL.Q.map g := by
  obtain ⟨H⟩ := h
  let _ : P202.Cellular.CWStructure (space B) := (cells B).val
  let _ : UCompactlyGeneratedSpace.{u} (space B) :=
    JointTopology.Homotopy.C1_6.cwGenerated (space B)
  let l : BasedMap (space B) ((orthPower X I).val.level m) :=
    { hom := curryK (A := X.val.level m) (fun z t => H (t,z)) (H.continuous.comp continuous_swap)
      point_eq := ContinuousMap.ext fun t =>
        (H.eq_fst t (x := (space B).point) rfl).trans (equiv adj D X f).point_eq }
  let k := (equiv adj D (orthPower X I)).symm l
  have ht : equiv adj D (orthPower X I) k = l := Equiv.apply_symm_apply _ _
  have left : k ≫ (orthPowers X I).ev 0 = f := by
    apply (equiv adj D X).injective
    erw [equivNat, ht]
    exact BasedMap.ext fun x => H.apply_zero x
  have right : k ≫ (orthPowers X I).ev 1 = g := by
    apply (equiv adj D X).injective
    erw [equivNat, ht]
    exact BasedMap.ext fun x => H.apply_one x
  erw [← left, ← right, WL.Q.map_comp k ((orthPowers X I).ev 0), WL.Q.map_comp k ((orthPowers X I).ev 1), endpoints X 0 1]
  rfl


abbrev tests (m : ℕ) (B : Based.{u}) := U ⋙ test m B

lemma testsInvert (m : ℕ) (B : Based.{u}) : WL.IsInvertedBy (tests m B) := by
  intro X Y g hg
  exact inverts m B (U.map g) ((createsLevel g).mp hg)

def seed : (tests m B).obj (P.obj D.obj) :=
  (test m B).map (adj.unit.app D.obj) (generator D)

lemma seedMap (f : P.obj D.obj ⟶ X) :
    (tests m B).map f (seed adj D) =
      (test m B).map (adj.homEquiv _ _ f) (generator D) := by
  rw [adj.homEquiv_unit, Functor.map_comp]
  rfl

lemma projectSeed (f : P.obj D.obj ⟶ X) :
    post (counitLevel (X.val.level m)) ((tests m B).map f (seed adj D)) =
      Quotient.mk _ (equiv adj D X f) := by
  rw [seedMap]
  rfl

theorem surjectiveSeed (X : Sp.{u}) (x : (tests m B).obj X) :
    ∃ f : P.obj D.obj ⟶ X, (tests m B).map f (seed adj D) = x := by
  have bi := postWeak (counitLevel (X.val.level m))
    (Cellular.singularCounit.1 (X.val.level m).space).2 B
  obtain ⟨g,hg⟩ := Quotient.exists_rep (post (T := space B) (counitLevel (X.val.level m)) x)
  refine ⟨(equiv adj D X).symm g, bi.1 ?_⟩
  rw [projectSeed, Equiv.apply_symm_apply]
  exact hg

theorem separateSeed (X : Sp.{u}) (f g : P.obj D.obj ⟶ X)
    (h : (tests m B).map f (seed adj D) = (tests m B).map g (seed adj D)) :
    WL.Q.map f = WL.Q.map g := by
  have he := congrArg (post (T := space B) (counitLevel (X.val.level m))) h
  rw [projectSeed,projectSeed] at he
  exact equalOfHomotopy adj D f g (Quotient.exact he)

lemma idWeak (X : Sp.{u}) : WL (𝟙 X) := by
  apply (createsLevel _).mpr
  rw [U.map_id]
  intro n
  exact Telescope.weakIso (Iso.refl _)

theorem derivedSurjective (X : Sp.{u}) (x : (tests m B).obj X) :
    ∃ f : P.obj D.obj ⟶ X,
      (tests m B).map f (seed adj D) = (tests m B).map (𝟙 X) x := by
  exact surjectiveSeed adj D X _

def readEquiv (X : Sp.{u}) :
    (WL.Q.obj (P.obj D.obj) ⟶ WL.Q.obj X) ≃ (test m B).obj (U.obj X) :=
  Equiv.ofBijective (Derived.read (testsInvert m B) (seed adj D))
    (Derived.bijective _ _ (𝟙 (𝟭 Sp.{u})) idWeak (derivedSurjective adj D)
      (separateSeed adj D) X)

include adj in
theorem represented (a : WL.Q.obj (P.obj D.obj) ⟶ WL.Q.obj X) :
    ∃ f : P.obj D.obj ⟶ X, WL.Q.map f = a := by
  obtain ⟨f,hf⟩ := Derived.represent (testsInvert m B) (seed adj D) (𝟙 (𝟭 Sp.{u}))
    idWeak (derivedSurjective adj D) (separateSeed adj D) a
  change WL.Q.map f = a ≫ WL.Q.map (𝟙 X) at hf
  rw [WL.Q.map_id,Category.comp_id] at hf
  exact ⟨f,hf⟩

def compare (X : Sp.{u}) :
    (WL.Q.obj (P.obj D.obj) ⟶ WL.Q.obj X) ≃
      (levelWeak.Q.obj D.obj ⟶ levelWeak.Q.obj (U.obj X)) :=
  (readEquiv adj D X).trans (derivedEquiv D (U.obj X)).symm

lemma compareMap (f : P.obj D.obj ⟶ X) :
    compare adj D X (WL.Q.map f) = levelWeak.Q.map (adj.homEquiv D.obj X f) := by
  apply (derivedEquiv D (U.obj X)).injective
  unfold compare
  rw [Equiv.trans_apply, Equiv.apply_symm_apply]
  change Derived.read (testsInvert m B) (seed adj D) (WL.Q.map f) =
    Derived.read (inverts m B) (generator D) (levelWeak.Q.map (adj.homEquiv D.obj X f))
  rw [Derived.read_map,Derived.read_map,seedMap]

include adj in
theorem stableMap (kan : ∀ A : Sp.{u}, ∀ n, SSet.KanComplex ((singular A).level n).obj)
    (f : E.obj ⟶ D.obj) (hf : stable f) : W (P.map f) := by
  apply (StableTests.orthogonal (P.map f)).mpr
  intro X hx
  have h := hf (U.obj X) (singularOmega kan X hx)
  apply (Function.Bijective.of_comp_iff' (compare adj E X).bijective _).mp
  have eq (a : WL.Q.obj (P.obj D.obj) ⟶ WL.Q.obj X) :
      compare adj E X (WL.Q.map (P.map f) ≫ a) = levelWeak.Q.map f ≫ compare adj D X a := by
    obtain ⟨g,rfl⟩ := represented adj D a
    rw [← WL.Q.map_comp, compareMap, compareMap, adj.homEquiv_naturality_left, Functor.map_comp]
  exact (show Function.Bijective (fun a => compare adj E X (WL.Q.map (P.map f) ≫ a)) by
    simp_rw [eq]
    exact h.comp (compare adj D X).bijective)

end Orth

namespace Suspension
open LoopProof (Iv low high cylinderChart)
open MonoidalCategory Convexity
open private realizedCylinder from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.KanHomotopyPullback
open private realizationChart realizationChart_map realizationChart_naturality from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

variable (B : Based.{u})

def endEdge (q : Deg) (i : Fin 2) : Edge q :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋1⦌ i)

def killed (q : Deg) (p : B.obj.obj q × Edge q) :=
  p.1 = B.pt q ∨ ∃ i, p.2 = endEdge q i

abbrev term (q : Deg) := Quot (collapseRel (killed B q))

def tag {q : Deg} (x : B.obj.obj q) (s : Edge q) : term B q :=
  Quot.mk _ (x,s)

def pt (q : Deg) := tag B (B.pt q) (endEdge q 0)

lemma kill {q : Deg} {x : B.obj.obj q} {s : Edge q} (h : killed B q (x,s)) :
    tag B x s = pt B q := Quot.sound ⟨h,.inl rfl⟩

def reindex {q r : Deg} (f : q ⟶ r) : term B q → term B r :=
  Quot.lift (fun p => tag B (B.obj.map f p.1) ((Δ[1] : SSet.{0}).map f p.2)) (by
    have hk (p : B.obj.obj q × Edge q) (h : killed B q p) :
        tag B (B.obj.map f p.1) ((Δ[1] : SSet.{0}).map f p.2) = pt B r := by
      apply kill
      rcases h with h|⟨i,h⟩
      · exact .inl ((congrArg (B.obj.map f) h).trans (B.nat f))
      · exact .inr ⟨i,(congrArg ((Δ[1] : SSet.{0}).map f) h).trans rfl⟩
    exact fun p p' h => (hk p h.1).trans (hk p' h.2).symm)

def obj : Based.{u} where
  obj := {
    obj := term B
    map := fun f => TypeCat.ofHom (reindex B f)
    map_id := by
      intro q
      ext x
      induction x using Quot.ind with
      | mk p =>
        change tag B (B.obj.map (𝟙 q) p.1) _ = _
        rw [B.obj.map_id, (Δ[1] : SSet.{0}).map_id]
        rfl
    map_comp := by
      intro p q r f g
      ext x
      induction x using Quot.ind with
      | mk z =>
        change tag B (B.obj.map (f ≫ g) z.1) _ = _
        rw [B.obj.map_comp]
        rfl }
  pt := pt B
  nat := by
    intro p q f
    exact kill B (.inl (B.nat f))

def projection : B.obj ⊗ Iv ⟶ (obj B).obj where
  app _ := TypeCat.ofHom fun z => tag B z.1 (low z.2)
  naturality _ _ _ := rfl


lemma timeEnd (q : Deg) (i : Fin 2) (t : PermutationSpec.D q) :
    time (endEdge q i) t = edgeHomeo (StdSimplex.single i) := by
  rw [time_eq]
  change edgeHomeo (t.map (fun _ => i)) = _
  rw [StdSimplex.map_const]

def label (q : Deg) (x : B.obj.obj q) (s : Edge q) :
    (sing (suspension (space B))).obj q :=
  pack (A := suspension (space B))
    ⟨fun t => suspMk (space B) (time s t) (realizationChart x t),
      (continuous_suspMk _).comp ((time s).continuous.prodMk (realizationChart x).continuous)⟩

lemma labelKill (q : Deg) (p : B.obj.obj q × Edge q) (h : killed B q p) :
    label B q p.1 p.2 = (singularLevel (suspension (space B))).pt q := by
  apply (TopCat.toSSetObjEquiv _ q).injective
  ext t : 1
  apply suspMk_eq_point
  rcases h with h|⟨i,h⟩
  · exact .inr (.inr (h ▸ chart_pt B q t))
  · rw [h, timeEnd]
    fin_cases i
    · exact .inl edge_zero
    · exact .inr (.inl edge_one)

def simplex : (obj B).obj ⟶ sing (suspension (space B)) where
  app q := TypeCat.ofHom (Quot.lift (fun p => label B q p.1 p.2)
    (fun p p' h => (labelKill B q p h.1).trans (labelKill B q p' h.2).symm))
  naturality := by
    intro p q f
    ext x
    induction x using Quot.ind with
    | mk z =>
      apply (TopCat.toSSetObjEquiv _ q).injective
      ext t : 1
      change suspMk (space B) (time ((Δ[1] : SSet.{0}).map f z.2) t)
          (realizationChart (B.obj.map f z.1) t) =
        suspMk (space B) (time z.2 (t.map f.unop)) (realizationChart z.1 (t.map f.unop))
      erw [realizationChart_map f.unop, time_eq, time_eq, StdSimplex.map_map]
      rfl

def forward : C(space (obj B), suspension (space B)) :=
  (counitLevel (suspension (space B))).hom.comp (SSet.toTop.map (simplex B)).hom

lemma forwardTag {q : Deg} (x : B.obj.obj q) (s : Edge q) (t : PermutationSpec.D q) :
    forward B (realizationChart (X := (obj B).obj) (tag B x s) t) =
      suspMk (space B) (time s t) (realizationChart x t) := by
  change counitLevel _ (realization.map (simplex B) _) = _
  erw [realizationChart_naturality, counit_chart]
  rfl

def raw : C(space B × I,space (obj B)) :=
  (realization.map (projection B)).hom.comp (realizedCylinder _)

lemma rawChart {q : Deg} (x : B.obj.obj q) (s : Edge q) (t : PermutationSpec.D q) :
    raw B (realizationChart x t,time s t) =
      realizationChart (X := (obj B).obj) (tag B x s) t := by
  change realization.map (projection B) (realizedCylinder _ _) = _
  erw [cylinderChart, realizationChart_naturality]
  rfl

lemma rawEnd (x : space B) (i : Fin 2) :
    raw B (x,edgeHomeo (StdSimplex.single i)) = (space (obj B)).point := by
  obtain ⟨n,y,⟨t⟩,hy⟩ := exists_simplexMap_eq B.obj x
  change realizationChart y t = x at hy
  rw [← hy, ← timeEnd (Opposite.op n) i t, rawChart,
    kill B (x := y) (s := endEdge _ i) (.inr ⟨i,rfl⟩)]
  exact chart_pt (obj B) _ _

lemma rawPoint (s : I) : raw B ((space B).point,s) = (space (obj B)).point := by
  let q := Opposite.op ⦋1⦌
  let t := edgeHomeo.symm s
  let a : Edge q := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  have ha : time a t = s := by
    rw [time_eq, show t.map (SSet.stdSimplex.objEquiv a) = t from StdSimplex.map_id t]
    exact edgeHomeo.apply_symm_apply _
  rw [← chart_pt B q t, ← ha, rawChart, kill B (x := B.pt q) (s := a) (.inl rfl)]
  exact chart_pt (obj B) _ _

def backward : BasedMap (suspension (space B)) (space (obj B)) :=
  suspDesc ⟨fun z => raw B (z.2,z.1), (raw B).continuous.comp continuous_swap⟩ (by
    rintro ⟨s,x⟩ (h|h|h)
    · change s = 0 at h
      subst s
      simpa only [edge_zero] using! rawEnd B x 0
    · change s = 1 at h
      subst s
      simpa only [edge_one] using! rawEnd B x 1
    · change x = _ at h
      subst x
      exact rawPoint B s)

def homeo : space (obj B) ≃ₜ suspension (space B) where
  toFun := forward B
  invFun := backward B
  continuous_toFun := (forward B).continuous
  continuous_invFun := (backward B).hom.continuous
  left_inv x := by
    obtain ⟨n,y,⟨t⟩,hy⟩ := exists_simplexMap_eq (obj B).obj x
    change realizationChart y t = x at hy
    subst x
    induction y using Quot.ind with
    | mk z =>
      erw [forwardTag B z.1 z.2 t]
      exact rawChart B z.1 z.2 t
  right_inv x := by
    induction x using Quot.ind with
    | mk z =>
      obtain ⟨n,y,⟨t⟩,hy⟩ := exists_simplexMap_eq B.obj z.2
      change realizationChart y t = z.2 at hy
      obtain ⟨q,g,s,u,h⟩ := prismCover (p := Opposite.op n) (t,z.1)
      have h₁ : realizationChart (B.obj.map g y) u = z.2 :=
        (realizationChart_map g.unop y u).trans ((congrArg (realizationChart y)
          (congrArg Prod.fst h)).trans hy)
      change forward B (raw B (z.2,z.1)) = suspMk (space B) z.1 z.2
      rw [← h₁, ← show time s u = z.1 from congrArg Prod.snd h, rawChart, forwardTag]

lemma homeoPoint : homeo B (space (obj B)).point = (suspension (space B)).point :=
  (homeo B).toEquiv.eq_symm_apply.mp (backward B).point_eq.symm


variable (A : Free m B)
def attach : (obj B).obj ⟶ (A.obj.level (m+1)).obj where
  app q := TypeCat.ofHom (Quot.lift (fun p =>
    A.obj.act ⟨_,.susp p.2⟩ (A.gen.app q p.1)) (by
      have aux (p : B.obj.obj q × Edge q) (h : killed B q p) :
          A.obj.act (n := m+1) ⟨_,.susp p.2⟩ (A.gen.app q p.1) =
            (A.obj.level (m+1)).pt q := by
        rcases h with h|⟨i,h⟩
        · rw [h,A.pt,A.obj.base]
        · rw [h,show (⟨_,.susp (endEdge q i)⟩ : PermutationSpec.Arrow q m (m+1)) =
            ⟨_,.zero⟩ from step_end q i m, A.obj.zero]
      exact fun p p' h => (aux p h.1).trans (aux p' h.2).symm))
  naturality := by
    intro p q f
    ext z
    induction z using Quot.ind with
    | mk y =>
      change A.obj.act ⟨_,.susp ((Δ[1] : SSet.{0}).map f y.2)⟩
        (A.gen.app q (B.obj.map f y.1)) = (A.obj.level (m+1)).obj.map f
          (A.obj.act ⟨_,.susp y.2⟩ (A.gen.app p y.1))
      rw [A.obj.nat,step_nat]
      exact congrArg (A.obj.act _) (ConcreteCategory.congr_hom (A.gen.naturality f) y.1)

lemma attachPt (q : Deg) : (attach B A).app q ((obj B).pt q) = (A.obj.level (m+1)).pt q := by
  change A.obj.act ⟨_,.susp (endEdge q 0)⟩ (A.gen.app q (B.pt q)) = _
  rw [A.pt, A.obj.base]

lemma attachChart (t : I) (x : space B) :
    SSet.toTop.map (attach B A) ((homeo B).symm (suspMk (space B) t x)) =
      structureMap A.obj m (suspMk _ t (genMap A x)) := by
  obtain ⟨n,y,⟨u⟩,hy⟩ := exists_simplexMap_eq B.obj x
  change realizationChart y u = x at hy
  obtain ⟨q,g,s,v,h⟩ := prismCover (p := Opposite.op n) (u,t)
  have h₁ : realizationChart (B.obj.map g y) v = x :=
    (realizationChart_map g.unop y v).trans ((congrArg (realizationChart y)
      (congrArg Prod.fst h)).trans hy)
  change realization.map (attach B A) (raw B (x,t)) =
    asPath (loopStructure A.obj m (realization.map A.gen x)) t
  rw [← h₁, ← show time s v = t from congrArg Prod.snd h, rawChart]
  erw [realizationChart_naturality,realizationChart_naturality,structure_eval]
  rfl

theorem stabilization (T : Free (m+1) (obj B)) :
    ∃ f : T.obj ⟶ A.obj, T.gen ≫ (evaluate (m+1)).map f = attach B A ∧ stable f := by
  obtain ⟨f,hf⟩ := T.exists_map A.obj (attach B A) (attachPt B A)
  refine ⟨f,hf,stableShift A (homeo B) (homeoPoint B) T f ?_⟩
  intro t x
  have h := attachChart B A t x
  erw [← hf, SSet.toTop.map_comp] at h
  exact h

include adj in
theorem unitShift (kan : ∀ X : Sp.{u}, ∀ n, SSet.KanComplex ((singular X).level n).obj)
    (T : Free (m+1) (obj B)) :
    stable (adj.unit.app T.obj) ↔ stable (adj.unit.app A.obj) := by
  obtain ⟨f,_,hf⟩ := stabilization B A T
  exact unitAcross adj kan f hf (Orth.stableMap adj A T kan f hf)


def iterate (B : Based.{u}) : ℕ → Based.{u} := Nat.rec B (fun _ A => obj A)

include adj in
/-- The free-spectrum reduction corresponding to the iterated stabilizing
maps in MMSS Lemma 10.3. -/
theorem iteratedUnit [HasColimitsOfSize.{u,u} SimSpec.{u}]
    (kan : ∀ X : Sp.{u}, ∀ n, SSet.KanComplex ((singular X).level n).obj)
    (F : ℕ → SSet.{u} ⥤ SimSpec.{u}) (a : ∀ i, F i ⊣ evaluate i)
    (base : Free 0 B) (n : ℕ) (T : Free n (iterate B n)) :
    stable (adj.unit.app T.obj) ↔ stable (adj.unit.app base.obj) := by
  induction n with
  | zero =>
    change Free 0 B at T
    obtain ⟨i,hi⟩ := T.exists_map _ base.gen base.pt
    obtain ⟨j,hj⟩ := base.exists_map _ T.gen T.pt
    have h : i ≫ j = 𝟙 T.obj := by
      apply T.unique
      erw [Functor.map_comp, ← Category.assoc, hi, hj, (evaluate 0).map_id, Category.comp_id]
    have k : j ≫ i = 𝟙 base.obj := by
      apply base.unique
      erw [Functor.map_comp, ← Category.assoc, hj, hi, (evaluate 0).map_id, Category.comp_id]
    exact ⟨retractUnit adj j i k, retractUnit adj i j h⟩
  | succ n ih =>
    obtain ⟨A⟩ := nonemptyFree (a n) (iterate B n)
    exact (unitShift adj (iterate B n) A kan T).trans (ih A)
end Suspension

open LoopProof (Pt point point_eval)

theorem freeCofibrant : cofibrant D.obj := by
  intro X Y p hp f
  let v := (evaluate m).map p
  let u := D.gen ≫ (evaluate m).map f
  have h : (MorphismProperty.monomorphisms SSet.{u}).rlp v := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨k⟩
    exact hp m k
  have hl : HasLiftingProperty (point B) v := h _ (by
    change Mono (point B)
    constructor
    intro A i j _
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext i j)
  have sq : CommSq (point (X.level m)) (point B) v u := by
    constructor
    ext q x
    change ((show Hom _ _ from p).app m).app q ((point (X.level m)).app q x) =
      ((show Hom _ _ from f).app m).app q (D.gen.app q ((point B).app q x))
    rw [point_eval,point_eval,D.pt,(show Hom _ _ from p).pt,(show Hom _ _ from f).pt]
  have hsq : sq.HasLift := hl.sq_hasLift sq
  have hpt (q : Deg) : sq.lift.app q (B.pt q) = (X.level m).pt q := by
    let z : Pt.{u}.obj q := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0)
    rw [← point_eval B z, ← point_eval (X.level m) z]
    exact ConcreteCategory.congr_hom (congrArg (fun l : Pt ⟶ (X.level m).obj => l.app q)
      sq.fac_left) z
  obtain ⟨g,hg⟩ := D.exists_map X sq.lift hpt
  refine ⟨g, D.unique _ _ ?_⟩
  erw [(evaluate m).map_comp, ← Category.assoc, hg]
  exact sq.fac_right

end Pointed
end IndexGeometry.TOP05.PermutationUnit
namespace IndexGeometry.TOP05.PermutationUnit.Pointed.ZeroLevel
open OrthogonalSpec PermutationSpec ConvolutionSpec PermutationRestriction PermutationUnitSpec
open scoped Simplicial OnePoint unitInterval
open private total0 headVec tailVec from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched
universe u

variable {a b c d : ℕ} {p q : Deg}

/-- The affine action on the one-point compactification, written using Option. -/
def affine (i : J a b) (v : Option (V a)) : Option (V b) := match i,v with
  | .some j, some x => some (j.vec + j.emb x)
  | _, _ => none

@[simp] lemma affine_none (j : J a b) : affine j none = none := by
  cases j using OnePoint.rec <;> rfl

lemma affine_comp (i : J a b) (j : J b c) (x : Option (V a)) :
    affine (compose j i) x = affine j (affine i x) := by
  cases x with
  | none => simp
  | some x =>
    cases i using OnePoint.rec with
    | infty => rw [compose_infty]; exact (affine_none j).symm
    | coe i =>
      cases j using OnePoint.rec with
      | infty => rfl
      | coe j =>
        change some (j.vec + j.emb i.vec + j.emb (i.emb x)) =
          some (j.vec + j.emb (i.vec + i.emb x))
        rw [map_add, add_assoc]

def coord (t : I) : Option ℝ :=
  if h : 2 * t.val - 1 ∈ Set.Ioo (-1 : ℝ) 1 then
    some ((orderIsoIooNegOneOne ℝ).symm ⟨_,h⟩)
  else none

def coords {n : ℕ} (s : Fin n → Edge q) (t : D q) : Option (V n) := by
  classical
  exact if h : ∃ x : V n, ∀ i, coord (time (s i) t) = some (x i)
    then some h.choose else none

lemma coords_some {n : ℕ} (s : Fin n → Edge q) (t : D q) (x : V n) :
    coords s t = some x ↔ ∀ i, coord (time (s i) t) = some (x i) := by
  unfold coords
  split
  · rename_i h
    constructor
    · rintro e
      obtain rfl := Option.some.inj e
      exact h.choose_spec
    · intro hx
      congr 1
      ext i
      exact Option.some.inj ((h.choose_spec i).symm.trans (hx i))
  · rename_i h
    exact ⟨by simp, fun hx => (h ⟨_,hx⟩).elim⟩

lemma option_ext {α : Type} {x y : Option α} (h : ∀ z, x = some z ↔ y = some z) :
    x = y := by
  cases x with
  | some x => exact ((h x).mp rfl).symm
  | none =>
    cases y with
    | none => rfl
    | some y => exact (h y).mpr rfl

lemma coords_pull {n : ℕ} (s : Fin n → Edge p) (g : p ⟶ q) (t : D q) :
    coords (fun i => (Δ[1] : SSet.{0}).map g (s i)) t = coords s (t.map g.unop) := by
  apply option_ext
  intro x
  rw [coords_some,coords_some]
  apply forall_congr'
  intro i
  rw [time_eq,time_eq,Convexity.StdSimplex.map_map]
  rfl

lemma coords_cons {n : ℕ} (s : Edge q) (v : Fin n → Edge q) (t : D q) :
    affine (step n s t) (coords v t) = coords (Fin.cons s v) t := by
  apply option_ext
  intro x
  rw [coords_some]
  change affine (circle n (time s t)) _ = some x ↔ _
  unfold circle
  split
  · rename_i h
    let r := (orderIsoIooNegOneOne ℝ).symm ⟨_,h⟩
    have hr : coord (time s t) = some r := by unfold coord; rw [dite_eq_left h]
    constructor
    · intro e
      cases hy : coords v t with
      | none => rw [hy, affine_none] at e; contradiction
      | some y =>
        rw [hy] at e
        obtain rfl := Option.some.inj e
        intro i
        cases i using Fin.cases with
        | zero => rw [Fin.cons_zero,headVec]; exact hr
        | succ i => rw [Fin.cons_succ,tailVec]; exact (coords_some v t y).mp hy i
    · intro hx
      let y : V n := WithLp.toLp 2 (fun i : Fin n => x i.succ)
      have hy : coords v t = some y := (coords_some v t y).mpr (fun i => by
        have := hx i.succ
        rw [Fin.cons_succ] at this
        exact this)
      rw [hy]
      change some ((standard n r).vec + (standard n r).emb y) = _
      congr 1
      ext i
      cases i using Fin.cases with
      | zero =>
        rw [headVec]
        have := hx 0
        rw [Fin.cons_zero,hr] at this
        exact Option.some.inj this
      | succ i => rw [tailVec]
  · rename_i h
    constructor
    · cases coords v t <;> simp [affine]
    · intro hx
      have := hx 0
      rw [Fin.cons_zero,coord,dite_eq_right h] at this
      contradiction

def pair (v : Option (V a)) (w : Option (V b)) : Option (V (a+b)) := match v,w with
  | some x, some y => some ((split a b).symm (WithLp.toLp 2 (x,y)))
  | _,_ => none

lemma pair_some {x : Option (V a)} {y : Option (V b)} (z : V (a+b)) :
    pair x y = some z ↔ x = some (split a b z).ofLp.1 ∧ y = some (split a b z).ofLp.2 := by
  cases x <;> cases y <;> simp [pair]
  rename_i x y
  rw [← (split a b).injective.eq_iff,LinearIsometryEquiv.apply_symm_apply]
  exact (WithLp.ofLp_injective 2).eq_iff.symm.trans (Prod.mk.injEq _ _ _ _).to_iff

lemma coords_pair (s : Fin (a+b) → Edge q) (t : D q) :
    pair (coords (fun i : Fin a => s (finSumFinEquiv (.inl i))) t)
      (coords (fun i : Fin b => s (finSumFinEquiv (.inr i))) t) = coords s t := by
  apply option_ext
  intro z
  rw [pair_some,coords_some,coords_some,coords_some]
  refine ⟨fun h i => ?_,fun h => ⟨fun i => h (finSumFinEquiv (.inl i)),fun i =>
    h (finSumFinEquiv (.inr i))⟩⟩
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl i => exact h.1 i
  | inr i => exact h.2 i

lemma affine_pair (i : J a b) (j : J c d) (x : Option (V a)) (y : Option (V c)) :
    affine (directSum i j) (pair x y) = pair (affine i x) (affine j y) := by
  cases x <;> cases y <;> cases i using OnePoint.rec <;> cases j using OnePoint.rec <;> try rfl
  rename_i x y i j
  change some ((split b d).symm _ + (split b d).symm
    (block i.emb j.emb (split a c ((split a c).symm _)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, ← map_add]
  rfl

lemma affine_perm (e : Fin a ≃ Fin b) (s : Fin a → Edge q) (t : D q) :
    affine (permutation e) (coords s t) = coords (s ∘ e.symm) t := by
  let u := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  apply option_ext
  intro z
  have eq : affine (permutation e) (coords s t) = some z ↔ coords s t = some (u.symm z) := by
    cases coords s t with
    | none => simp
    | some x =>
      change some (0 + u x) = _ ↔ _
      rw [zero_add,Option.some.injEq, Option.some.injEq]
      exact u.eq_symm_apply.symm
  rw [eq,coords_some,coords_some]
  have hu (i : Fin a) : (u.symm z) i = z (e i) := by
    unfold u
    rw [LinearIsometryEquiv.piLpCongrLeft_symm]
    rfl
  constructor
  · intro h i
    have := h (e.symm i)
    rw [hu] at this
    rwa [e.apply_symm_apply] at this
  · intro h i
    have := h (e i)
    rw [Function.comp_apply, e.symm_apply_apply] at this
    rw [hu]
    exact this

def Encoded {n : ℕ} (z : D q → Option (V n)) : Prop :=
  (∀ t, z t = none) ∨ ∃ s : Fin n → Edge q, ∀ t, z t = coords s t

lemma encoded_pair {x : D q → Option (V a)} {y : D q → Option (V b)}
    (hx : Encoded x) (hy : Encoded y) : Encoded (fun t => pair (x t) (y t)) := by
  rcases hx with h|⟨s,hs⟩
  · exact .inl fun t => by dsimp only; rw [h]; rfl
  rcases hy with h|⟨r,hr⟩
  · exact .inl fun t => by dsimp only; rw [h]; cases x t <;> rfl
  let v : Fin (a+b) → Edge q := (Sum.elim s r) ∘ finSumFinEquiv.symm
  refine .inr ⟨v,fun t => ?_⟩
  dsimp only
  rw [hs,hr,← coords_pair v t]
  simp [v]

lemma encoded {i : C(D p,J a b)} (hi : Generated (q := p) i) :
    ∀ {q : Deg} (f : p ⟶ q) {x : D q → Option (V a)}, Encoded x →
      Encoded (fun t => affine (i (t.map f.unop)) (x t)) := by
  induction hi with
  | zero =>
    intro q f x _
    exact .inl fun t => by cases x t <;> rfl
  | identArrow =>
    intro q f x h
    convert h using 1
    funext t
    cases x t with
    | none => rfl
    | some y => exact congrArg some (zero_add y)
  | perm e =>
    intro q f x h
    rcases h with h|⟨s,hs⟩
    · exact .inl fun t => by dsimp only; rw [h]; rfl
    exact .inr ⟨s ∘ e.symm, fun t => by dsimp only; rw [hs]; exact affine_perm e s t⟩
  | @susp p n s =>
    intro q f x h
    rcases h with h|⟨v,hv⟩
    · exact .inl fun t => by dsimp only; rw [h,affine_none]
    let r := (Δ[1] : SSet.{0}).map f s
    refine .inr ⟨Fin.cons r v, fun t => ?_⟩
    dsimp only
    rw [hv,← coords_cons]
    have eq : step n s (t.map f.unop) = step n r t :=
      congrArg (fun j : PermutationSpec.Arrow q n (n+1) => j.val t)
        (Realize.step_nat f s n)
    rw [eq]
  | comp _ _ _ ih jh =>
    intro q f x h
    have h' := jh f (ih f h)
    simpa only [ContinuousMap.coe_mk,affine_comp] using h'
  | @sum p a b c d i j _ _ _ ih jh =>
    intro q f x h
    rcases h with h|⟨s,hs⟩
    · exact .inl fun t => by dsimp only; rw [h,affine_none]
    let l := fun k : Fin a => s (finSumFinEquiv (.inl k))
    let r := fun k : Fin c => s (finSumFinEquiv (.inr k))
    have h' := encoded_pair (ih f (x := coords l) (.inr ⟨_,fun _ => rfl⟩))
      (jh f (x := coords r) (.inr ⟨_,fun _ => rfl⟩))
    convert h' using 1
    funext t
    rw [hs,← coords_pair s t]
    exact affine_pair _ _ _ _
  | @pull p r a b g i _ ih =>
    intro q f x h
    convert ih (g ≫ f) h using 1
    funext t
    change affine (i ((t.map f.unop).map g.unop)) _ = _
    rw [Convexity.StdSimplex.map_map]
    rfl

lemma affine_injective {b : ℕ} :
    Function.Injective (fun j : J 0 b => affine j (some 0)) := by
  intro i j
  cases i using OnePoint.rec <;> cases j using OnePoint.rec <;> try exact fun _ => rfl
  · intro h; contradiction
  · intro h; contradiction
  · rename_i i j
    intro h
    change some (i.vec + i.emb 0) = some (j.vec + j.emb 0) at h
    rw [map_zero,map_zero,add_zero,add_zero] at h
    exact congrArg OnePoint.some (total0 (Option.some.inj h))

lemma emptyCoords (s : Fin 0 → Edge q) (t : D q) : coords s t = some 0 :=
  (coords_some s t 0).mpr (fun i => Fin.elim0 i)

lemma encodeArrow (s : Fin b → Edge q) :
    ∃ i : PermutationSpec.Arrow q 0 b, ∀ t, affine (i.val t) (some 0) = coords s t := by
  induction b with
  | zero =>
    refine ⟨⟨_,.identArrow⟩,fun t => ?_⟩
    rw [emptyCoords]
    exact congrArg some (Subsingleton.elim _ _)
  | succ n ih =>
    obtain ⟨i,hi⟩ := ih (fun k => s k.succ)
    refine ⟨ParameterAction.composite i ⟨_,.susp (s 0)⟩,fun t => ?_⟩
    change affine (compose (step n (s 0) t) (i.val t)) _ = _
    rw [affine_comp,hi,coords_cons]
    congr 2
    funext k
    cases k using Fin.cases <;> simp

lemma arrowForm (i : PermutationSpec.Arrow q 0 b) :
    i = ⟨_,.zero⟩ ∨ ∃ s : Fin b → Edge q, ∀ t, affine (i.val t) (some 0) = coords s t := by
  have h := encoded i.property (𝟙 q) (x := fun _ => some 0)
    (.inr ⟨Fin.elim0, fun t => (emptyCoords _ t).symm⟩)
  simp only [show ∀ t : D q, t.map (𝟙 q).unop = t from fun t => Convexity.StdSimplex.map_id t] at h
  rcases h with h|h
  · left
    apply Subtype.ext
    ext t : 1
    exact affine_injective (h t)
  · exact .inr h

lemma arrowBase (i : PermutationSpec.Arrow q 0 0) :
    i = ⟨_,.zero⟩ ∨ i = ⟨_,.identArrow⟩ := by
  rcases arrowForm i with h|⟨s,h⟩
  · exact .inl h
  right
  apply Subtype.ext
  ext t : 1
  apply affine_injective
  change affine (i.val t) (some 0) = affine (unit 0) (some 0)
  rw [h,emptyCoords]
  exact congrArg some (Subsingleton.elim _ _)

lemma arrowStep (i : PermutationSpec.Arrow q 0 (b+1)) :
    i = ⟨_,.zero⟩ ∨ ∃ (j : PermutationSpec.Arrow q 0 b) (s : Edge q),
      ∀ t, i.val t = compose (step b s t) (j.val t) := by
  rcases arrowForm i with h|⟨s,h⟩
  · exact .inl h
  obtain ⟨j,hj⟩ := encodeArrow (fun k : Fin b => s k.succ)
  refine .inr ⟨j,s 0,fun t => ?_⟩
  apply affine_injective
  change affine (i.val t) (some 0) = affine (compose _ _) (some 0)
  rw [h,affine_comp,hj,coords_cons]
  congr 2
  funext k
  cases k using Fin.cases <;> simp

variable {B : Based.{u}} (A : Free 0 B)

/-- The simplices hit by the free generator and the indexing action. -/
def hit (n : ℕ) (q : Deg) (z : (A.obj.level n).obj.obj q) : Prop :=
  ∃ (i : PermutationSpec.Arrow q 0 n) (x : B.obj.obj q), A.obj.act i (A.gen.app q x) = z

lemma hitPoint (n : ℕ) (q : Deg) : hit A n q ((A.obj.level n).pt q) :=
  ⟨⟨_,.zero⟩, B.pt q, A.obj.zero _⟩

lemma hitMap (n : ℕ) (f : p ⟶ q) {z} (h : hit A n p z) :
    hit A n q ((A.obj.level n).obj.map f z) := by
  obtain ⟨i,x,rfl⟩ := h
  refine ⟨pull f i,B.obj.map f x,?_⟩
  rw [A.obj.nat]
  exact congrArg (A.obj.act _) (ConcreteCategory.congr_hom (A.gen.naturality f) x)

lemma hitAct (i : PermutationSpec.Arrow q a b) {z} (h : hit A a q z) :
    hit A b q (A.obj.act i z) := by
  obtain ⟨j,x,rfl⟩ := h
  exact ⟨ParameterAction.composite j i,x,A.obj.comp _ _ _ (fun _ => rfl) _⟩

def subLevel (n : ℕ) : Based.{u} where
  obj := {
    obj := fun q => Subtype (hit A n q)
    map := fun f => TypeCat.ofHom fun z => ⟨_,hitMap A n f z.property⟩
    map_id := by
      intro q
      apply ConcreteCategory.hom_ext; intro x
      apply Subtype.ext
      exact ConcreteCategory.congr_hom ((A.obj.level n).obj.map_id q) x.val
    map_comp := by
      intro p q r f g
      apply ConcreteCategory.hom_ext; intro x
      apply Subtype.ext
      exact ConcreteCategory.congr_hom ((A.obj.level n).obj.map_comp f g) x.val }
  pt q := ⟨_,hitPoint A n q⟩
  nat f := Subtype.ext ((A.obj.level n).nat f)

def sub : SimSpec.{u} where
  level := subLevel A
  act := fun i x => ⟨_,hitAct A i x.property⟩
  nat f i x := Subtype.ext (A.obj.nat f i x.val)
  zero x := Subtype.ext (A.obj.zero x.val)
  base i := Subtype.ext (A.obj.base i)
  ident x := Subtype.ext (A.obj.ident x.val)
  comp i j k h x := Subtype.ext (A.obj.comp i j k h x.val)

def incl : sub A ⟶ A.obj := (show Hom _ _ from
  { app := fun n => { app := fun q => TypeCat.ofHom Subtype.val
                      naturality := by intros; rfl }
    pt := by intros; rfl
    nat := by intros; rfl })

lemma allHit (n : ℕ) (z : (A.obj.level n).obj.obj q) : hit A n q z := by
  let g : B.obj ⟶ ((sub A).level 0).obj :=
    { app := fun r => TypeCat.ofHom fun x =>
        ⟨A.gen.app r x, ⟨⟨_,.identArrow⟩, x, A.obj.ident _⟩⟩
      naturality := by
        intro r s f
        ext x
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (A.gen.naturality f) x }
  obtain ⟨l,hl⟩ := A.exists_map (sub A) g (fun r => Subtype.ext (A.pt r))
  have e : l ≫ incl A = 𝟙 A.obj := by
    apply A.unique
    erw [(evaluate 0).map_comp, ← Category.assoc,hl,(evaluate 0).map_id,Category.comp_id]
    rfl
  have hz : (((show Hom _ _ from l).app n).app q z).val = z :=
    congrArg (fun f : A.obj ⟶ A.obj => ((show Hom _ _ from f).app n).app q z) e
  exact hz ▸ (((show Hom _ _ from l).app n).app q z).property

open PermutationRestriction.Realize KTheoryFoundations.Topology JointTopology.Homotopy
open private realizationChart realizationChart_naturality from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

theorem realized_unique {X : Seq.{u}} (f g : R.obj A.obj ⟶ X)
    (h : (f.hom.level 0).comp (genMap A) = (g.hom.level 0).comp (genMap A)) : f = g := by
  apply ObjectProperty.hom_ext _
  apply SpectrumMap.ext
  intro n
  induction n with
  | zero =>
    intro x
    obtain ⟨k,y,⟨t⟩,hy⟩ := exists_simplexMap_eq (A.obj.level 0).obj x
    change realizationChart y t = x at hy
    subst x
    obtain ⟨i,z,rfl⟩ := allHit A 0 y
    rcases arrowBase i with rfl|rfl
    · rw [A.obj.zero,chart_pt]
      exact (f.hom.level 0).point_eq.trans (g.hom.level 0).point_eq.symm
    · rw [A.obj.ident,← realizationChart_naturality]
      exact congrArg (fun k : BasedMap (space B) (X.obj.stage 0) => k (realizationChart z t)) h
  | succ n ih =>
    intro x
    obtain ⟨k,y,⟨t⟩,hy⟩ := exists_simplexMap_eq (A.obj.level (n+1)).obj x
    change realizationChart y t = x at hy
    subst x
    obtain ⟨i,z,rfl⟩ := allHit A (n+1) y
    rcases arrowStep i with rfl|⟨j,s,hj⟩
    · rw [A.obj.zero,chart_pt]
      exact (f.hom.level _).point_eq.trans (g.hom.level _).point_eq.symm
    · rw [A.obj.comp j ⟨_,.susp s⟩ i hj,← structure_eval]
      let w := realizationChart (A.obj.act j (A.gen.app _ z)) t
      exact (f.hom.commute n (time s t) w).trans
        ((congrArg (fun u => X.obj.structureMap n (suspMk _ (time s t) u)) (ih w)).trans
          (g.hom.commute n (time s t) w).symm)

open P202.Cellular JointTopology JointGeometry.CWReplacement.Specs

def realizedSpace (B : Based.{u}) : Spaces.Objects.{u} :=
  ⟨space B, by
    let T := SSet.toTop.obj B.obj
    let : CWStructure T := realizationCWStructure _
    let : T2Space T := CWStructure.hausdorff
    exact ⟨C1_6.cwGenerated T, (weakHausdorff_of_t2 : WeakHausdorff.{u} T)⟩⟩

theorem comparisonWeak (l : A.obj ⟶ U.obj (Enriched.F (realizedSpace B) 0))
    (hl : Orth.eval A l = Enriched.generator (realizedSpace B) 0) : levelWeak l := by
  let K := realizedSpace B
  let Y := Enriched.F K 0
  let v : R.obj A.obj ⟶ Enriched.R K := R.map l ≫ counit Y
  obtain ⟨w,hw⟩ := (Enriched.restrictedFree K (R.obj A.obj)).surjective (genMap A)
  have left : v ≫ w = 𝟙 _ := by
    apply realized_unique A
    exact (congrArg (w.hom.level 0).comp hl).trans hw
  have right : w ≫ v = 𝟙 _ := by
    apply (Enriched.restrictedFree K (Enriched.R K)).injective
    exact (congrArg (v.hom.level 0).comp hw).trans hl
  intro n
  apply (HWeakLaws.twoOfThree _ _).2.1 (Cellular.singularCounit.1 (Y.val.level n).space).2
  change HPi.Spec.weakEquivalence (v.hom.level n).hom
  apply HWeakLaws.ofHomotopyInverse
  refine ⟨(w.hom.level n).hom, ?_, ?_⟩
  · have e : (w.hom.level n).hom.comp (v.hom.level n).hom = ContinuousMap.id _ :=
      congrArg (fun f : R.obj A.obj ⟶ R.obj A.obj => (f.hom.level n).hom) left
    rw [e]
  · have e : (v.hom.level n).hom.comp (w.hom.level n).hom = ContinuousMap.id _ :=
      congrArg (fun f : Enriched.R K ⟶ Enriched.R K => (f.hom.level n).hom) right
    rw [e]

variable {P : SimSpec.{u} ⥤ Sp.{u}} (adj : P ⊣ U)

theorem unitZero : stable (adj.unit.app A.obj) := by
  let K := realizedSpace B
  let Y := Enriched.F K 0
  obtain ⟨l,hl⟩ := (Orth.evalBijective A Y).surjective (Enriched.generator K 0)
  let b := (adj.homEquiv A.obj Y).symm l
  have hb : adj.unit.app A.obj ≫ U.map b = l := (adj.homEquiv A.obj Y).apply_symm_apply l
  have he : Orth.equiv adj A Y b = Enriched.generator K 0 :=
    (congrArg (Orth.eval A) ((adj.homEquiv A.obj Y).apply_symm_apply l)).trans hl
  have bij (Z : Sp.{u}) : Function.Bijective (fun k : Y ⟶ Z => b ≫ k) := by
    let e := Orth.equiv adj A Z
    have eq : (fun k : Y ⟶ Z => e (b ≫ k)) =
        (Enriched.freeEquiv (K := K) (a := 0) (X := Z)) := by
      funext k
      change Orth.equiv adj A Z (b ≫ k) = _
      rw [Orth.equivNat,he]
      rfl
    exact (Function.Bijective.of_comp_iff' e.bijective (fun k : Y ⟶ Z => b ≫ k)).mp
      (show Function.Bijective (fun k : Y ⟶ Z => e (b ≫ k)) by rw [eq]; exact Equiv.bijective _)
  obtain ⟨r,hr⟩ := (bij _).surjective (𝟙 _)
  change b ≫ r = _ at hr
  have : IsIso b := ⟨r,hr,(bij _).injective (by
    rw [← Category.assoc,hr,Category.id_comp,Category.comp_id])⟩
  have hi : IsIso (levelWeak.Q.map (adj.unit.app A.obj)) := by
    rw [← isIso_comp_right_iff _ (levelWeak.Q.map (U.map b)), ← Functor.map_comp,hb]
    exact levelWeak.Q_inverts _ (comparisonWeak A l hl)
  intro Z _
  simpa [Iso.homCongr] using
    (Iso.homCongr (asIso (levelWeak.Q.map (adj.unit.app A.obj))).symm
      (Iso.refl (levelWeak.Q.obj Z))).bijective

theorem shiftedUnit [HasColimitsOfSize.{u,u} SimSpec.{u}]
    (kan : ∀ X : Sp.{u}, ∀ n, SSet.KanComplex ((singular X).level n).obj)
    (F : ℕ → SSet.{u} ⥤ SimSpec.{u}) (a : ∀ i, F i ⊣ evaluate i)
    (n : ℕ) (T : Free n (Suspension.iterate B n)) :
    stable (adj.unit.app T.obj) := by
  obtain ⟨D⟩ := nonemptyFree (a 0) B
  exact (Suspension.iteratedUnit adj B kan F a D n T).mpr (unitZero D adj)

end IndexGeometry.TOP05.PermutationUnit.Pointed.ZeroLevel

namespace IndexGeometry.TOP05.PermutationUnit.Deloop
open OrthogonalSpec ConvolutionSpec PermutationSpec PermutationRestriction
open PermutationRestriction.ParameterAction StableTests.Tower
open scoped Simplicial OnePoint unitInterval
universe u

def shifted (X : SimSpec.{u}) : SimSpec.{u} where
  level n := X.level (n+1)
  act i x := X.act (up i) x
  nat f i x := X.nat f (up i) x
  zero x := X.zero x
  base i := X.base (up i)
  ident := by
    intro q n x
    have h : up (⟨_,.identArrow⟩ : PermutationSpec.Arrow q n n) = ⟨_,.identArrow⟩ := by
      apply Subtype.ext
      ext t : 1
      exact shift_unit _
    rw [h]
    exact X.ident x
  comp i j k h x := X.comp (up i) (up j) (up k) (fun t => by
    rw [upVal,h,shift_comp,upVal,upVal]) x

def sh : SimSpec.{u} ⥤ SimSpec.{u} where
  obj := shifted
  map f := (show Hom _ _ from
    { app := fun n => (show Hom _ _ from f).app (n+1)
      pt := fun n => (show Hom _ _ from f).pt (n+1)
      nat := fun i x => (show Hom _ _ from f).nat (up i) x })

lemma shWeak {X Y : SimSpec.{u}} {f : X ⟶ Y} (h : levelWeak f) : levelWeak (sh.map f) :=
  fun n => h (n+1)

def flip (n : ℕ) := Equiv.swap (0 : Fin (n+2)) (Fin.succ 0)
def flipLin (n : ℕ) := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (flip n)

lemma flipZero {n : ℕ} (x : V (n+2)) : flipLin n x 0 = x (Fin.succ 0) := by
  change x ((flip n).symm 0) = _
  simp [flip]

lemma flipOne {n : ℕ} (x : V (n+2)) : flipLin n x (Fin.succ 0) = x 0 := by
  change x ((flip n).symm (Fin.succ 0)) = _
  simp [flip]

lemma flipRest {n : ℕ} (x : V (n+2)) (i : Fin n) :
    flipLin n x i.succ.succ = x i.succ.succ := by
  change x ((flip n).symm i.succ.succ) = _
  simp only [flip, Equiv.symm_swap, Equiv.swap_apply_def, Fin.succ_ne_zero, Fin.succ_inj, ite_false]

lemma flipTwice (n : ℕ) :
    compose (permutation (flip n)) (permutation (flip n)) = unit (n+2) := by
  apply total_ext
  · intro x
    change flipLin n (flipLin n x) = x
    ext i
    change x ((flip n).symm ((flip n).symm i)) = x i
    simp [flip]
  · simp

lemma flipCircle (n : ℕ) (t : I) :
    shift (circle n t) = compose (permutation (flip n)) (circle (n+1) t) := by
  unfold circle
  split
  · apply total_ext
    · intro x
      change liftEmb (inclusion n) x = flipLin n (inclusion (n+1) x)
      ext i
      cases i using Fin.cases with
      | zero => rw [flipZero,inc_succ]; rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rw [flipOne,lift_succ,inc_zero,inc_zero]
        | succ i => rw [flipRest,lift_succ,inc_succ,inc_succ]; rfl
    · rename_i h
      let r := (orderIsoIooNegOneOne ℝ).symm ⟨_,h⟩
      change inclusion (n+1) (EuclideanSpace.single 0 r) =
        0 + flipLin n (EuclideanSpace.single 0 r)
      rw [zero_add]
      ext i
      cases i using Fin.cases with
      | zero => simp [flipZero]
      | succ i =>
        cases i using Fin.cases with
        | zero => rw [flipOne,inc_succ]; simp
        | succ i => simp [flipRest]
  · rfl

variable (X : SimSpec.{u}) (n : ℕ)
def twist (q : Deg) := X.act (perm q (flip n))

lemma twistTwice (q : Deg) (x : (X.level (n+2)).obj.obj q) :
    twist X n q (twist X n q x) = x := by
  unfold twist
  rw [← X.comp (perm q (flip n)) (perm q (flip n)) ⟨_,.identArrow⟩ (fun _ => (flipTwice n).symm), X.ident]

def twistLoops (p : Deg) (x : LoopSimplex (X.level (n+2)) p) :
    LoopSimplex (X.level (n+2)) p where
  eval q f s := twist X n q (x.eval q f s)
  ends q f i := by rw [x.ends]; exact X.base _
  nat g f s := by unfold twist; rw [X.nat,x.nat]; rfl

def twistEquiv (p : Deg) : Equiv.Perm (LoopSimplex (X.level (n+2)) p) :=
  Function.Involutive.toPerm (twistLoops X n p) (fun _ =>
    LoopProof.loopExt fun q _ _ => twistTwice X n q _)

lemma shOmega (h : omega X) : omega (sh.obj X) := by
  refine ⟨fun n => h.1 (n+1),fun n => ?_⟩
  obtain ⟨L,e,a,ha,hn,he⟩ := h.2 (n+1)
  refine ⟨L,fun p => (e p).trans (twistEquiv X n p),a,ha,?_,?_⟩
  · intro p q f x r g s
    exact congrArg (twist X n r) (hn p q f x r g s)
  · intro p x q f s
    change twist X n q ((e p (a.app p x)).eval q f s) =
      X.act (up (⟨_,.susp s⟩ : PermutationSpec.Arrow q n (n+1))) _
    erw [he]
    exact (X.comp ⟨_,.susp s⟩ (perm q (flip n)) (up (⟨_,.susp s⟩ : PermutationSpec.Arrow q n (n+1))) (fun t => flipCircle n (time s t)) _).symm

open Realize JointGeometry.CWReplacement JointGeometry.CWReplacement.Specs
open JointTopology.Homotopy

abbrev Ω (n : ℕ) := loops (space (X.level n))

def loopObj : SimSpec.{u} where
  level n := singularLevel (Ω X n)
  act := fun {q a b} i x => pack (A := Ω X b)
    ⟨fun t => loopMap (onLayer X 0 i t) (ev (A := Ω X a) x t), by
      apply (Path.continuous_uncurry_iff (g := fun t =>
        asPath (loopMap (onLayer X 0 i t) (ev (A := Ω X a) x t)))).mp
      have h := Path.continuous_uncurry_iff.mpr (ev (A := Ω X a) x).continuous
      exact (actCont X i).comp (continuous_fst.prodMk h)⟩
  nat := by
    intro p q a b f i x
    apply (TopCat.toSSetObjEquiv (TopCat.of (Ω X b)) q).injective
    ext t : 1
    exact loop_ext fun s =>
      (actPull X i f t (asPath (ev (A := Ω X a) x (t.map f.unop)) s)).symm
  zero := by
    intro q a b x
    apply (TopCat.toSSetObjEquiv (TopCat.of (Ω X b)) q).injective
    ext t : 1
    exact loop_ext fun s => actZero X t (asPath (ev (A := Ω X a) x t) s)
  base := by
    intro q a b i
    apply (TopCat.toSSetObjEquiv (TopCat.of (Ω X b)) q).injective
    ext t : 1
    exact loop_ext fun _ => actBase X i t
  ident := by
    intro q a x
    apply (TopCat.toSSetObjEquiv (TopCat.of (Ω X a)) q).injective
    ext t : 1
    exact loop_ext fun s => actIdent X t (asPath (ev (A := Ω X a) x t) s)
  comp := by
    intro q a b c i j k h x
    apply (TopCat.toSSetObjEquiv (TopCat.of (Ω X c)) q).injective
    ext t : 1
    exact loop_ext fun s => actComp X i j k h t (asPath (ev (A := Ω X a) x t) s)

variable {X} {Y Z : SimSpec.{u}}

def loopOn (f : X ⟶ Y) : loopObj X ⟶ loopObj Y :=
  (show Hom _ _ from
    { app := fun n => TopCat.toSSet.map (TopCat.ofHom (loopMap (levelMap f n)).hom)
      pt := by
        intro n q
        apply (TopCat.toSSetObjEquiv (TopCat.of (Ω Y n)) q).injective
        ext t : 1
        exact (loopMap (levelMap f n)).point_eq
      nat := by
        intro q a b i x
        apply (TopCat.toSSetObjEquiv (TopCat.of (Ω Y b)) q).injective
        ext t : 1
        exact loop_ext fun s => actNatural X f i t (asPath (ev (A := Ω X a) x t) s) })

def loopFunctor : SimSpec.{u} ⥤ SimSpec.{u} where
  obj := loopObj
  map := loopOn
  map_id X := by
    apply Hom.ext
    funext n
    ext q x
    apply (TopCat.toSSetObjEquiv (TopCat.of (Ω X n)) q).injective
    ext t : 1
    exact loop_ext fun s => ConcreteCategory.congr_hom ((realizationAt n).map_id X)
      (asPath (ev (A := Ω X n) x t) s)
  map_comp := by
    intro X Y Z f g
    apply Hom.ext
    funext n
    ext q x
    apply (TopCat.toSSetObjEquiv (TopCat.of (Ω Z n)) q).injective
    ext t : 1
    exact loop_ext fun s => ConcreteCategory.congr_hom ((realizationAt n).map_comp f g)
      (asPath (ev (A := Ω X n) x t) s)

open private loopMap_weak from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.QuillenLocalization
open KTheoryFoundations.Topology

lemma loopWeak {f : X ⟶ Y} (h : levelWeak f) : levelWeak (loopFunctor.map f) := by
  intro n
  apply (singularWeak (TopCat.ofHom (loopMap (levelMap f n)).hom)).mpr
  let b : KTheoryFoundations.TopologyModelSpec.BasedMap
      (space (X.level n)).point (space (Y.level n)).point :=
    ⟨(levelMap f n).hom,(levelMap f n).point_eq⟩
  exact (whiteheadCompatibility _).mp
    (loopMap_weak b ((whiteheadCompatibility _).mpr (h n)))

def delta (X : SimSpec.{u}) : X ⟶ loopFunctor.obj (sh.obj X) :=
  (show Hom _ _ from
    { app := fun n => sSetTopAdj.unit.app (X.level n).obj ≫
        TopCat.toSSet.map (TopCat.ofHom (loopStructure X n))
      pt := by
        intro n q
        apply (TopCat.toSSetObjEquiv (TopCat.of (Ω X (n+1))) q).injective
        ext t : 1
        change loopStructure X n (ev (A := Realization.V X n)
          ((sSetTopAdj.unit.app (X.level n).obj).app q _) t) = (Ω X (n+1)).point
        rw [Realization.unitEval,chart_pt]
        exact loop_ext (loop_point X n)
      nat := by
        intro q a b i x
        apply (TopCat.toSSetObjEquiv (TopCat.of (Ω X (b+1))) q).injective
        ext t : 1
        change loopStructure X b (ev (A := Realization.V X b)
          ((sSetTopAdj.unit.app (X.level b).obj).app q (X.act i x)) t) =
          loopMap (onLayer X 0 (up i) t) (loopStructure X a (ev (A := Realization.V X a)
            ((sSetTopAdj.unit.app (X.level a).obj).app q x) t))
        rw [Realization.unitEval,Realization.unitEval,← actSelf]
        exact loop_ext fun s => (circleSquare X i t s _).symm })

lemma deltaWeak (h : omega X) : levelWeak (delta X) := by
  intro n
  have hw := omegaRealization LoopProof.loopComparison X h n
  change weak (sSetTopAdj.unit.app (X.level n).obj ≫ TopCat.toSSet.map (TopCat.ofHom (loopStructure X n)))
  unfold weak
  rw [Functor.map_comp,TopCat.hom_comp]
  exact (HWeakLaws.twoOfThree _ _).1 (Realization.ηWeak X n)
    ((singularWeak (TopCat.ofHom (loopStructure X n))).mpr hw)

lemma deltaNat (f : X ⟶ Y) : f ≫ delta Y = delta X ≫ loopFunctor.map (sh.map f) := by
  apply Hom.ext
  funext n
  ext q x
  apply (TopCat.toSSetObjEquiv (TopCat.of (Ω Y (n+1))) q).injective
  ext t : 1
  change loopStructure Y n (ev (A := Realization.V Y n)
    ((sSetTopAdj.unit.app (Y.level n).obj).app q (((show Hom _ _ from f).app n).app q x)) t) =
    loopMap (levelMap f (n+1)) (loopStructure X n (ev (A := Realization.V X n)
      ((sSetTopAdj.unit.app (X.level n).obj).app q x) t))
  rw [Realization.unitEval,Realization.unitEval,← level_chart]
  exact loop_ext fun s => ((R.map f).hom.commute n s _).symm
end IndexGeometry.TOP05.PermutationUnit.Deloop

namespace IndexGeometry.TOP05.PermutationUnit.Deloop
open OrthogonalSpec ConvolutionSpec PermutationSpec PermutationRestriction
open PermutationRestriction.ParameterAction StableTests.Tower
open scoped Simplicial OnePoint unitInterval
universe u
variable {X Y Z : SimSpec.{u}}
set_option maxHeartbeats 800000


open Localization

abbrev Q := levelWeak.{u}.Q

def derived (F : SimSpec.{u} ⥤ SimSpec.{u})
    (h : ∀ ⦃X Y⦄ ⦃f : X ⟶ Y⦄, levelWeak f → levelWeak (F.map f)) :=
  Construction.lift (F ⋙ Q) (W := levelWeak) (fun _ _ f hf => levelWeak.Q_inverts _ (h hf))

abbrev S := derived.{u} sh (fun _ _ _ => shWeak)
abbrev L := derived.{u} loopFunctor (fun _ _ _ => loopWeak)

lemma derived_map (F : SimSpec.{u} ⥤ SimSpec.{u})
    (h : ∀ ⦃X Y⦄ ⦃f : X ⟶ Y⦄, levelWeak f → levelWeak (F.map f)) (f : X ⟶ Y) :
    (derived F h).map (Q.map f) = Q.map (F.map f) :=
  Functor.congr_hom (Construction.fac (F ⋙ Q) (W := levelWeak)
    (fun _ _ _ hf => levelWeak.Q_inverts _ (h hf))) f



section
variable (F : SimSpec.{u} ⥤ SimSpec.{u})
    (h : ∀ ⦃X Y⦄ ⦃f : X ⟶ Y⦄, levelWeak f → levelWeak (F.map f))

def dm (f : Q.obj X ⟶ Q.obj Y) : Q.obj (F.obj X) ⟶ Q.obj (F.obj Y) := (derived F h).map f
lemma dm_comp (f : Q.obj X ⟶ Q.obj Y) (g : Q.obj Y ⟶ Q.obj Z) :
    dm F h (f ≫ g) = dm F h f ≫ dm F h g := (derived F h).map_comp f g
lemma dm_id : dm F h (𝟙 (Q.obj X)) = 𝟙 _ := (derived F h).map_id _
lemma dm_iso (f : Q.obj X ⟶ Q.obj Y) [IsIso f] : IsIso (dm F h f) := (derived F h).map_isIso f
lemma dm_map (f : X ⟶ Y) : dm F h (Q.map f) = Q.map (F.map f) := derived_map F h f
end
def sm (f : Q.obj X ⟶ Q.obj Y) : Q.obj (sh.obj X) ⟶ Q.obj (sh.obj Y) := dm sh (fun _ _ _ => shWeak) f
def lm (f : Q.obj X ⟶ Q.obj Y) : Q.obj (loopFunctor.obj X) ⟶ Q.obj (loopFunctor.obj Y) := dm loopFunctor (fun _ _ _ => loopWeak) f
lemma sm_comp (f : Q.obj X ⟶ Q.obj Y) (g : Q.obj Y ⟶ Q.obj Z) :
    sm (f ≫ g) = sm f ≫ sm g := dm_comp _ _ f g
lemma lm_comp (f : Q.obj X ⟶ Q.obj Y) (g : Q.obj Y ⟶ Q.obj Z) :
    lm (f ≫ g) = lm f ≫ lm g := dm_comp _ _ f g
lemma sm_id : sm (𝟙 (Q.obj X)) = 𝟙 _ := dm_id _ _
lemma lm_id : lm (𝟙 (Q.obj X)) = 𝟙 _ := dm_id _ _
lemma sm_iso (f : Q.obj X ⟶ Q.obj Y) [IsIso f] : IsIso (sm f) := dm_iso _ _ f
lemma lm_iso (f : Q.obj X ⟶ Q.obj Y) [IsIso f] : IsIso (lm f) := dm_iso _ _ f
lemma S_map (f : X ⟶ Y) : sm (Q.map f) = Q.map (sh.map f) := dm_map _ _ f
lemma L_map (f : X ⟶ Y) : lm (Q.map f) = Q.map (loopFunctor.map f) := dm_map _ _ f

lemma natural (f : Q.obj X ⟶ Q.obj Y) :
    f ≫ Q.map (delta Y) = Q.map (delta X) ≫ lm (sm f) := by
  let T : StructuredArrow (Q.obj X) Q → Prop := fun a =>
    a.hom ≫ Q.map (delta a.right) = Q.map (delta X) ≫ lm (sm a.hom)
  have base {A B : SimSpec.{u}} (g : A ⟶ B) :
      Q.map g ≫ Q.map (delta B) = Q.map (delta A) ≫ lm (sm (Q.map g)) := by
    rw [S_map,L_map,← Q.map_comp,← Q.map_comp,deltaNat]
  apply induction_structuredArrow Q levelWeak T _ _ _ (StructuredArrow.mk f)
  · change 𝟙 _ ≫ Q.map (delta X) = Q.map (delta X) ≫ lm (sm (𝟙 _))
    rw [sm_id,lm_id,Category.id_comp,Category.comp_id]
  · intro A B g a ha
    change a ≫ Q.map (delta A) = _ at ha
    change (a ≫ Q.map g) ≫ Q.map (delta B) = Q.map (delta X) ≫ lm (sm (a ≫ Q.map g))
    rw [Category.assoc,base,← Category.assoc,ha,sm_comp,lm_comp,Category.assoc]
    rfl
  · intro A B g hg a ha
    let b := a ≫ (isoOfHom Q levelWeak g hg).inv
    have hb : b ≫ Q.map g = a := by simp [b]
    have := levelWeak.Q_inverts _ hg
    change a ≫ Q.map (delta B) = Q.map (delta X) ≫ lm (sm a) at ha
    change b ≫ Q.map (delta A) = Q.map (delta X) ≫ lm (sm b)
    have := sm_iso (Q.map g)
    have := lm_iso (sm (Q.map g))
    rw [← cancel_mono (lm (sm (Q.map g))),Category.assoc,← base,← Category.assoc,hb,
      ha,Category.assoc,← lm_comp,← sm_comp,hb]

/-- A factorization of the adjoint structure map through loops on another spectrum. -/
structure Factor (X T : SimSpec.{u}) where
  out : T ⟶ sh.obj X
  into : Q.obj X ⟶ Q.obj (loopFunctor.obj T)
  eq : into ≫ Q.map (loopFunctor.map out) = Q.map (delta X)

variable {T V : SimSpec.{u}}

def forward (a : Factor X T) (f : Q.obj X ⟶ Q.obj Z) :
    Q.obj T ⟶ Q.obj (sh.obj Z) := Q.map a.out ≫ sm f

def back (a : Factor X T) (h : omega Z) (g : Q.obj T ⟶ Q.obj (sh.obj Z)) :
    Q.obj X ⟶ Q.obj Z :=
  a.into ≫ lm g ≫ (isoOfHom Q levelWeak _ (deltaWeak h)).inv

lemma back_forward (a : Factor X T) (h : omega Z) (f : Q.obj X ⟶ Q.obj Z) :
    back a h (forward a f) = f := by
  unfold back forward
  rw [lm_comp,L_map,← Category.assoc,← Category.assoc,a.eq,
    ← natural,Category.assoc]
  simp

theorem reflect (a : Factor X T) (b : Factor Y V) (f : X ⟶ Y) (g : T ⟶ V)
    (ho : a.out ≫ sh.map f = g ≫ b.out)
    (hi : Q.map f ≫ b.into = a.into ≫ Q.map (loopFunctor.map g)) (hg : stable g) : stable f := by
  intro Z hz
  have hn (k : Q.obj Y ⟶ Q.obj Z) :
      forward a (Q.map f ≫ k) = Q.map g ≫ forward b k := by
    unfold forward
    rw [sm_comp,S_map,← Category.assoc,← Q.map_comp,ho,Q.map_comp,Category.assoc]
  have hm (k : Q.obj V ⟶ Q.obj (sh.obj Z)) :
      back a hz (Q.map g ≫ k) = Q.map f ≫ back b hz k := by
    unfold back
    rw [lm_comp,L_map,← Category.assoc,← Category.assoc,← hi,
      Category.assoc,Category.assoc]
  specialize hg _ (shOmega Z hz)
  constructor
  · intro k l e
    have eq : forward b k = forward b l := hg.injective
      ((hn k).symm.trans ((congrArg (forward a) e).trans (hn l)))
    simpa only [back_forward] using congrArg (back b hz) eq
  · intro k
    obtain ⟨l,hl⟩ := hg.surjective (forward a k)
    exact ⟨back b hz l,(hm l).symm.trans ((congrArg (back a hz) hl).trans
      (back_forward a hz k))⟩

end IndexGeometry.TOP05.PermutationUnit.Deloop

namespace IndexGeometry.TOP05.PermutationUnit
open OrthogonalSpec ConvolutionSpec PermutationSpec PermutationUnitSpec
universe u

def plus (K : SSet.{u}) : Based.{u} where
  obj := {
    obj q := Option (K.obj q)
    map f := TypeCat.ofHom (Option.map (K.map f))
    map_id := by
      intro q
      apply ConcreteCategory.hom_ext; intro x
      change Option.map (K.map (𝟙 q)) x = x
      rw [K.map_id]
      cases x <;> rfl
    map_comp := by
      intro p q r f g
      apply ConcreteCategory.hom_ext; intro x
      change Option.map (K.map (f ≫ g)) x = Option.map (K.map g) (Option.map (K.map f) x)
      rw [K.map_comp]
      cases x <;> rfl }
  pt _ := none
  nat _ := rfl

def extendPlus {K : SSet.{u}} (B : Based.{u}) (g : K ⟶ B.obj) :
    (plus K).obj ⟶ B.obj where
  app q := TypeCat.ofHom fun x => Option.elim x (B.pt q) (g.app q)
  naturality := by
    intro p q f
    ext x
    change Option.elim (Option.map (K.map f) x) (B.pt q) (g.app q) =
      B.obj.map f (Option.elim x (B.pt p) (g.app p))
    cases x with
    | none => exact (B.nat f).symm
    | some x => exact ConcreteCategory.congr_hom (g.naturality f) x

def incPlus (K : SSet.{u}) : K ⟶ (plus K).obj where
  app _ := TypeCat.ofHom some
  naturality := by intros; rfl

def freePlus {m : ℕ} {G : SSet.{u} ⥤ SimSpec.{u}} (a : G ⊣ evaluate m) (K : SSet.{u}) :
    Pointed.Free m (plus K) where
  obj := G.obj K
  gen := extendPlus ((G.obj K).level m) (a.unit.app K)
  pt _ := rfl
  unique := by
    intro X f g h
    apply (a.homEquiv K X).injective
    rw [a.homEquiv_unit,a.homEquiv_unit]
    apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; intro x
    have e := NatTrans.congr_app h q
    exact ConcreteCategory.congr_hom e (show (plus K).obj.obj q from some x)
  exists_map := by
    intro X f hf
    let b := incPlus K ≫ f
    let g := (a.homEquiv K X).symm b
    have h : a.homEquiv K X g = b := Equiv.apply_symm_apply _ _
    rw [a.homEquiv_unit] at h
    refine ⟨g, ?_⟩
    apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; intro x
    change Option (K.obj q) at x
    cases x with
    | none => exact ((show Hom _ _ from g).pt m q).trans (hf q).symm
    | some x => exact ConcreteCategory.congr_hom (NatTrans.congr_app h q) x

end IndexGeometry.TOP05.PermutationUnit

namespace IndexGeometry.TOP05.PermutationUnit
open OrthogonalSpec ConvolutionSpec PermutationSpec PermutationUnitSpec
open IndexGeometry.TOP05.PermutationUnit.Pointed Pointed.ZeroLevel
universe u
variable {P : SimSpec.{u} ⥤ Sp.{u}} (adj : P ⊣ U)

abbrev target (m : ℕ) (B : Based.{u}) := Enriched.F (realizedSpace B) m

theorem comparisonIff {m : ℕ} {B : Based.{u}} (A : Pointed.Free m B)
    (l : A.obj ⟶ U.obj (target m B))
    (hl : Pointed.Orth.eval A l = Enriched.generator (realizedSpace B) m) :
    stable (adj.unit.app A.obj) ↔ stable l := by
  let K := realizedSpace B
  let Y := Enriched.F K m
  let b := (adj.homEquiv A.obj Y).symm l
  have hb : adj.unit.app A.obj ≫ U.map b = l := (adj.homEquiv A.obj Y).apply_symm_apply l
  have he : Orth.equiv adj A Y b = Enriched.generator K m :=
    (congrArg (Orth.eval A) ((adj.homEquiv A.obj Y).apply_symm_apply l)).trans hl
  have bij (Z : Sp.{u}) : Function.Bijective (fun k : Y ⟶ Z => b ≫ k) := by
    let e := Orth.equiv adj A Z
    have eq : (fun k : Y ⟶ Z => e (b ≫ k)) =
        (Enriched.freeEquiv (K := K) (a := m) (X := Z)) := by
      funext k
      change Orth.equiv adj A Z (b ≫ k) = _
      rw [Orth.equivNat,he]
      rfl
    exact (Function.Bijective.of_comp_iff' e.bijective (fun k : Y ⟶ Z => b ≫ k)).mp
      (show Function.Bijective (fun k : Y ⟶ Z => e (b ≫ k)) by rw [eq]; exact Equiv.bijective _)
  obtain ⟨r,hr⟩ := (bij _).surjective (𝟙 _)
  change b ≫ r = _ at hr
  have : IsIso b := ⟨r,hr,(bij _).injective (by
    rw [← Category.assoc,hr,Category.id_comp,Category.comp_id])⟩
  rw [← hb]
  have h (Z : SimSpec.{u}) :
      Function.Bijective (fun k : levelWeak.Q.obj (U.obj Y) ⟶ levelWeak.Q.obj Z =>
        levelWeak.Q.map (U.map b) ≫ k) := by
    simpa [Iso.homCongr] using
      (Iso.homCongr (asIso (levelWeak.Q.map (U.map b))).symm (Iso.refl (levelWeak.Q.obj Z))).bijective
  have e (Z : SimSpec.{u}) :
      Function.Bijective (fun k : levelWeak.Q.obj (U.obj Y) ⟶ levelWeak.Q.obj Z =>
        levelWeak.Q.map (adj.unit.app A.obj ≫ U.map b) ≫ k) ↔
      Function.Bijective (fun k : levelWeak.Q.obj (U.obj (P.obj A.obj)) ⟶ levelWeak.Q.obj Z =>
        levelWeak.Q.map (adj.unit.app A.obj) ≫ k) := by
    simp only [Functor.map_comp,Category.assoc]
    exact Function.Bijective.of_comp_iff _ (h Z)
  exact ⟨fun H Z hz => (e Z).mpr (H Z hz), fun H Z hz => (e Z).mp (H Z hz)⟩

def Descent : Prop :=
  ∀ (m : ℕ) (B : Based.{u}) (A : Pointed.Free m B)
    (T : Pointed.Free m (Suspension.obj B)),
    stable (adj.unit.app T.obj) → stable (adj.unit.app A.obj)

theorem freeOfDescent (desc : Descent adj)
    (kan : ∀ A : Sp.{u}, ∀ n, SSet.KanComplex ((singular A).level n).obj)
    (F : ℕ → SSet.{u} ⥤ SimSpec.{u}) (a : ∀ m, F m ⊣ evaluate m)
    [HasColimitsOfSize.{u,u} SimSpec.{u}] (m : ℕ) (K : SSet.{u}) :
    stable (adj.unit.app ((F m).obj K)) := by
  suffices ∀ (B : Based.{u}) (A : Pointed.Free m B), stable (adj.unit.app A.obj) from
    this _ (freePlus (a m) K)
  induction m with
  | zero => exact fun _ A => unitZero A adj
  | succ n ih =>
    intro B A
    obtain ⟨D⟩ := nonemptyFree (a n) B
    obtain ⟨T⟩ := nonemptyFree (a (n+1)) (Suspension.obj B)
    exact desc _ B A T ((Suspension.unitShift adj B D kan T).mpr (ih B D))

end IndexGeometry.TOP05.PermutationUnit

namespace IndexGeometry.TOP05.PermutationUnit.Deloop
open OrthogonalSpec ConvolutionSpec PermutationSpec PermutationRestriction PermutationUnitSpec
open JointGeometry.CWReplacement Realize IndexGeometry.TOP05.PermutationUnit.Pointed JointGeometry.CWReplacement.Specs JointTopology.Homotopy
open scoped unitInterval
universe u
variable {m : ℕ} {B : Based.{u}} (A : Pointed.Free m B)
    (T : Pointed.Free m (Suspension.obj B))

def insert : BasedMap (space B) (Ω T.obj m) :=
  adjoint ((genMap T).comp (Suspension.backward B))

set_option maxHeartbeats 1000000 in
theorem sourceFactor :
    ∃ (a : Factor A.obj T.obj) (i : A.obj ⟶ loopFunctor.obj T.obj),
      a.into = Q.map i ∧
      T.gen ≫ (evaluate m).map a.out = Suspension.attach B A ∧
      A.gen ≫ (evaluate m).map i =
        sSetTopAdj.homEquiv B.obj (Ω T.obj m).space (TopCat.ofHom (insert T).hom) := by
  obtain ⟨o,ho⟩ := T.exists_map (sh.obj A.obj) (Suspension.attach B A) (Suspension.attachPt B A)
  obtain ⟨i,hi⟩ := liftBased A (loopFunctor.obj T.obj) (Ω T.obj m) rfl (insert T)
  have hi' := eq_of_heq hi
  suffices e : i ≫ loopFunctor.map o = delta A.obj by
    exact ⟨⟨o,Q.map i,by rw [← Q.map_comp,e]⟩,i,rfl,ho,hi'⟩
  apply A.unique
  erw [Functor.map_comp, ← Category.assoc, hi']
  change sSetTopAdj.homEquiv B.obj (Ω T.obj m).space (TopCat.ofHom (insert T).hom) ≫ TopCat.toSSet.map
      (TopCat.ofHom (loopMap (levelMap o m)).hom) =
    A.gen ≫ (sSetTopAdj.unit.app (A.obj.level m).obj ≫
      TopCat.toSSet.map (TopCat.ofHom (loopStructure A.obj m)))
  erw [← sSetTopAdj.homEquiv_naturality_right, ← Category.assoc,
    sSetTopAdj.unit.naturality, Category.assoc]
  rw [sSetTopAdj.homEquiv_unit]
  apply congrArg (_ ≫ ·)
  erw [← TopCat.toSSet.map_comp]
  apply congrArg TopCat.toSSet.map
  apply TopCat.ext; intro x
  apply loop_ext
  intro s
  have e := Suspension.attachChart B A s x
  erw [← ho, SSet.toTop.map_comp] at e
  exact e

end IndexGeometry.TOP05.PermutationUnit.Deloop

namespace IndexGeometry.TOP05.PermutationUnit.Deloop
open OrthogonalSpec ConvolutionSpec PermutationSpec PermutationRestriction PermutationUnitSpec
open JointGeometry.CWReplacement Realize JointGeometry.CWReplacement.Specs JointTopology.Homotopy
open StableTests.Tower ParameterAction
open scoped unitInterval OnePoint
universe u
set_option maxHeartbeats 700000
variable (Y : Sp.{u})

def next : Sp.{u} :=
  ⟨⟨fun n => Y.val.level (n+1), fun j x => Y.val.act (shift j) x⟩, {
    convenient := fun n => Y.property.convenient (n+1)
    continuous := fun m n => (Y.property.continuous (m+1) (n+1)).comp
      ((shift_continuous.comp continuous_fst).prodMk continuous_snd)
    infinity := fun m n x => Y.property.infinity (m+1) (n+1) x
    based := fun j => Y.property.based (shift j)
    identity := by
      intro n x
      change Y.val.act (shift (unit n)) x = x
      rw [shift_unit,Y.property.identity]
    composition := by
      intro l m n j i x
      change Y.val.act (shift (compose j i)) x = _
      rw [shift_comp,Y.property.composition]
      }⟩

abbrev OL (n : ℕ) := loops (Y.val.level n)

def actual : SimSpec.{u} where
  level n := singularLevel (OL Y n)
  act := fun {q a b} i x => pack (A := OL Y b)
    ⟨fun t => loopMap (StableTests.Tower.act Y 0 (i.val t)) (ev (A := OL Y a) x t), by
      apply (Path.continuous_uncurry_iff (g := fun t =>
        asPath (loopMap (StableTests.Tower.act Y 0 (i.val t)) (ev (A := OL Y a) x t)))).mp
      have h := Path.continuous_uncurry_iff.mpr (ev (A := OL Y a) x).continuous
      exact (Y.property.continuous a b).comp ((i.val.continuous.comp continuous_fst).prodMk h)⟩
  nat _ _ _ := rfl
  zero := by
    intro q a b x
    apply (TopCat.toSSetObjEquiv (TopCat.of (OL Y b)) q).injective
    ext t : 1
    exact loop_ext fun s => Y.property.infinity a b (asPath (ev (A := OL Y a) x t) s)
  base := by
    intro q a b i
    apply (TopCat.toSSetObjEquiv (TopCat.of (OL Y b)) q).injective
    ext t : 1
    exact loop_ext fun _ => Y.property.based (i.val t)
  ident := by
    intro q a x
    apply (TopCat.toSSetObjEquiv (TopCat.of (OL Y a)) q).injective
    ext t : 1
    exact loop_ext fun s => Y.property.identity a (asPath (ev (A := OL Y a) x t) s)
  comp := by
    intro q a b c i j k h x
    apply (TopCat.toSSetObjEquiv (TopCat.of (OL Y c)) q).injective
    ext t : 1
    apply loop_ext
    intro s
    let z := asPath (ev (A := OL Y a) x t) s
    exact (congrArg (fun w => Y.val.act w z) (h t)).trans (Y.property.composition _ _ _)

def bridge : loopFunctor.obj (U.obj Y) ⟶ actual Y :=
  (show Hom _ _ from {
    app := fun n => TopCat.toSSet.map (TopCat.ofHom (loopMap (counitLevel (Y.val.level n))).hom)
    pt := by
      intro n q
      apply (TopCat.toSSetObjEquiv (TopCat.of (OL Y n)) q).injective
      ext t : 1
      exact (loopMap (counitLevel (Y.val.level n))).point_eq
    nat := by
      intro q a b i x
      apply (TopCat.toSSetObjEquiv (TopCat.of (OL Y b)) q).injective
      ext t : 1
      apply loop_ext
      intro s
      let z := asPath (ev (A := Ω (U.obj Y) a) x t) s
      have h := Realization.extendAct (A := Y) (𝟙 (U.obj Y)) i t z
      have he (n : ℕ) : Realization.extend (A := Y) (𝟙 (U.obj Y)) n = counitLevel (Y.val.level n) := by
        apply BasedMap.ext
        intro w
        exact congrArg (counitLevel (Y.val.level n)) (ConcreteCategory.congr_hom
          ((realizationAt n).map_id (U.obj Y)) w)
      rw [he,he] at h
      exact h })

open private loopMap_weak from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.QuillenLocalization
open KTheoryFoundations.Topology
lemma bridgeWeak : levelWeak (bridge Y) := by
  intro n
  let c := counitLevel (Y.val.level n)
  apply (singularWeak (TopCat.ofHom (loopMap c).hom)).mpr
  let b : KTheoryFoundations.TopologyModelSpec.BasedMap
      (space (singularLevel (Y.val.level n))).point (Y.val.level n).point :=
    ⟨c.hom,c.point_eq⟩
  exact (whiteheadCompatibility _).mp (loopMap_weak b
    ((whiteheadCompatibility _).mpr (Cellular.singularCounit.1 (Y.val.level n).space).2))


variable {Y} {Z : Sp.{u}}

def actualMap (p : Y ⟶ Z) : actual Y ⟶ actual Z :=
  (show Hom _ _ from {
    app := fun n => TopCat.toSSet.map (TopCat.ofHom (loopMap ((show Map _ _ from p).level n)).hom)
    pt := by
      intro n q
      apply (TopCat.toSSetObjEquiv (TopCat.of (OL Z n)) q).injective
      ext t : 1
      exact (loopMap ((show Map _ _ from p).level n)).point_eq
    nat := by
      intro q a b i x
      apply (TopCat.toSSetObjEquiv (TopCat.of (OL Z b)) q).injective
      ext t : 1
      exact loop_ext fun s => (show Map _ _ from p).natural (i.val t)
        (asPath (ev (A := OL Y a) x t) s) })

lemma bridgeNat (p : Y ⟶ Z) :
    bridge Y ≫ actualMap p = loopFunctor.map (U.map p) ≫ bridge Z := by
  apply Hom.ext
  funext n
  ext q x
  apply (TopCat.toSSetObjEquiv (TopCat.of (OL Z n)) q).injective
  ext t : 1
  apply loop_ext
  intro s
  exact ConcreteCategory.congr_hom
    (sSetTopAdj.counit.naturality (TopCat.ofHom ((show Map _ _ from p).level n).hom)).symm
    (asPath (ev (A := Ω (U.obj Y) n) x t) s)

end IndexGeometry.TOP05.PermutationUnit.Deloop
namespace IndexGeometry.TOP05.PermutationUnit.Deloop
open OrthogonalSpec ConvolutionSpec PermutationSpec PermutationRestriction PermutationUnitSpec
open JointGeometry.CWReplacement Realize JointGeometry.CWReplacement.Specs JointTopology.Homotopy
open StableTests.Tower ParameterAction Pointed.ZeroLevel
open IndexGeometry.TOP05.PermutationUnit.Pointed
open scoped unitInterval OnePoint
universe u
set_option maxHeartbeats 240000
variable {m : ℕ} {B : Based.{u}} {Z : Sp.{u}}

def cellLoop (m : ℕ) (B : Based.{u}) (h : BasedMap (space B) (OL Z m)) (n : ℕ) :
    BasedMap ((target m B).val.level n) (OL Z n) := by
  let g : ULift.{u} (J m n) × space B → OL Z n :=
    fun p => loopMap (StableTests.Tower.act Z 0 p.1.down) (h p.2)
  have hb (p : ULift.{u} (J m n) × space B) (e : p.1 = ⟨∞⟩ ∨ p.2 = (space B).point) :
      g p = (OL Z n).point := by
    unfold g
    rcases e with e|e
    · rw [e]
      exact loop_ext fun s => Z.property.infinity m n (asPath (h p.2) s)
    · rw [e,h.point_eq]
      exact (loopMap _).point_eq
  refine ⟨⟨Quot.lift g (fun p q e => (hb p e.1).trans (hb q e.2).symm), ?_⟩, hb _ (.inl rfl)⟩
  apply (Enriched.cellQ (realizedSpace B)).continuous_iff.mpr
  apply (Path.continuous_uncurry_iff (g := fun p : J m n × space B =>
    asPath (loopMap (StableTests.Tower.act Z 0 p.1) (h p.2)))).mp
  have hc := Path.continuous_uncurry_iff.mpr h.hom.continuous
  exact (Z.property.continuous m n).comp (continuous_fst.fst.prodMk
    (hc.comp (continuous_fst.snd.prodMk continuous_snd)))

def induce (m : ℕ) (B : Based.{u}) (h : BasedMap (space B) (OL Z m)) :
    U.obj (target m B) ⟶ actual Z :=
  (show Hom _ _ from {
    app := fun n => TopCat.toSSet.map (TopCat.ofHom (cellLoop m B h n).hom)
    pt := by
      intro n q
      apply (TopCat.toSSetObjEquiv (TopCat.of (OL Z n)) q).injective
      ext t : 1
      exact (cellLoop m B h n).point_eq
    nat := by
      intro q a b i x
      apply (TopCat.toSSetObjEquiv (TopCat.of (OL Z b)) q).injective
      ext t : 1
      apply loop_ext
      intro s
      let j := i.val t
      let y := ev (A := (target m B).val.level a) x t
      change asPath (cellLoop m B h b ((target m B).val.act j y)) s =
        Z.val.act j (asPath (cellLoop m B h a y) s)
      obtain ⟨⟨k,w⟩,hw⟩ := (Enriched.cellQ (realizedSpace B)).surjective y
      rw [← hw]
      exact Z.property.composition j k (asPath (h w) s) })

def seedLoop (m : ℕ) (B : Based.{u}) : BasedMap (space B) (OL (target m (Suspension.obj B)) m) :=
  adjoint ((Enriched.generator (realizedSpace (Suspension.obj B)) m).comp (Suspension.backward B))

variable (A : Pointed.Free m B) (T : Pointed.Free m (Suspension.obj B))
variable (f : A.obj ⟶ U.obj (target m B)) (g : T.obj ⟶ U.obj (target m (Suspension.obj B)))

theorem output (o : T.obj ⟶ sh.obj A.obj)
    (ho : T.gen ≫ (evaluate m).map o = Suspension.attach B A)
    (hf : Orth.eval A f = Enriched.generator (realizedSpace B) m)
    (hg : Orth.eval T g = Enriched.generator (realizedSpace (Suspension.obj B)) m) :
    ∃ p : target m (Suspension.obj B) ⟶ next (target m B),
      o ≫ sh.map f = g ≫ U.map p ∧
      ∀ x : space B, ∀ s : I,
      (show Map _ _ from p).level m (asPath (seedLoop m B x) s) =
        (target m B).val.act (circle m s) (Enriched.generator (realizedSpace B) m x) := by
  let Y := target m B
  let k : T.obj ⟶ U.obj (next Y) := o ≫ sh.map f
  obtain ⟨p,hp⟩ := (Enriched.freeEquiv (K := realizedSpace (Suspension.obj B))
    (a := m) (X := next Y)).surjective (Orth.eval T k)
  refine ⟨p, (Orth.evalBijective T (next Y)).injective ?_, ?_⟩
  · exact hp.symm.trans ((congrArg ((show Map _ _ from p).level m).comp hg.symm).trans (Orth.evalNat T g p).symm)
  intro x s
  have e := congrArg (fun l : BasedMap (space (Suspension.obj B)) ((next Y).val.level m) =>
    l (Suspension.backward B (suspMk (space B) s x))) hp
  refine e.trans ?_
  have h := Suspension.attachChart B A s x
  erw [← ho, SSet.toTop.map_comp] at h
  change counitLevel (Y.val.level (m+1)) (levelMap k m (genMap T (Suspension.backward B (suspMk (space B) s x)))) = _
  have hk : levelMap k m (genMap T (Suspension.backward B (suspMk (space B) s x))) =
      levelMap f (m+1) (structureMap A.obj m (suspMk _ s (genMap A x))) := by
    rw [← h]
    exact ConcreteCategory.congr_hom ((realizationAt m).map_comp o (sh.map f)) _
  rw [hk]
  have comm := (R.map f ≫ counit Y).hom.commute m s (genMap A x)
  exact comm.trans (congrArg (Y.val.act (circle m s))
    (congrArg (fun v : BasedMap (space B) (Y.val.level m) => v x) hf))

end IndexGeometry.TOP05.PermutationUnit.Deloop
namespace IndexGeometry.TOP05.PermutationUnit.Deloop
open OrthogonalSpec ConvolutionSpec PermutationSpec PermutationRestriction PermutationUnitSpec
open JointGeometry.CWReplacement Realize JointGeometry.CWReplacement.Specs JointTopology.Homotopy
open StableTests.Tower ParameterAction Pointed.ZeroLevel
open IndexGeometry.TOP05.PermutationUnit.Pointed
open scoped unitInterval OnePoint
universe u
set_option maxHeartbeats 800000
variable {m : ℕ} {B : Based.{u}} {Z : Sp.{u}}

lemma deltaEval (Y : Sp.{u}) (n : ℕ) {q : Deg} (x : (sing (Y.val.level n)).obj q)
    (t : D q) (s : I) :
    asPath (ev (A := OL (next Y) n)
      (((show Hom _ _ from (delta (U.obj Y) ≫ bridge (next Y))).app n).app q x) t) s =
      Y.val.act (circle n s) (ev (A := Y.val.level n) x t) := by
  change counitLevel (Y.val.level (n+1)) (asPath (loopStructure (U.obj Y) n
    (ev (A := Realization.V (U.obj Y) n)
      ((sSetTopAdj.unit.app ((U.obj Y).level n).obj).app q x) t)) s) = _
  erw [Realization.unitEval (U.obj Y) n x t]
  refine ((counit Y).hom.commute n s _).trans ?_
  exact congrArg (Y.val.act (circle n s)) (counit_chart _ _ _)

lemma factorEq (p : target m (Suspension.obj B) ⟶ next (target m B))
    (hp : ∀ x : space B, ∀ s : I,
      (show Map _ _ from p).level m (asPath (seedLoop m B x) s) =
        (target m B).val.act (circle m s) (Enriched.generator (realizedSpace B) m x)) :
    induce m B (seedLoop m B) ≫ actualMap p =
      delta (U.obj (target m B)) ≫ bridge (next (target m B)) := by
  let Y := target m B
  let Z := target m (Suspension.obj B)
  apply Hom.ext
  funext n
  ext q x
  apply (TopCat.toSSetObjEquiv (TopCat.of (OL (next Y) n)) q).injective
  ext t : 1
  apply loop_ext
  intro s
  refine Eq.trans ?_ (deltaEval Y n x t s).symm
  let y := ev (A := Y.val.level n) x t
  change (show Map _ _ from p).level n (asPath (cellLoop m B (seedLoop m B) n y) s) =
    Y.val.act (circle n s) y
  obtain ⟨⟨j,w⟩,hw⟩ := (Enriched.cellQ (realizedSpace B)).surjective y
  rw [← hw]
  refine ((show Map _ _ from p).natural j (asPath (seedLoop m B w) s)).trans ?_
  refine (congrArg ((next Y).val.act j) (hp w s)).trans ?_
  change Y.val.act (shift j) (Y.val.act (circle m s) (Enriched.generator (realizedSpace B) m w)) =
    Y.val.act (circle n s) (Enriched.cell (realizedSpace B) j w)
  erw [← Y.property.composition,shift_circle,Y.property.composition]
  change Y.val.act (circle n s) (Enriched.cell (realizedSpace B) (compose j (unit m)) w) = _
  erw [compose_unit]
end IndexGeometry.TOP05.PermutationUnit.Deloop

namespace IndexGeometry.TOP05.PermutationUnit.Deloop
open OrthogonalSpec ConvolutionSpec PermutationSpec PermutationRestriction PermutationUnitSpec
open JointGeometry.CWReplacement Realize JointGeometry.CWReplacement.Specs JointTopology.Homotopy
open StableTests.Tower ParameterAction Pointed.ZeroLevel
open IndexGeometry.TOP05.PermutationUnit.Pointed
open scoped unitInterval OnePoint
universe u
set_option maxHeartbeats 450000
variable {m : ℕ} {B : Based.{u}}
variable (A : Pointed.Free m B) (T : Pointed.Free m (Suspension.obj B))
variable (f : A.obj ⟶ U.obj (target m B)) (g : T.obj ⟶ U.obj (target m (Suspension.obj B)))

def asTop {C D : BasedSpace.{u}} (b : BasedMap C D) : C.space ⟶ D.space := TopCat.ofHom b.hom

lemma innerSquare (i : A.obj ⟶ loopFunctor.obj T.obj)
    (hi : A.gen ≫ (evaluate m).map i =
        sSetTopAdj.homEquiv B.obj (Ω T.obj m).space (TopCat.ofHom (insert T).hom))
    (hf : Orth.eval A f = Enriched.generator (realizedSpace B) m)
    (hg : Orth.eval T g = Enriched.generator (realizedSpace (Suspension.obj B)) m) :
    f ≫ induce m B (seedLoop m B) =
      i ≫ loopFunctor.map g ≫ bridge (target m (Suspension.obj B)) := by
  let Y := target m B
  let Z := target m (Suspension.obj B)
  have h : A.gen ≫ (evaluate m).map f = sSetTopAdj.homEquiv B.obj (Y.val.level m).space
      (asTop (Enriched.generator (realizedSpace B) m)) := by
    erw [← hf,asTop,Orth.eval_eq,Equiv.apply_symm_apply]
    rfl
  apply A.unique
  erw [Functor.map_comp,← Category.assoc,h, (evaluate m).map_comp i, ← Category.assoc,hi]
  let H := seedLoop m B
  change sSetTopAdj.homEquiv B.obj (Y.val.level m).space
      (asTop (Enriched.generator (realizedSpace B) m)) ≫
      TopCat.toSSet.map (asTop (cellLoop m B H m)) =
    sSetTopAdj.homEquiv B.obj (Ω T.obj m).space (TopCat.ofHom (insert T).hom) ≫
      TopCat.toSSet.map (TopCat.ofHom (loopMap (levelMap g m)).hom) ≫
      TopCat.toSSet.map (TopCat.ofHom (loopMap (counitLevel (Z.val.level m))).hom)
  erw [← sSetTopAdj.homEquiv_naturality_right, ← Category.assoc,
    ← sSetTopAdj.homEquiv_naturality_right, ← sSetTopAdj.homEquiv_naturality_right]
  apply congrArg (sSetTopAdj.homEquiv B.obj (OL Z m).space)
  apply TopCat.ext
  intro x
  apply loop_ext
  intro s
  refine (Z.property.identity m (asPath (H x) s)).trans ?_
  exact (congrArg (fun v : BasedMap (space (Suspension.obj B)) (Z.val.level m) =>
    v (Suspension.backward B (suspMk (space B) s x))) hg).symm

end IndexGeometry.TOP05.PermutationUnit.Deloop

namespace IndexGeometry.TOP05.PermutationUnit
open OrthogonalSpec ConvolutionSpec PermutationSpec PermutationUnitSpec
open IndexGeometry.TOP05.PermutationUnit.Pointed
open Pointed.ZeroLevel
universe u
namespace Deloop
theorem viaBridge {X T Y V C D : SimSpec.{u}} (a : Factor X T)
    (i : X ⟶ loopFunctor.obj T) (hi : a.into = Q.map i)
    (f : X ⟶ Y) (g : T ⟶ V) (o : V ⟶ sh.obj Y)
    (j : Y ⟶ C) (b : loopFunctor.obj V ⟶ C) (d : loopFunctor.obj (sh.obj Y) ⟶ D)
    (w : C ⟶ D) (hb : levelWeak b) (hd : levelWeak d)
    (hn : b ≫ w = loopFunctor.map o ≫ d)
    (he : j ≫ w = delta Y ≫ d)
    (ho : a.out ≫ sh.map f = g ≫ o)
    (hs : f ≫ j = i ≫ loopFunctor.map g ≫ b)
    (hg : stable g) : stable f := by
  have := levelWeak.Q_inverts _ hb
  have := levelWeak.Q_inverts _ hd
  let k := Q.map j ≫ inv (Q.map b)
  have e : k ≫ Q.map b = Q.map j := by simp [k]
  have eq : k ≫ Q.map (loopFunctor.map o) = Q.map (delta Y) := by
    rw [← cancel_mono (Q.map d), Category.assoc, ← Q.map_comp, ← hn,
      Q.map_comp, ← Category.assoc, e, ← Q.map_comp, he, Q.map_comp]
  apply reflect a ⟨o,k,eq⟩ f g ho _ hg
  change Q.map f ≫ k = a.into ≫ _
  rw [hi, ← cancel_mono (Q.map b), Category.assoc,e,← Q.map_comp,hs,
    Q.map_comp,Q.map_comp,Category.assoc]

theorem descend {P : SimSpec.{u} ⥤ Sp.{u}} (adj : P ⊣ U) : Descent adj := by
  intro m B A T ht
  obtain ⟨f,hf⟩ := (Orth.evalBijective A (target m B)).surjective (Enriched.generator (realizedSpace B) m)
  obtain ⟨g,hg⟩ := (Orth.evalBijective T (target m (Suspension.obj B))).surjective
    (Enriched.generator (realizedSpace (Suspension.obj B)) m)
  obtain ⟨a,i,hi,ho,hi'⟩ := sourceFactor A T
  obtain ⟨p,hop,hp⟩ := output A T f g a.out ho hf hg
  apply (comparisonIff adj A f hf).mpr
  exact viaBridge a i hi f g (U.map p) (induce m B (seedLoop m B))
    (bridge (target m (Suspension.obj B))) (bridge (next (target m B))) (actualMap p)
    (bridgeWeak _) (bridgeWeak _) (bridgeNat p) (factorEq p hp) hop
    (innerSquare A T f g i hi' hf hg) ((comparisonIff adj T g hg).mp ht)

end Deloop

theorem freeUnit : PermutationUnitSpec.freeUnit.{u} := by
  intro P adj kan _ F a col _ _ m K
  exact freeOfDescent adj (Deloop.descend adj) kan F a m K

end IndexGeometry.TOP05.PermutationUnit
