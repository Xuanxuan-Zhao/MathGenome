import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.MinimalKanFactorization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationTestAcyclic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationJoin
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationFiniteTests
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.HomologicalBarFiber
import Mathlib.CategoryTheory.Localization.StructuredArrow
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.KanHomotopyPullback
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationRestriction
import Mathlib.Topology.Homotopy.TopCat.ToSSet

noncomputable section
open CategoryTheory CategoryTheory.Limits Set Topology
namespace IndexGeometry.TOP05.PermutationUnit.Unions
open OrthogonalSpec ConvolutionSpec PermutationSpec
universe u

open TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open scoped Simplicial
open SSet.modelCategoryQuillen
open PermutationUnitSpec (evaluate)
open scoped Simplicial
open MorphismProperty

theorem trivialLevel {X Y : SimSpec.{u}} {f : X ⟶ Y}
    (hf : PermutationSpec.trivial f) : levelWeak f := by
  intro n
  apply JointTopology.Homotopy.HWeakLaws.ofHomotopyInverse
  apply KTheoryFoundations.KanHomotopyPullback.realization_homotopyInverse_of_rlp_monomorphisms
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨k⟩
  exact hf n k

def terminalOne : IsTerminal one.{u} :=
  IsTerminal.ofUniqueHom forgetPoint (by
    intro X f
    apply Hom.ext
    funext n
    ext q x
    exact Subsingleton.elim (α := PUnit) _ _)

theorem cofibrantOfInitial {O X : SimSpec.{u}} (h : IsInitial O) {f : O ⟶ X}
    (hf : PermutationSpec.trivial.llp f) : cofibrant X := by
  intro A B p hp g
  have := hf p hp
  have sq : CommSq (h.to A) f p g := ⟨h.hom_ext _ _⟩
  exact ⟨sq.lift,sq.fac_right⟩

namespace DerivedTests
open PermutationSpec (trivial)
open Localization

/-- Two strict maps identified by cancelling a projection with the
boundary lifting property. The witness object is allowed to vary. -/
def related {X Y : SimSpec.{u}} (f g : X ⟶ Y) : Prop :=
  ∃ (T D : SimSpec.{u}) (p : T ⟶ D) (a b : X ⟶ T) (k : T ⟶ Y),
    PermutationSpec.trivial p ∧ a ≫ p = b ≫ p ∧ a ≫ k = f ∧ b ≫ k = g

abbrev classes (X Y : SimSpec.{u}) := Quot (related (X := X) (Y := Y))

def strict (X : SimSpec.{u}) : SimSpec.{u} ⥤ Type u where
  obj Y := classes X Y
  map f := TypeCat.ofHom (Quot.lift (fun a => Quot.mk related (a ≫ f)) (by
    rintro a b ⟨T,D,p,x,y,k,hp,e,rfl,rfl⟩
    exact Quot.sound ⟨T,D,p,x,y,k ≫ f,hp,e,(Category.assoc ..).symm,(Category.assoc ..).symm⟩))
  map_id Y := by
    ext z
    induction z using Quot.inductionOn with
    | h a => exact congrArg (Quot.mk related) (Category.comp_id a)
  map_comp f g := by
    ext z
    induction z using Quot.inductionOn with
    | h a => exact congrArg (Quot.mk related) (Category.assoc a f g).symm

lemma cancelProjection {X Y Z : SimSpec.{u}} {p : Y ⟶ Z}
    (hp : PermutationSpec.trivial p) {f g : X ⟶ Y} (e : f ≫ p = g ≫ p) :
    Quot.mk related f = Quot.mk related g :=
  Quot.sound ⟨Y,Z,p,f,g,𝟙 _,hp,e,Category.comp_id _,Category.comp_id _⟩

variable (cover : ∀ T : SimSpec.{u}, ∃ (A : SimSpec.{u}) (p : A ⟶ T),
    cofibrant A ∧ PermutationSpec.trivial p)

include cover in
theorem strictTrivial {X Y Z : SimSpec.{u}} (hx : cofibrant X) (p : Y ⟶ Z)
    (hp : PermutationSpec.trivial p) : IsIso ((strict X).map p) := by
  choose lift fac using hx p hp
  have sound (f g : X ⟶ Z) (e : related f g) :
      Quot.mk related (lift f) = Quot.mk related (lift g) := by
    obtain ⟨T,D,q,a,b,k,hq,h,rfl,rfl⟩ := e
    obtain ⟨A,r,ha,hr⟩ := cover T
    obtain ⟨x,hx'⟩ := hx r hr a
    obtain ⟨y,hy'⟩ := hx r hr b
    obtain ⟨l,hl⟩ := ha p hp (r ≫ k)
    have hcomp : PermutationSpec.trivial (r ≫ q) := by
      intro n m
      have := hr n m
      have := hq n m
      exact inferInstanceAs (HasLiftingProperty ∂Δ[m].ι
        ((show Hom _ _ from r).app n ≫ (show Hom _ _ from q).app n))
    calc
      _ = Quot.mk related (x ≫ l) := cancelProjection hp (by
        rw [fac, Category.assoc,hl,← Category.assoc,hx'])
      _ = Quot.mk related (y ≫ l) := Quot.sound
        ⟨A,D,r ≫ q,x,y,l,hcomp,by rw [← Category.assoc,← Category.assoc,hx',hy',h],rfl,rfl⟩
      _ = _ := cancelProjection hp (by rw [fac, Category.assoc,hl,← Category.assoc,hy'])
  let invP : (strict X).obj Z ⟶ (strict X).obj Y :=
    TypeCat.ofHom (Quot.lift (fun f => Quot.mk related (lift f)) sound)
  refine ⟨⟨invP,?_,?_⟩⟩
  · ext z
    exact Quot.inductionOn z fun f => cancelProjection hp (fac (f ≫ p))
  · ext z
    exact Quot.inductionOn z fun f => congrArg (Quot.mk related) (fac f)

/-- Postcompose by a replacement that turns level equivalences into
spans of boundary-trivial maps. -/
def spans (R : SimSpec.{u} ⥤ SimSpec.{u}) : Prop :=
  ∀ {Y Z : SimSpec.{u}} (f : Y ⟶ Z), levelWeak f →
    ∃ (T : SimSpec.{u}) (a : R.obj Y ⟶ T) (b : T ⟶ R.obj Y) (p : T ⟶ R.obj Z),
      a ≫ b = 𝟙 _ ∧ a ≫ p = R.map f ∧ PermutationSpec.trivial b ∧ PermutationSpec.trivial p

include cover in
theorem inverted {R : SimSpec.{u} ⥤ SimSpec.{u}} (hR : spans R)
    {X : SimSpec.{u}} (hx : cofibrant X) : levelWeak.IsInvertedBy (R ⋙ strict X) := by
  intro Y Z f hf
  obtain ⟨T,a,b,p,hab,hap,hb,hp⟩ := hR f hf
  have := strictTrivial cover hx b hb
  have : IsIso ((strict X).map a) := by
    rw [← isIso_comp_right_iff _ ((strict X).map b),← Functor.map_comp,hab,(strict X).map_id]
    infer_instance
  change IsIso ((strict X).map (R.map f))
  rw [← hap,Functor.map_comp]
  have := strictTrivial cover hx p hp
  infer_instance

variable {R : SimSpec.{u} ⥤ SimSpec.{u}} (η : 𝟭 _ ⟶ R)
  (hη : ∀ Z, levelWeak (η.app Z)) (hR : spans R)

lemma related_map {X Y : SimSpec.{u}} {f g : X ⟶ Y} (h : related f g) :
    levelWeak.Q.map f = levelWeak.Q.map g := by
  obtain ⟨T,D,p,a,b,k,hp,e,rfl,rfl⟩ := h
  have := levelWeak.Q_inverts _ (trivialLevel hp)
  have eq : levelWeak.Q.map a = levelWeak.Q.map b := by
    rw [← cancel_mono (levelWeak.Q.map p),← Functor.map_comp,← Functor.map_comp,e]
  rw [Functor.map_comp,Functor.map_comp,eq]

def localize (X Y : SimSpec.{u}) : classes X Y → (levelWeak.Q.obj X ⟶ levelWeak.Q.obj Y) :=
  Quot.lift (fun f => levelWeak.Q.map f) fun _ _ => related_map

include cover hR hη in
theorem represent {X Y : SimSpec.{u}} (hx : cofibrant X)
    (g : levelWeak.Q.obj X ⟶ levelWeak.Q.obj Y) :
    ∃ f : X ⟶ R.obj Y, levelWeak.Q.map f = g ≫ levelWeak.Q.map (η.app Y) := by
  let L := levelWeak.{u}.Q
  let P : StructuredArrow (L.obj X) L → Prop := fun t =>
    ∃ f : X ⟶ R.obj t.right, L.map f = t.hom ≫ L.map (η.app t.right)
  apply induction_structuredArrow L levelWeak P _ _ _ (StructuredArrow.mk g)
  · exact ⟨η.app X,(Category.id_comp _).symm⟩
  · intro A B f a h
    obtain ⟨k,hk⟩ := h
    change L.map k = a ≫ L.map (η.app A) at hk
    refine ⟨k ≫ R.map f,?_⟩
    change L.map _ = (a ≫ L.map f) ≫ L.map (η.app B)
    rw [Functor.map_comp,hk,Category.assoc,Category.assoc,← L.map_comp,← L.map_comp,
      ← η.naturality]
    rfl
  · intro A B f hf a h
    obtain ⟨k,hk⟩ := h
    change L.map k = a ≫ L.map (η.app B) at hk
    obtain ⟨v,hv⟩ := ((isIso_iff_bijective _).mp (inverted cover hR hx f hf)).2
      (Quot.mk related k)
    obtain ⟨b,rfl⟩ := Quot.exists_rep v
    have e : L.map (b ≫ R.map f) = L.map k := congrArg (localize X (R.obj B)) hv
    have : IsIso (L.map (R.map f)) := by
      have := levelWeak.Q_inverts _ (hη A)
      have := levelWeak.Q_inverts _ (hη B)
      have := levelWeak.Q_inverts _ hf
      rw [← isIso_comp_left_iff (L.map (η.app A)),← L.map_comp,← η.naturality,L.map_comp]
      exact inferInstanceAs (IsIso (L.map f ≫ L.map (η.app B)))
    refine ⟨b,?_⟩
    change L.map b = (a ≫ (isoOfHom L levelWeak f hf).inv) ≫ L.map (η.app A)
    rw [← cancel_mono (L.map (R.map f)),← L.map_comp,e,hk,Category.assoc,← L.map_comp,
      ← η.naturality,L.map_comp]
    change _ = (a ≫ (isoOfHom L levelWeak f hf).inv) ≫ L.map f ≫ L.map (η.app B)
    simp

include cover hR in
theorem detect {X Y : SimSpec.{u}} (hx : cofibrant X) {f g : X ⟶ Y}
    (e : levelWeak.Q.map f = levelWeak.Q.map g) :
    Quot.mk related (f ≫ η.app Y) = Quot.mk related (g ≫ η.app Y) := by
  let F := R ⋙ strict X
  let hw := inverted cover hR hx
  have eq : F.map f = F.map g := by
    have n (k : X ⟶ Y) :
        (Construction.lift F hw).map (levelWeak.Q.map k) = F.map k :=
      Functor.congr_hom (Construction.fac F hw) k
    rw [← n,← n,e]
  have h : Quot.mk related (η.app X ≫ R.map f) = Quot.mk related (η.app X ≫ R.map g) :=
    ConcreteCategory.congr_hom eq (Quot.mk related (η.app X))
  rw [← η.naturality,← η.naturality] at h
  exact h

def restrict {X Y : SimSpec.{u}} (i : X ⟶ Y) (Z : SimSpec.{u}) :
    classes Y Z → classes X Z :=
  Quot.lift (fun f => Quot.mk related (i ≫ f)) (by
    rintro _ _ ⟨T,D,p,a,b,k,hp,e,rfl,rfl⟩
    exact Quot.sound ⟨T,D,p,i ≫ a,i ≫ b,k,hp,
      by rw [Category.assoc,Category.assoc,e],Category.assoc ..,Category.assoc ..⟩)

include cover hR hη in
theorem stableOfStrict {X Y : SimSpec.{u}} (i : X ⟶ Y)
    (hx : cofibrant X) (hy : cofibrant Y)
    (sur : ∀ Z, omega Z → Function.Surjective (restrict i (R.obj Z)))
    (inj : ∀ Z, omega Z → Function.Injective (restrict i (R.obj (R.obj Z)))) :
    stable i := by
  intro Z hz
  let L := levelWeak.{u}.Q
  have h₁ : IsIso (L.map (η.app Z)) := levelWeak.Q_inverts _ (hη _)
  constructor
  · intro a b e
    change L.map i ≫ a = L.map i ≫ b at e
    obtain ⟨f,hf⟩ := represent cover η hη hR hy a
    obtain ⟨g,hg⟩ := represent cover η hη hR hy b
    have w : L.map (i ≫ f) = L.map (i ≫ g) := by
      rw [L.map_comp,L.map_comp,hf,hg,← Category.assoc,← Category.assoc,e]
    have q : Quot.mk related (f ≫ η.app (R.obj Z)) =
        Quot.mk related (g ≫ η.app (R.obj Z)) := by
      apply inj Z hz
      change Quot.mk related (i ≫ f ≫ η.app (R.obj Z)) =
        Quot.mk related (i ≫ g ≫ η.app (R.obj Z))
      rw [← Category.assoc,← Category.assoc]
      exact detect cover η hR hx w
    have : IsIso (L.map (η.app (R.obj Z))) := levelWeak.Q_inverts _ (hη _)
    rw [← cancel_mono (L.map (η.app Z)),← hf,← hg,
      ← cancel_mono (L.map (η.app (R.obj Z))),← L.map_comp,← L.map_comp]
    exact congrArg (localize Y _) q
  · intro a
    obtain ⟨f,hf⟩ := represent cover η hη hR hx a
    obtain ⟨v,hv⟩ := sur Z hz (Quot.mk related f)
    obtain ⟨g,rfl⟩ := Quot.exists_rep v
    have e : L.map (i ≫ g) = L.map f := congrArg (localize X _) hv
    refine ⟨L.map g ≫ inv (L.map (η.app Z)),?_⟩
    change L.map i ≫ L.map g ≫ inv (L.map (η.app Z)) = a
    rw [← Category.assoc,← L.map_comp,e,hf,Category.assoc,IsIso.hom_inv_id,Category.comp_id]


/-- Extension of maps and of homotopies between extensions suffices for
bijectivity on strict classes. The quotient can involve a zigzag. -/
theorem bijectiveOfExtensions {X Y : SimSpec.{u}} (i : X ⟶ Y) (T : SimSpec.{u})
    (extend : ∀ a : X ⟶ T, ∃ b : Y ⟶ T, i ≫ b = a)
    (lift : ∀ a b : Y ⟶ T, related (i ≫ a) (i ≫ b) → related a b) :
    Function.Bijective (restrict i T) := by
  choose ext fac using extend
  let back : classes X T → classes Y T := Quot.lift (fun f => Quot.mk related (ext f))
    (fun f g e => Quot.sound (lift _ _ (by rw [fac,fac]; exact e)))
  constructor
  · have h : Function.LeftInverse back (restrict i T) := by
      intro a
      obtain ⟨f,rfl⟩ := Quot.exists_rep a
      apply Quot.sound
      apply lift
      rw [fac]
      exact ⟨T,T,𝟙 _,i ≫ f,i ≫ f,𝟙 _,by intro n k; exact inferInstanceAs (HasLiftingProperty ∂Δ[k].ι (𝟙 (T.level n).obj)),rfl,
        Category.comp_id _,Category.comp_id _⟩
    exact h.injective
  · intro a
    obtain ⟨f,rfl⟩ := Quot.exists_rep a
    exact ⟨Quot.mk related (ext f),congrArg (Quot.mk related) (fac f)⟩

/-- An endpoint presentation with a boundary-trivial evaluation at zero.
The two maps from a cofibrant object that agree over a trivial map can
be joined, and postcomposition carries such a join to this path object. -/
structure Paths (Z : SimSpec.{u}) where
  P : SimSpec.{u}
  E : SimSpec.{u}
  left : E ⟶ Z
  right : E ⟶ Z
  pair : ∀ {D : SimSpec.{u}}, (D ⟶ Z) → (D ⟶ Z) → (D ⟶ E)
  fst : ∀ {D} (a b : D ⟶ Z), pair a b ≫ left = a
  snd : ∀ {D} (a b : D ⟶ Z), pair a b ≫ right = b
  pair_comp : ∀ {C D} (f : C ⟶ D) (a b : D ⟶ Z),
    f ≫ pair a b = pair (f ≫ a) (f ≫ b)
  ends : P ⟶ E
  start : PermutationSpec.trivial (ends ≫ left)
  constPath : Z ⟶ P
  const_ends : constPath ≫ ends = pair (𝟙 _) (𝟙 _)
  join : ∀ {X : SimSpec.{u}}, cofibrant X → ∀ a b : X ⟶ Z,
    related a b → ∃ H : X ⟶ P, H ≫ ends = pair a b

theorem Paths.bijective {Z X Y : SimSpec.{u}} (p : Paths Z)
    (i : X ⟶ Y) (hx : cofibrant X)
    (h₀ : HasLiftingProperty i (forgetPoint Z))
    (h₁ : HasLiftingProperty i p.ends) : Function.Bijective (restrict i Z) := by
  apply bijectiveOfExtensions
  · intro a
    have sq : CommSq a i (forgetPoint Z) (forgetPoint Y) :=
      ⟨terminalOne.hom_ext _ _⟩
    exact ⟨sq.lift,sq.fac_left⟩
  · intro a b e
    obtain ⟨H,hH⟩ := p.join hx _ _ e
    have sq : CommSq H i p.ends (p.pair a b) := ⟨hH.trans (p.pair_comp i a b).symm⟩
    have l : a ≫ p.constPath ≫ p.ends = p.pair a a := by
      rw [p.const_ends,p.pair_comp,Category.comp_id]
    refine ⟨p.P,Z,p.ends ≫ p.left,a ≫ p.constPath,sq.lift,p.ends ≫ p.right,p.start,?_,?_,?_⟩
    · rw [← Category.assoc,Category.assoc a,l,p.fst,← Category.assoc,sq.fac_right,p.fst]
    · rw [← Category.assoc,Category.assoc a,l,p.snd]
    · rw [← Category.assoc,sq.fac_right,p.snd]

theorem covers [HasColimitsOfSize.{u,u} SimSpec.{u}]
    (F : ℕ → SSet.{u} ⥤ SimSpec.{u})
    [HasSmallObjectArgument.{u} (PermutationUnitSpec.boundaries F)]
    (hr : (PermutationUnitSpec.boundaries F).rlp = PermutationSpec.trivial)
    (T : SimSpec.{u}) : ∃ (A : SimSpec.{u}) (p : A ⟶ T),
      cofibrant A ∧ PermutationSpec.trivial p := by
  let W := (PermutationUnitSpec.boundaries F).rlp
  let t := factorizationData W.llp W (initial.to T)
  refine ⟨t.Z,t.p,cofibrantOfInitial initialIsInitial (f := t.i) ?_,?_⟩
  · rw [← hr]
    exact t.hi
  · rw [← hr]
    exact t.hp

/- With the two endpoint lifting tests, acyclicity on cofibrant
sources follows in the actual level localization. -/
include cover hη hR in
theorem acyclicOfPaths (S : MorphismProperty SimSpec.{u})
    (sub : S ≤ PermutationSpec.trivial.llp)
    (tests : ∀ Z, omega Z →
      S.rlp (forgetPoint (R.obj Z)) ∧
      S.rlp (forgetPoint (R.obj (R.obj Z))) ∧
      ∃ p : Paths (R.obj (R.obj Z)), S.rlp p.ends)
    {X Y : SimSpec.{u}} (i : X ⟶ Y) (hx : cofibrant X) (hi : S.rlp.llp i) :
    stable i := by
  have hcof : PermutationSpec.trivial.llp i := by
    intro A B p hp
    exact hi p (fun {_ _} j h => sub j h p hp)
  have hy : cofibrant Y := by
    intro A B p hp f
    obtain ⟨a,ha⟩ := hx p hp (i ≫ f)
    have := hcof p hp
    have sq : CommSq a i p f := ⟨ha⟩
    exact ⟨sq.lift,sq.fac_right⟩
  apply stableOfStrict cover η hη hR i hx hy
  · intro Z hz v
    obtain ⟨a,rfl⟩ := Quot.exists_rep v
    have := hi _ (tests Z hz).1
    have sq : CommSq a i (forgetPoint (R.obj Z)) (forgetPoint Y) :=
      ⟨terminalOne.hom_ext _ _⟩
    exact ⟨Quot.mk related sq.lift,congrArg (Quot.mk related) sq.fac_left⟩
  · intro Z hz
    obtain ⟨_,h,p,hp⟩ := tests Z hz
    exact (p.bijective i hx (hi _ h) (hi _ hp)).1

end DerivedTests

namespace SingularTests
open JointGeometry.Spectra.Specs PermutationRestriction Convexity
open JointTopology.Homotopy
open scoped unitInterval Simplicial
open private realizationChart from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

/-- Parameterized actions suffice for taking singular spectra. -/
structure Family where
  level : ℕ → BasedSpace.{u}
  act : ∀ {q m n}, PermutationSpec.Arrow q m n → D q → level m → level n
  cont : ∀ {q m n} (i : PermutationSpec.Arrow q m n),
    Continuous (fun z : D q × level m => act i z.1 z.2)
  nat : ∀ {p q m n} (i : PermutationSpec.Arrow p m n) (f : p ⟶ q) (t : D q) x,
    act (pull f i) t x = act i (t.map f.unop) x
  zero : ∀ {q m n} (t : D q) (x : level m),
    act (n := n) ⟨_, .zero⟩ t x = (level n).point
  base : ∀ {q m n} (i : PermutationSpec.Arrow q m n) t,
    act i t (level m).point = (level n).point
  ident : ∀ {q n} (t : D q) (x : level n), act ⟨_, .identArrow⟩ t x = x
  comp : ∀ {q a b c} (i : PermutationSpec.Arrow q a b) (j : PermutationSpec.Arrow q b c)
    (k : PermutationSpec.Arrow q a c), (∀ t, k.val t = compose (j.val t) (i.val t)) →
    ∀ t x, act k t x = act j t (act i t x)

def Family.spec (A : Family.{u}) : SimSpec.{u} where
  level n := singularLevel (A.level n)
  act := fun {q m n} i x => pack (A := A.level n)
    ⟨_, (A.cont i).comp (continuous_id.prodMk (ev (A := A.level m) x).continuous)⟩
  nat := by
    intro p q m n f i x
    apply (TopCat.toSSetObjEquiv (TopCat.of (A.level n)) q).injective
    ext t
    exact (A.nat i f t (ev (A := A.level m) x (t.map f.unop))).symm
  zero := by
    intro q m n x
    apply (TopCat.toSSetObjEquiv (TopCat.of (A.level n)) q).injective
    ext t
    exact A.zero t (ev (A := A.level m) x t)
  base := by
    intro q m n i
    apply (TopCat.toSSetObjEquiv (TopCat.of (A.level n)) q).injective
    ext t
    exact A.base i t
  ident := by
    intro q n x
    apply (TopCat.toSSetObjEquiv (TopCat.of (A.level n)) q).injective
    ext t
    exact A.ident t (ev (A := A.level n) x t)
  comp := by
    intro q a b c i j k h x
    apply (TopCat.toSSetObjEquiv (TopCat.of (A.level c)) q).injective
    ext t
    exact A.comp i j k h t (ev (A := A.level a) x t)

structure Transformation (A B : Family.{u}) where
  app : ∀ n, BasedMap (A.level n) (B.level n)
  comm : ∀ {q m n} (i : PermutationSpec.Arrow q m n) t x,
    app n (A.act i t x) = B.act i t (app m x)

variable {A B : Family.{u}}

def Transformation.atLevel (f : Transformation A B) (n : ℕ) :
    (A.level n).space ⟶ (B.level n).space := TopCat.ofHom (f.app n).hom

def Transformation.map (f : Transformation A B) : A.spec ⟶ B.spec :=
  show PermutationSpec.Hom _ _ from
  { app := fun n => TopCat.toSSet.map (f.atLevel n)
    pt := by
      intro n q
      apply (TopCat.toSSetObjEquiv (TopCat.of (B.level n)) q).injective
      ext t
      exact (f.app n).point_eq
    nat := by
      intro q m n i x
      apply (TopCat.toSSetObjEquiv (TopCat.of (B.level n)) q).injective
      ext t
      exact f.comm i t (ev (A := A.level m) x t) }

open ParameterAction in
def realize (X : SimSpec.{u}) : Family.{u} where
  level n := Realize.space (X.level n)
  act := act X
  cont := actCont X
  nat := actPull X
  zero := actZero X
  base := actBase X
  ident := actIdent X
  comp := actComp X

def induced {X Y : SimSpec.{u}} (f : X ⟶ Y) : Transformation (realize X) (realize Y) where
  app := Realize.levelMap f
  comm := ParameterAction.actNatural X f

def replacement : SimSpec.{u} ⥤ SimSpec.{u} where
  obj X := (realize X).spec
  map f := (induced f).map
  map_id X := by
    apply PermutationSpec.Hom.ext
    funext n
    exact (SSet.toTop ⋙ TopCat.toSSet).map_id (X.level n).obj
  map_comp {X Y Z} f g := by
    apply PermutationSpec.Hom.ext
    funext n
    exact (SSet.toTop ⋙ TopCat.toSSet).map_comp
      ((show PermutationSpec.Hom X Y from f).app n) ((show PermutationSpec.Hom Y Z from g).app n)

lemma unit_eval (X : SSet.{u}) {q : Deg} (x : X.obj q) (t : D q) :
    (show SimplexCategory.toTop.{u}.obj q.unop ⟶ SSet.toTop.obj X from ((sSetTopAdj.unit.app X).app q x).down) ⟨t⟩ = realizationChart x t := by
  rw [sSetTopAdj_unit_app_app_down]
  rfl

def unitMap (X : SimSpec.{u}) : X ⟶ replacement.obj X :=
  show PermutationSpec.Hom _ _ from
  { app := fun n => sSetTopAdj.unit.app (X.level n).obj
    pt := by
      intro n q
      apply (TopCat.toSSetObjEquiv (TopCat.of (Realize.space (X.level n))) q).injective
      ext t
      exact (unit_eval _ _ t).trans (Realize.chart_pt _ q t)
    nat := by
      intro q m n i x
      apply (TopCat.toSSetObjEquiv (TopCat.of (Realize.space (X.level n))) q).injective
      ext t
      exact (unit_eval _ (X.act i x) t).trans ((ParameterAction.actSelf X i t x).symm.trans
        (congrArg (ParameterAction.act X i t) (unit_eval _ x t).symm)) }

def η : 𝟭 SimSpec.{u} ⟶ replacement where
  app := unitMap
  naturality {X Y} f := by
    apply PermutationSpec.Hom.ext
    funext n
    exact sSetTopAdj.unit.naturality ((show PermutationSpec.Hom X Y from f).app n)

theorem unitWeak (X : SimSpec.{u}) : levelWeak (η.app X) := by
  intro n
  change weak (sSetTopAdj.unit.app (X.level n).obj)
  apply (HWeakLaws.twoOfThree _ _).2.1
    (Cellular.singularCounit.1 (SSet.toTop.obj (X.level n).obj)).2
  erw [← TopCat.hom_comp, sSetTopAdj.left_triangle_components]
  exact HWeakLaws.ofHomotopyInverse ⟨ContinuousMap.id _, .refl _, .refl _⟩

open KTheoryFoundations.HomologicalBarFiber
open KTheoryFoundations.Topology (whiteheadCompatibility)
open private MappingPaths mappingPathsTarget mappingPathsSource mappingPathsRetract
  mappingPathsTarget_simplexLift from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.HomologicalBarFiber

section
variable {V W : TopCat.{u}} (g : V ⟶ W)

def backwards (γ : C(I,W)) : C(I,W) := γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩

lemma backwards_cont : Continuous (backwards (W := W)) :=
  ContinuousMap.continuous_precomp _

def reverseToId : MappingPaths g ⟶ MappingPaths (𝟙 W) := by
  refine TopCat.ofHom ⟨fun x => ⟨(x.val.2 1, backwards x.val.2), ?_⟩, ?_⟩
  · change x.val.2 (unitInterval.symm 0) = x.val.2 1
    rw [unitInterval.symm_zero]
  · apply Continuous.subtype_mk
    exact (mappingPathsTarget g).hom.continuous.prodMk
      (backwards_cont.comp (continuous_snd.comp continuous_subtype_val))

lemma retractLift (k : ℕ) :
    HasLiftingProperty ∂Δ[k].ι (TopCat.toSSet.map (mappingPathsRetract g)) := by
  apply (sSetTopAdj.hasLiftingProperty_iff _ _).mp
  have hw : JointTopology.Homotopy.HPi.Spec.weakEquivalence (𝟙 W : W ⟶ W).hom :=
    HWeakLaws.ofHomotopyInverse ⟨ContinuousMap.id _, .refl _, .refl _⟩
  let i := SSet.toTop.map (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι
  have : HasLiftingProperty i (mappingPathsTarget (𝟙 W)) :=
    mappingPathsTarget_simplexLift (𝟙 W) ((whiteheadCompatibility _).mpr hw) k
  constructor
  intro a b sq
  have sq' : CommSq (a ≫ reverseToId g) i (mappingPathsTarget (𝟙 W)) (b ≫ g) := by
    constructor
    ext x : 1
    change (a x).val.2 (unitInterval.symm 1) = g (b (i x))
    rw [unitInterval.symm_one, (a x).property]
    exact congrArg g (ConcreteCategory.congr_hom sq.w x)
  let l := sq'.lift
  let lift : SSet.toTop.obj (Δ[k] : SSet.{u}) ⟶ MappingPaths g :=
    TopCat.ofHom ⟨fun x => ⟨(b x,backwards (l x).val.2), by
      change (l x).val.2 (unitInterval.symm 0) = g (b x)
      rw [unitInterval.symm_zero]
      exact ConcreteCategory.congr_hom sq'.fac_right x⟩,
      by apply Continuous.subtype_mk; exact (b.hom.continuous.prodMk (backwards_cont.comp (continuous_snd.comp
        (continuous_subtype_val.comp l.hom.continuous))))⟩
  refine ⟨⟨lift, ?_, ?_⟩⟩
  · ext x : 1
    apply Subtype.ext
    apply Prod.ext
    · exact (ConcreteCategory.congr_hom sq.w x).symm
    · apply ContinuousMap.ext
      intro t
      have e : l (i x) = reverseToId g (a x) := ConcreteCategory.congr_hom sq'.fac_left x
      change (l (i x)).val.2 (unitInterval.symm t) = (a x).val.2 t
      rw [e]
      exact congrArg (a x).val.2 (unitInterval.symm_symm t)
  · ext x : 1
    rfl

end

variable (f : Transformation A B)

def pathsAt (n : ℕ) : BasedSpace.{u} :=
  ⟨MappingPaths (f.atLevel n), mappingPathsSource (f.atLevel n) (A.level n).point⟩

def actOnPath {q m n} (i : PermutationSpec.Arrow q m n) (t : D q)
    (x : pathsAt f m) : pathsAt f n :=
  ⟨(A.act i t x.val.1, ⟨fun s => B.act i t (x.val.2 s),
    (B.cont i).comp (continuous_const.prodMk x.val.2.continuous)⟩), by
      change B.act i t (x.val.2 0) = f.app n (A.act i t x.val.1)
      rw [x.property, f.comm]
      rfl⟩

lemma actOnPath_cont {q m n} (i : PermutationSpec.Arrow q m n) :
    Continuous (fun z : D q × pathsAt f m => actOnPath f i z.1 z.2) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact (A.cont i).comp (continuous_fst.prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact (B.cont i).comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp
        continuous_fst))).eval continuous_snd))

lemma path_ext {n} {x y : pathsAt f n} (h : x.val.1 = y.val.1)
    (k : ∀ t, x.val.2 t = y.val.2 t) : x = y :=
  Subtype.ext (Prod.ext h (ContinuousMap.ext k))

def mappingFamily : Family.{u} where
  level := pathsAt f
  act := actOnPath f
  cont := actOnPath_cont f
  nat := by
    intro p q m n i g t x
    exact path_ext f (A.nat i g t x.val.1) (fun s => B.nat i g t (x.val.2 s))
  zero := by
    intro q m n t x
    exact path_ext f (A.zero t x.val.1) (fun s =>
      (B.zero (n := n) t (x.val.2 s)).trans (f.app n).point_eq.symm)
  base := by
    intro q m n i t
    apply path_ext f (A.base i t)
    intro s
    change B.act i t (f.app m (A.level m).point) = f.app n (A.level n).point
    rw [(f.app m).point_eq, (f.app n).point_eq, B.base]
  ident := by
    intro q n t x
    exact path_ext f (A.ident t x.val.1) (fun s => B.ident t (x.val.2 s))
  comp := by
    intro q a b c i j k h t x
    exact path_ext f (A.comp i j k h t x.val.1)
      (fun s => B.comp i j k h t (x.val.2 s))

def sectionMap : Transformation A (mappingFamily f) where
  app n := ⟨(mappingPathsSource (f.atLevel n)).hom, rfl⟩
  comm := by
    intro q m n i t x
    exact path_ext f rfl (fun _ => f.comm i t x)

def projection : Transformation (mappingFamily f) A where
  app n := ⟨(mappingPathsRetract (f.atLevel n)).hom, rfl⟩
  comm := by intros; rfl

def endpoint : Transformation (mappingFamily f) B where
  app n := ⟨(mappingPathsTarget (f.atLevel n)).hom, (f.app n).point_eq⟩
  comm := by intros; rfl

theorem replacementSpans : DerivedTests.spans replacement.{u} := by
  intro X Y g hg
  let h := induced g
  refine ⟨(mappingFamily h).spec,(sectionMap h).map,(projection h).map,
    (endpoint h).map,?_,?_,?_,?_⟩
  · rfl
  · rfl
  · intro n k
    exact retractLift (h.atLevel n) k
  · intro n k
    exact (sSetTopAdj.hasLiftingProperty_iff _ _).mp
      (mappingPathsTarget_simplexLift (h.atLevel n)
        ((whiteheadCompatibility _).mpr (hg n)) k)

open StableTests.Tower JointGeometry.CWReplacement.Specs

theorem replacementOmega (X : SimSpec.{u}) (hx : omega X) :
    omega (replacement.obj X) := by
  refine ⟨fun n => KTheoryFoundations.KanHomotopyPullback.singular_kanComplex
    (Realize.space (X.level n)).space,fun n => ?_⟩
  let Y := Realize.space (X.level (n+1))
  let a := TopCat.ofHom (Realize.loopStructure X n)
  refine ⟨sing (loops Y),loopEquiv Y,TopCat.toSSet.map a,
    (singularWeak a).mpr (omegaRealization LoopProof.loopComparison X hx n),?_,?_⟩
  · intro p q f x r g s
    apply (TopCat.toSSetObjEquiv (TopCat.of Y) r).injective
    ext t
    change asPath (ev (A := loops Y) x ((t.map g.unop).map f.unop)) (time s t) = _
    rw [StdSimplex.map_map]
    rfl
  · intro p x q f s
    apply (TopCat.toSSetObjEquiv (TopCat.of Y) q).injective
    ext t
    exact (ParameterAction.actCircle X s t
      (ev (A := Realize.space (X.level n)) x (t.map f.unop))).symm

/-- A single endpoint test on singular realizations suffices for both
applications of replacement in the localization argument. -/
theorem stableLeft [HasColimitsOfSize.{u,u} SimSpec.{u}]
    (F : ℕ → SSet.{u} ⥤ SimSpec.{u})
    [HasSmallObjectArgument.{u} (PermutationUnitSpec.boundaries F)]
    (hr : (PermutationUnitSpec.boundaries F).rlp = PermutationSpec.trivial)
    (S : MorphismProperty SimSpec.{u}) (sub : S ≤ PermutationSpec.trivial.llp)
    (tests : ∀ Z, omega Z → S.rlp (forgetPoint (replacement.obj Z)) ∧
      ∃ p : DerivedTests.Paths (replacement.obj Z), S.rlp p.ends)
    {X Y : SimSpec.{u}} (i : X ⟶ Y) (hx : cofibrant X) (hi : S.rlp.llp i) :
    stable i :=
  DerivedTests.acyclicOfPaths (DerivedTests.covers F hr) η unitWeak replacementSpans S sub
    (fun Z hz => ⟨(tests Z hz).1, tests _ (replacementOmega Z hz)⟩) i hx hi

def pairs (Z : SimSpec.{u}) : SimSpec.{u} where
  level n :=
    { obj := {
        obj := fun q => (Z.level n).obj.obj q × (Z.level n).obj.obj q
        map := fun h => TypeCat.ofHom (Prod.map ((Z.level n).obj.map h) ((Z.level n).obj.map h))
        map_id := by intro q; ext x <;> simp
        map_comp := by intros; ext x <;> simp }
      pt := fun q => ((Z.level n).pt q,(Z.level n).pt q)
      nat := by intro p q g; exact Prod.ext ((Z.level n).nat g) ((Z.level n).nat g) }
  act := fun i x => (Z.act i x.1,Z.act i x.2)
  nat := by
    intro p q m n g i x
    exact Prod.ext (Z.nat g i x.1) (Z.nat g i x.2)
  zero := by
    intro q m n x
    exact Prod.ext (Z.zero (n := n) x.1) (Z.zero (n := n) x.2)
  base := by intro q m n i; exact Prod.ext (Z.base i) (Z.base i)
  ident := by intro q n x; exact Prod.ext (Z.ident x.1) (Z.ident x.2)
  comp := by
    intro q a b c i j k h x
    exact Prod.ext (Z.comp i j k h x.1) (Z.comp i j k h x.2)

def first (Z : SimSpec.{u}) : pairs Z ⟶ Z :=
  show PermutationSpec.Hom (pairs Z) Z from
    ⟨fun n => {app := fun _ => TypeCat.ofHom Prod.fst, naturality := by intros; rfl},
      by intros; rfl, by intros; rfl⟩

def second (Z : SimSpec.{u}) : pairs Z ⟶ Z :=
  show PermutationSpec.Hom (pairs Z) Z from
    ⟨fun n => {app := fun _ => TypeCat.ofHom Prod.snd, naturality := by intros; rfl},
      by intros; rfl, by intros; rfl⟩

def pair {T Z : SimSpec.{u}} (a b : T ⟶ Z) : T ⟶ pairs Z :=
  let u := (show PermutationSpec.Hom T Z from a)
  let v := (show PermutationSpec.Hom T Z from b)
  show PermutationSpec.Hom T (pairs Z) from
    { app := fun n => {
        app := fun q => TypeCat.ofHom fun x => ((u.app n).app q x,(v.app n).app q x)
        naturality := by
          intro p q g
          refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
          have h := ConcreteCategory.congr_hom ((u.app n).naturality g) x
          have k := ConcreteCategory.congr_hom ((v.app n).naturality g) x
          exact Prod.ext h k }
      pt := fun n q => Prod.ext (u.pt n q) (v.pt n q)
      nat := fun i x => Prod.ext (u.nat i x) (v.nat i x) }

def identity (Z : Family.{u}) : Transformation Z Z where
  app _ := ⟨ContinuousMap.id _,rfl⟩
  comm := by intros; rfl

def bothEnds (Z : Family.{u}) : (mappingFamily (identity Z)).spec ⟶ pairs Z.spec :=
  pair (projection (identity Z)).map (endpoint (identity Z)).map

def pathPresentation (Z : Family.{u})
    (join : ∀ {X : SimSpec.{u}}, cofibrant X → ∀ a b : X ⟶ Z.spec,
      DerivedTests.related a b → ∃ H : X ⟶ (mappingFamily (identity Z)).spec,
        H ≫ bothEnds Z = pair a b) : DerivedTests.Paths Z.spec where
  P := (mappingFamily (identity Z)).spec
  E := pairs Z.spec
  left := first _
  right := second _
  pair := pair
  fst := by intros; rfl
  snd := by intros; rfl
  pair_comp := by intros; rfl
  ends := bothEnds Z
  start := fun n k => retractLift ((identity Z).atLevel n) k
  constPath := (sectionMap (identity Z)).map
  const_ends := rfl
  join := join

open Opposite
open private realizationLift realizationLift_chart realizationChart_continuous_iff from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

namespace Cylinder
variable {X : SimSpec.{u}} {Z : Family.{u}} {a b : X ⟶ Z.spec} (H : Cylinder a b)
  (n : ℕ) {p : Deg} (x : (X.level n).obj.obj p)

def coord {r : SimplexCategory} (z : (prism p).obj (op r)) : C(D (op r),Z.level n) :=
  ev (A := Z.level n) (H.run n (op r)
    ((X.level n).obj.map (SSet.stdSimplex.objEquiv z.1).op x) z.2)

lemma coord_nat {r s : SimplexCategory} (f : r ⟶ s) (z : (prism p).obj (op s)) (t : D (op r)) :
    H.coord n x ((prism p).map f.op z) t = H.coord n x z (t.map f) := by
  have h := H.nat n f.op ((X.level n).obj.map (SSet.stdSimplex.objEquiv z.1).op x) z.2
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] at h
  exact congrArg (fun w => ev (A := Z.level n) w t) h.symm

def trace : C(D p × I,Z.level n) :=
  let v := realizationLift (prism p) (fun z t => H.coord n x z t) (H.coord_nat n x)
  have hv : Continuous v := by
    apply (realizationChart_continuous_iff _ _).mpr
    intro r z
    exact (H.coord n x z).continuous.congr fun t =>
      (realizationLift_chart (fun z t => H.coord n x z t) (H.coord_nat n x) z t).symm
  ⟨_,hv.comp (prismHomeo p).symm.continuous⟩

lemma trace_eval {q : Deg} (f : p ⟶ q) (s : Edge q) (t : D q) :
    H.trace n x (t.map f.unop,time s t) =
      ev (A := Z.level n) (H.run n q ((X.level n).obj.map f x) s) t := by
  rw [← prism_chart f s t]
  unfold trace
  simp only [ContinuousMap.coe_mk,Function.comp_apply,Homeomorph.symm_apply_apply]
  erw [realizationLift_chart]
  rfl

lemma trace_end (i : Fin 2) (t : D p) :
    H.trace n x (t,edgeHomeo (StdSimplex.single i)) =
      ev (A := Z.level n) (H.run n p x (vertexEdge p i)) t := by
  have he := H.trace_eval n x (𝟙 _) (vertexEdge p i) t
  rw [time_eq,show t.map (𝟙 p).unop = t from StdSimplex.map_id t,
    show t.map (SSet.stdSimplex.objEquiv (vertexEdge p i)) = StdSimplex.single i
      from StdSimplex.map_const t i] at he
  erw [(X.level n).obj.map_id] at he
  exact he

def simplex : (sing (pathsAt (identity Z) n)).obj p :=
  pack (A := pathsAt (identity Z) n)
    ⟨fun t => ⟨((H.trace n x) (t,0),(H.trace n x).curry t),rfl⟩,by
      apply Continuous.subtype_mk
      exact ((H.trace n x).continuous.comp (continuous_id.prodMk continuous_const)).prodMk
        (H.trace n x).curry.continuous⟩

lemma paths_equal {v w : pathsAt (identity Z) n}
    (h : ∀ s, v.val.2 s = w.val.2 s) : v = w :=
  path_ext _ (v.property.symm.trans ((h 0).trans w.property)) h

def toPaths : X ⟶ (mappingFamily (identity Z)).spec :=
  show PermutationSpec.Hom X (mappingFamily (identity Z)).spec from
  { app := fun m => {
      app := fun _ => TypeCat.ofHom (H.simplex m)
      naturality := by
        intro q r g
        apply ConcreteCategory.hom_ext
        intro y
        apply (TopCat.toSSetObjEquiv (TopCat.of (pathsAt (identity Z) m)) r).injective
        ext t : 1
        apply paths_equal
        intro s
        change H.trace m ((X.level m).obj.map g y) (t,s) =
          H.trace m y (t.map g.unop,s)
        obtain ⟨k,f,e,u,rfl,rfl⟩ := prismCover (t,s)
        rw [trace_eval,StdSimplex.map_map]
        refine Eq.trans ?_ (H.trace_eval m y (g ≫ f) e u).symm
        simp only [Functor.map_comp,ConcreteCategory.comp_apply] }
    pt := by
      intro m q
      apply (TopCat.toSSetObjEquiv (TopCat.of (pathsAt (identity Z) m)) q).injective
      ext t : 1
      apply paths_equal
      intro s
      change H.trace m ((X.level m).pt q) (t,s) = (Z.level m).point
      obtain ⟨k,f,e,u,rfl,rfl⟩ := prismCover (t,s)
      rw [trace_eval,(X.level m).nat,H.base]
      rfl
    nat := by
      intro q m l i y
      apply (TopCat.toSSetObjEquiv (TopCat.of (pathsAt (identity Z) l)) q).injective
      ext t : 1
      apply paths_equal
      intro s
      change H.trace l (X.act i y) (t,s) = Z.act i t (H.trace m y (t,s))
      obtain ⟨k,f,e,u,rfl,rfl⟩ := prismCover (t,s)
      rw [trace_eval,trace_eval,X.nat,H.act,← Z.nat i f u]
      rfl }

include H in
theorem joined : ∃ h : X ⟶ (mappingFamily (identity Z)).spec,
    h ≫ bothEnds Z = pair a b := by
  refine ⟨H.toPaths,?_⟩
  apply PermutationSpec.Hom.ext
  funext m
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro y
  apply Prod.ext
  · apply (TopCat.toSSetObjEquiv (TopCat.of (Z.level m)) q).injective
    ext t
    have e := H.trace_end m y 0 t
    rw [edge_zero,H.start] at e
    exact e
  · apply (TopCat.toSSetObjEquiv (TopCat.of (Z.level m)) q).injective
    ext t
    have e := H.trace_end m y 1 t
    rw [edge_one,H.finish] at e
    exact e
end Cylinder

def Cylinder.post {X T Y : SimSpec.{u}} {a b : X ⟶ T} (h : Cylinder a b)
    (k : T ⟶ Y) : Cylinder (a ≫ k) (b ≫ k) where
  run n q x s := ((show PermutationSpec.Hom T Y from k).app n).app q (h.run n q x s)
  nat := by
    intro n p q f x s
    have e := ConcreteCategory.congr_hom
      (((show PermutationSpec.Hom T Y from k).app n).naturality f) (h.run n p x s)
    rw [← h.nat]
    exact e.symm
  base := by
    intro n q s
    rw [h.base]
    exact (show PermutationSpec.Hom T Y from k).pt n q
  act := by
    intro q m n i x s
    rw [h.act]
    exact (show PermutationSpec.Hom T Y from k).nat i _
  start := by intros; rw [h.start]; rfl
  finish := by intros; rw [h.finish]; rfl

def paths (hj : joinsOverTrivial.{u}) (Z : Family.{u}) : DerivedTests.Paths Z.spec :=
  pathPresentation Z (by
    intro X hx a b h
    obtain ⟨T,D,p,u,v,k,hp,e,rfl,rfl⟩ := h
    obtain ⟨H⟩ := hj hx p hp u v e
    exact (H.post k).joined)

theorem stableByEndpoints [HasColimitsOfSize.{u,u} SimSpec.{u}]
    (F : ℕ → SSet.{u} ⥤ SimSpec.{u})
    [HasSmallObjectArgument.{u} (PermutationUnitSpec.boundaries F)]
    (hr : (PermutationUnitSpec.boundaries F).rlp = PermutationSpec.trivial)
    (hj : joinsOverTrivial.{u}) (S : MorphismProperty SimSpec.{u})
    (sub : S ≤ PermutationSpec.trivial.llp)
    (tests : ∀ Z, omega Z → S.rlp (forgetPoint (replacement.obj Z)) ∧
      S.rlp (bothEnds (realize Z)))
    {X Y : SimSpec.{u}} (i : X ⟶ Y) (hx : cofibrant X) (hi : S.rlp.llp i) :
    stable i :=
  stableLeft F hr S sub (fun Z hz =>
    ⟨(tests Z hz).1,paths hj (realize Z),(tests Z hz).2⟩) i hx hi

open KTheoryFoundations.KanHomotopyPullback
open MonoidalClosed
set_option maxHeartbeats 1600000

namespace Comparison
variable {K L : SSet.{u}} {V W : BasedSpace.{u}} {p q : Deg}

def smallEdge (s : (Δ[1] : SSet.{u}).obj q) : Edge q :=
  SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv s)

def bigEdge (s : Edge q) : (Δ[1] : SSet.{u}).obj q :=
  SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv s)

variable (a : K ⊗ Δ[1] ⟶ sing W) (x : K.obj p)

def chart {r : SimplexCategory} (z : (prism p).obj (op r)) : C(D (op r),W) :=
  ev (A := W) (a.app (op r) (K.map (SSet.stdSimplex.objEquiv z.1).op x,bigEdge z.2))

lemma chart_nat {r s : SimplexCategory} (f : r ⟶ s) (z : (prism p).obj (op s)) (t : D (op r)) :
    chart a x ((prism p).map f.op z) t = chart a x z (t.map f) := by
  let y : (K ⊗ (Δ[1] : SSet.{u})).obj (op s) := (K.map (SSet.stdSimplex.objEquiv z.1).op x,bigEdge z.2)
  have h := a.naturality_apply f.op y
  unfold chart
  change ev (A := W) (a.app _ (K.map ((SSet.stdSimplex.objEquiv z.1).op ≫ f.op) x,_)) t = _
  rw [Functor.map_comp]
  exact congrArg (fun w => ev (A := W) w t) h

def interp : C(D p × I,W) :=
  let v := realizationLift (prism p) (fun z t => chart a x z t) (chart_nat a x)
  have hv : Continuous v := by
    apply (realizationChart_continuous_iff _ _).mpr
    intro r z
    exact (chart a x z).continuous.congr fun t =>
      (realizationLift_chart (fun z t => chart a x z t) (chart_nat a x) z t).symm
  ⟨_,hv.comp (prismHomeo p).symm.continuous⟩

lemma interp_eval (f : p ⟶ q) (s : Edge q) (t : D q) :
    interp a x (t.map f.unop,time s t) = ev (A := W) (a.app q (K.map f x,bigEdge s)) t := by
  rw [← prism_chart f s t]
  unfold interp
  simp only [ContinuousMap.coe_mk,Function.comp_apply,Homeomorph.symm_apply_apply]
  erw [realizationLift_chart]
  rfl

lemma interp_at (s : Edge p) (t : D p) :
    interp a x (t,time s t) = ev (A := W) (a.app p (x,bigEdge s)) t := by
  have h := interp_eval a x (𝟙 _) s t
  rw [show t.map (𝟙 p).unop = t from StdSimplex.map_id t,K.map_id] at h
  exact h

lemma vertexTime (i : Fin 2) (t : D p) :
    time (vertexEdge p i) t = edgeHomeo (StdSimplex.single i) := by
  rw [time_eq]
  exact congrArg edgeHomeo (StdSimplex.map_const t i)

variable (g : V.space ⟶ W.space)
abbrev mp (V W : BasedSpace.{u}) (g : V.space ⟶ W.space) : BasedSpace.{u} :=
  ⟨MappingPaths g, mappingPathsSource g V.point⟩

def spread (b : K ⟶ sing (mp V W g)) : K ⊗ Δ[1] ⟶ sing W where
  app r := TypeCat.ofHom fun z => pack (A := W) ⟨fun t =>
    (ev (A := mp V W g) (b.app r z.1) t).val.2 (time (smallEdge z.2) t),
    (continuous_snd.comp (continuous_subtype_val.comp
      (ev (A := mp V W g) (b.app r z.1)).continuous)).eval (time _).continuous⟩
  naturality r s f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply (TopCat.toSSetObjEquiv W.space s).injective
    ext t : 1
    change (ev (A := mp V W g) (b.app s (K.map f z.1)) t).val.2
      (time (smallEdge ((Δ[1] : SSet.{u}).map f z.2)) t) =
      (ev (A := mp V W g) (b.app r z.1) (t.map f.unop)).val.2
      (time (smallEdge z.2) (t.map f.unop))
    rw [b.naturality_apply,time_eq,time_eq,StdSimplex.map_map]
    rfl

lemma spread_zero (b : K ⟶ sing (mp V W g)) :
    SSet.ι₀ ≫ spread g b = b ≫ TopCat.toSSet.map (mappingPathsRetract g) ≫ TopCat.toSSet.map g := by
  ext r y
  apply (TopCat.toSSetObjEquiv W.space r).injective
  ext t : 1
  change (ev (A := mp V W g) (b.app r y) t).val.2 (time (vertexEdge r 0) t) = _
  rw [vertexTime,edge_zero]
  exact (ev (A := mp V W g) (b.app r y) t).property

lemma spread_one (b : K ⟶ sing (mp V W g)) :
    SSet.ι₁ ≫ spread g b = b ≫ TopCat.toSSet.map (mappingPathsTarget g) := by
  ext r y
  apply (TopCat.toSSetObjEquiv W.space r).injective
  ext t : 1
  change (ev (A := mp V W g) (b.app r y) t).val.2 (time (vertexEdge r 1) t) = _
  rw [vertexTime,edge_one]
  rfl

lemma spread_ext {b c : K ⟶ sing (mp V W g)}
    (e : b ≫ TopCat.toSSet.map (mappingPathsRetract g) = c ≫ TopCat.toSSet.map (mappingPathsRetract g))
    (d : spread g b = spread g c) : b = c := by
  ext r y
  apply (TopCat.toSSetObjEquiv (mp V W g).space r).injective
  ext t : 1
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun k : K ⟶ sing V => ev (A := V) (k.app r y) t) e
  apply ContinuousMap.ext
  intro s
  obtain ⟨q,f,i,u,rfl,rfl⟩ := prismCover (t,s)
  have h := congrArg (fun k : K ⊗ Δ[1] ⟶ sing W =>
    ev (A := W) (k.app q (K.map f y,bigEdge i)) u) d
  change (ev (A := mp V W g) (b.app q (K.map f y)) u).val.2 (time i u) =
    (ev (A := mp V W g) (c.app q (K.map f y)) u).val.2 (time i u) at h
  rw [b.naturality_apply,c.naturality_apply] at h
  exact h

lemma combine (v : K ⟶ sing V) (h : SSet.ι₀ ≫ a = v ≫ TopCat.toSSet.map g) :
    ∃ b : K ⟶ sing (mp V W g), b ≫ TopCat.toSSet.map (mappingPathsRetract g) = v ∧
      spread g b = a := by
  have eq (r : Deg) (y : K.obj r) (t : D r) : interp a y (t,0) = g (ev (A := V) (v.app r y) t) := by
    have e := interp_at a y (vertexEdge r 0) t
    rw [vertexTime,edge_zero] at e
    exact e.trans (congrArg (fun k : K ⟶ sing W => ev (A := W) (k.app r y) t) h)
  let b : K ⟶ sing (mp V W g) :=
    { app := fun r => TypeCat.ofHom fun y => pack (A := mp V W g)
        ⟨fun t => ⟨(ev (A := V) (v.app r y) t,(interp a y).curry t),eq r y t⟩,
          by apply Continuous.subtype_mk
             exact (ev (A := V) (v.app r y)).continuous.prodMk (interp a y).curry.continuous⟩
      naturality := by
        intro r s f
        apply ConcreteCategory.hom_ext
        intro y
        apply (TopCat.toSSetObjEquiv (mp V W g).space s).injective
        ext t : 1
        apply Subtype.ext
        apply Prod.ext
        · exact congrArg (fun z => ev (A := V) z t) (v.naturality_apply f y)
        apply ContinuousMap.ext
        intro j
        change interp a (K.map f y) (t,j) = interp a y (t.map f.unop,j)
        obtain ⟨q,k,i,u,rfl,rfl⟩ := prismCover (t,j)
        rw [interp_eval,StdSimplex.map_map]
        refine Eq.trans ?_ (interp_eval a y (f ≫ k) i u).symm
        rw [Functor.map_comp]
        rfl }
  refine ⟨b,?_,?_⟩
  · ext r y
    apply (TopCat.toSSetObjEquiv V.space r).injective
    ext t : 1
    rfl
  · ext r z
    apply (TopCat.toSSetObjEquiv W.space r).injective
    ext t : 1
    exact interp_at a z.1 (smallEdge z.2) t

variable {X Y : SimSpec.{u}} {n : ℕ}
variable [HasColimitsOfSize.{u,u} SimSpec.{u}]
abbrev headOf (a : K ⟶ pathsAtLevel X n) := a ≫ pullback.fst _ _
def tailOf (a : K ⟶ pathsAtLevel X n) : K ⊗ Δ[1] ⟶ loopsAt (X.level (n+1)) :=
  traceEquiv _ _ (a ≫ pullback.snd _ _)

lemma tail_pre (i : L ⟶ K) (a : K ⟶ pathsAtLevel X n) :
    tailOf (i ≫ a) = i ▷ Δ[1] ≫ tailOf a := by
  unfold tailOf
  rw [Category.assoc,trace_left]

lemma tail_post (p : X ⟶ Y) (a : K ⟶ pathsAtLevel X n) :
    tailOf (a ≫ pathMap p n) = tailOf a ≫ loopMap p (n+1) := by
  unfold tailOf
  rw [← trace_right]
  simp [pathMap]

lemma tail_zero (a : K ⟶ pathsAtLevel X n) :
    SSet.ι₀ ≫ tailOf a = headOf a ≫ suspensionMap X n := by
  unfold tailOf headOf
  rw [trace_start,Category.assoc,Category.assoc,pullback.condition]
  simp

lemma tail_one (a : K ⟶ pathsAtLevel X n) :
    SSet.ι₁ ≫ tailOf a = a ≫ Unions.endpoint X n := by
  unfold tailOf Unions.endpoint
  rw [trace_finish,Category.assoc]

omit [HasColimitsOfSize.{u,u} SimSpec.{u}] in
lemma path_eq {a b : K ⟶ pathsAtLevel X n}
    (h : headOf a = headOf b) (e : tailOf a = tailOf b) : a = b :=
  pullback.hom_ext h ((traceEquiv _ _).injective e)

lemma assemble (x : K ⟶ (X.level n).obj) (t : K ⊗ Δ[1] ⟶ loopsAt (X.level (n+1)))
    (h : SSet.ι₀ ≫ t = x ≫ suspensionMap X n) :
    ∃ a : K ⟶ pathsAtLevel X n, headOf a = x ∧ tailOf a = t := by
  obtain ⟨b,rfl⟩ := (traceEquiv _ _).surjective t
  rw [trace_start] at h
  refine ⟨pullback.lift x b (by rw [Category.comp_id,h]),pullback.lift_fst ..,?_⟩
  simp [tailOf]

def loopIso (W : BasedSpace.{u}) : sing (loops W) ≅ loopsAt (singularLevel W) :=
  NatIso.ofComponents (fun p => (loopEquiv W p).toIso) (by
    intro p q f
    ext x
    apply Unions.loop_ext
    intro r k s
    apply (TopCat.toSSetObjEquiv W.space r).injective
    ext t : 1
    change asPath (ev (A := loops W) x ((t.map k.unop).map f.unop)) (time s t) = _
    rw [StdSimplex.map_map]
    rfl)

lemma endpoint_rlp_aux (RZ : SimSpec.{u}) (n : ℕ)
    (e : sing W ≅ loopsAt (RZ.level (n+1))) (d : sing V ≅ (RZ.level n).obj)
    (he : TopCat.toSSet.map g ≫ e.hom = d.hom ≫ suspensionMap RZ n)
    (hg : HPi.Spec.weakEquivalence g.hom) :
    (monomorphisms SSet).rlp (Unions.endpoint RZ n) := by
  rw [SSet.rlp_monomorphisms]
  rintro U T _ ⟨k⟩
  constructor
  intro a v sq
  obtain ⟨b,hb,ht⟩ := combine (tailOf a ≫ e.inv) g (headOf a ≫ d.inv) (by
    rw [← Category.assoc,tail_zero]
    rw [← cancel_mono e.hom]
    simp [Category.assoc,he])
  have : HasLiftingProperty ∂Δ[k].ι (TopCat.toSSet.map (mappingPathsTarget g)) :=
    (sSetTopAdj.hasLiftingProperty_iff _ _).mp
      (mappingPathsTarget_simplexLift g ((whiteheadCompatibility _).mpr hg) k)
  have s : CommSq b ∂Δ[k].ι (TopCat.toSSet.map (mappingPathsTarget g)) (v ≫ e.inv) := by
    constructor
    rw [← spread_one g,ht,← Category.assoc,tail_one,sq.w,Category.assoc]
  obtain ⟨l,hl,hu⟩ := assemble (X := RZ) (n := n)
    (s.lift ≫ TopCat.toSSet.map (mappingPathsRetract g) ≫ d.hom)
    (spread g s.lift ≫ e.hom) (by rw [← Category.assoc,spread_zero]; simp [Category.assoc,he])
  refine ⟨⟨⟨l,path_eq ?_ ?_,?_⟩⟩⟩
  · change ∂Δ[k].ι ≫ headOf l = _
    rw [hl,← Category.assoc,s.fac_left,← Category.assoc,hb]
    simp
  · rw [tail_pre,hu,← Category.assoc]
    change spread g (∂Δ[k].ι ≫ s.lift) ≫ e.hom = _
    rw [s.fac_left,ht]
    simp
  · rw [← tail_one,hu,← Category.assoc,spread_one,s.fac_right]
    simp

theorem endpoint_rlp (X : SimSpec.{u}) (hx : omega X) (n : ℕ) :
    (monomorphisms SSet).rlp (Unions.endpoint (replacement.obj X) n) := by
  let V := Realize.space (X.level n)
  let Y := Realize.space (X.level (n+1))
  let g : V.space ⟶ (loops Y).space := TopCat.ofHom (Realize.loopStructure X n)
  refine endpoint_rlp_aux (V := V) (W := loops Y) g _ n (loopIso Y) (Iso.refl _) ?_
    (omegaRealization LoopProof.loopComparison X hx n)
  ext p x
  apply Unions.loop_ext
  intro q f s
  apply (TopCat.toSSetObjEquiv Y.space q).injective
  ext t : 1
  exact (ParameterAction.actCircle X s t (ev (A := V) x (t.map f.unop))).symm

open private fillPrism from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.MinimalKanFactorization

section Horn
omit [HasColimitsOfSize.{u,u} SimSpec.{u}]
abbrev bd := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)

lemma edgeConst {r : Deg} (s : (bd : SSet.{u}).obj r) :
    s.val = bigEdge (vertexEdge r (SSet.stdSimplex.asOrderHom s.val 0)) := by
  obtain ⟨j,hj⟩ := (SSet.mem_boundary_iff_notMem_range s.val).mp s.property
  apply SSet.stdSimplex.ext
  intro i
  have ne (l : Fin (r.unop.len + 1)) : SSet.stdSimplex.asOrderHom s.val l ≠ j :=
    fun e => hj ⟨l,e⟩
  change SSet.stdSimplex.asOrderHom s.val i = SSet.stdSimplex.asOrderHom s.val 0
  exact Fin.ext (by have := ne i; have := ne 0; omega)

def edgeIndex {r : Deg} (s : (bd : SSet.{u}).obj r) : Fin 2 :=
  SSet.stdSimplex.asOrderHom s.val 0

lemma hornCylinder {E : SSet.{u}} [SSet.KanComplex E] (k : ℕ) (j : Fin (k+2))
    (a : (Λ[k+1,j] : SSet) ⊗ Δ[1] ⟶ E) (b c : Δ[k+1] ⟶ E)
    (h : SSet.ι₀ ≫ a = Λ[k+1,j].ι ≫ b) (h' : SSet.ι₁ ≫ a = Λ[k+1,j].ι ≫ c) :
    ∃ l : Δ[k+1] ⊗ Δ[1] ⟶ E, Λ[k+1,j].ι ▷ Δ[1] ≫ l = a ∧ SSet.ι₀ ≫ l = b ∧
      SSet.ι₁ ≫ l = c := by
  let T : SSet.{u} := Δ[k+1]
  let D : T.Subcomplex := Λ[k+1,j]
  let side : (bd : SSet.{u}) ⊗ T ⟶ E :=
    { app := fun r => TypeCat.ofHom fun z =>
        if edgeIndex z.1 = 0 then b.app r z.2 else c.app r z.2
      naturality := by
        intro r s f
        apply ConcreteCategory.hom_ext
        intro z
        have e : edgeIndex ((bd : SSet.{u}).map f z.1) = edgeIndex z.1 := by
          change SSet.stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map f z.1.val) 0 = _
          conv_lhs => rw [edgeConst z.1]
          rfl
        change (if edgeIndex ((bd : SSet.{u}).map f z.1) = 0 then b.app s (T.map f z.2)
          else c.app s (T.map f z.2)) =
          E.map f (if edgeIndex z.1 = 0 then b.app r z.2 else c.app r z.2)
        rw [e]
        split
        · exact b.naturality_apply f _
        · exact c.naturality_apply f _ }
  have comm : bd.ι ▷ (D : SSet) ≫ (β_ _ _).hom ≫ a = (bd : SSet) ◁ D.ι ≫ side := by
    ext r z
    change a.app r (z.2,z.1.val) =
      if edgeIndex z.1 = 0 then b.app r z.2.val else c.app r z.2.val
    have ez : z.1.val = bigEdge (vertexEdge r (edgeIndex z.1)) := edgeConst z.1
    rw [ez]
    have : edgeIndex z.1 = 0 ∨ edgeIndex z.1 = 1 := by omega
    rcases this with e|e
    · rw [ite_eq_left e,e]
      exact congrArg (fun f : (D : SSet) ⟶ E => f.app r z.2) h
    · rw [ite_eq_right (by omega),e]
      exact congrArg (fun f : (D : SSet) ⟶ E => f.app r z.2) h'
  obtain ⟨l,h₁,h₂,_⟩ := fillPrism bd D (SSet.anodyneExtensions.horn_ι j)
    (terminal.from E) side ((β_ _ _).hom ≫ a) (terminal.from _) comm
    (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _)
  refine ⟨(β_ T _).hom ≫ l,?_,?_,?_⟩
  · ext r z
    exact congrArg (fun f : (Δ[1] : SSet.{u}) ⊗ (D : SSet) ⟶ E => f.app r (z.2,z.1)) h₂
  · ext r z
    let s : (bd : SSet.{u}).obj r := ⟨bigEdge (vertexEdge r 0),
      (SSet.mem_boundary_iff_notMem_range _).mpr ⟨1,by rintro ⟨i,e⟩; exact Fin.zero_ne_one e⟩⟩
    exact congrArg (fun f : (bd : SSet.{u}) ⊗ T ⟶ E => f.app r (s,z)) h₁
  · ext r z
    let s : (bd : SSet.{u}).obj r := ⟨bigEdge (vertexEdge r 1),
      (SSet.mem_boundary_iff_notMem_range _).mpr ⟨0,by rintro ⟨i,e⟩; exact Fin.zero_ne_one e.symm⟩⟩
    exact congrArg (fun f : (bd : SSet.{u}) ⊗ T ⟶ E => f.app r (s,z)) h₁
end Horn

abbrev PX (Z : Family.{u}) := (mappingFamily (identity Z)).spec
abbrev front (Z : Family.{u}) : PX Z ⟶ Z.spec := (projection (identity Z)).map
abbrev back (Z : Family.{u}) : PX Z ⟶ Z.spec := (endpoint (identity Z)).map
variable {Z : Family.{u}} {m : ℕ}

def runLevel (Z : Family.{u}) (m : ℕ) (a : K ⟶ ((PX Z).level m).obj) :
    K ⊗ Δ[1] ⟶ (Z.spec.level m).obj :=
  spread (V := Z.level m) (W := Z.level m) ((identity Z).atLevel m) a

section
omit [HasColimitsOfSize.{u,u} SimSpec.{u}]
lemma runLevel_zero (a : K ⟶ ((PX Z).level m).obj) :
    SSet.ι₀ ≫ runLevel Z m a = a ≫ (evaluate m).map (front Z) :=
  spread_zero (V := Z.level m) (W := Z.level m) ((identity Z).atLevel m) a

lemma runLevel_one (a : K ⟶ ((PX Z).level m).obj) :
    SSet.ι₁ ≫ runLevel Z m a = a ≫ (evaluate m).map (back Z) :=
  spread_one (V := Z.level m) (W := Z.level m) ((identity Z).atLevel m) a

lemma runLevel_inj : Function.Injective (runLevel (K := K) Z m) := by
  intro a b h
  apply spread_ext (V := Z.level m) (W := Z.level m) ((identity Z).atLevel m) _ h
  change a ≫ (evaluate m).map (front Z) = b ≫ (evaluate m).map (front Z)
  rw [← runLevel_zero,← runLevel_zero,h]

lemma runLevel_surj : Function.Surjective (runLevel (K := K) Z m) := by
  intro a
  obtain ⟨b,_,hb⟩ := combine (V := Z.level m) (W := Z.level m) a ((identity Z).atLevel m)
    (SSet.ι₀ ≫ a) rfl
  exact ⟨b,hb⟩

end

def flipLast (K : SSet.{u}) : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] where
  app _ := TypeCat.ofHom fun z => ((z.1.1,z.2),z.1.2)
  naturality _ _ _ := rfl

lemma loop_exists (Z : Family.{u}) (m : ℕ) (a : K ⟶ loopsAt ((PX Z).level m)) :
    ∃ b : K ⊗ Δ[1] ⟶ loopsAt (Z.spec.level m),
      flatten b = flipLast K ≫ runLevel Z m (flatten a) := by
  let t := flipLast K ≫ runLevel Z m (flatten a)
  have e : runLevel Z m (baseMap K ((PX Z).level m)) = baseMap (K ⊗ Δ[1]) (Z.spec.level m) := rfl
  have h : SSet.ι₀ ≫ t = baseMap _ (Z.spec.level m) := by
    change runLevel Z m (SSet.ι₀ ≫ flatten a) = _
    rw [flat_zero,e]
  have h' : SSet.ι₁ ≫ t = baseMap _ (Z.spec.level m) := by
    change runLevel Z m (SSet.ι₁ ≫ flatten a) = _
    rw [flat_one,e]
  exact ⟨roll t h h',flat_roll ..⟩

def runLoop (Z : Family.{u}) (m : ℕ) (a : K ⟶ loopsAt ((PX Z).level m)) :=
  (loop_exists Z m a).choose

lemma runLoop_flat (a : K ⟶ loopsAt ((PX Z).level m)) :
    flatten (runLoop Z m a) = flipLast K ≫ runLevel Z m (flatten a) :=
  (loop_exists Z m a).choose_spec

lemma runLoop_inj : Function.Injective (runLoop (K := K) Z m) := by
  intro a b h
  apply flat_inj
  apply runLevel_inj (Z := Z) (m := m)
  have e := congrArg flatten h
  rw [runLoop_flat,runLoop_flat] at e
  exact congrArg (fun f => flipLast K ≫ f) e

lemma runLoop_surj : Function.Surjective (runLoop (K := K) Z m) := by
  intro b
  obtain ⟨a,ha⟩ := runLevel_surj (Z := Z) (m := m) (flipLast K ≫ flatten b)
  have h : SSet.ι₀ ≫ a = baseMap K ((PX Z).level m) := by
    apply runLevel_inj (Z := Z) (m := m)
    change SSet.ι₀ ▷ Δ[1] ≫ runLevel Z m a = baseMap _ (Z.spec.level m)
    rw [ha]
    exact flat_zero b
  have h' : SSet.ι₁ ≫ a = baseMap K ((PX Z).level m) := by
    apply runLevel_inj (Z := Z) (m := m)
    change SSet.ι₁ ▷ Δ[1] ≫ runLevel Z m a = baseMap _ (Z.spec.level m)
    rw [ha]
    exact flat_one b
  refine ⟨roll a h h',flat_inj ?_⟩
  rw [runLoop_flat,flat_roll,ha]
  rfl

lemma runLoop_pre (i : L ⟶ K) (a : K ⟶ loopsAt ((PX Z).level m)) :
    runLoop Z m (i ≫ a) = i ▷ Δ[1] ≫ runLoop Z m a := by
  apply flat_inj
  change flatten _ = (i ▷ Δ[1]) ▷ Δ[1] ≫ flatten (runLoop Z m a)
  rw [runLoop_flat,runLoop_flat]
  rfl

lemma runLoop_zero (a : K ⟶ loopsAt ((PX Z).level m)) :
    SSet.ι₀ ≫ runLoop Z m a = a ≫ loopMap (front Z) m := by
  apply flat_inj
  change SSet.ι₀ ▷ Δ[1] ≫ flatten (runLoop Z m a) = _
  rw [runLoop_flat]
  exact runLevel_zero (Z := Z) (m := m) (flatten a)

lemma runLoop_one (a : K ⟶ loopsAt ((PX Z).level m)) :
    SSet.ι₁ ≫ runLoop Z m a = a ≫ loopMap (back Z) m := by
  apply flat_inj
  change SSet.ι₁ ▷ Δ[1] ≫ flatten (runLoop Z m a) = _
  rw [runLoop_flat]
  exact runLevel_one (Z := Z) (m := m) (flatten a)

lemma run_susp (a : K ⟶ ((PX Z).level n).obj) :
    runLoop Z (n+1) (a ≫ suspensionMap (PX Z) n) =
      runLevel Z n a ≫ suspensionMap Z.spec n := by
  apply flat_inj
  rw [runLoop_flat]
  ext r z
  apply (TopCat.toSSetObjEquiv (Z.level (n+1)).space r).injective
  ext t : 1
  let y := ev (A := pathsAt (identity Z) n) (a.app r z.1.1) (t.map (𝟙 r).unop)
  exact congrArg (fun s => Z.act ⟨_, .susp (smallEdge z.2)⟩ t (y.val.2 s))
    (congrArg (time (smallEdge z.1.2)) (show t = t.map (𝟙 r).unop from (StdSimplex.map_id t).symm))

lemma path_exists (Z : Family.{u}) (n : ℕ) (a : K ⟶ pathsAtLevel (PX Z) n) :
    ∃ b : K ⊗ Δ[1] ⟶ pathsAtLevel Z.spec n, headOf b = runLevel Z n (headOf a) ∧
      tailOf b = flipLast K ≫ runLoop Z (n+1) (tailOf a) := by
  apply assemble
  change SSet.ι₀ ▷ Δ[1] ≫ runLoop Z (n+1) (tailOf a) = _
  rw [← runLoop_pre,tail_zero,run_susp]

def runPath (Z : Family.{u}) (n : ℕ) (a : K ⟶ pathsAtLevel (PX Z) n) :=
  (path_exists Z n a).choose

lemma runHead (a : K ⟶ pathsAtLevel (PX Z) n) :
    headOf (runPath Z n a) = runLevel Z n (headOf a) := (path_exists Z n a).choose_spec.1
lemma runTail (a : K ⟶ pathsAtLevel (PX Z) n) :
    tailOf (runPath Z n a) = flipLast K ≫ runLoop Z (n+1) (tailOf a) :=
  (path_exists Z n a).choose_spec.2

lemma runPath_inj : Function.Injective (runPath (K := K) Z n) := by
  intro a b h
  apply path_eq
  · apply runLevel_inj (Z := Z) (m := n)
    rw [← runHead,← runHead,h]
  · apply runLoop_inj (Z := Z) (m := n+1)
    have e := congrArg tailOf h
    rw [runTail,runTail] at e
    exact congrArg (fun f => flipLast K ≫ f) e

lemma runPath_surj : Function.Surjective (runPath (K := K) Z n) := by
  intro b
  obtain ⟨x,hx⟩ := runLevel_surj (Z := Z) (m := n) (headOf b)
  obtain ⟨t,ht⟩ := runLoop_surj (Z := Z) (m := n+1) (flipLast K ≫ tailOf b)
  have e : SSet.ι₀ ≫ t = x ≫ suspensionMap (PX Z) n := by
    apply runLoop_inj (Z := Z) (m := n+1)
    rw [runLoop_pre,run_susp,hx,ht]
    exact tail_zero b
  obtain ⟨a,h,k⟩ := assemble x t e
  refine ⟨a,path_eq ?_ ?_⟩
  · rw [runHead,h,hx]
  · rw [runTail,k,ht]
    rfl

lemma runPath_pre (i : L ⟶ K) (a : K ⟶ pathsAtLevel (PX Z) n) :
    runPath Z n (i ≫ a) = i ▷ Δ[1] ≫ runPath Z n a := by
  apply path_eq
  · change headOf _ = i ▷ Δ[1] ≫ headOf (runPath Z n a)
    rw [runHead,runHead]
    rfl
  · rw [runTail,tail_pre,runLoop_pre,tail_pre,runTail]
    rfl

lemma runPath_zero (a : K ⟶ pathsAtLevel (PX Z) n) :
    SSet.ι₀ ≫ runPath Z n a = a ≫ pathMap (front Z) n := by
  apply path_eq
  · change SSet.ι₀ ≫ headOf (runPath Z n a) = _
    rw [runHead,runLevel_zero]
    simp [headOf,pathMap]
    exact Category.assoc ..
  · rw [tail_pre,runTail,tail_post]
    exact runLoop_zero (tailOf a)

lemma runPath_one (a : K ⟶ pathsAtLevel (PX Z) n) :
    SSet.ι₁ ≫ runPath Z n a = a ≫ pathMap (back Z) n := by
  apply path_eq
  · change SSet.ι₁ ≫ headOf (runPath Z n a) = _
    rw [runHead,runLevel_one]
    simp [headOf,pathMap]
    exact Category.assoc ..
  · rw [tail_pre,runTail,tail_post]
    exact runLoop_one (tailOf a)

lemma runPath_end (a : K ⟶ pathsAtLevel (PX Z) n) :
    runPath Z n a ≫ Unions.endpoint Z.spec n =
    runLoop Z (n+1) (a ≫ Unions.endpoint (PX Z) n) := by
  rw [← tail_one,runTail,← tail_one,runLoop_pre]
  rfl

omit [HasColimitsOfSize.{u,u} SimSpec.{u}] in
lemma path_comp (p : X ⟶ Y) {T : SimSpec.{u}} (q : Y ⟶ T) (n : ℕ) :
    pathMap p n ≫ pathMap q n = pathMap (p ≫ q) n := by
  apply pullback.hom_ext
  · simp [pathMap]
    erw [← Category.assoc]
    simp
    exact Category.assoc ..
  · simp [pathMap,← Functor.map_comp]
    rfl

omit [HasColimitsOfSize.{u,u} SimSpec.{u}] in
lemma pair_level {a b : K ⟶ ((pairs X).level n).obj}
    (h : a ≫ (evaluate n).map (first X) = b ≫ (evaluate n).map (first X))
    (k : a ≫ (evaluate n).map (second X) = b ≫ (evaluate n).map (second X)) : a = b := by
  ext r z
  exact Prod.ext (congrArg (fun f : K ⟶ (X.level n).obj => f.app r z) h)
    (congrArg (fun f : K ⟶ (X.level n).obj => f.app r z) k)

lemma pair_loop {a b : K ⟶ loopsAt ((pairs X).level n)}
    (h : a ≫ loopMap (first X) n = b ≫ loopMap (first X) n)
    (k : a ≫ loopMap (second X) n = b ≫ loopMap (second X) n) : a = b := by
  apply flat_inj
  apply pair_level (X := X) (n := n)
  · exact congrArg flatten h
  · exact congrArg flatten k

lemma pair_path {a b : K ⟶ pathsAtLevel (pairs X) n}
    (h : a ≫ pathMap (first X) n = b ≫ pathMap (first X) n)
    (k : a ≫ pathMap (second X) n = b ≫ pathMap (second X) n) : a = b := by
  apply path_eq
  · apply pair_level (X := X) (n := n)
    · unfold headOf
      erw [Category.assoc a,Category.assoc b]
      simpa [headOf,pathMap] using! congrArg headOf h
    · unfold headOf
      erw [Category.assoc a,Category.assoc b]
      simpa [headOf,pathMap] using! congrArg headOf k
  · apply pair_loop (X := X) (n := n+1)
    · rw [← tail_post,← tail_post,h]
    · rw [← tail_post,← tail_post,k]

open private paths_unique one_unique from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationFiniteTests

lemma terminal_test (X : SimSpec.{u}) (hx : omega X) :
    stableTest (forgetPoint (replacement.obj X)) := by
  constructor
  · intro n k j
    have : SSet.KanComplex ((replacement.obj X).level n).obj := (replacementOmega X hx).1 n
    constructor
    intro a b sq
    let E := ((replacement.obj X).level n).obj
    have s : CommSq a Λ[k+1,j].ι (terminal.from E) (terminal.from _) :=
      ⟨terminalIsTerminal.hom_ext _ _⟩
    have : HasLiftingProperty Λ[k+1,j].ι (terminal.from E) :=
      (SSet.anodyneExtensions.horn_ι j) _ ((HomotopicalAlgebra.fibration_iff _).mp inferInstance)
    have : s.HasLift := this.sq_hasLift s
    exact ⟨⟨⟨s.lift,s.fac_left,one_unique n _ _⟩⟩⟩
  · intro n k a v w h _ _
    have s : CommSq a ∂Δ[k].ι (Unions.endpoint (replacement.obj X) n) v := ⟨h⟩
    have := endpoint_rlp X hx n ∂Δ[k].ι (by infer_instance : Mono _)
    exact ⟨s.lift,s.fac_left,s.fac_right,paths_unique n _ _⟩

lemma ends_test (Z : Family.{u}) (kan : ∀ n, SSet.KanComplex (Z.spec.level n).obj)
    (he : ∀ n, (monomorphisms SSet).rlp (Unions.endpoint Z.spec n)) :
    stableTest (bothEnds Z) := by
  constructor
  · intro n k j
    constructor
    intro a w sq
    have := kan n
    obtain ⟨l,hl,h₀,h₁⟩ := hornCylinder k j (runLevel Z n a)
      (w ≫ (evaluate n).map (first Z.spec)) (w ≫ (evaluate n).map (second Z.spec))
      (by erw [runLevel_zero (Z := Z) (m := n) a,← Category.assoc,← sq.w,Category.assoc]; rfl)
      (by erw [runLevel_one (Z := Z) (m := n) a,← Category.assoc,← sq.w,Category.assoc]; rfl)
    obtain ⟨b,rfl⟩ := runLevel_surj (Z := Z) (m := n) l
    rw [runLevel_zero] at h₀
    rw [runLevel_one] at h₁
    refine ⟨⟨⟨b,runLevel_inj (Z := Z) (m := n) hl,pair_level (X := Z.spec) (n := n) ?_ ?_⟩⟩⟩
    · exact h₀
    · exact h₁
  · intro n k a v w ha hw hv
    obtain ⟨l,hl,h₀,h₁,ht⟩ := prism_lift ∂Δ[k].ι _ (he n) (runPath Z n a)
      (w ≫ pathMap (first Z.spec) n) (w ≫ pathMap (second Z.spec) n) (runLoop Z (n+1) v)
      (by rw [runPath_zero,← Category.assoc,← hw,Category.assoc,path_comp]; rfl)
      (by rw [runPath_one,← Category.assoc,← hw,Category.assoc,path_comp]; rfl)
      (by rw [runPath_end,ha,runLoop_pre])
      (by rw [runLoop_zero,Category.assoc,endpoint_nat,← Category.assoc,← hv]; rfl)
      (by rw [runLoop_one,Category.assoc,endpoint_nat,← Category.assoc,← hv]; rfl)
    obtain ⟨b,rfl⟩ := runPath_surj (Z := Z) (n := n) l
    rw [runPath_zero] at h₀
    rw [runPath_one] at h₁
    rw [runPath_end] at ht
    refine ⟨b,runPath_inj (Z := Z) (n := n) ?_,runLoop_inj (Z := Z) (m := n+1) ht,
      pair_path (X := Z.spec) (n := n) ?_ ?_⟩
    · rw [runPath_pre,hl]
    · rw [Category.assoc,path_comp]
      exact h₀
    · rw [Category.assoc,path_comp]
      exact h₁

end Comparison
end SingularTests

open SingularTests in
theorem testAcyclic (F : ℕ → SSet.{u} ⥤ SimSpec.{u})
    [HasColimitsOfSize.{u,u} SimSpec.{u}]
    [HasSmallObjectArgument.{u} (PermutationUnitSpec.boundaries F)]
    (hr : (PermutationUnitSpec.boundaries F).rlp = PermutationSpec.trivial)
    (S : MorphismProperty SimSpec.{u}) (sub : S ≤ PermutationSpec.trivial.llp)
    (eq : S.rlp = stableTest) {X Y : SimSpec.{u}} (i : X ⟶ Y)
    (hx : cofibrant X) (hi : S.rlp.llp i) : stable i := by
  refine stableByEndpoints F hr joinTrivial S sub ?_ i hx hi
  intro Z hz
  rw [eq]
  exact ⟨Comparison.terminal_test Z hz,
    Comparison.ends_test (realize Z) (replacementOmega Z hz).1 (Comparison.endpoint_rlp Z hz)⟩

end IndexGeometry.TOP05.PermutationUnit.Unions
