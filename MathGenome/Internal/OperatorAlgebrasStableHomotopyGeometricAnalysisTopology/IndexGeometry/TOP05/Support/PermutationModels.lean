import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Localization.Prod
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.KanHomotopyPullback
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationModels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PushoutProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationRestriction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationUnit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationSmash
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationDay

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.PermutationModels
open PermutationSpec ConvolutionSpec
universe u

theorem loc : PermutationSpec.loc.{u} :=
  ⟨inferInstance, fun _ _ _ hf => PermutationUnit.Unions.stableOfLevel hf⟩

open private extSing from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationDay

/-- Use the same restriction of pairings as the Day comparison. The ring
identities can then be checked at each point of a singular simplex. -/
def restrictRing {A : Sp.{u}} (r : OrthRing A) : SymRing (singular A) where
  toProductMap := PermutationDay.restrictPair r.toPairing
  one _ := pack (A := A.val.level 0) (ContinuousMap.const _ r.one)
  oneNat _ := rfl
  rightUnit := by
    intro q a x
    apply extSing (A := A.val.level a)
    intro t
    exact r.rightUnit a (ev (A := A.val.level a) x t)
  assoc := by
    intro q a b c x y z
    apply extSing (A := A.val.level (a+b+c))
    intro t
    exact r.assoc a b c (ev (A := A.val.level a) x t)
      (ev (A := A.val.level b) y t) (ev (A := A.val.level c) z t)
  comm := by
    intro q a b x y
    apply extSing (A := A.val.level (a+b))
    intro t
    exact r.comm a b (ev (A := A.val.level a) x t) (ev (A := A.val.level b) y t)

theorem strict : PermutationSpec.strict.{u} := by
  intro A r
  exact ⟨restrictRing r, by intros; rfl, by intros; rfl⟩

open Convexity SSet
open scoped Simplicial
namespace HornFiller

abbrev T (n : ℕ) := StdSimplex ℝ (Fin (n+1))
variable {n : ℕ}

def face (j : Fin (n+2)) : T n → T (n+1) := StdSimplex.map j.succAbove

theorem inFace (j : Fin (n+2)) (x : T (n+1)) :
    x ∈ Set.range (face j) ↔ x.weights j = 0 := by
  unfold face
  rw [StdSimplex.mem_range_map_iff]
  simp

theorem coord (j : Fin (n+2)) (x : T n) (k : Fin (n+1)) :
    (face j x).weights (j.succAbove k) = x.weights k :=
  Finsupp.mapDomain_apply_of_injective (Fin.succAbove_right_injective (p := j)) x.weights k

theorem inj (j : Fin (n+2)) : Function.Injective (face j) := by
  intro x y h
  apply StdSimplex.ext
  ext k
  rw [← coord j x k, h, coord]

variable {A : BasedSpace.{u}}
def simplex : (Δ[n] ⟶ sing A) ≃ C(T n,A) :=
  yonedaEquiv.trans (TopCat.toSSetObjEquiv (TopCat.of A) _)

lemma evalFace (f : Δ[n+1] ⟶ sing A) (j : Fin (n+2)) (x : T n) :
    simplex (stdSimplex.δ j ≫ f) x = simplex f (face j x) := by
  unfold simplex
  rw [Equiv.trans_apply, stdSimplex.yonedaEquiv_δ_comp]
  rfl

lemma doubleFace (j k : Fin (n+2)) (h : j ≤ k) (x : T n) :
    face k.succ (face j x) = face j.castSucc (face k x) := by
  have e : (fun a => k.succ.succAbove (j.succAbove a)) =
      (fun a => j.castSucc.succAbove (k.succAbove a)) :=
    congrArg (fun f : ⦋n⦌ ⟶ ⦋n+2⦌ => fun a => f a) (SimplexCategory.δ_comp_δ h)
  unfold face
  rw [StdSimplex.map_map, StdSimplex.map_map, e]

theorem kan (A : BasedSpace.{u}) : SSet.KanComplex (sing A) :=
  KTheoryFoundations.KanHomotopyPullback.singular_kanComplex (TopCat.of A)

end HornFiller

theorem singularKan (A : Sp.{u}) (n : ℕ) :
    SSet.KanComplex ((singular A).level n).obj := HornFiller.kan (A.val.level n)


open CategoryTheory.Functor
section Descent
variable {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
  {V : MorphismProperty C} {R : MorphismProperty D}

private theorem descent (L : C ⥤ D) (H : D ⥤ C)
    (l : V.IsInvertedBy (L ⋙ R.Q)) (h : R.IsInvertedBy (H ⋙ V.Q))
    (unit : V.Q ≅ L ⋙ H ⋙ V.Q) (counit : H ⋙ L ⋙ R.Q ≅ R.Q) :
    ∃ E : V.Localization ≌ R.Localization,
      Nonempty (V.Q ⋙ E.functor ≅ L ⋙ R.Q) ∧ Nonempty (R.Q ⋙ E.inverse ≅ H ⋙ V.Q) := by
  let F := Localization.lift _ l V.Q
  let G := Localization.lift _ h R.Q
  let a : V.Q ⋙ F ≅ L ⋙ R.Q := Localization.fac _ l V.Q
  let b : R.Q ⋙ G ≅ H ⋙ V.Q := Localization.fac _ h R.Q
  let i : 𝟭 _ ≅ F ⋙ G :=
    (Localization.fullyFaithfulWhiskeringLeft V.Q V _).preimageIso
      (unit ≪≫ isoWhiskerLeft L b.symm ≪≫ isoWhiskerRight a.symm G)
  let e : G ⋙ F ≅ 𝟭 _ :=
    (Localization.fullyFaithfulWhiskeringLeft R.Q R _).preimageIso
      (isoWhiskerRight b F ≪≫ isoWhiskerLeft H a ≪≫ counit)
  exact ⟨CategoryTheory.Equivalence.mk F G i e, ⟨a⟩, ⟨b⟩⟩

private def invertNat {K : Type (u+1)} [Category.{u} K] {F G : K ⥤ C}
    (t : F ⟶ G) (ht : ∀ X, V (t.app X)) : F ⋙ V.Q ≅ G ⋙ V.Q := by
  haveI : IsIso (whiskerRight t V.Q) := by
    exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (whiskerRight t V.Q) (fun X => V.Q_inverts _ (ht X))
  exact asIso (whiskerRight t V.Q)

end Descent

private theorem stableComp {A B C : SimSpec.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (hf : stable f) : stable (f ≫ g) ↔ stable g := by
  unfold stable at *
  refine forall_congr' fun Z => forall_congr' fun hz => ?_
  simp only [Functor.map_comp, Category.assoc]
  exact (hf Z hz).of_comp_iff' (fun h => levelWeak.Q.map g ≫ h)

section Replacement
variable {P : SimSpec.{u} ⥤ Sp.{u}} {Q : SimSpec.{u} ⥤ SimSpec.{u}}

/-- Apply the counit after replacing the restricted spectrum. -/
def replacementCounit (adj : P ⊣ U) (q : Q ⟶ 𝟭 _) : U ⋙ Q ⋙ P ⟶ 𝟭 _ :=
  whiskerRight (whiskerLeft U q) P ≫ adj.counit

theorem counitStable
    (creates : ∀ {A B : Sp.{u}} (f : A ⟶ B), W f ↔ stable (U.map f))
    (adj : P ⊣ U) (q : Q ⟶ 𝟭 _) (hq : ∀ X, stable (q.app X))
    (hu : ∀ X, stable (adj.unit.app (Q.obj X))) (A : Sp.{u}) :
    W ((replacementCounit adj q).app A) := by
  apply (creates _).mpr
  rw [← stableComp _ _ (hu (U.obj A))]
  change stable (adj.unit.app _ ≫ U.map (P.map (q.app (U.obj A)) ≫ adj.counit.app A))
  rw [Functor.map_comp, ← Category.assoc, ← Functor.comp_map, ← adj.unit.naturality,
    Category.assoc]
  change stable (q.app (U.obj A) ≫ adj.unit.app (U.obj A) ≫ U.map (adj.counit.app A))
  rw [adj.right_triangle_components]
  erw [Category.comp_id]
  exact hq _

theorem replacementStable
    (creates : ∀ {A B : Sp.{u}} (f : A ⟶ B), W f ↔ stable (U.map f))
    (adj : P ⊣ U) (q : Q ⟶ 𝟭 _) (hq : ∀ X, stable (q.app X))
    (hu : ∀ X, stable (adj.unit.app (Q.obj X))) {X Y : SimSpec.{u}}
    (f : X ⟶ Y) (hf : stable f) : W ((Q ⋙ P).map f) := by
  apply (creates _).mpr
  have hQ := (PermutationRestriction.stableSquare (q.naturality f) (hq X) (hq Y)).mpr hf
  exact (PermutationRestriction.stableSquare (adj.unit.naturality (Q.map f))
    (hu X) (hu Y)).mp hQ

end Replacement

/-- Descent of the composite comparison. The right adjoint creates
equivalences on all objects. Only the cofibrant unit is needed. -/
theorem comparisonOfUnit
    (creates : ∀ {A B : Sp.{u}} (f : A ⟶ B), W f ↔ stable (U.map f))
    (P : SimSpec.{u} ⥤ Sp.{u}) (adj : P ⊣ U) (Q : SimSpec.{u} ⥤ SimSpec.{u}) (q : Q ⟶ 𝟭 _)
    (rep : ∀ X, cofibrant (Q.obj X) ∧ trivial (q.app X) ∧ levelWeak (q.app X))
    (unit : ∀ X, cofibrant X →
      (∃ O, Nonempty (Limits.IsInitial O) ∧ ∃ i : O ⟶ P.obj X, LevelSpec.cof LevelSpec.orth i) ∧
      stable (adj.unit.app X))
    (smash : smashComparison P adj) : comparison.{u} := by
  have hq (X) : stable (q.app X) := loc.2 _ (rep X).2.2
  have hu (X) := (unit _ (rep X).1).2
  have hl : stable.IsInvertedBy ((Q ⋙ P) ⋙ W.Q) := fun _ _ f hf =>
    W.Q_inverts _ (replacementStable creates adj q hq hu f hf)
  have hr : W.IsInvertedBy (U ⋙ stable.Q) := fun _ _ f hf =>
    stable.Q_inverts _ ((creates _).mp hf)
  let c := replacementCounit adj q
  have hc := counitStable creates adj q hq hu
  obtain ⟨E,a,b⟩ := descent (Q ⋙ P) U hl hr
    ((invertNat q hq).symm ≪≫ invertNat (whiskerLeft Q adj.unit) hu) (invertNat c hc)
  exact ⟨singularKan,creates,P,adj,Q,q,E,rep,unit,a,b,smash⟩


namespace Prolong
open Limits LevelSpec
local instance : HasColimitsOfSize.{u,u} Sp.{u} := LevelModel.orthColimits

/-- A free orthogonal cell representing a singular simplex at level n. -/
def cell (n : ℕ) (q : Deg) : FreeAt orth.{u} n (TopCat.of (PermutationSpec.D q)) := by
  let : T2Space (PermutationSpec.D q) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let : FirstCountableTopology (PermutationSpec.D q) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).firstCountableTopology
  exact (LevelModel.freeAt LevelModel.orthFree n (TopCat.of (PermutationSpec.D q))).some

abbrev SimpAt (Y : Sp.{u}) (n : ℕ) (q : Deg) := ((U.obj Y).level n).obj.obj q

def post {A B : Sp.{u}} (f : A ⟶ B) (n : ℕ) (q : Deg) :
    SimpAt A n q → SimpAt B n q := ((show Hom _ _ from U.map f).app n).app q

def reprAt (Y : Sp.{u}) (n : ℕ) (q : Deg) :
    ((cell n q).obj ⟶ Y) ≃ SimpAt Y n q :=
  (Equiv.ofBijective _ ((cell n q).universal Y)).trans
    (TopCat.toSSetObjEquiv (TopCat.of (Y.val.level n)) q).symm

theorem repr_post {A B : Sp.{u}} {n q} (g : (cell n q).obj ⟶ A) (f : A ⟶ B) :
    reprAt B n q (g ≫ f) = post f n q (reprAt A n q g) := rfl

variable (X : SimSpec.{u})
abbrev Index := Σ n q, (X.level n).obj.obj q
abbrev cells (i : Index X) : Sp.{u} := (cell i.1 i.2.1).obj
abbrev raw : Sp.{u} := ∐ (cells X)

def gen (n : ℕ) (q : Deg) (x : (X.level n).obj.obj q) : SimpAt (raw X) n q :=
  reprAt (raw X) n q (Sigma.ι (cells X) ⟨n,q,x⟩)

def extend {A : Sp.{u}} (f : Hom X (U.obj A)) : raw X ⟶ A :=
  Sigma.desc (fun i : Index X => (reprAt A i.1 i.2.1).symm ((f.app i.1).app i.2.1 i.2.2))

theorem extend_gen {A : Sp.{u}} (f : Hom X (U.obj A)) n q x :
    post (extend X f) n q (gen X n q x) = (f.app n).app q x := by
  unfold gen
  erw [← repr_post]
  unfold extend
  erw [Sigma.ι_comp_desc]
  exact Equiv.apply_symm_apply _ _

/-- Congruence generated by the simplicial, basepoint and action laws,
tested against all compatible families. The index still has size u. -/
structure Relation where
  n : ℕ
  q : Deg
  lhs : SimpAt (raw X) n q
  rhs : SimpAt (raw X) n q
  eq : ∀ {A : Sp.{u}} (f : Hom X (U.obj A)),
    post (extend X f) n q lhs = post (extend X f) n q rhs

abbrev relCell (i : Relation X) : Sp.{u} := (cell i.n i.q).obj

def left : ∐ (relCell X) ⟶ raw X :=
  Sigma.desc fun i : Relation X => (reprAt _ i.n i.q).symm i.lhs

def right : ∐ (relCell X) ⟶ raw X :=
  Sigma.desc fun i : Relation X => (reprAt _ i.n i.q).symm i.rhs

abbrev obj := coequalizer (left X) (right X)
abbrev proj : raw X ⟶ obj X := coequalizer.π (left X) (right X)

theorem post_inv {A B : Sp.{u}} {n q} (f : A ⟶ B) (x : SimpAt A n q) :
    reprAt B n q ((reprAt A n q).symm x ≫ f) = post f n q x := by
  rw [repr_post, Equiv.apply_symm_apply]

theorem impose {n q} (x y : SimpAt (raw X) n q)
    (h : ∀ {A : Sp.{u}} (f : Hom X (U.obj A)),
      post (extend X f) n q x = post (extend X f) n q y) :
    post (proj X) n q x = post (proj X) n q y := by
  let i : Relation X := ⟨n,q,x,y,h⟩
  have he := congrArg (fun k => Sigma.ι (relCell X) i ≫ k)
    (coequalizer.condition (left X) (right X))
  dsimp only [left,right] at he
  erw [← Category.assoc, ← Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc] at he
  have e := congrArg (reprAt (obj X) i.n i.q) he
  exact (post_inv (proj X) x).symm.trans (e.trans (post_inv (proj X) y))

theorem respects {A : Sp.{u}} (f : Hom X (U.obj A)) :
    left X ≫ extend X f = right X ≫ extend X f := by
  apply Sigma.hom_ext
  intro i
  unfold left right
  erw [← Category.assoc, ← Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
  apply (reprAt A i.n i.q).injective
  rw [post_inv, post_inv]
  exact i.eq f

theorem post_simp {A B : Sp.{u}} (f : A ⟶ B) (n : ℕ) {p q : Deg} (a : p ⟶ q)
    (x : SimpAt A n p) :
    post f n q (((U.obj A).level n).obj.map a x) =
      ((U.obj B).level n).obj.map a (post f n p x) := rfl

theorem post_act {A B : Sp.{u}} (f : A ⟶ B) {m n : ℕ} {q : Deg} (i : Arrow q m n)
    (x : SimpAt A m q) :
    post f n q ((U.obj A).act i x) = (U.obj B).act i (post f m q x) :=
  (show Hom _ _ from U.map f).nat i x

theorem post_base {A B : Sp.{u}} (f : A ⟶ B) (n : ℕ) (q : Deg) :
    post f n q (((U.obj A).level n).pt q) = ((U.obj B).level n).pt q :=
  (show Hom _ _ from U.map f).pt n q

def unitMap : Hom X (U.obj (obj X)) where
  app n :=
    { app := fun q => ↾fun x => post (proj X) n q (gen X n q x)
      naturality := by
        intro p q a
        ext x
        change post (proj X) n q (gen X n q ((X.level n).obj.map a x)) =
          ((U.obj (obj X)).level n).obj.map a (post (proj X) n p (gen X n p x))
        rw [← post_simp]
        apply impose
        intro A f
        rw [post_simp, extend_gen, extend_gen]
        exact ConcreteCategory.congr_hom ((f.app n).naturality a) x }
  pt := by
    intro n q
    change post (proj X) n q (gen X n q _) = _
    rw [← post_base (proj X)]
    apply impose
    intro A f
    rw [post_base, extend_gen]
    exact f.pt n q
  nat := by
    intro q m n i x
    change post (proj X) n q (gen X n q (X.act i x)) =
      (U.obj (obj X)).act i (post (proj X) m q (gen X m q x))
    rw [← post_act]
    apply impose
    intro A f
    rw [post_act, extend_gen, extend_gen]
    exact f.nat i x

theorem bijective (A : Sp.{u}) :
    Function.Bijective (fun f : obj X ⟶ A => (show X ⟶ U.obj (obj X) from unitMap X) ≫ U.map f) := by
  constructor
  · intro f g h
    apply (cancel_epi (proj X)).mp
    apply Sigma.hom_ext
    rintro ⟨n,q,x⟩
    apply (reprAt A n q).injective
    rw [repr_post, repr_post]
    exact congrArg (fun k : X ⟶ U.obj A => ((show Hom _ _ from k).app n).app q x) h
  · intro f
    let k := coequalizer.desc (extend X f) (respects X f)
    have hk : proj X ≫ k = extend X f := coequalizer.π_desc _ _
    refine ⟨k, ?_⟩
    apply Hom.ext
    funext n
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro x
    change post (proj X ≫ k) n q (gen X n q x) = _
    rw [hk]
    exact extend_gen X f n q x

def homEquiv (A : Sp.{u}) : (obj X ⟶ A) ≃ (X ⟶ U.obj A) :=
  Equiv.ofBijective _ (bijective X A)

theorem natural (A B : Sp.{u}) (f : A ⟶ B) (g : obj X ⟶ A) :
    homEquiv X B (g ≫ f) = homEquiv X A g ≫ U.map f := by
  change (show X ⟶ U.obj (obj X) from unitMap X) ≫ U.map (g ≫ f) =
    ((show X ⟶ U.obj (obj X) from unitMap X) ≫ U.map g) ≫ U.map f
  rw [Functor.map_comp, Category.assoc]

def realization : SimSpec.{u} ⥤ Sp.{u} :=
  Adjunction.leftAdjointOfEquiv (G := U) (F_obj := obj) homEquiv natural

def adjunction : realization.{u} ⊣ U :=
  Adjunction.adjunctionOfEquivLeft (G := U) (F_obj := obj) homEquiv natural

end Prolong

namespace Sphere
open OrthogonalSpec Opposite
open scoped OnePoint

def level (n : ℕ) : Based.{u} where
  obj := {
    obj := fun q => ULift.{u} (Arrow q 0 n)
    map := fun f => ↾fun i => ⟨pull f i.down⟩
    map_id := by
      intro q
      apply ConcreteCategory.hom_ext
      intro x
      apply ULift.ext
      apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      exact congrArg x.down.val (StdSimplex.map_id t)
    map_comp := by
      intro p q r f g
      apply ConcreteCategory.hom_ext
      intro x
      apply ULift.ext
      apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      exact congrArg x.down.val (StdSimplex.map_comp t g.unop f.unop) }
  pt _ := ⟨⟨_,.zero⟩⟩
  nat _ := rfl

def S : SimSpec.{u} where
  level := level
  act := fun i x => ULift.up (PermutationSmash.mult i x.down)
  nat _ _ _ := rfl
  zero := by
    intro q m n x
    apply ULift.ext
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    exact infty_compose (x.down.val t)
  base := by
    intro q m n i
    apply ULift.ext
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    exact compose_infty (i.val t)
  ident := by
    intro q n x
    apply ULift.ext
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    exact unit_compose (x.down.val t)
  comp := by
    intro q a b c i j k h x
    apply ULift.ext
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    exact (congrArg (fun z => compose z (x.down.val t)) (h t)).trans
      (compose_assoc _ _ _).symm

def tip (q : Deg) : (S.{u}.level 0).obj.obj q := ULift.up ⟨_,.identArrow⟩

theorem tip_act {q : Deg} {n : ℕ} (i : Arrow q 0 n) :
    S.{u}.act i (tip q) = ULift.up i := by
  apply ULift.ext
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  exact compose_unit (i.val t)

theorem isSphere : PermutationSpec.sphere S.{u} := by
  refine ⟨tip, fun _ _ _ => rfl, fun q n => ?_⟩
  simp only [tip_act]
  exact (Equiv.ulift.{u,0} (α := Arrow q 0 n)).symm.bijective

abbrev vertex := op ⦋0⦌
def collapse (q : Deg) : vertex ⟶ q := (SimplexCategory.const _ _ 0).op

def fromPoint (A : SimSpec.{u}) (x : (A.level 0).obj.obj vertex) : Hom S A where
  app n := {
    app := fun q => ↾fun i => A.act i.down ((A.level 0).obj.map (collapse q) x)
    naturality := by
      intro p q f
      apply ConcreteCategory.hom_ext
      intro i
      change A.act (pull f i.down) ((A.level 0).obj.map (collapse q) x) =
        (A.level n).obj.map f (A.act i.down ((A.level 0).obj.map (collapse p) x))
      rw [A.nat, ← CategoryTheory.comp_apply, ← Functor.map_comp]
      rfl }
  pt n q := A.zero _
  nat := by
    intro q m n i j
    exact A.comp j.down i (PermutationSmash.mult i j.down) (fun _ => rfl) _

theorem fromPoint_tip (A : SimSpec.{u}) (x : (A.level 0).obj.obj vertex) :
    ((fromPoint A x).app 0).app vertex (tip vertex) = x := by
  change A.act ⟨_, .identArrow⟩ ((A.level 0).obj.map (collapse vertex) x) = x
  have h : collapse vertex = 𝟙 _ := congrArg Quiver.Hom.op SimplexCategory.const_eq_id
  rw [A.ident, h, CategoryTheory.Functor.map_id]
  rfl

theorem extPoint {A : SimSpec.{u}} (f g : Hom S A)
    (h : (f.app 0).app vertex (tip vertex) = (g.app 0).app vertex (tip vertex)) : f = g := by
  apply Hom.ext
  funext n
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  rintro ⟨i⟩
  have eq (k : Hom S A) : (k.app 0).app q (tip q) =
      (A.level 0).obj.map (collapse q) ((k.app 0).app vertex (tip vertex)) :=
    ConcreteCategory.congr_hom ((k.app 0).naturality (collapse q)) (tip vertex)
  rw [← tip_act, f.nat, g.nat, eq f, eq g, h]

theorem isCofibrant : cofibrant S.{u} := by
  intro A B p hp f
  let a := (show Hom A B from p).app 0
  let x := ((show Hom S B from f).app 0).app vertex (tip vertex)
  have h : HasLiftingProperty ∂Δ[0].ι a := hp 0 0
  rw [SSet.boundary_zero] at h
  have sq : CommSq (Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      a (yonedaEquiv.symm x) := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  refine ⟨fromPoint A (yonedaEquiv sq.lift), ?_⟩
  apply extPoint
  change a.app vertex (((fromPoint A (yonedaEquiv sq.lift)).app 0).app vertex (tip vertex)) = x
  rw [fromPoint_tip, ← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

def points (A : SimSpec.{u}) : (S ⟶ A) ≃ (A.level 0).obj.obj vertex where
  toFun f := ((show Hom S A from f).app 0).app vertex (tip vertex)
  invFun := fromPoint A
  left_inv f := extPoint _ f (fromPoint_tip A _)
  right_inv := fromPoint_tip A

variable {P : SimSpec.{u} ⥤ Sp.{u}} (adj : P ⊣ U)

def pointEquiv (A : Sp.{u}) : (P.obj S ⟶ A) ≃ A.val.level 0 :=
  ((adj.homEquiv S A).trans (points (U.obj A))).trans
    (TopCat.toSSetObj₀Equiv (X := TopCat.of (A.val.level 0)))

theorem point_natural {A B : Sp.{u}} (f : P.obj S ⟶ A) (g : A ⟶ B) :
    pointEquiv adj B (f ≫ g) = (show Map A B from g).level 0 (pointEquiv adj A f) := rfl

def orthFrom (A : Sp.{u}) (x : A.val.level 0) : Map Convolution.sphere A where
  level n := {
    hom := ⟨fun j => A.val.act j.down x,
      (A.property.continuous 0 n).comp (continuous_uliftDown.prodMk continuous_const)⟩
    point_eq := A.property.infinity _ _ _ }
  natural i j := A.property.composition i j.down x

def sphereIso : Convolution.sphere ≅ P.obj S := by
  let x := pointEquiv adj (P.obj S) (𝟙 _)
  let f : Convolution.sphere ⟶ P.obj S := orthFrom _ x
  let g := (pointEquiv adj Convolution.sphere).symm Convolution.tip
  have hf : (show Map _ _ from f).level 0 Convolution.tip = x :=
    (P.obj S).property.identity _ _
  have hg : (show Map _ _ from g).level 0 x = Convolution.tip := by
    unfold x
    rw [← point_natural, Category.id_comp]
    exact Equiv.apply_symm_apply _ _
  refine ⟨f,g,?_,?_⟩
  · apply Map.ext
    funext n
    apply BasedMap.ext
    intro z
    obtain ⟨j,rfl⟩ := Convolution.tipGen z
    change (show Map _ _ from g).level n ((show Map _ _ from f).level n
      (Convolution.sphere.val.act j Convolution.tip)) = Convolution.sphere.val.act j Convolution.tip
    rw [(show Map _ _ from f).natural, hf, (show Map _ _ from g).natural, hg]
  · apply (pointEquiv adj _).injective
    rw [point_natural, show pointEquiv adj _ g = Convolution.tip from Equiv.apply_symm_apply _ _]
    exact hf

def levelHomeo {A B : Sp.{u}} (e : A ≅ B) (n : ℕ) : A.val.level n ≃ₜ B.val.level n where
  toFun := (show Map A B from e.hom).level n
  invFun := (show Map B A from e.inv).level n
  left_inv x := congrArg (fun k : A ⟶ A => (show Map A A from k).level n x) e.hom_inv_id
  right_inv x := congrArg (fun k : B ⟶ B => (show Map B B from k).level n x) e.inv_hom_id
  continuous_toFun := ((show Map A B from e.hom).level n).hom.continuous
  continuous_invFun := ((show Map B A from e.inv).level n).hom.continuous

include adj in
theorem unitComparison :
    ∃ T : SimSpec.{u}, PermutationSpec.sphere T ∧ cofibrant T ∧
    ∃ e : ∀ n, homSpace.{u} 0 n ≃ₜ (P.obj T).val.level n,
      (∀ n, e n ⟨∞⟩ = ((P.obj T).val.level n).point) ∧
      ∀ m n (j : J m n) k, (P.obj T).val.act j (e m ⟨k⟩) = e n ⟨compose j k⟩ := by
  refine ⟨S, isSphere, isCofibrant, levelHomeo (sphereIso adj), ?_, ?_⟩
  · exact fun n => ((show Map _ _ from (sphereIso adj).hom).level n).point_eq
  · exact fun _ _ j k => ((show Map _ _ from (sphereIso adj).hom).natural j ⟨k⟩).symm

end Sphere


theorem trivialLevelWeak : PermutationSpec.trivial.{u} ≤ levelWeak :=
  fun _ _ _ hp => PermutationUnit.Unions.trivialLevel hp

namespace SimplexDisk
open LevelSpec HornFiller
open scoped unitInterval
variable {n : ℕ}

abbrev Ix (n : ℕ) := Fin (n+1)
def peak (f : Ix n → ℝ) := Finset.univ.sup' Finset.univ_nonempty f
lemma le_peak (f : Ix n → ℝ) (i : Ix n) : f i ≤ peak f :=
  Finset.le_sup' f (Finset.mem_univ i)
lemma peak_eq (f : Ix n → ℝ) : ∃ i, peak f = f i := by
  obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨i,h⟩

lemma peak_cont {Z : Type*} [TopologicalSpace Z] (f : Z → Ix n → ℝ)
    (h : ∀ i, Continuous fun z => f z i) : Continuous fun z => peak (f z) :=
  Continuous.finset_sup'_apply (f := fun i z => f z i) Finset.univ_nonempty (fun i _ => h i)

def den (x : Disk (n+1)) := 1 - peak (fun i => (x i).val) + ∑ i, (x i).val

lemma peak_le (x : Disk (n+1)) : peak (fun i => (x i).val) ≤ 1 := by
  obtain ⟨i,h⟩ := peak_eq (fun i => (x i).val)
  exact h.le.trans (x i).property.2

lemma den_pos (x : Disk (n+1)) : 0 < den x := by
  obtain ⟨i,h⟩ := peak_eq (fun i => (x i).val)
  have ht : (x i).val ≤ ∑ j, (x j).val :=
    Finset.single_le_sum (f := fun j => (x j).val) (fun j _ => (x j).property.1) (Finset.mem_univ i)
  unfold den
  rw [h]
  linarith

def weights (x : Disk (n+1)) : Fin (n+2) → ℝ :=
  Fin.cons ((1 - peak (fun i => (x i).val)) / den x) (fun i => (x i).val / den x)

def radial (x : Disk (n+1)) : T (n+1) where
  weights := Finsupp.equivFunOnFinite.symm (weights x)
  nonneg := by
    intro i
    change 0 ≤ weights x i
    cases i using Fin.cases with
    | zero => exact div_nonneg (sub_nonneg.mpr (peak_le x)) (den_pos x).le
    | succ i => simpa [weights] using div_nonneg (x i).property.1 (den_pos x).le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change ∑ i, weights x i = 1
    rw [Fin.sum_univ_succ]
    simp only [weights, Fin.cons_zero, Fin.cons_succ, ← Finset.sum_div, ← add_div]
    exact div_self (den_pos x).ne'

theorem radial_cont : Continuous (radial (n := n)) := by
  have hm : Continuous (fun x : Disk (n+1) => peak (fun i => (x i).val)) :=
    peak_cont _ fun _ => by fun_prop
  have hd : Continuous (den (n := n)) :=
    (continuous_const.sub hm).add (continuous_finsetSum _ fun _ _ => by fun_prop)
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  apply continuous_pi
  intro i
  change Continuous fun x => weights x i
  cases i using Fin.cases with
  | zero => exact (continuous_const.sub hm).div hd (fun x => (den_pos x).ne')
  | succ i =>
    simp only [weights, Fin.cons_succ]
    exact (continuous_apply i).subtype_val.div hd (fun x => (den_pos x).ne')

def scale (y : T (n+1)) := y.weights 0 + peak (fun i : Ix n => y.weights i.succ)

lemma scale_pos (y : T (n+1)) : 0 < scale y := by
  by_contra! h
  have he (i : Ix n) := le_peak (fun j : Ix n => y.weights j.succ) i
  have hz (i : Fin (n+2)) : y.weights i = 0 := by
    have hp (j) : 0 ≤ y.weights j := y.nonneg j
    unfold scale at h
    cases i using Fin.cases with
    | zero => linarith [hp 0, hp (0 : Ix n).succ, he 0]
    | succ i => linarith [hp 0, hp i.succ, he i]
  have ht := y.total_of_fintype
  simp [hz] at ht

def sectionMap (y : T (n+1)) : Disk (n+1) := fun i =>
  ⟨y.weights i.succ / scale y, div_nonneg (y.nonneg _) (scale_pos y).le,
    (div_le_one (scale_pos y)).mpr
      ((le_peak (fun j : Ix n => y.weights j.succ) i).trans
        (le_add_of_nonneg_left (show 0 ≤ y.weights 0 from y.nonneg _)))⟩

theorem section_cont : Continuous (sectionMap (n := n)) := by
  have hs : Continuous (scale (n := n)) :=
    (StdSimplex.continuous_weights_apply ℝ _).add
      (peak_cont _ fun i => StdSimplex.continuous_weights_apply ℝ _)
  exact continuous_pi fun i => Continuous.subtype_mk
    ((StdSimplex.continuous_weights_apply ℝ _).div hs fun y => (scale_pos y).ne') _

lemma peak_section (y : T (n+1)) :
    peak (fun i => (sectionMap y i).val) =
      peak (fun i : Ix n => y.weights i.succ) / scale y := by
  obtain ⟨i,hi⟩ := peak_eq (fun i => (sectionMap y i).val)
  obtain ⟨j,hj⟩ := peak_eq (fun j : Ix n => y.weights j.succ)
  apply le_antisymm
  · rw [hi]
    exact div_le_div_of_nonneg_right (le_peak (fun j : Ix n => y.weights j.succ) i) (scale_pos y).le
  · rw [hj]
    exact le_peak (fun i => (sectionMap y i).val) j

lemma first (y : T (n+1)) :
    1 - peak (fun i => (sectionMap y i).val) = y.weights 0 / scale y := by
  rw [peak_section, sub_eq_iff_eq_add, ← add_div]
  exact (div_self (scale_pos y).ne').symm

lemma retract (y : T (n+1)) : radial (sectionMap y) = y := by
  have hd : den (sectionMap y) = 1 / scale y := by
    unfold den
    rw [first]
    simp only [sectionMap, ← Finset.sum_div, ← add_div]
    rw [← Fin.sum_univ_succ, y.total_of_fintype]
  apply StdSimplex.ext
  ext i
  change weights (sectionMap y) i = _
  have h := (scale_pos y).ne'
  cases i using Fin.cases with
  | zero =>
    simp only [weights, Fin.cons_zero, first, hd]
    field_simp
  | succ i =>
    simp only [weights, Fin.cons_succ, hd, sectionMap]
    field_simp

lemma radial_bd (x : Disk (n+1)) (hx : x ∈ Cube.boundary (Fin (n+1))) :
    ∃ j, (radial x).weights j = 0 := by
  obtain ⟨i,hi|hi⟩ := hx
  · refine ⟨i.succ, ?_⟩
    change weights x i.succ = 0
    simp [weights,hi]
  · have he := le_peak (fun i => (x i).val) i
    rw [hi] at he
    have hm := le_antisymm (peak_le x) he
    refine ⟨0, ?_⟩
    change weights x 0 = 0
    simp [weights,hm]

lemma section_bd (y : T (n+1)) (i : Fin (n+2)) (hi : y.weights i = 0) :
    sectionMap y ∈ Cube.boundary (Fin (n+1)) := by
  cases i using Fin.cases with
  | zero =>
    obtain ⟨j,hj⟩ := peak_eq (fun j : Ix n => y.weights j.succ)
    refine ⟨j, Or.inr (Subtype.ext ?_)⟩
    change y.weights j.succ / scale y = 1
    apply (div_eq_one_iff_eq (scale_pos y).ne').mpr
    rw [scale, hi, zero_add, hj]
  | succ i =>
    refine ⟨i, Or.inl (Subtype.ext ?_)⟩
    change y.weights i.succ / scale y = 0
    rw [hi, zero_div]

variable {A B : BasedSpace.{u}}

private lemma agreementLt (a : (∂Δ[n+1] : SSet) ⟶ sing A)
    (j k : Fin (n+2)) (h : j < k) (x y : T n) (he : face j x = face k y) :
    simplex (boundary.ι j ≫ a) x = simplex (boundary.ι k ≫ a) y := by
  obtain ⟨j,rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt h)
  obtain ⟨k,rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h)
  have hjk : j ≤ k := Fin.castSucc_lt_succ_iff.mp h
  have hx : x.weights k = 0 := by
    rw [← coord j.castSucc x k, Fin.succAbove_castSucc_of_le _ _ hjk, he]
    exact (inFace _ _).mp ⟨y,rfl⟩
  cases n with
  | zero =>
    let : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
    exact (zero_ne_one (hx.symm.trans (StdSimplex.weights_apply_eq_one x k))).elim
  | succ n =>
    obtain ⟨z,rfl⟩ := (inFace k x).mpr hx
    have hy := inj k.succ ((doubleFace j k hjk z).trans he)
    subst y
    have eq : stdSimplex.δ k ≫ boundary.ι.{u} j.castSucc =
        stdSimplex.δ j ≫ boundary.ι k.succ := by
      rw [← cancel_mono ∂Δ[n+2].ι, Category.assoc, Category.assoc,
        boundary.ι_ι, boundary.ι_ι, stdSimplex.δ_comp_δ hjk]
    rw [← evalFace, ← evalFace, ← Category.assoc, eq, Category.assoc]

private lemma agreement (a : (∂Δ[n+1] : SSet) ⟶ sing A)
    (j k : Fin (n+2)) (x y : T n) (he : face j x = face k y) :
    simplex (boundary.ι j ≫ a) x = simplex (boundary.ι k ≫ a) y := by
  rcases lt_trichotomy j k with h | rfl | h
  · exact agreementLt a j k h x y he
  · rw [inj j he]
  · exact (agreementLt a k j h y x he.symm).symm

theorem glue (a : (∂Δ[n+1] : SSet) ⟶ sing A) :
    ∃ g : C(↥(Cube.boundary (Fin (n+1))),A),
      ∀ (x : ↥(Cube.boundary (Fin (n+1)))) j y, face j y = radial x.val → g x = simplex (boundary.ι j ≫ a) y := by
  let r : C(↥(Cube.boundary (Fin (n+1))),T (n+1)) :=
    ⟨_, radial_cont.comp continuous_subtype_val⟩
  have lift (x : ↥(Cube.boundary (Fin (n+1)))) : ∃ j y, face j y = r x := by
    obtain ⟨j,h⟩ := radial_bd x.val x.property
    exact ⟨j,(inFace j _).mpr h⟩
  choose idx pt hpt using lift
  let g (x : ↥(Cube.boundary (Fin (n+1)))) := simplex (boundary.ι (idx x) ≫ a) (pt x)
  have hg (x : ↥(Cube.boundary (Fin (n+1)))) (j : Fin (n+2)) (y : T n) (h : face j y = r x) :
      g x = simplex (boundary.ι j ≫ a) y := agreement a _ _ _ _ ((hpt x).trans h.symm)
  refine ⟨⟨g,?_⟩,hg⟩
  let : T2Space (T (n+1)) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let F (j : Fin (n+2)) := r ⁻¹' Set.range (face j)
  have emb (j : Fin (n+2)) : Topology.IsClosedEmbedding (face j) :=
    (StdSimplex.continuous_map ℝ j.succAbove).isClosedEmbedding (inj j)
  apply (locallyFinite_of_finite F).continuous
  · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨idx x,pt x,hpt x⟩
  · exact fun j => (emb j).isClosed_range.preimage r.continuous
  · intro j
    let b := Function.invFun (face j)
    have hb : Function.LeftInverse b (face j) := Function.leftInverse_invFun (inj j)
    have cb : ContinuousOn b (Set.range (face j)) := by
      rw [(emb j).isEmbedding.continuousOn_iff]
      exact continuousOn_id.congr hb.rightInvOn_range
    apply ((simplex (boundary.ι j ≫ a)).continuous.comp_continuousOn
      (cb.comp r.continuous.continuousOn (Set.mapsTo_preimage _ _))).congr
    intro x hx
    apply hg
    exact hb.rightInvOn_range hx

def singularMap (p : C(A,B)) : sing A ⟶ sing B := TopCat.toSSet.map (TopCat.ofHom p)

lemma map_simplex (p : C(A,B)) (a : Δ[n] ⟶ sing A) (x : T n) :
    simplex (a ≫ singularMap p) x = p (simplex a x) := rfl

theorem singularPositive (p : C(A,B)) (hp : lifts (bd (n+1)) p) :
    HasLiftingProperty ∂Δ[n+1].ι (singularMap p) := by
  constructor
  intro a b sq
  obtain ⟨g,hg⟩ := glue a
  let v : C(Disk (n+1),B) := (simplex b).comp ⟨radial,radial_cont⟩
  have comm : p.comp g = v.comp (bd (n+1)).inc := by
    apply ContinuousMap.ext
    intro x
    obtain ⟨j,hj⟩ := radial_bd x.val x.property
    obtain ⟨y,hy⟩ := (inFace j _).mpr hj
    change p (g x) = simplex b (radial x.val)
    rw [hg x j y hy, ← map_simplex, Category.assoc, sq.w, boundary.ι_ι_assoc, evalFace, hy]
  obtain ⟨l,hl,hp'⟩ := hp g v comm
  let s : C(T (n+1),A) := l.comp ⟨sectionMap, section_cont⟩
  refine ⟨⟨simplex.symm s, ?_, ?_⟩⟩
  · apply boundary.hom_ext
    intro i
    rw [boundary.ι_ι_assoc]
    apply simplex.injective
    apply ContinuousMap.ext
    intro y
    rw [evalFace, Equiv.apply_symm_apply]
    let x : ↥(Cube.boundary (Fin (n+1))) :=
      ⟨sectionMap (face i y), section_bd _ i ((inFace i _).mp ⟨y,rfl⟩)⟩
    exact (DFunLike.congr_fun hl x).trans (hg x i y (retract _).symm)
  · apply simplex.injective
    apply ContinuousMap.ext
    intro y
    rw [map_simplex, Equiv.apply_symm_apply]
    exact (DFunLike.congr_fun hp' (sectionMap y)).trans (congrArg (simplex b) (retract y))

theorem singularZero (p : C(A,B)) (hp : lifts (bd 0) p) :
    HasLiftingProperty ∂Δ[0].ι (singularMap p) := by
  constructor
  intro a b sq
  let x : T 0 := StdSimplex.single 0
  have empty (z : (bd 0).src) : False := by
    obtain ⟨i,_⟩ := z.property
    exact Fin.elim0 i
  let g : C((bd 0).src,A) := ContinuousMap.const _ A.point
  let v : C((bd 0).tgt,B) := ContinuousMap.const _ (simplex b x)
  obtain ⟨l,_,h⟩ := hp g v (ContinuousMap.ext fun z => (empty z).elim)
  let z : Disk 0 := fun i => Fin.elim0 i
  refine ⟨⟨simplex.symm (ContinuousMap.const _ (l z)), boundary.hom_ext₀, ?_⟩⟩
  apply simplex.injective
  apply ContinuousMap.ext
  intro y
  rw [map_simplex, Equiv.apply_symm_apply]
  have e : x = y := @Subsingleton.elim (T 0) (inferInstanceAs (Subsingleton (StdSimplex ℝ (Fin (⦋0⦌.len + 1))))) _ _
  exact (DFunLike.congr_fun h z).trans (congrArg (simplex b) e)

end SimplexDisk

theorem singLift {A B : Sp.{u}} (f : A ⟶ B)
    (hf : LevelSpec.fib LevelSpec.orth f) (hw : LevelSpec.weak LevelSpec.orth f) :
    PermutationSpec.trivial (U.map f) := by
  intro n k
  have := (LevelModel.convenientOrth A n).1
  have := (LevelModel.convenientOrth B n).1
  have hp : ∀ d, LevelSpec.lifts (LevelSpec.bd d) (LevelSpec.orth.map f n).hom :=
    LevelModel.boundaryTest.mpr ⟨hf n, hw n⟩
  cases k with
  | zero => exact SimplexDisk.singularZero (A := A.val.level n) (B := B.val.level n) _ (hp 0)
  | succ k => exact SimplexDisk.singularPositive (A := A.val.level n) (B := B.val.level n) _ (hp (k+1))
open Limits

/-- The lifting condition required for cofibrancy of prolongation is
entirely levelwise. -/
theorem prolongCofibrant {P : SimSpec.{u} ⥤ Sp.{u}} (adj : P ⊣ U)
    (X : SimSpec.{u}) (hx : cofibrant X) :
    ∃ O, Nonempty (IsInitial O) ∧ ∃ i : O ⟶ P.obj X, LevelSpec.cof LevelSpec.orth i := by
  let : HasColimitsOfSize.{u,u} Sp.{u} := LevelModel.orthColimits
  refine ⟨⊥_ _, ⟨initialIsInitial⟩, initial.to _, ?_⟩
  intro A B f hf
  constructor
  intro a b sq
  obtain ⟨l, hl⟩ := hx (U.map f) (singLift f hf.1 hf.2) (adj.homEquiv X B b)
  refine ⟨⟨(adj.homEquiv X A).symm l, initialIsInitial.hom_ext _ _, ?_⟩⟩
  apply (adj.homEquiv X B).injective
  rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, hl]

namespace FreeLevel
open OrthogonalSpec
open PermutationUnitSpec (evaluate)
variable (m : ℕ) (K : SSet.{u})

abbrev Terms (n : ℕ) (q : Deg) := Option (Arrow q m n × K.obj q)

inductive Collapse (n : ℕ) (q : Deg) : Terms m K n q → Terms m K n q → Prop where
  | base (x : K.obj q) : Collapse n q (some (⟨_,.zero⟩, x)) none

abbrev At (n : ℕ) (q : Deg) := Quot (Collapse m K n q)

variable {m K} {n a b : ℕ} {q r : Deg}

def inc (i : Arrow q m n) (x : K.obj q) : At m K n q := Quot.mk _ (some (i,x))
def base : At m K n q := Quot.mk _ none

lemma vanish (x : K.obj q) : inc (m := m) (n := n) (K := K) ⟨_,.zero⟩ x = base :=
  Quot.sound (.base x)

def fold {Z : Type u} (z : Z) (f : Arrow q m n → K.obj q → Z)
    (h : ∀ x, f ⟨_,.zero⟩ x = z) : At m K n q → Z :=
  Quot.lift (fun t => Option.elim t z (Function.uncurry f)) (by
    intro a b hab
    cases hab with
    | base x => exact h x)

def changeDeg (g : q ⟶ r) : At m K n q → At m K n r :=
  fold base (fun i x => inc (pull g i) (K.map g x)) (fun x => vanish (K := K) (K.map g x))

def act (j : Arrow q a b) : At m K a q → At m K b q :=
  fold base (fun i x => inc (PermutationSmash.mult j i) x) (by
    intro x
    have h : PermutationSmash.mult j (⟨_,.zero⟩ : Arrow q m a) = (⟨_,.zero⟩ : Arrow q m b) :=
      Subtype.ext (ContinuousMap.ext fun t => compose_infty (j.val t))
    rw [h]
    exact vanish x)

variable (m K)
def level (n : ℕ) : Based.{u} where
  obj := {
    obj := At m K n
    map := fun g => ↾(changeDeg g)
    map_id := by
      intro q
      apply ConcreteCategory.hom_ext
      rintro ⟨_|⟨i,x⟩⟩
      · rfl
      change inc (K := K) (pull (𝟙 q) i) (K.map (𝟙 q) x) = inc i x
      have h : pull (𝟙 q) i = i :=
        Subtype.ext (ContinuousMap.ext fun t => congrArg i.val (StdSimplex.map_id t))
      rw [h,CategoryTheory.Functor.map_id]
      rfl
    map_comp := by
      intro p q r f g
      apply ConcreteCategory.hom_ext
      rintro ⟨_|⟨i,x⟩⟩
      · rfl
      change inc (K := K) (pull (f ≫ g) i) (K.map (f ≫ g) x) =
        inc (pull g (pull f i)) (K.map g (K.map f x))
      have h : pull (f ≫ g) i = pull g (pull f i) :=
        Subtype.ext (ContinuousMap.ext fun t => congrArg i.val (StdSimplex.map_comp t g.unop f.unop))
      rw [h,CategoryTheory.Functor.map_comp]
      rfl }
  pt _ := base
  nat _ := rfl

def free : SimSpec.{u} where
  level := level m K
  act := fun j => act j
  nat := by
    intro p q a b f i
    rintro ⟨_|⟨j,x⟩⟩ <;> rfl
  zero := by
    intro q a b
    rintro ⟨_|⟨i,x⟩⟩
    · rfl
    have h : PermutationSmash.mult (⟨_,.zero⟩ : Arrow q a b) i = (⟨_,.zero⟩ : Arrow q m b) :=
      Subtype.ext (ContinuousMap.ext fun t => infty_compose (i.val t))
    exact (congrArg (fun j => inc (K := K) j x) h).trans (vanish x)
  base _ := rfl
  ident := by
    intro q n
    rintro ⟨_|⟨i,x⟩⟩
    · rfl
    have h : PermutationSmash.mult (⟨_,.identArrow⟩ : Arrow q n n) i = i :=
      Subtype.ext (ContinuousMap.ext fun t => unit_compose (i.val t))
    exact congrArg (fun j => inc (K := K) j x) h
  comp := by
    intro q a b c i j k h
    rintro ⟨_|⟨l,x⟩⟩
    · rfl
    have e : PermutationSmash.mult k l = PermutationSmash.mult j (PermutationSmash.mult i l) :=
      Subtype.ext (ContinuousMap.ext fun t =>
        (congrArg (fun z => compose z (l.val t)) (h t)).trans (compose_assoc _ _ _).symm)
    exact congrArg (fun z => inc (K := K) z x) e

def generator : K ⟶ (evaluate m).obj (free m K) where
  app _ := ↾fun x => inc (K := K) (m := m) ⟨_,.identArrow⟩ x
  naturality _ _ _ := rfl

variable (X : SimSpec.{u})

def lift (f : K ⟶ (evaluate m).obj X) : Hom (free m K) X where
  app n := {
    app := fun q => ↾(fold ((X.level n).pt q)
      (fun i x => X.act i (f.app q x)) (fun x => X.zero _))
    naturality := by
      intro p q g
      apply ConcreteCategory.hom_ext
      rintro ⟨_|⟨i,x⟩⟩
      · exact ((X.level n).nat g).symm
      change X.act (pull g i) (f.app q (K.map g x)) =
        (X.level n).obj.map g (X.act i (f.app p x))
      refine Eq.trans ?_ (X.nat g i (f.app p x)).symm
      exact congrArg (X.act (pull g i)) (ConcreteCategory.congr_hom (f.naturality g) x) }
  pt _ _ := rfl
  nat := by
    intro q a b j
    rintro ⟨_|⟨i,x⟩⟩
    · exact (X.base j).symm
    exact X.comp i j (PermutationSmash.mult j i) (fun _ => rfl) _

def equivalence : (free m K ⟶ X) ≃ (K ⟶ (evaluate m).obj X) where
  toFun g := generator m K ≫ (evaluate m).map g
  invFun := lift m K X
  left_inv g := by
    apply Hom.ext
    funext n
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    rintro ⟨_|⟨i,x⟩⟩
    · exact ((show Hom _ _ from g).pt n q).symm
    have e : PermutationSmash.mult i (⟨_,.identArrow⟩ : Arrow q m m) = i :=
      Subtype.ext (ContinuousMap.ext fun t => compose_unit (i.val t))
    have h := (show Hom _ _ from g).nat i ((generator m K).app q x)
    have h' : (free m K).act i ((generator m K).app q x) = inc (K := K) i x :=
      congrArg (fun j => inc (K := K) j x) e
    rw [h'] at h
    exact h.symm
  right_inv f := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro x
    exact X.ident (f.app q x)

theorem natural (Y : SimSpec.{u}) (g : X ⟶ Y) (h : free m K ⟶ X) :
    equivalence m K Y (h ≫ g) = equivalence m K X h ≫ (evaluate m).map g := rfl

def functor : SSet.{u} ⥤ SimSpec.{u} :=
  Adjunction.leftAdjointOfEquiv (G := evaluate m) (F_obj := free m) (equivalence m) (natural m)

def adjunction : functor.{u} m ⊣ evaluate m :=
  Adjunction.adjunctionOfEquivLeft (G := evaluate m) (F_obj := free m) (equivalence m) (natural m)

abbrev generators : MorphismProperty SimSpec.{u} :=
  PermutationUnitSpec.boundaries functor

theorem generators_rlp : generators.{u}.rlp = PermutationSpec.trivial := by
  ext A B p
  constructor
  · intro h n k
    exact ((adjunction n).hasLiftingProperty_iff ∂Δ[k].ι p).mp (h _ ⟨(n,k)⟩)
  · rintro h _ _ _ ⟨⟨n,k⟩⟩
    exact ((adjunction n).hasLiftingProperty_iff ∂Δ[k].ι p).mpr (h n k)

end FreeLevel

namespace FreeLevel
open MorphismProperty
def zero : SimSpec.{u} := (functor 0).obj (⊥_ SSet.{u})

def initialZero : IsInitial zero.{u} :=
  IsInitial.ofUniqueHom
    (fun Y => ((adjunction 0).homEquiv (⊥_ SSet.{u}) Y).symm (initial.to _))
    (fun Y f => by
      apply ((adjunction 0).homEquiv (⊥_ SSet.{u}) Y).injective
      exact initialIsInitial.hom_ext _ _)

def initialArrows : SimSpec.{u} ⥤ CategoryTheory.Arrow SimSpec.{u} where
  obj X := CategoryTheory.Arrow.mk (initialZero.to X)
  map f := CategoryTheory.Arrow.homMk (𝟙 _) f (initialZero.hom_ext _ _)
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

theorem replacement [HasSmallObjectArgument.{u} generators.{u}] :
    ∃ (Q : SimSpec.{u} ⥤ SimSpec.{u}) (q : Q ⟶ 𝟭 _),
      ∀ X, cofibrant (Q.obj X) ∧ PermutationSpec.trivial (q.app X) := by
  let F := functorialFactorizationData generators.{u}.rlp.llp generators.rlp
  refine ⟨initialArrows ⋙ F.Z, whiskerLeft initialArrows F.p, fun X => ⟨?_,?_⟩⟩
  · apply PermutationUnit.Unions.cofibrantOfInitial initialZero (f := F.i.app (initialArrows.obj X))
    rw [← generators_rlp]
    exact F.hi _
  · rw [← generators_rlp]
    exact F.hp _

end FreeLevel

end IndexGeometry.TOP05.PermutationModels
namespace IndexGeometry.TOP05.PermutationModels
open PermutationSpec CategoryTheory.Limits
namespace Colimits
open PermutationUnitSpec (evaluate)
variable {J : Type u} [SmallCategory J] (F : J ⥤ SimSpec.{u})
abbrev ColElm (n : ℕ) (q : Deg) := Option (Σ j, ((F.obj j).level n).obj.obj q)

inductive ColRel (n : ℕ) (q : Deg) : ColElm F n q → ColElm F n q → Prop where
  | base (j) : ColRel n q (some ⟨j, ((F.obj j).level n).pt q⟩) none
  | along {j k} (f : j ⟶ k) (x) :
      ColRel n q (some ⟨j,x⟩) (some ⟨k, ((evaluate n).map (F.map f)).app q x⟩)

abbrev ColAt (n : ℕ) (q : Deg) := Quot (ColRel F n q)
variable {n a b : ℕ} {q r : Deg}

def inc (j : J) (x : ((F.obj j).level n).obj.obj q) : ColAt F n q :=
  Quot.mk _ (some ⟨j,x⟩)

def pt : ColAt F n q := Quot.mk _ none

def recAt {Z : Type u} (z : Z) (f : ∀ j, ((F.obj j).level n).obj.obj q → Z)
    (hb : ∀ j, f j (((F.obj j).level n).pt q) = z)
    (hn : ∀ {j k} (g : j ⟶ k) x, f j x = f k (((evaluate n).map (F.map g)).app q x)) :
    ColAt F n q → Z :=
  Quot.lift (fun t => Option.elim t z fun p => f p.1 p.2) (by
    intro l r h
    cases h with
    | base j => exact hb j
    | along g x => exact hn g x)

def changeDeg (g : q ⟶ r) : ColAt F n q → ColAt F n r :=
  recAt F (pt F) (fun j x => inc F j (((F.obj j).level n).obj.map g x))
    (by intro j; rw [Based.nat]; exact Quot.sound (.base j))
    (by
      intro j k f x
      have h := ConcreteCategory.congr_hom (((evaluate n).map (F.map f)).naturality g) x
      refine (Quot.sound (ColRel.along (F := F) (n := n) (q := r) f (((F.obj j).level n).obj.map g x))).trans ?_
      exact congrArg (inc F (n := n) (q := r) k) h)

def action (i : Arrow q a b) : ColAt F a q → ColAt F b q :=
  recAt F (pt F) (fun j x => inc F j ((F.obj j).act i x))
    (by intro j; rw [SimSpec.base]; exact Quot.sound (.base j))
    (by
      intro j k f x
      refine (Quot.sound (ColRel.along (F := F) (n := b) (q := q) f ((F.obj j).act i x))).trans ?_
      exact congrArg (inc F (n := b) (q := q) k) ((show Hom _ _ from F.map f).nat i x))

def level (n : ℕ) : Based.{u} where
  obj := {
    obj := ColAt F n
    map := fun g => ↾(changeDeg F g)
    map_id := by
      intro p
      apply ConcreteCategory.hom_ext
      rintro ⟨_|⟨j,x⟩⟩
      · rfl
      change inc F j (((F.obj j).level n).obj.map (𝟙 p) x) = inc F j x
      rw [CategoryTheory.Functor.map_id]
      rfl
    map_comp := by
      intro p q r f g
      apply ConcreteCategory.hom_ext
      rintro ⟨_|⟨j,x⟩⟩
      · rfl
      exact congrArg (inc F (n := n) (q := r) j)
        (ConcreteCategory.congr_hom (((F.obj j).level n).obj.map_comp f g) x) }
  pt _ := pt F
  nat _ := rfl

def obj : SimSpec.{u} where
  level := level F
  act := fun i => action F i
  nat := by
    intro p q a b f i
    rintro ⟨_|⟨j,x⟩⟩
    · rfl
    exact congrArg (inc F (n := b) (q := q) j) ((F.obj j).nat f i x)
  zero := by
    intro q a b
    rintro ⟨_|⟨j,x⟩⟩
    · rfl
    exact (congrArg (inc F (n := b) (q := q) j) ((F.obj j).zero (n := b) x)).trans
      (Quot.sound (.base j))
  base _ := rfl
  ident := by
    intro q n
    rintro ⟨_|⟨j,x⟩⟩
    · rfl
    exact congrArg (inc F (n := n) (q := q) j) ((F.obj j).ident x)
  comp := by
    intro q a b c i j k h
    rintro ⟨_|⟨l,x⟩⟩
    · rfl
    exact congrArg (inc F (n := c) (q := q) l) ((F.obj l).comp i j k h x)

def leg (j : J) : Hom (F.obj j) (obj F) where
  app n := {app := fun q => ↾(inc F (n := n) (q := q) j), naturality := by intros; rfl}
  pt _ _ := Quot.sound (.base j)
  nat _ _ := rfl

def cocone : Cocone F where
  pt := obj F
  ι := {
    app := fun j => leg F j
    naturality := by
      intro j k f
      apply Hom.ext
      funext n
      apply NatTrans.ext
      funext q
      apply ConcreteCategory.hom_ext
      intro x
      exact (Quot.sound (ColRel.along (F := F) (n := n) (q := q) f x)).symm }

def descend (s : Cocone F) : Hom (obj F) s.pt where
  app n := {
    app := fun q => ↾(recAt F ((s.pt.level n).pt q)
      (fun j => ((evaluate n).map (s.ι.app j)).app q)
      (fun j => (show Hom _ _ from s.ι.app j).pt n q)
      (by
        intro j k g x
        exact congrArg (fun l => (((evaluate n).map l).app q) x) (s.w g).symm))
    naturality := by
      intro p q g
      apply ConcreteCategory.hom_ext
      rintro ⟨_|⟨j,x⟩⟩
      · exact ((s.pt.level n).nat g).symm
      exact ConcreteCategory.congr_hom (((evaluate n).map (s.ι.app j)).naturality g) x }
  pt _ _ := rfl
  nat := by
    intro q a b i
    rintro ⟨_|⟨j,x⟩⟩
    · exact (s.pt.base i).symm
    exact (show Hom _ _ from s.ι.app j).nat i x

def colimit : IsColimit (cocone F) where
  desc s := descend F s
  fac _ _ := rfl
  uniq s g h := by
    apply Hom.ext
    funext n
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    rintro ⟨_|⟨j,x⟩⟩
    · exact (show Hom _ _ from g).pt n q
    exact congrArg (fun l => (((evaluate n).map l).app q) x) (h j)

theorem allColimits : HasColimitsOfSize.{u,u} SimSpec.{u} :=
  ⟨fun _ _ => ⟨fun G => ⟨⟨cocone G, colimit G⟩⟩⟩⟩

open MorphismProperty
open scoped Simplicial
attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

theorem small : HasSmallObjectArgument.{u} FreeLevel.generators.{u} := by
  have := allColimits.{u}
  refine ⟨⟨Cardinal.aleph0.{u}, inferInstance, inferInstance, {
    isSmall := by exact isSmall_ofHoms _
    preservesColimit := ?_ }⟩⟩
  rintro A B X Y i ⟨⟨m,k⟩⟩ f hf
  have := PermutationUnit.Unions.freeFinite FreeLevel.adjunction m (∂Δ[k] : SSet.{u})
  have := preservesColimitsOfShape_of_isCardinalPresentable
    ((FreeLevel.functor m).obj (∂Δ[k] : SSet.{u})) Cardinal.aleph0.{u} Cardinal.aleph0.{u}.ord.ToType
  infer_instance

end Colimits

theorem cofibrantReplacement :
    ∃ (Q : SimSpec.{u} ⥤ SimSpec.{u}) (q : Q ⟶ 𝟭 _),
      ∀ X, cofibrant (Q.obj X) ∧ PermutationSpec.trivial (q.app X) ∧ levelWeak (q.app X) := by
  have := Colimits.small.{u}
  obtain ⟨Q,q,h⟩ := FreeLevel.replacement.{u}
  exact ⟨Q,q,fun X => ⟨(h X).1,(h X).2,trivialLevelWeak _ (h X).2⟩⟩

open ConvolutionSpec

/-- Apply the cellular unit theorem with the free evaluation adjunctions
and the boundary maps used above for cofibrant replacement. -/
theorem stableUnit {P : SimSpec.{u} ⥤ Sp.{u}} (adj : P ⊣ U) :
    ∀ X, cofibrant X → stable (adj.unit.app X) :=
  PermutationUnit.stableUnit P adj singularKan (prolongCofibrant adj)
    FreeLevel.functor FreeLevel.adjunction Colimits.allColimits Colimits.small
    FreeLevel.generators_rlp

/-- Both the unit and the binary smash are computed on cofibrant models.
The Day structure on the image of the smash uses its universal pairing. -/
theorem compatibleSmash {P : SimSpec.{u} ⥤ Sp.{u}} (adj : P ⊣ U) :
    smashComparison P adj := by
  refine ⟨Sphere.unitComparison adj, ?_⟩
  intro A B hA hB
  obtain ⟨C,p,hp,hC⟩ := PermutationSmash.existsCofibrant A B hA hB
  exact ⟨C,p,hp,hC,PermutationDay.transport P adj A B C p hA hB hC hp⟩

/-- Realization and orthogonal prolongation on cofibrant replacements
induce the equivalence inverse to singular restriction. -/
theorem comparison : PermutationSpec.comparison.{u} := by
  obtain ⟨Q,q,rep⟩ := cofibrantReplacement.{u}
  exact comparisonOfUnit (PermutationRestriction.creates singularKan)
    Prolong.realization Prolong.adjunction Q q rep
    (fun X h => ⟨prolongCofibrant Prolong.adjunction X h, stableUnit Prolong.adjunction X h⟩)
    (compatibleSmash Prolong.adjunction)

end IndexGeometry.TOP05.PermutationModels

namespace IndexGeometry.TOP05.PermutationModels.Derived
open PermutationSpec ConvolutionSpec CategoryTheory.Limits
universe u

/-- The point-set tensor on the orthogonal side, with the specified order
of the two coordinate blocks. -/
def orthTensor : Sp.{u} × Sp.{u} ⥤ Sp.{u} where
  obj X := Convolution.day X.1 X.2
  map f := Convolution.mul f.1 f.2
  map_id X := Convolution.mulId X.1 X.2
  map_comp f g := (Convolution.mulComp f.1 f.2 g.1 g.2).symm

def orthCofibrant (A : Sp.{u}) : Prop :=
  ∃ O, Nonempty (IsInitial O) ∧ ∃ i : O ⟶ A, LevelSpec.cof LevelSpec.orth i

section Orthogonal
open IndexGeometry.TOP05.Convolution OrthogonalSpec
variable {A B C D : Sp.{u}}

private def initialDay {O : Sp.{u}} (hO : IsInitial O) (X : Sp.{u}) :
    IsInitial (day X O) := by
  have := (adj X).isLeftAdjoint
  exact (IsInitial.isInitialObj (byRight X) O hO).ofIso (braiding O X)

/-- Smashing an acyclic cofibration with a cofibrant spectrum is the
pushout product with the map from the initial spectrum. -/
theorem acyclicRight (hC : orthCofibrant C) (i : A ⟶ B)
    (hi : LevelSpec.cof LevelSpec.orth i) (wi : W i) :
    W ((byRight C).map i) := by
  obtain ⟨O,⟨hO⟩,j,hj⟩ := hC
  let f : day A O ⟶ day B O := mul i (one O)
  let g : day A O ⟶ day A C := mul (one A) j
  let l : day B O ⟶ day A C := (initialDay hO B).to _
  have : IsIso f := isIso_of_isInitial (initialDay hO A) (initialDay hO B) f
  have sq : IsPushout f g l (𝟙 _) :=
    IsPushout.of_horiz_isIso ⟨(initialDay hO A).hom_ext _ _⟩
  have eq : l ≫ (byRight C).map i = (show day B O ⟶ day B C from mul (one B) j) :=
    (initialDay hO B).hom_ext _ _
  refine (PushoutProduct.pushoutProduct i j hi hj (canonical A O) (canonical B O)
    (canonical A C) (canonical B C) ((byRight C).map i)
    (mulP i (one O)) (mulP (one A) j) sq ?_ ?_).2 (.inl wi)
  · erw [eq]
    exact mulP (one B) j
  · erw [Category.id_comp]
    exact mulP i (one C)

open HomotopicalAlgebra in
theorem invertRight (hA : orthCofibrant A) (hB : orthCofibrant B)
    (hC : orthCofibrant C) (f : A ⟶ B) (hf : W f) :
    IsIso (W.Q.map ((byRight C).map f)) := by
  obtain ⟨_,_,_,_,_,_,_,_,M,hw,_,hc,_⟩ := StableModel.both.{u}.2
  let : ModelCategory Sp.{u} := M
  have cof (X : Sp.{u}) (hX : orthCofibrant X) : IsCofibrant X := by
    obtain ⟨O,⟨hO⟩,k,hk⟩ := hX
    rw [isCofibrant_iff_of_isInitial k hO, cofibration_iff, hc]
    exact hk
  have := cof A hA
  have := cof B hB
  have : WeakEquivalence f := by rw [weakEquivalence_iff,hw]; exact hf
  let F := byRight C ⋙ W.Q
  have ac {X Y : Sp.{u}} (i : X ⟶ Y) [Cofibration i] [WeakEquivalence i] :
      IsIso (F.map i) := by
    apply W.Q_inverts
    exact acyclicRight hC i (by rw [← hc, ← cofibration_iff]; infer_instance)
      (by change StableModelSpec.stable restriction i
          rw [← hw, ← weakEquivalence_iff]; infer_instance)
  obtain ⟨t⟩ := (inferInstance : Nonempty (CofibrantBrownFactorization f))
  have := ac t.i
  have := ac t.s
  have : IsIso (F.map t.p) := by
    rw [← isIso_comp_left_iff (F.map t.s), ← F.map_comp, t.s_p, F.map_id]
    infer_instance
  change IsIso (F.map f)
  rw [← t.fac, F.map_comp]
  infer_instance

theorem invertTensor (hA : orthCofibrant A) (hB : orthCofibrant B)
    (hC : orthCofibrant C) (hD : orthCofibrant D)
    (f : A ⟶ B) (g : C ⟶ D) (hf : W f) (hg : W g) :
    IsIso (W.Q.map (show day A C ⟶ day B D from mul f g)) := by
  have h₁ : IsIso (W.Q.map (show day A C ⟶ day B C from mul f (one C))) :=
    invertRight hA hB hC f hf
  have h₂ : IsIso (W.Q.map (show day C B ⟶ day D B from mul g (one B))) :=
    invertRight hC hD hB g hg
  have e : (show day B C ⟶ day B D from mul (one B) g) ≫ (braiding B D).hom =
      (braiding B C).hom ≫ mul g (one B) := braidNat (one B) g
  have h₃ : IsIso (W.Q.map (show day B C ⟶ day B D from mul (one B) g)) := by
    rw [← isIso_comp_right_iff _ (W.Q.map (braiding B D).hom), ← W.Q.map_comp, e, W.Q.map_comp]
    infer_instance
  have d : (show day A C ⟶ day B C from mul f (one C)) ≫ mul (one B) g =
      mul f g := mulComp f (one C) (one B) g
  rw [← d, W.Q.map_comp]
  infer_instance

end Orthogonal

section Pairings
open OrthogonalSpec (Map)
open private extSing from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationDay
open PermutationSmash (El pairing universal descend runGen)
open PermutationDay (prePair)
variable {A B C D : SimSpec.{u}}

abbrev atLevel (f : A ⟶ B) {q : Deg} {n : ℕ} (x : El A n q) : El B n q :=
  ((show Hom A B from f).app n).app q x

def tensorMap (f : A ⟶ C) (g : B ⟶ D) :
    PermutationSmash.smash A B ⟶ PermutationSmash.smash C D :=
  descend (prePair (pairing C D) f g)

lemma tensorMap_pair (f : A ⟶ C) (g : B ⟶ D) (q : Deg) (a b : ℕ) (x : El A a q) (y : El B b q) :
    atLevel (tensorMap f g) ((pairing A B).pair q a b x y) =
      (pairing C D).pair q a b (atLevel f x) (atLevel g y) :=
  runGen (prePair (pairing C D) f g) x y

def symTensor : SimSpec.{u} × SimSpec.{u} ⥤ SimSpec.{u} where
  obj X := PermutationSmash.smash X.1 X.2
  map f := tensorMap f.1 f.2
  map_id X := (universal X.1 X.2 _ (pairing X.1 X.2)).unique
    (tensorMap_pair (𝟙 X.1) (𝟙 X.2)) (by intros; rfl)
  map_comp {X Y Z} f g := by
    apply (universal X.1 X.2 _ (prePair (pairing Z.1 Z.2) (f.1 ≫ g.1) (f.2 ≫ g.2))).unique
    · exact tensorMap_pair (f.1 ≫ g.1) (f.2 ≫ g.2)
    · intro q a b x y
      exact (congrArg (fun z => atLevel (tensorMap g.1 g.2) z)
        (tensorMap_pair f.1 f.2 q a b x y)).trans (tensorMap_pair g.1 g.2 q a b _ _)

variable {P : SimSpec.{u} ⥤ Sp.{u}} (adj : P ⊣ U)

/-- Restrict the canonical orthogonal pairing along both adjunction units. -/
def restricted (A B : SimSpec.{u}) :
    ProductMap A B (U.obj (Convolution.day (P.obj A) (P.obj B))) :=
  PermutationDay.restrict adj (Convolution.pair (P.obj A) (P.obj B))

lemma unit_natural (f : A ⟶ B) {q : Deg} {n : ℕ} (x : El A n q) (t : PermutationSpec.D q) :
    PermutationDay.gen adj B q n (atLevel f x) t =
      (show Map (P.obj A) (P.obj B) from P.map f).level n (PermutationDay.gen adj A q n x t) := by
  have h : ((show Hom B (U.obj (P.obj B)) from adj.unit.app B).app n).app q (atLevel f x) =
      ((show Hom _ _ from U.map (P.map f)).app n).app q (atLevel (adj.unit.app A) x) :=
    congrArg (fun k : A ⟶ U.obj (P.obj B) => atLevel k x) (adj.unit.naturality f)
  unfold PermutationDay.gen
  erw [h]
  rfl

/-- Comparison before localization, natural in both inputs. -/
def compare : symTensor.{u} ⟶ P.prod P ⋙ orthTensor ⋙ U where
  app X := descend (restricted adj X.1 X.2)
  naturality := by
    rintro ⟨A,B⟩ ⟨C,D⟩ ⟨f,g⟩
    apply (universal A B _ (prePair (restricted adj C D) f g)).unique
    · intro q a b x y
      exact (congrArg (fun z => atLevel (descend (restricted adj C D)) z)
        (tensorMap_pair f g q a b x y)).trans (runGen (restricted adj C D) _ _)
    · intro q a b x y
      let k : Convolution.day (P.obj A) (P.obj B) ⟶ Convolution.day (P.obj C) (P.obj D) :=
        Convolution.mul (P.map f) (P.map g)
      refine (congrArg (fun z => atLevel (U.map k) z)
        (runGen (restricted adj A B) x y)).trans ?_
      apply extSing (A := (Convolution.day (P.obj C) (P.obj D)).val.level (a+b))
      intro t
      change (Convolution.mul (P.map f) (P.map g)).level (a+b)
        (Convolution.p _ _ a b (PermutationDay.gen adj A q a x t) (PermutationDay.gen adj B q b y t)) =
        Convolution.p _ _ a b (PermutationDay.gen adj C q a (atLevel f x) t)
          (PermutationDay.gen adj D q b (atLevel g y) t)
      rw [Convolution.mulP,unit_natural,unit_natural]

open IndexGeometry.TOP05.Convolution in
def dayIso {X Y Z : Sp.{u}} (d : Day X Y Z) : Z ≅ day X Y where
  hom := liftPair d (pair X Y)
  inv := liftPair (canonical X Y) (Convolution.pairing d)
  hom_inv_id := by
    apply extP d
    intro a b x y
    exact (congrArg ((liftPair (canonical X Y) (Convolution.pairing d)).level _)
      (liftP d (pair X Y) a b x y)).trans (liftP _ (Convolution.pairing d) _ _ _ _)
  inv_hom_id := by
    apply extP (canonical X Y)
    intro a b x y
    exact (congrArg ((liftPair d (pair X Y)).level _)
      (liftP (canonical X Y) (Convolution.pairing d) a b x y)).trans (liftP d (pair X Y) _ _ _ _)

/-- The comparison is the stable unit of the smash followed by the
restriction of the isomorphism supplied by the Day universal property. -/
theorem compareStable (hA : cofibrant A) (hB : cofibrant B) :
    stable ((compare adj).app (A,B)) := by
  have h : cofibrant (PermutationSmash.smash A B) :=
    PermutationSmash.cofibrantOfUniversal _ (universal A B) hA hB
  obtain ⟨d,hd⟩ := PermutationDay.transport P adj A B _ (pairing A B) hA hB h (universal A B)
  have e : adj.unit.app (PermutationSmash.smash A B) ≫ U.map (dayIso d).hom =
      (compare adj).app (A,B) := by
    apply (universal A B _ (restricted adj A B)).unique
    · intro q a b x y
      apply extSing (A := (Convolution.day (P.obj A) (P.obj B)).val.level (a+b))
      intro t
      exact (congrArg ((Convolution.liftPair d (Convolution.pair (P.obj A) (P.obj B))).level _)
        (hd q a b x y t)).trans (Convolution.liftP d _ a b _ _)
    · exact fun _ _ _ x y => runGen (restricted adj A B) x y
  rw [← e]
  apply (stableComp _ (U.map (dayIso d).hom) (stableUnit adj _ h)).mpr
  exact loc.2 _ (PermutationRestriction.weakOfIso _ (by infer_instance))

end Pairings
open CategoryTheory.Functor

/-- Both smash bifunctors on the localized categories are computed by
applying the point-set smash to cofibrant models. The last two isomorphisms
identify the derived binary product and the sphere under the equivalence. -/
theorem monoidalComparison :
    ∃ (P : SimSpec.{u} ⥤ Sp.{u}) (_ : P ⊣ U)
      (Q : SimSpec.{u} ⥤ SimSpec.{u}) (q : Q ⟶ 𝟭 _)
      (R : Sp.{u} ⥤ Sp.{u}) (r : R ⟶ 𝟭 _)
      (E : stable.{u}.Localization ≌ W.{u}.Localization)
      (L : stable.Localization × stable.Localization ⥤ stable.Localization)
      (M : W.Localization × W.Localization ⥤ W.Localization),
      (∀ X, cofibrant (Q.obj X) ∧ PermutationSpec.trivial (q.app X) ∧ levelWeak (q.app X)) ∧
      (∀ Y, orthCofibrant (R.obj Y) ∧ W (r.app Y)) ∧
      Nonempty (stable.Q ⋙ E.functor ≅ Q ⋙ P ⋙ W.Q) ∧
      Nonempty (W.Q ⋙ E.inverse ≅ U ⋙ stable.Q) ∧
      Nonempty (stable.Q.prod stable.Q ⋙ L ≅ Q.prod Q ⋙ symTensor ⋙ stable.Q) ∧
      Nonempty (W.Q.prod W.Q ⋙ M ≅ R.prod R ⋙ orthTensor ⋙ W.Q) ∧
      Nonempty (L ⋙ E.functor ≅ E.functor.prod E.functor ⋙ M) ∧
      Nonempty (E.functor.obj (stable.Q.obj Sphere.S) ≅ W.Q.obj Convolution.sphere) := by
  obtain ⟨_,creates,P,adj,Q,q,E,rep,unit,⟨a⟩,⟨b⟩,_⟩ := PermutationModels.comparison.{u}
  have hq (X) : stable (q.app X) := loc.2 _ (rep X).2.2
  have hu (X) := (unit _ (rep X).1).2
  have hp (X) : orthCofibrant ((Q ⋙ P).obj X) := (unit _ (rep X).1).1
  have hi : (stable.prod stable).IsInvertedBy
      ((Q ⋙ P).prod (Q ⋙ P) ⋙ orthTensor ⋙ W.Q) := by
    intro X Y f hf
    exact invertTensor (hp X.1) (hp Y.1) (hp X.2) (hp Y.2) _ _
      (replacementStable creates adj q hq hu f.1 hf.1)
      (replacementStable creates adj q hq hu f.2 hf.2)
  have : stable.{u}.ContainsIdentities :=
    ⟨fun X => loc.2 _ (PermutationRestriction.weakOfIso (𝟙 X) (by infer_instance))⟩
  let H := Localization.lift _ hi (stable.Q.prod stable.Q)
  let k : stable.Q.prod stable.Q ⋙ H ≅ (Q ⋙ P).prod (Q ⋙ P) ⋙ orthTensor ⋙ W.Q :=
    Localization.fac _ hi (stable.Q.prod stable.Q)
  let c := invertNat (V := stable) (Functor.whiskerLeft (Q.prod Q) (compare adj))
    (fun X => compareStable adj (rep X.1).1 (rep X.2).1)
  let R := U ⋙ Q ⋙ P
  let L := H ⋙ E.inverse
  let M := E.inverse.prod E.inverse ⋙ H
  refine ⟨P,adj,Q,q,R,replacementCounit adj q,E,L,M,rep,
    fun Y => ⟨hp (U.obj Y),counitStable creates adj q hq hu Y⟩,⟨a⟩,⟨b⟩,⟨?_⟩,⟨?_⟩,⟨?_⟩,⟨?_⟩⟩
  · exact isoWhiskerRight k E.inverse ≪≫
      isoWhiskerLeft ((Q ⋙ P).prod (Q ⋙ P) ⋙ orthTensor) b ≪≫ c.symm
  · exact isoWhiskerRight (NatIso.prod b b) H ≪≫ isoWhiskerLeft (U.prod U) k
  · exact isoWhiskerLeft H E.counitIso ≪≫ isoWhiskerRight (E.prod E).unitIso H
  · have := stable.Q_inverts _ (stableUnit adj Sphere.S Sphere.isCofibrant)
    let s : stable.Q.obj Sphere.S ≅ E.inverse.obj (W.Q.obj Convolution.sphere) :=
      asIso (stable.Q.map (adj.unit.app Sphere.S)) ≪≫
      (U ⋙ stable.Q).mapIso (Sphere.sphereIso adj).symm ≪≫ (b.app _).symm
    exact E.functor.mapIso s ≪≫ E.counitIso.app _

end IndexGeometry.TOP05.PermutationModels.Derived
