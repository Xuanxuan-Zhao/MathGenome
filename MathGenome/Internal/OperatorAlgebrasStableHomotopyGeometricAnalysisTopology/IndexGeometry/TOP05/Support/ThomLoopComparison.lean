import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.Connected
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PushoutProduct
import Mathlib.Algebra.Category.Grp.FilteredColimits
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomLoopComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomComplementAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomRing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Convolution

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open scoped TensorProduct unitInterval
namespace IndexGeometry.TOP05.IntegralBordism
open StructuredBordismSpec IndexGeometry.TOP05.Sequential TriangleSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem thomExists (h : ThomRingSpec.complex) : Nonempty Thom := by
  obtain ⟨A,R,d,E,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  exact ⟨⟨A,R,d,E,h₁,h₂,h₃,h₄,h₅,h₆⟩⟩

def identityMiddle (T : Thom) : Middle where
  X := T.A.level
  d := T.d
  E := T.E
  stages := T.stages
  act := T.R.act
  id := T.R.id
  comp := T.R.comp
  mul := T.R.mul
  cont := T.R.cont
  left := T.R.left
  right := T.R.right
  natural := T.R.natural
  assoc := T.R.assoc
  symm := T.R.symm
  η := T.R.η
  equivariant := T.R.equivariant
  add := T.R.add
  one := T.R.one
  coord := T.coord

lemma cancelTransport {X Y : BasedSpace.{0}} (h : X = Y) (x : Y) :
    transport h (transport h.symm x) = x := by cases h; rfl

theorem identityFirst (T : Thom) : first (identityMiddle T) T (𝟙 T.E) := by
  have eq : evenMap (X := T.A.level) (Y := T.A.level)
      (fun r => (T.stages r).1) (fun r => (T.stages r).1) (𝟙 T.E) =
      fun _ x => x := by
    funext r x
    exact cancelTransport (T.stages r).1 x
  unfold first
  dsimp only [identityMiddle]
  rw [eq]
  refine ⟨fun j => ?_, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  change IsIso ((stableGroupFunctor j).map (𝟙 T.E))
  rw [CategoryTheory.Functor.map_id]
  infer_instance

variable {E F : StructuredBordismSpec.Seq} {X Y : Levels}
open OrthogonalSpec ConvolutionSpec MonoidalCategory
variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
  {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
  {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}

/-- A point-set criterion for a commutative Day monoid. The laws are
tested on vectors with the specified order of coordinates. -/
structure BlockLaws (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n)
    (A : Sp.{0}) (u : Map (𝟙_ Sp.{0}) A) (q : Pairing A A A) : Prop where
  left : ∀ a (j : OrthogonalSpec.J a (0+a)), (∀ x, realizes j x (joinV (0 : V 0) x)) →
    ∀ x, q.pair 0 a (u.level 0 (s 0 ⟨unit 0⟩)) x = A.val.act j x
  right : ∀ a (j : OrthogonalSpec.J a (a+0)), (∀ x, realizes j x (joinV x (0 : V 0))) →
    ∀ x, q.pair a 0 x (u.level 0 (s 0 ⟨unit 0⟩)) = A.val.act j x
  assoc : ∀ a b c (j : OrthogonalSpec.J (a+(b+c)) (a+b+c)),
    (∀ (x : V a) (y : V b) (z : V c), realizes j (joinV x (joinV y z)) (joinV (joinV x y) z)) →
    ∀ x y z, q.pair (a+b) c (q.pair a b x y) z = A.val.act j (q.pair a (b+c) x (q.pair b c y z))
  swap : ∀ a b (j : OrthogonalSpec.J (b+a) (a+b)),
    (∀ (x : V b) (y : V a), realizes j (joinV x y) (joinV y x)) →
    ∀ x y, A.val.act j (q.pair b a y x) = q.pair a b x y

open IndexGeometry.TOP05.Convolution (extP liftPair liftP pairing onto actP)
omit [SymmetricCategory Sp.{0}] in
lemma generate {A B : Sp.{0}} {n : ℕ} (x : (A ⊗ B).val.level n) :
    ∃ (a b : ℕ) (i : OrthogonalSpec.J (a+b) n), ∃ y z,
      x = (A ⊗ B).val.act i ((d A B).p a b y z) := by
  obtain ⟨a,b,i,y,z,rfl⟩ := onto (d A B) x
  exact ⟨a,b,i,y,z,(actP _ i y z).symm⟩

omit [SymmetricCategory Sp.{0}] in
lemma moveLeft {A B : Sp.{0}} {a b c : ℕ} (j : OrthogonalSpec.J a c) x y :
    (d A B).p c b (A.val.act j x) y =
      (A ⊗ B).val.act (directSum j (unit b)) ((d A B).p a b x y) := by
  have h := (pairing (d A B)).nat j (unit b) x y
  rw [B.property.identity] at h
  exact h

omit [SymmetricCategory Sp.{0}] in
lemma moveRight {A B : Sp.{0}} {a b c : ℕ} (j : OrthogonalSpec.J b c) x y :
    (d A B).p a c x (B.val.act j y) =
      (A ⊗ B).val.act (directSum (unit a) j) ((d A B).p a b x y) := by
  have h := (pairing (d A B)).nat (unit a) j x y
  rw [A.property.identity] at h
  exact h

lemma unitGenerated (h : Coherent d s) {n : ℕ} (x : (𝟙_ Sp.{0}).val.level n) :
    ∃ i : OrthogonalSpec.J 0 n, x = (𝟙_ Sp.{0}).val.act i (s 0 ⟨unit 0⟩) := by
  obtain ⟨⟨i⟩,rfl⟩ := (s n).surjective x
  refine ⟨i,?_⟩
  rw [h.2.1,compose_unit]

lemma blockMonoid (h : Coherent d s) (A : Sp.{0}) (u : Map (𝟙_ Sp.{0}) A)
    (q : Pairing A A A) (hq : BlockLaws s A u q) :
    ∃ (_ : MonObj A) (_ : IsCommMonObj A), MonObj.one (X := A) = u ∧
      ∀ a b x y, (show Map _ _ from MonObj.mul (X := A)).level _ ((d A A).p a b x y) =
        q.pair a b x y := by
  let m := liftPair (d A A) q
  have ten := h.2.2.1
  have uni := h.2.2.2.2.2.1
  let M : MonObj A := {
    one := u
    mul := m
    one_mul := by
      rw [← tensorHom_id]
      apply extP (d _ A)
      intro a b x y
      obtain ⟨i,rfl⟩ := unitGenerated h x
      rw [moveLeft,Map.natural,Map.natural]
      apply congrArg
      obtain ⟨l,r,e,t⟩ := uni b
      change m.level _ ((show Map _ _ from (show 𝟙_ Sp ⟶ A from u) ⊗ₘ 𝟙 A).level _ _) = _
      rw [ten,(t A y).1]
      exact (liftP _ q _ _ _ _).trans (hq.left _ l (fun v => (e v).1) y)
    mul_one := by
      rw [← id_tensorHom]
      apply extP (d A _)
      intro a b x y
      obtain ⟨i,rfl⟩ := unitGenerated h y
      rw [moveRight,Map.natural,Map.natural]
      apply congrArg
      obtain ⟨l,r,e,t⟩ := uni a
      change m.level _ ((show Map _ _ from 𝟙 A ⊗ₘ (show 𝟙_ Sp ⟶ A from u)).level _ _) = _
      rw [ten,(t A x).2]
      exact (liftP _ q _ _ _ _).trans (hq.right _ r (fun v => (e v).2) x)
    mul_assoc := by
      rw [← tensorHom_id,← id_tensorHom]
      apply extP (d (A ⊗ A) A)
      intro n c w z
      obtain ⟨a,b,i,x,y,rfl⟩ := generate (d := d) w
      rw [moveLeft,Map.natural,Map.natural]
      apply congrArg
      obtain ⟨j,e,t⟩ := h.2.2.2.1 a b c
      let f : Map _ _ := (show A ⊗ A ⟶ A from m) ⊗ₘ 𝟙 A
      let g : Map _ _ := 𝟙 A ⊗ₘ (show A ⊗ A ⟶ A from m)
      change m.level _ (f.level _ _) = m.level _ (g.level _ ((show Map _ _ from (α_ A A A).hom).level _ _))
      unfold f g m
      rw [t,Map.natural,Map.natural,ten,ten,liftP,liftP,liftP,liftP]
      exact hq.assoc _ _ _ j e x y z }
  refine ⟨M,⟨?_⟩,rfl,liftP _ q⟩
  apply extP (d A A)
  intro a b x y
  obtain ⟨j,e,t⟩ := h.2.2.2.2.1 a b
  change m.level _ ((show Map _ _ from (β_ A A).hom).level _ _) = m.level _ _
  unfold m
  rw [t,Map.natural,liftP,liftP]
  exact hq.swap _ _ j e x y

omit [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}] in
theorem existsThom : Nonempty Thom :=
  thomExists ThomRing.result.2.2.2.1

/-- The point at level zero determines the unit morphism in every
coherent presentation of the Day product. -/
def unitMap (h : Coherent d s) (A : Sp.{0}) (x : A.val.level 0) :
    Map (𝟙_ Sp.{0}) A where
  level n := {
    hom := ⟨fun z => A.val.act ((s n).symm z).down x,
      (A.property.continuous 0 n).comp
        ((Homeomorph.ulift.continuous.comp (s n).symm.continuous).prodMk continuous_const)⟩
    point_eq := by
      change A.val.act ((s n).symm _).down x = _
      rw [← h.1 n,Homeomorph.symm_apply_apply]
      exact A.property.infinity _ _ _ }
  natural := by
    intro m n j y
    obtain ⟨⟨k⟩,rfl⟩ := (s m).surjective y
    change A.val.act ((s n).symm _).down x = A.val.act j (A.val.act ((s m).symm _).down x)
    rw [h.2.1,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
    exact A.property.composition j k x

theorem unitMap_apply (h : Coherent d s) (A : Sp.{0}) (x : A.val.level 0) :
    (unitMap h A x).level 0 (s 0 ⟨unit 0⟩) = x := by
  change A.val.act ((s 0).symm _).down x = x
  rw [Homeomorph.symm_apply_apply]
  exact A.property.identity 0 x

section ChangeIndex
omit [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
open ThomLevels

def pull {A B C : BasedSpace.{0}} (h : A = B) (f : BasedMap B C) :
    BasedMap A C := h.symm ▸ f

lemma pull_apply {A B C : BasedSpace.{0}} (h : A = B) (f : BasedMap B C) (x : A) :
    pull h f x = f (transport h x) := by cases h; rfl

lemma shiftAcross {A B C D : BasedSpace.{0}} (h : A = C) (k : B = D)
    {f : BasedMap (suspension A) B} {g : BasedMap (suspension C) D}
    (e : HEq f g) (t : I) (x : A) :
    transport k (f (suspMk _ t x)) = g (suspMk _ t (transport h x)) := by
  cases h
  cases k
  cases eq_of_heq e
  rfl

/-- Extend across the odd levels using just the double structure squares.
In particular the codomain may be restriction of an orthogonal spectrum. -/
theorem extendEven {E F : StructuredBordismSpec.Seq} {δ : Doubles X} (h : interleaves X δ E)
    (a : ∀ r, BasedMap (X r) (F.obj.stage (2*r)))
    (ha : ∀ r (t u : I) x, a (r+1) (δ r (suspMk _ t (suspMk _ u x))) =
      F.obj.structureMap (2*r+1) (suspMk _ t
        (F.obj.structureMap (2*r) (suspMk _ u (a r x))))) :
    ∃ f : E ⟶ F, ∀ r x, f.hom.level (2*r) (transport (h r).1.symm x) = a r x := by
  let b (r : ℕ) := (F.obj.structureMap (2*r)).comp (suspMap (a r))
  have step (m : ℕ) : ∃ f : BasedMap (E.obj.stage m) (F.obj.stage m),
      (∀ r, m = 2*r → HEq f (pull (h r).1 (a r))) ∧
      (∀ r, m = 2*r+1 → HEq f (pull (h r).2.1 (b r))) := by
    obtain ⟨r,hr⟩ : ∃ r, m = 2*r ∨ m = 2*r+1 := ⟨m/2,by omega⟩
    rcases hr with rfl|rfl
    · exact ⟨pull (h r).1 (a r),fun k e => by rw [show k = r by omega],fun k e => by omega⟩
    · exact ⟨pull (h r).2.1 (b r),fun k e => by omega,fun k e => by rw [show k = r by omega]⟩
  choose f hf using step
  have ev (r : ℕ) : f (2*r) = pull (h r).1 (a r) := eq_of_heq ((hf _).1 r rfl)
  have od (r : ℕ) : f (2*r+1) = pull (h r).2.1 (b r) := eq_of_heq ((hf _).2 r rfl)
  have comm (m : ℕ) (t : I) (x : E.obj.stage m) :
      f (m+1) (E.obj.structureMap m (suspMk _ t x)) =
        F.obj.structureMap m (suspMk _ t (f m x)) := by
    obtain ⟨r,hr⟩ : ∃ r, m = 2*r ∨ m = 2*r+1 := ⟨m/2,by omega⟩
    rcases hr with rfl|rfl
    · rw [od,ev,pull_apply,pull_apply,shiftAcross (h r).1 (h r).2.1 (h r).2.2.1]
      rfl
    · have e : f (2*r+1+1) = pull (h (r+1)).1 (a (r+1)) := ev (r+1)
      rw [e,od,pull_apply,pull_apply]
      refine (congrArg (fun y => a (r+1) y) (shiftAcross (h r).2.1 (h (r+1)).1 (h r).2.2.2 t x)).trans ?_
      generalize transport (h r).2.1 x = y
      obtain ⟨⟨u,z⟩,rfl⟩ := Quot.exists_rep y
      exact ha r t u z
  refine ⟨ObjectProperty.homMk (show SpectrumMap E.obj F.obj from ⟨f,comm⟩),?_⟩
  intro r x
  change f (2*r) _ = _
  rw [ev,pull_apply,cancelTransport]

end ChangeIndex
end IndexGeometry.TOP05.IntegralBordism

namespace IndexGeometry.TOP05.IntegralBordism
open StructuredBordismSpec IndexGeometry.TOP05.Sequential
open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X Y : Levels} {E F : StructuredBordismSpec.Seq}

/-- At a fixed pair of even stages the multiplication only needs continuity
on the compactly generated product and to kill the wedge. -/
structure BasedProducts (m : Products X) : Prop where
  cont : ∀ r s, Continuous (X := Spaces.product (X r) (X s))
    (fun p => m r s p.1 p.2)
  left : ∀ r s y, m r s (X r).point y = (X (r+s)).point
  right : ∀ r s x, m r s x (X s).point = (X (r+s)).point

theorem middleBased (B : Middle) : BasedProducts B.mul := ⟨B.cont,B.left,B.right⟩

theorem thomBased (T : Thom) : BasedProducts T.R.mul := middleBased (identityMiddle T)

variable {m : Products X} {r t : ℕ} (hm : BasedProducts m)
include hm in
lemma pairCont {Z : Type} [TopologicalSpace Z] [UCompactlyGeneratedSpace.{0} Z]
    {x : Z → X r} {y : Z → X t} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => m r t (x z) (y z)) :=
  (hm.cont r t).comp (@intoK.{0} Z (X r × X t) _ instTopologicalSpaceProd _ _ (hx.prodMk hy))

end IndexGeometry.TOP05.IntegralBordism
namespace IndexGeometry.TOP05.IntegralBordism
open StructuredBordismSpec IndexGeometry.TOP05.Sequential TriangleSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace MappingPath
open Topology TopologicalSpace ThomLevels
open private compactlyGenerated_kification continuous_from_kification_id compactlyGenerated_interval_prod
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge

variable {A B : BasedSpace.{0}} (j : BasedMap A B)

abbrev Graph := {p : A × C(I,B) // p.2 0 = j p.1}

def space : BasedSpace.{0} :=
  @based (Graph j) (compactlyGenerated.{0} _) ⟨(A.point,ContinuousMap.const I B.point),j.point_eq.symm⟩

def proj (x : space j) : A := x.val.1
def atTime (t : I) (x : space j) : B := x.val.2 t

lemma ext {x y : space j} (h : proj j x = proj j y)
    (k : ∀ t, atTime j t x = atTime j t y) : x = y :=
  Subtype.ext (Prod.ext h (ContinuousMap.ext k))

lemma forgetCont : Continuous (X := space j) (fun x => (x.val : A × C(I,B))) :=
  continuous_subtype_val.comp (@continuous_from_kification_id.{0} (Graph j) _)

lemma evalCont {Z : Type} [TopologicalSpace Z] {x : Z → space j} {t : Z → I}
    (hx : Continuous x) (ht : Continuous t) : Continuous (fun z => atTime j (t z) (x z)) :=
  (((forgetCont j).comp hx).snd).eval ht

theorem cg (ha : IsCGWH A) (hb : IsCGWH B) : IsCGWH (space j) := by
  refine ⟨@compactlyGenerated_kification.{0} (Graph j) _,?_⟩
  intro K f g
  convert (ha.2 K ⟨_,((forgetCont j).comp f.continuous).fst⟩
    ⟨_,((forgetCont j).comp g.continuous).fst⟩).inter
    (isClosed_iInter (fun t : I => hb.2 K
      ⟨_,evalCont j f.continuous (continuous_const (y := t))⟩
      ⟨_,evalCont j g.continuous (continuous_const (y := t))⟩)) using 1
  ext k
  simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
  exact ⟨fun h => ⟨congrArg (proj j) h,fun t => congrArg (atTime j t) h⟩,
    fun h => ext j h.1 h.2⟩

theorem cont {Z : Type} [TopologicalSpace Z] [UCompactlyGeneratedSpace.{0} Z]
    (x : Z → space j) (ha : Continuous (fun z => proj j (x z)))
    (hb : Continuous (fun p : I × Z => atTime j p.1 (x p.2))) : Continuous x := by
  apply @intoK.{0} Z (Graph j) _ _ _ x
  apply continuous_induced_rng.mpr
  exact ha.prodMk (ContinuousMap.continuous_of_continuous_uncurry (fun z => (x z).val.2)
    (hb.comp continuous_swap))

def projection : BasedMap (space j) A := ⟨⟨_,(forgetCont j).fst⟩,rfl⟩
def endpoint : BasedMap (space j) B :=
  ⟨⟨_,evalCont j continuous_id (continuous_const (y := 1))⟩,rfl⟩

def lift (ha : IsCGWH A) : BasedMap A (space j) := by
  letI := ha.1
  refine ⟨⟨fun a => ⟨(a,ContinuousMap.const I (j a)),rfl⟩,
    cont j _ continuous_id (j.hom.continuous.comp continuous_snd)⟩,?_⟩
  exact ext j rfl (fun _ => j.point_eq)

def shrink (s : I) (x : space j) : space j :=
  ⟨(proj j x,⟨fun t => atTime j (s*t) x,evalCont j continuous_const
    (continuous_const.mul continuous_id)⟩),by
      change atTime j (s*0) x = _
      rw [mul_zero]
      exact x.property⟩

lemma shrinkCont (ha : IsCGWH A) (hb : IsCGWH B) :
    Continuous (fun p : I × space j => shrink j p.1 p.2) := by
  letI := (cg j ha hb).1
  letI : UCompactlyGeneratedSpace.{0} (I × space j) := compactlyGenerated_interval_prod
  refine cont j _ ?_ ?_
  · change Continuous (fun p : I × space j => proj j p.2)
    exact (forgetCont j).fst.comp continuous_snd
  · exact
      (evalCont j (t := fun p : I × I × space j => p.2.1 * p.1) (x := fun p => p.2.2) continuous_snd.snd (continuous_snd.fst.mul continuous_fst))


lemma projectionPi (ha : IsCGWH A) (hb : IsCGWH B) (n : ℕ) :
    Function.Bijective (piMap (projection j) n) := by
  have h : Function.LeftInverse (piMap (lift j ha) n) (piMap (projection j) n) := by
    intro x
    induction x using Quotient.inductionOn with
    | _ a =>
      apply Quotient.sound
      change GenLoop.Homotopic (mapLoop (lift j ha) (mapLoop (projection j) a)) a
      refine ⟨{ toFun := fun p => shrink j p.1 (a p.2)
                continuous_toFun := (shrinkCont j ha hb).comp
                  (continuous_fst.prodMk (a.1.continuous.comp continuous_snd))
                map_zero_left := ?_
                map_one_left := ?_
                prop' := ?_ }⟩
      · intro w
        refine ext j rfl (fun t => ?_)
        change atTime j (0*t) (a w) = j (proj j (a w))
        rw [zero_mul]
        exact (a w).property
      · intro w
        refine ext j rfl (fun t => ?_)
        change atTime j (1*t) (a w) = _
        rw [one_mul]; rfl
      · intro s w hw
        change shrink j s (a w) = (lift j ha) (proj j (a w))
        rw [GenLoop.boundary a w hw]
        exact ext j rfl (fun _ => j.point_eq.symm)
  refine ⟨h.injective,fun y => ⟨piMap (lift j ha) n y,?_⟩⟩
  induction y using Quotient.inductionOn with
  | _ a => exact congrArg Quotient.mk' (GenLoop.ext
      (mapLoop (projection j) (mapLoop (lift j ha) a)) a (fun _ => rfl))

end MappingPath
open ThomLevels

theorem stableOfEven {E F : StructuredBordismSpec.Seq} (f : E ⟶ F)
    (hf : ∀ r n, Function.Bijective (piMap (f.hom.level (2*r)) n)) :
    stableEquivalences f := by
  intro i
  let g := stablePiNatTrans f.hom i
  let J := evenIndex i
  haveI : ∀ n, IsIso ((Functor.whiskerLeft J g).app n) := by
    intro n
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (piMap (f.hom.level (tailStart i + J.obj n)) (excessDegree i + J.obj n))
    obtain ⟨r,e⟩ := (evenComparisonTheorem E i).1 n
    rw [show tailStart i + J.obj n = 2*r from e.trans (two_mul r).symm]
    apply hf
  haveI : IsIso (Functor.whiskerLeft J g) := NatIso.isIso_of_isIso_app _
  haveI : IsIso (colimit.pre (stablePiDiagram E.obj i) J) := (evenComparisonTheorem E i).2
  haveI : IsIso (colimit.pre (stablePiDiagram F.obj i) J) := (evenComparisonTheorem F i).2
  change IsIso (colimMap g)
  have eq : colimit.pre _ J ≫ colimMap g =
      colimMap (Functor.whiskerLeft J g) ≫ colimit.pre _ J := by
    apply colimit.hom_ext
    intro n
    simp only [colimit.ι_pre_assoc,ι_colimMap,ι_colimMap_assoc,Functor.whiskerLeft_app,
      colimit.ι_pre]
  haveI : IsIso (colimit.pre _ J ≫ colimMap g) := by
    rw [eq]
    change IsIso (colim.map (Functor.whiskerLeft J g) ≫ colimit.pre _ J)
    infer_instance
  exact IsIso.of_isIso_comp_left (colimit.pre _ J) _

namespace MappingPath
open Topology TopologicalSpace JointTopology.Bundles.Frames
open private compactlyGenerated_kification continuous_from_kification_id compactlyGenerated_interval_prod
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open scoped OnePoint

/-- A multiplicative map on levels together with a path between its sphere
map and the target sphere map. The path itself is multiplicative. -/
structure Data (T : Thom) (C : Middle) where
  j : ∀ r, BasedMap (T.A.level r) (C.X r)
  prod : OnProducts T.R.mul C.mul (fun r => (j r).hom)
  perm : ∀ {r s} (e : Fin r ≃ Fin s) x, j s (T.R.act e x) = C.act e (j r x)
  H : ∀ r, I → BasedMap (compactify (Std ℂ r)) (C.X r)
  cont : ∀ r, Continuous fun p : I × compactify (Std ℂ r) => H r p.1 p.2
  start : ∀ r v, H r 0 v = j r (T.R.η r v)
  finish : ∀ r v, H r 1 v = C.η r v
  unit : ∀ t, H 0 t (OnePoint.some 0) = C.η 0 (OnePoint.some 0)
  eqv : ∀ {r s} (e : Fin r ≃ Fin s) t (v : Std ℂ r),
    C.act e (H r t (OnePoint.some v)) = H s t (OnePoint.some (v ∘ e.symm))
  add : ∀ r s t (v : Std ℂ r) (w : Std ℂ s),
    C.mul r s (H r t (OnePoint.some v)) (H s t (OnePoint.some w)) =
      H (r+s) t (OnePoint.some (Fin.append v w))

variable {T : Thom} {C : Middle} (D : Data T C)

abbrev levels : Levels := fun r => space (D.j r)

lemma levelsCG (r : ℕ) : IsCGWH (levels D r) := by
  apply cg _ (T.A.cg r)
  rw [← (C.stages r).1]
  exact C.E.property _

def act {r s} (e : Fin r ≃ Fin s) : BasedMap (levels D r) (levels D s) := by
  letI := (levelsCG D r).1
  let a (x : levels D r) : levels D s :=
    ⟨(T.R.act e x.val.1,(C.act e).hom.comp x.val.2),by
      change C.act e (x.val.2 0) = D.j s (T.R.act e x.val.1)
      rw [x.property,D.perm]⟩
  refine ⟨⟨a,cont _ a ((T.R.act e).hom.continuous.comp (forgetCont _).fst)
    ((C.act e).hom.continuous.comp (evalCont (D.j r) continuous_snd continuous_fst))⟩,?_⟩
  exact ext _ (T.R.act e).point_eq (fun _ => (C.act e).point_eq)

def mul : Products (levels D) := fun r s x y =>
  ⟨(T.R.mul r s x.val.1 y.val.1,⟨fun t => C.mul r s (x.val.2 t) (y.val.2 t),
    pairCont (middleBased C) x.val.2.continuous y.val.2.continuous⟩),by
      change C.mul r s (x.val.2 0) (y.val.2 0) = D.j _ (T.R.mul r s x.val.1 y.val.1)
      rw [x.property,y.property]
      exact (D.prod _ _ _ _).symm⟩

lemma basedMul : BasedProducts (mul D) := by
  constructor
  · intro r s
    let P := Spaces.product (levels D r) (levels D s)
    have : UCompactlyGeneratedSpace.{0} P :=
      @compactlyGenerated_kification.{0} (levels D r × levels D s) instTopologicalSpaceProd
    have : UCompactlyGeneratedSpace.{0} (I × P) := compactlyGenerated_interval_prod
    have h : Continuous (X := P) (fun p => ((p.1,p.2) : levels D r × levels D s)) :=
      @continuous_from_kification_id.{0} (levels D r × levels D s) instTopologicalSpaceProd
    exact cont _ _ (pairCont (thomBased T) ((forgetCont _).fst.comp h.fst)
        ((forgetCont _).fst.comp h.snd))
      (pairCont (middleBased C)
        (evalCont _ (h.fst.comp continuous_snd) continuous_fst)
        (evalCont _ (h.snd.comp continuous_snd) continuous_fst))
  · intro r s y
    exact ext _ (T.R.left r s _) (fun _ => C.left r s _)
  · intro r s x
    exact ext _ (T.R.right r s _) (fun _ => C.right r s _)

def sphere (r : ℕ) : BasedMap (compactify (Std ℂ r)) (levels D r) := by
  let a (v : compactify (Std ℂ r)) : levels D r :=
    ⟨(T.R.η r v,⟨fun t => D.H r t v,(D.cont r).comp
      (continuous_id.prodMk continuous_const)⟩),D.start r v⟩
  refine ⟨⟨a,?_⟩,ext _ (T.R.η r).point_eq (fun t => (D.H r t).point_eq)⟩
  have : UCompactlyGeneratedSpace.{0} (compactify (Std ℂ r)) :=
    inferInstanceAs (UCompactlyGeneratedSpace.{0} (OnePoint (Std ℂ r)))
  exact cont _ a (T.R.η r).hom.continuous (D.cont r)

def line (r : ℕ) (v : compactify (Std ℂ 1)) (x : levels D r) :=
  act D (finCongr (Nat.add_comm 1 r)) (mul D 1 r (sphere D 1 v) x)

theorem lineChart : ∃ a : C(I × I, compactify (Std ℂ 1)),
    (∀ t u : I, t = 0 ∨ t = 1 ∨ u = 0 ∨ u = 1 → a (t,u) = (compactify (Std ℂ 1)).point) ∧
    ∀ t u : I, t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 →
      a (t,u) = OnePoint.some (fun _ => (⟨chart t,chart u⟩ : ℂ)) := by
  obtain ⟨e,hb,he⟩ := complexLineFormula Unit
  let h := (Homeomorph.prodUnique ℂ Unit).onePointCongr.trans
    (Homeomorph.piUnique (fun _ : Fin 1 => ℂ)).symm.onePointCongr
  let X := compactify Unit
  let z : X := OnePoint.some ()
  refine ⟨⟨fun p => h (e (suspMk (suspension X) p.1 (suspMk X p.2 z))),
    h.continuous.comp (e.continuous.comp ((continuous_suspMk _).comp
      (continuous_fst.prodMk ((continuous_suspMk X).comp
        (continuous_snd.prodMk continuous_const)))))⟩,?_,?_⟩
  · intro t u ht
    have eq : suspMk (suspension X) t (suspMk X u z) = (suspension (suspension X)).point :=
      suspMk_eq_point (ht.imp_right (Or.imp_right fun hu =>
        suspMk_eq_point (hu.imp_right Or.inl)))
    exact congrArg h ((congrArg e eq).trans hb)
  · intro t u ht ht' hu hu'
    exact congrArg h (he t u ht ht' hu hu' ())

theorem shifts (r : ℕ) :
    ∃ d : BasedMap (suspension (suspension (levels D r))) (levels D (r+1)),
      ∀ t u : I, t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
        d (suspMk _ t (suspMk _ u x)) =
          line D r (OnePoint.some (fun _ => (⟨chart t,chart u⟩ : ℂ))) x := by
  obtain ⟨a,ha,hi⟩ := lineChart
  have := (levelsCG D r).1
  have : UCompactlyGeneratedSpace.{0} (I × levels D r) := compactlyGenerated_interval_prod
  have : UCompactlyGeneratedSpace.{0} (I × I × levels D r) := compactlyGenerated_interval_prod
  have hc : Continuous (fun p : I × I × levels D r => line D r (a (p.1,p.2.1)) p.2.2) :=
    (act D (finCongr (Nat.add_comm 1 r))).hom.continuous.comp
      (pairCont (basedMul D) ((sphere D 1).hom.continuous.comp
        (a.continuous.comp (continuous_fst.prodMk continuous_snd.fst))) continuous_snd.snd)
  obtain ⟨d,hd⟩ := ThomRing.doubleDesc (X := levels D r) (Y := levels D (r+1))
    (fun t u => line D r (a (t,u))) hc (by
      intro t u x hx
      unfold line
      by_cases h : x = (levels D r).point
      · rw [h,(basedMul D).right,BasedMap.point_eq]
      · rw [ha t u (by tauto),BasedMap.point_eq,(basedMul D).left,BasedMap.point_eq])
  refine ⟨d,fun t u ht ht' hu hu' x => ?_⟩
  rw [hd,hi t u ht ht' hu hu']

def delta : Doubles (levels D) := fun r => (shifts D r).choose

def model : Middle where
  X := levels D
  d := delta D
  E := (interpolationTheorem _ (levelsCG D) (delta D)).choose
  stages := (interpolationTheorem _ (levelsCG D) (delta D)).choose_spec
  act := act D
  id r x := ext _ (T.R.id r _) (fun _ => C.id r _)
  comp e f x := ext _ (T.R.comp e f _) (fun _ => C.comp e f _)
  mul := mul D
  cont := (basedMul D).cont
  left := (basedMul D).left
  right := (basedMul D).right
  natural e f x y := ext _ (T.R.natural e f _ _) (fun _ => C.natural e f _ _)
  assoc r s t x y z := ext _ (T.R.assoc r s t _ _ _) (fun _ => C.assoc r s t _ _ _)
  symm r s x y := ext _ (T.R.symm r s _ _) (fun _ => C.symm r s _ _)
  η := sphere D
  equivariant e v := ext _ (T.R.equivariant e v) (fun t => D.eqv e t v)
  add r s v w := ext _ (T.R.add r s v w) (fun t => D.add r s t v w)
  one r x := by
    refine ext _ (T.R.one r _) (fun t => ?_)
    change C.act _ (C.mul 0 r (D.H 0 t (OnePoint.some 0)) (x.val.2 t)) = x.val.2 t
    rw [D.unit,C.one]
  coord r := (shifts D r).choose_spec
end MappingPath
end IndexGeometry.TOP05.IntegralBordism

namespace IndexGeometry.TOP05.IntegralBordism
open StructuredBordismSpec IndexGeometry.TOP05.Sequential ThomLevels
open scoped OnePoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def pushTarget {A B C : BasedSpace.{0}} (h : B = C) (f : BasedMap A C) :
    BasedMap A B := h.symm ▸ f

lemma pushTarget_apply {A B C : BasedSpace.{0}} (h : B = C) (f : BasedMap A C) (x : A) :
    transport h (pushTarget h f x) = f x := by cases h; rfl

lemma transport_inj {A B : BasedSpace.{0}} (h : A = B) :
    Function.Injective (transport h) := by cases h; exact Function.injective_id

lemma doubleEdge (B : Middle) (r : ℕ) (t u : I) (x : B.X r)
    (h : t = 0 ∨ t = 1 ∨ u = 0 ∨ u = 1) :
    B.d r (suspMk _ t (suspMk _ u x)) = (B.X (r+1)).point := by
  have he : suspMk _ t (suspMk _ u x) = (suspension (suspension (B.X r))).point := by
    rcases h with h|h|h|h
    · exact suspMk_eq_point (.inl h)
    · exact suspMk_eq_point (.inr (.inl h))
    · exact suspMk_eq_point (.inr (.inr (suspMk_eq_point (.inl h))))
    · exact suspMk_eq_point (.inr (.inr (suspMk_eq_point (.inr (.inl h)))))
  rw [he,BasedMap.point_eq]

abbrev component {B C : Middle} (f : B.E ⟶ C.E) :=
  evenMap (X := B.X) (Y := C.X) (fun r => (B.stages r).1) (fun r => (C.stages r).1) f

theorem extendMiddle (B C : Middle) (a : ∀ r, BasedMap (B.X r) (C.X r))
    (prod : OnProducts B.mul C.mul (fun r => (a r).hom))
    (perm : ∀ {r s} (e : Fin r ≃ Fin s) x, a s (B.act e x) = C.act e (a r x))
    (sphere : ∀ r v, a r (B.η r v) = C.η r v) :
    ∃ f : B.E ⟶ C.E, component (B := B) (C := C) f = fun r x => a r x := by
  let b := fun r => pushTarget (C.stages r).1 (a r)
  have hb (r) (x) : transport (C.stages r).1 (b r x) = a r x := pushTarget_apply _ _ _
  have sq (r) (t u : I) (x : B.X r) :
      a (r+1) (B.d r (suspMk _ t (suspMk _ u x))) =
        C.d r (suspMk _ t (suspMk _ u (a r x))) := by
    by_cases h : t = 0 ∨ t = 1 ∨ u = 0 ∨ u = 1
    · rw [doubleEdge _ _ _ _ _ h,doubleEdge _ _ _ _ _ h,BasedMap.point_eq]
    push Not at h
    obtain ⟨ht,ht',hu,hu'⟩ := h
    unfold OnProducts at prod
    rw [B.coord r t u ht ht' hu hu', C.coord r t u ht ht' hu hu',perm]
    dsimp only at prod
    rw [prod,sphere]
  have comm (r) (t u : I) (x : B.X r) :
      b (r+1) (B.d r (suspMk _ t (suspMk _ u x))) =
        C.E.obj.structureMap (2*r+1) (suspMk _ t
          (C.E.obj.structureMap (2*r) (suspMk _ u (b r x)))) := by
    apply transport_inj (C.stages (r+1)).1
    refine (hb _ _).trans ((sq r t u x).trans ?_)
    symm
    refine (shiftAcross (C.stages r).2.1 (C.stages (r+1)).1 (C.stages r).2.2.2 t
      (C.E.obj.structureMap _ (suspMk _ u (b r x)))).trans ?_
    rw [shiftAcross (C.stages r).1 (C.stages r).2.1 (C.stages r).2.2.1,hb]
    rfl
  obtain ⟨f,hf⟩ := extendEven (F := C.E) B.stages b comm
  refine ⟨f,?_⟩
  funext r x
  unfold component evenMap
  rw [hf,hb]

lemma bijectiveAcross {A B X Y : BasedSpace.{0}} (h : A = X) (k : B = Y)
    (f : BasedMap A B) (g : BasedMap X Y)
    (e : ∀ x, transport k (f (transport h.symm x)) = g x) (n : ℕ)
    (hg : Function.Bijective (piMap g n)) : Function.Bijective (piMap f n) := by
  cases h
  cases k
  have eq : f = g := by
    cases f
    cases g
    congr 1
    exact ContinuousMap.ext e
  rwa [eq]

namespace MappingPath
variable {T : Thom} {C : Middle} (D : Data T C)

theorem firstLeg : ∃ f : (model D).E ⟶ T.E, first (model D) T f ∧
    component (B := model D) (C := identityMiddle T) f = fun r x => projection (D.j r) x := by
  obtain ⟨f,hf⟩ := extendMiddle (model D) (identityMiddle T)
    (fun r => projection (D.j r)) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨f,?_,hf⟩
  have he := hf
  change stableEquivalences f ∧ OnProducts (model D).mul T.R.mul (component (B := model D) (C := identityMiddle T) f) ∧ (∀ r v, component (B := model D) (C := identityMiddle T) f r ((model D).η r v) = T.R.η r v) ∧ ∀ r s (e : Fin r ≃ Fin s) x, component (B := model D) (C := identityMiddle T) f s ((model D).act e x) = T.R.act e (component (B := model D) (C := identityMiddle T) f r x)
  rw [he]
  refine ⟨stableOfEven f ?_,fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  intro r n
  have hc : IsCGWH (C.X r) := by rw [← (C.stages r).1]; exact C.E.property _
  exact bijectiveAcross ((model D).stages r).1 (T.stages r).1 (f.hom.level _)
    (projection (D.j r)) (congrFun (congrFun hf r)) n (projectionPi _ (T.A.cg r) hc n)

theorem endpointLeg : ∃ g : (model D).E ⟶ C.E,
    component (B := model D) (C := C) g = fun r x => endpoint (D.j r) x :=
  extendMiddle (model D) C (fun r => endpoint (D.j r))
    (fun _ _ _ _ => rfl) (fun _ _ => rfl) D.finish

end MappingPath
end IndexGeometry.TOP05.IntegralBordism

namespace IndexGeometry.TOP05.IntegralBordism.MappingPath
open StructuredBordismSpec IndexGeometry.TOP05.Sequential
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {T : Thom} {C : Middle} (D : Data T C)
variable {E F : StructuredBordismSpec.Seq} {X Y : Levels}
theorem evenRepresentatives (i : ℤ) (x : G E i) :
    ∃ n r, tailStart i + n = 2*r ∧ ∃ a : Loop E i n, @cls E i n a = x := by
  let D := stablePiDiagram E.obj i
  obtain ⟨n,y,rfl⟩ := Concrete.colimit_exists_rep D x
  let r := tailStart i + n
  let k := n + r
  let f : n ⟶ k := homOfLE (Nat.le_add_right n r)
  refine ⟨k,r,by unfold k r; omega,?_⟩
  have h : colimit.ι D k (D.map f y) = colimit.ι D n y :=
    ConcreteCategory.congr_hom (colimit.w D f) y
  obtain ⟨a,ha⟩ := Quotient.exists_rep (show HomotopyGroup.Pi (degree i k)
    (E.obj.stage (tailStart i + k)) (E.obj.stage (tailStart i + k)).point from D.map f y)
  exact ⟨a, (congrArg (fun z : D.obj k => colimit.ι D k z)
    (show (Quotient.mk' a : D.obj k) = D.map f y from ha)).trans h⟩

def push (f : E ⟶ F) {i : ℤ} {n : ℕ} (a : Loop E i n) : Loop F i n :=
  mapLoop (f.hom.level _) a

theorem pushClass (f : E ⟶ F) {i : ℤ} {n : ℕ} (a : Loop E i n) :
    (stableGroupFunctor i).map f (@cls E i n a) = @cls F i n (push f a) := by
  exact (ConcreteCategory.congr_hom (ι_colimMap (stablePiNatTrans f.hom i) n)
    (Quotient.mk' a)).trans rfl

lemma pushEval (f : E ⟶ F) (h : ∀ r, E.obj.stage (2*r) = X r)
    (k : ∀ r, F.obj.stage (2*r) = Y r) {i : ℤ} {n r : ℕ}
    (e : tailStart i + n = 2*r) (a : Loop E i n) w :
    eval k e (push f a) w = evenMap h k f r (eval h e a w) := by
  suffices ∀ (m : ℕ) (hm : m = 2*r) (x : E.obj.stage m),
      transport ((congrArg F.obj.stage hm).trans (k r)) (f.hom.level m x) =
        evenMap h k f r (transport ((congrArg E.obj.stage hm).trans (h r)) x) from
    this _ e (a w)
  intro m hm x
  subst m
  unfold evenMap
  exact congrArg (fun y => transport (k r) (f.hom.level _ y))
    (cancelTransport (h r).symm x).symm

def stageMap {i : ℤ} {n r : ℕ} (e : tailStart i + n = 2*r)
    (B C : Middle) (a : BasedMap (B.X r) (C.X r)) (x : Loop B.E i n) : Loop C.E i n :=
  mapLoop (pull ((congrArg B.E.obj.stage e).trans (B.stages r).1)
    (pushTarget ((congrArg C.E.obj.stage e).trans (C.stages r).1) a)) x

lemma stageEval {i : ℤ} {n r : ℕ} (e : tailStart i + n = 2*r)
    (B C : Middle) (a : BasedMap (B.X r) (C.X r)) (x : Loop B.E i n) w :
    eval (X := C.X) (fun s => (C.stages s).1) e (stageMap e B C a x) w =
    a (eval (X := B.X) (fun s => (B.stages s).1) e x w) := by
  unfold StructuredBordismSpec.eval stageMap
  change transport _ (pull _ (pushTarget _ a) (x w)) = _
  rw [pull_apply,pushTarget_apply]

lemma pushLift {i : ℤ} {n r : ℕ} (e : tailStart i + n = 2*r)
    (Z : Middle) (g : (model D).E ⟶ Z.E) (a : BasedMap (T.A.level r) (Z.X r))
    (hg : ∀ x, component (B := model D) (C := Z) g r (lift (D.j r) (T.A.cg r) x) = a x)
    (x : Loop T.E i n) :
    push g (stageMap e (identityMiddle T) (model D) (lift (D.j r) (T.A.cg r)) x) =
      stageMap e (identityMiddle T) Z a x := by
  apply GenLoop.ext
  intro w
  apply transport_inj ((congrArg Z.E.obj.stage e).trans (Z.stages r).1)
  change eval (X := Z.X) (fun s => (Z.stages s).1) e (push g _) w =
    eval (X := Z.X) (fun s => (Z.stages s).1) e (stageMap e (identityMiddle T) Z a x) w
  rw [pushEval g (X := (model D).X) (fun s => ((model D).stages s).1),stageEval,stageEval]
  exact hg _

/-- Stable comparison on representatives, without requiring j to commute strictly
with suspension. The endpoint may fail to be a level equivalence. -/
def Compares : Prop :=
  ∀ i : ℤ, ∃ q : G T.E i ≃ G C.E i,
    ∀ n r (e : tailStart i + n = 2*r) (x : Loop T.E i n),
      q (@cls T.E i n x) = @cls C.E i n (stageMap e (identityMiddle T) C (D.j r) x)

theorem endpointStable (hc : Compares D) (g : (model D).E ⟶ C.E)
    (hg : component (B := model D) (C := C) g = fun r x => endpoint (D.j r) x) :
    stableEquivalences g := by
  obtain ⟨f,hf,ef⟩ := firstLeg D
  intro i
  obtain ⟨q,hq⟩ := hc i
  have hbij := (ConcreteCategory.isIso_iff_bijective ((stableGroupFunctor i).map f)).mp (hf.1 i)
  apply (ConcreteCategory.isIso_iff_bijective ((stableGroupFunctor i).map g)).mpr
  suffices h : ∀ y : G (model D).E i,
      (stableGroupFunctor i).map g y = q ((stableGroupFunctor i).map f y) from
    (funext h).symm ▸ (show Function.Bijective (fun y => q ((stableGroupFunctor i).map f y)) from
      q.bijective.comp hbij)
  intro y
  obtain ⟨n,r,e,x,hx⟩ := evenRepresentatives i ((stableGroupFunctor i).map f y)
  let z := stageMap e (identityMiddle T) (model D) (lift (D.j r) (T.A.cg r)) x
  have hz : push f z = x := by
    refine (pushLift D e (identityMiddle T) f (BasedMap.id _) (by rw [ef]; intro; rfl) x).trans ?_
    apply GenLoop.ext
    intro w
    apply transport_inj ((congrArg T.E.obj.stage e).trans (T.stages r).1)
    exact stageEval e (identityMiddle T) (identityMiddle T) (BasedMap.id _) x w
  have hy : @cls (model D).E i n z = y := hbij.1 (by rw [pushClass,hz,hx])
  rw [← hy,pushClass,pushClass,hz,hq n r e x]
  exact congrArg (@cls C.E i n) (pushLift D e C g (D.j r) (by rw [hg]; intro; rfl) x)
end IndexGeometry.TOP05.IntegralBordism.MappingPath

namespace IndexGeometry.TOP05.IntegralBordism.MappingPath
open StructuredBordismSpec IndexGeometry.TOP05.Sequential OrthogonalSpec ConvolutionSpec MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {T : Thom} {C : Middle} (D : Data T C)
variable [MonoidalCategory Sp.{0}]
  {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
  {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
  {A : Sp.{0}} [MonObj A]

theorem secondLeg (g : (model D).E ⟶ C.E)
    (hg : component (B := model D) (C := C) g = fun r x => endpoint (D.j r) x)
    (k : C.E ⟶ restrict A) (hk : second d s A C k) :
    second d s A (model D) (g ≫ k) := by
  let b := evenMap (X := C.X) (Y := orthLevels A)
    (fun r => (C.stages r).1) (fun _ => rfl) k
  have eq : evenMap (X := (model D).X) (Y := orthLevels A)
      (fun r => ((model D).stages r).1) (fun _ => rfl) (g ≫ k) =
      fun r x => b r (endpoint (D.j r) x) := by
    funext r x
    rw [← congrFun (congrFun hg r) x]
    unfold b component evenMap
    rw [cancelTransport (C.stages r).1.symm]
    rfl
  unfold second
  dsimp only
  rw [eq]
  refine ⟨fun r t x y => hk.1 r t _ _,?_,?_⟩
  · exact (congrArg (b 0) (D.finish 0 _)).trans hk.2.1
  · intro r t e
    obtain ⟨p,hp,he,hx⟩ := hk.2.2 r t e
    exact ⟨p,hp,he,fun x => hx (endpoint (D.j r) x)⟩

theorem assemble (hc : Compares D) (k : C.E ⟶ restrict A)
    (hk : second d s A C k) (hs : stableEquivalences k) :
    ∃ (B : Middle) (f : B.E ⟶ T.E) (g : B.E ⟶ restrict A),
      first B T f ∧ second d s A B g ∧ stableEquivalences g := by
  obtain ⟨f,hf,_⟩ := firstLeg D
  obtain ⟨g,hg⟩ := endpointLeg D
  refine ⟨model D,f,g ≫ k,hf,secondLeg D g hg k hk,?_⟩
  intro i
  haveI : IsIso ((stableGroupFunctor i).map g) := endpointStable D hc g hg i
  haveI : IsIso ((stableGroupFunctor i).map k) := hs i
  change IsIso ((stableGroupFunctor i).map (g ≫ k))
  rw [CategoryTheory.Functor.map_comp]
  infer_instance

end IndexGeometry.TOP05.IntegralBordism.MappingPath

namespace IndexGeometry.TOP05.IntegralBordism.Paired
open StructuredBordismSpec IndexGeometry.TOP05.Sequential OrthogonalSpec ConvolutionSpec MonoidalCategory ThomLevels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {r t u : ℕ}

def indices (r : ℕ) : Fin r × Fin 2 ≃ Fin (2*r) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm r 2))

def pairs (e : Fin r ≃ Fin t) : Fin (2*r) ≃ Fin (2*t) :=
  (indices r).symm.trans ((Equiv.prodCongr e (Equiv.refl _)).trans (indices t))

lemma pairs_apply (e : Fin r ≃ Fin t) (i : Fin r) (j : Fin 2) :
    pairs e (pairIndex i j) = pairIndex (e i) j := by
  change pairs e (indices r (i,j)) = indices t (e i,j)
  simp [pairs]

def permutation (e : Fin r ≃ Fin t) : Total (2*r) (2*t) :=
  ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (pairs e)).toLinearIsometry,0,by simp⟩

lemma perm_apply (e : Fin r ≃ Fin t) (v : V (2*r)) (i : Fin r) (j : Fin 2) :
    (permutation e).emb v (pairIndex (e i) j) = v (pairIndex i j) := by
  change v ((pairs e).symm (pairIndex (e i) j)) = _
  rw [← pairs_apply,(pairs e).symm_apply_apply]

lemma vector_ext {x y : V (2*r)} (h : ∀ i j, x (pairIndex i j) = y (pairIndex i j)) : x = y := by
  ext k
  obtain ⟨⟨i,j⟩,rfl⟩ := (indices r).surjective k
  exact h i j

lemma perm_id (r : ℕ) : OnePoint.some (permutation (Equiv.refl (Fin r))) = unit (2*r) := by
  have he : (permutation (Equiv.refl (Fin r))).emb = LinearIsometry.id := by
    apply LinearIsometry.ext
    intro v
    apply vector_ext
    intro i j
    exact perm_apply (Equiv.refl (Fin r)) v i j
  unfold unit
  unfold permutation at *
  exact congrArg OnePoint.some (by congr 1)

lemma perm_comp (e : Fin r ≃ Fin t) (f : Fin t ≃ Fin u) :
    OnePoint.some (permutation (e.trans f)) =
      compose (OnePoint.some (permutation f)) (OnePoint.some (permutation e)) := by
  have he : (permutation (e.trans f)).emb = (permutation f).emb.comp (permutation e).emb := by
    apply LinearIsometry.ext
    intro v
    apply vector_ext
    intro k j
    obtain ⟨i,rfl⟩ := (e.trans f).surjective k
    rw [perm_apply,Equiv.trans_apply]
    exact ((perm_apply f ((permutation e).emb v) (e i) j).trans (perm_apply e v i j)).symm
  simp only [compose,permutation,map_zero,add_zero]
  exact congrArg OnePoint.some (by congr 1)

variable (A : Sp.{0})

def action (e : Fin r ≃ Fin t) : BasedMap (orthLevels A r) (orthLevels A t) :=
  ⟨⟨A.val.act (OnePoint.some (permutation e)),
    (A.property.continuous _ _).comp (continuous_const.prodMk continuous_id)⟩,
    A.property.based _⟩

lemma action_id (r : ℕ) (x : orthLevels A r) : action A (Equiv.refl (Fin r)) x = x := by
  change A.val.act _ x = x
  rw [perm_id,A.property.identity]

lemma action_comp (e : Fin r ≃ Fin t) (f : Fin t ≃ Fin u) (x : orthLevels A r) :
    action A (e.trans f) x = action A f (action A e x) := by
  change A.val.act _ x = A.val.act _ (A.val.act _ x)
  rw [perm_comp,A.property.composition]

def delta : Doubles (orthLevels A) := fun r =>
  ((restrict A).obj.structureMap (2*r+1)).comp (suspMap ((restrict A).obj.structureMap (2*r)))

theorem comparison {E : StructuredBordismSpec.Seq} (h : interleaves (orthLevels A) (delta A) E) :
    ∃ k : E ⟶ restrict A, stableEquivalences k ∧
      ∀ r x, k.hom.level (2*r) (transport (h r).1.symm x) = x := by
  obtain ⟨k,hk⟩ := extendEven (F := restrict A) h (fun r => BasedMap.id _) (fun _ _ _ _ => rfl)
  refine ⟨k,stableOfEven k ?_,hk⟩
  intro r n
  refine bijectiveAcross (h r).1 rfl (k.hom.level _) (BasedMap.id _) (hk r) n ?_
  have he : ⇑(piMap (BasedMap.id (orthLevels A r)) n) = id := by
    funext a
    induction a using Quotient.inductionOn with
    | _ a => exact congrArg Quotient.mk' (GenLoop.ext (mapLoop (BasedMap.id _) a) a (fun _ => rfl))
  exact (congrArg Function.Bijective he).mpr Function.bijective_id
end IndexGeometry.TOP05.IntegralBordism.Paired

namespace IndexGeometry.TOP05.IntegralBordism.Paired
open StructuredBordismSpec IndexGeometry.TOP05.Sequential OrthogonalSpec ConvolutionSpec
open IndexGeometry.TOP05.Convolution JointTopology.Bundles.Frames
open scoped OnePoint
open private lineCoord lineCoord_mono lineCoord_surj from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Change from the Thom line chart to the chart of the real structure map. -/
def adjustOrder : ℝ ≃o ℝ :=
  let a := StrictMono.orderIsoOfSurjective lineCoord lineCoord_mono lineCoord_surj
  let b : Set.Ioo (0 : I) 1 → Set.Ioo (-1 : ℝ) 1 := fun t =>
    ⟨2 * t.val.val - 1, by
      have h : (0 : ℝ) < t.val.val := t.property.1
      have k : t.val.val < (1 : ℝ) := t.property.2
      constructor <;> linarith⟩
  let hb : StrictMono b := by
    intro x y h
    change x.val.val < y.val.val at h
    change 2*x.val.val-1 < 2*y.val.val-1
    linarith
  let sb : Function.Surjective b := by
    rintro ⟨x,h,k⟩
    have h₁ : 0 < (x+1)/2 := by linarith
    have h₂ : (x+1)/2 < 1 := by linarith
    refine ⟨⟨⟨_,h₁.le,h₂.le⟩,h₁,h₂⟩,Subtype.ext ?_⟩
    change 2*((x+1)/2)-1 = x
    ring
  (a.symm.trans ((hb.orderIsoOfSurjective b sb).trans
    (orderIsoIooNegOneOne ℝ).symm))

def adjust : ℝ ≃ₜ ℝ := adjustOrder.toHomeomorph

lemma circle_eq (n : ℕ) (t : I) (h : t ≠ 0) (k : t ≠ 1) :
    circle n t = OnePoint.some (standard n (adjust (ThomLevels.chart t))) := by
  let z : Set.Ioo (0 : I) 1 := ⟨t,lt_of_le_of_ne bot_le h.symm,lt_of_le_of_ne le_top k⟩
  have l : 0 < t.val := z.property.1
  have u : t.val < 1 := z.property.2
  have hz : 2*t.val-1 ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> linarith
  rw [circle,dite_eq_left hz]
  let a := StrictMono.orderIsoOfSurjective lineCoord lineCoord_mono lineCoord_surj
  have e : a.symm (ThomLevels.chart t) = z := a.symm_apply_apply z
  congr 2
  apply (orderIsoIooNegOneOne ℝ).injective
  rw [OrderIso.apply_symm_apply]
  apply Subtype.ext
  change 2*t.val-1 = ((orderIsoIooNegOneOne ℝ) ((orderIsoIooNegOneOne ℝ).symm _)).val
  rw [OrderIso.apply_symm_apply]
  change 2*t.val-1 = 2*(a.symm (ThomLevels.chart t)).val.val-1
  rw [e]

variable {r s t u : ℕ}
def part (z : ℂ) (j : Fin 2) : ℝ := if j = 0 then adjust z.re else adjust z.im

def pack (r : ℕ) : Std ℂ r ≃ₜ V (2*r) where
  toFun v := WithLp.toLp 2 fun k => part (v ((indices r).symm k).1) ((indices r).symm k).2
  invFun v i := ⟨adjust.symm (v (indices r (i,0))),adjust.symm (v (indices r (i,1)))⟩
  left_inv v := by
    funext i
    simp [part]
  right_inv v := by
    apply vector_ext
    intro i j
    change _ = v (indices r (i,j))
    unfold pairIndex
    change part _ ((indices r).symm (indices r (i,j))).2 = _
    change part (⟨adjust.symm (v (indices r (((indices r).symm (indices r (i,j))).1,0))),
      adjust.symm (v (indices r (((indices r).symm (indices r (i,j))).1,1)))⟩ : ℂ) _ = _
    fin_cases j <;> simp [part]
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (2*r) => ℝ)).comp
    apply continuous_pi
    intro k
    unfold part
    split <;> fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((adjust.symm.continuous.comp (PiLp.continuous_apply 2 _ (indices r (i,0)))).prodMk
       (adjust.symm.continuous.comp (PiLp.continuous_apply 2 _ (indices r (i,1)))))

lemma pack_apply (x : Std ℂ r) (i : Fin r) (j : Fin 2) :
    pack r x (pairIndex i j) = part (x i) j := by
  change part (x ((indices r).symm (indices r (i,j))).1) ((indices r).symm (indices r (i,j))).2 = _
  rw [Equiv.symm_apply_apply]

def changeDim {a b : ℕ} (h : a = b) : J a b := h ▸ unit a
def regroup (r s : ℕ) : J (2*r+2*s) (2*(r+s)) := changeDim (Nat.mul_add 2 r s).symm

lemma changeSends {a b : ℕ} (h : a = b) (x : V a) (y : V b)
    (e : ∀ i, x i = y (finCongr h i)) : sends (changeDim h) x y := by
  subst b
  have : x = y := by ext i; exact e i
  subst y
  exact sUnit x

lemma joinLeft {a b : ℕ} (x : V a) (y : V b) (i : Fin a) :
    joinV x y (i.castAdd b) = x i := by
  exact congrArg (fun v : V a => v i) (fstJoin x y)

lemma joinRight {a b : ℕ} (x : V a) (y : V b) (i : Fin b) :
    joinV x y (i.natAdd a) = y i := by
  exact congrArg (fun v : V b => v i) (sndJoin x y)

lemma grouped (x : Std ℂ r) (y : Std ℂ s) :
    sends (regroup r s) (joinV (pack r x) (pack s y)) (pack (r+s) (Fin.append x y)) := by
  apply changeSends
  intro k
  cases k using Fin.addCases with
  | left i =>
    obtain ⟨⟨a,j⟩,rfl⟩ := (indices r).surjective i
    have e : finCongr (Nat.mul_add 2 r s).symm ((indices r (a,j)).castAdd (2*s)) =
        pairIndex (a.castAdd s) j := by rfl
    rw [e,joinLeft,pack_apply,Fin.append_left]
    exact pack_apply x a j
  | right i =>
    obtain ⟨⟨a,j⟩,rfl⟩ := (indices s).surjective i
    have e : finCongr (Nat.mul_add 2 r s).symm ((indices s (a,j)).natAdd (2*r)) =
        pairIndex (a.natAdd r) j := by
      apply Fin.ext
      change 2*r+(j.val+2*a.val) = j.val+2*(r+a.val)
      omega
    rw [e,joinRight,pack_apply,Fin.append_right]
    exact pack_apply y a j

lemma renamed (e : Fin r ≃ Fin t) (x : Std ℂ r) (y : Std ℂ t) (h : y ∘ e = x) :
    sends (OnePoint.some (permutation e)) (pack r x) (pack t y) := by
  refine ⟨_,rfl,(zero_add _).trans ?_⟩
  apply vector_ext
  intro i j
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [perm_apply,pack_apply,pack_apply,← h]
  rfl


variable {A : Sp.{0}} (q : Pairing A A A)

def combine : Products (orthLevels A) := fun r s x y =>
  A.val.act (regroup r s) (q.pair _ _ x y)

lemma combine_based : BasedProducts (combine q) := by
  constructor
  · intro r s
    exact (A.property.continuous _ _).comp (continuous_const.prodMk (q.cont _ _))
  · intro r s y
    unfold combine orthLevels
    rw [q.left,A.property.based]
  · intro r s x
    unfold combine orthLevels
    rw [q.right,A.property.based]

lemma combine_natural (e : Fin r ≃ Fin t) (f : Fin s ≃ Fin u) (x : orthLevels A r) (y : orthLevels A s) :
    action A (ThomRingSpec.sum e f) (combine q r s x y) =
      combine q t u (action A e x) (action A f y) := by
  change A.val.act (OnePoint.some (permutation _)) (A.val.act _ _) =
    A.val.act _ (q.pair _ _ (A.val.act (OnePoint.some (permutation e)) x)
      (A.val.act (OnePoint.some (permutation f)) y))
  rw [q.nat,← A.property.composition,← A.property.composition]
  apply congrArg (fun i => A.val.act i (q.pair _ _ x y))
  apply jext
  intro v
  obtain ⟨a,b,rfl⟩ := decomp v
  obtain ⟨a,rfl⟩ := (pack r).surjective a
  obtain ⟨b,rfl⟩ := (pack s).surjective b
  have ha : (a ∘ e.symm) ∘ e = a := by ext; simp
  have hb : (b ∘ f.symm) ∘ f = b := by ext; simp
  refine ⟨_,?_,((renamed e a _ ha).ds (renamed f b _ hb)).comp (grouped _ _)⟩
  apply (grouped a b).comp
  apply renamed
  rw [ThomRing.app_sum,ha,hb]

open MonoidalCategory
variable [MonoidalCategory Sp.{0}]
  {sph : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
  {unMap : Map (𝟙_ Sp.{0}) A} (laws : BlockLaws sph A unMap q)

include laws in
lemma combine_assoc (r s t : ℕ) (x : orthLevels A r) (y : orthLevels A s) (z : orthLevels A t) :
    action A (finCongr (Nat.add_assoc r s t)) (combine q (r+s) t (combine q r s x y) z) =
      combine q r (s+t) x (combine q s t y z) := by
  have h₁ := q.nat (regroup r s) (unit (2*t)) (q.pair _ _ x y) z
  have h₂ := q.nat (unit (2*r)) (regroup s t) x (q.pair _ _ y z)
  rw [A.property.identity] at h₁ h₂
  change A.val.act (OnePoint.some (permutation _)) (combine q _ _ _ _) = _
  unfold combine
  rw [h₁,h₂,laws.assoc _ _ _ _ reReal]
  simp only [← A.property.composition]
  apply congrArg (fun i => A.val.act i (q.pair _ _ x (q.pair _ _ y z)))
  apply jext
  intro v
  obtain ⟨a,d,rfl⟩ := decomp v
  obtain ⟨b,c,rfl⟩ := decomp d
  obtain ⟨a,rfl⟩ := (pack r).surjective a
  obtain ⟨b,rfl⟩ := (pack s).surjective b
  obtain ⟨c,rfl⟩ := (pack t).surjective c
  refine ⟨_,?_,((sUnit _).ds (grouped b c)).comp (grouped a _)⟩
  exact (((sRe _ _ _).comp ((grouped a b).ds (sUnit _))).comp (grouped _ c)).comp
    (renamed _ _ _ (ThomRing.app_assoc a b c))

include laws in
lemma combine_symm (r s : ℕ) (x : orthLevels A r) (y : orthLevels A s) :
    action A finAddFlip (combine q r s x y) = combine q s r y x := by
  change A.val.act (OnePoint.some (permutation _)) (combine q _ _ _ _) = _
  unfold combine
  rw [← laws.swap _ _ _ swReal y x,← A.property.composition,← A.property.composition]
  apply congrArg (fun i => A.val.act i (q.pair _ _ x y))
  apply jext
  intro v
  obtain ⟨a,b,rfl⟩ := decomp v
  obtain ⟨a,rfl⟩ := (pack r).surjective a
  obtain ⟨b,rfl⟩ := (pack s).surjective b
  exact ⟨_,(grouped a b).comp (renamed _ _ _ (ThomRing.app_flip a b)),
    (sSw _ _).comp (grouped b a)⟩

open private total0 from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched
open ThomLevels

def atVector (v : Std ℂ r) : J 0 (2*r) := OnePoint.some (origin _ (pack r v))

omit [MonoidalCategory Sp.{0}] in
lemma vectorSends (v : Std ℂ r) (x : V 0) : sends (atVector v) x (pack r v) := by
  refine ⟨_,rfl,?_⟩
  rw [Subsingleton.elim x 0,map_zero,add_zero]
  rfl

def sphere (a : A.val.level 0) (r : ℕ) : BasedMap (compactify (Std ℂ r)) (orthLevels A r) :=
  ⟨⟨fun v => A.val.act ((pack r |>.trans (origin _)).onePointCongr v) a,
    (A.property.continuous _ _).comp
      ((pack r |>.trans (origin _)).onePointCongr.continuous.prodMk continuous_const)⟩,
     A.property.infinity _ _ _⟩

omit [MonoidalCategory Sp.{0}] in
lemma sphereZero (a : A.val.level 0) : sphere (A := A) a 0 (OnePoint.some 0) = a := by
  have h : atVector (0 : Std ℂ 0) = unit 0 :=
    congrArg OnePoint.some (total0 (@Subsingleton.elim (V 0) _ _ _))
  change A.val.act (atVector (0 : Std ℂ 0)) a = a
  rw [h,A.property.identity]

omit [MonoidalCategory Sp.{0}] in
lemma sphereEquivariant (a : A.val.level 0) (e : Fin r ≃ Fin t) (v : Std ℂ r) :
    action A e (sphere (A := A) a r (OnePoint.some v)) =
      sphere (A := A) a t (OnePoint.some (v ∘ e.symm)) := by
  change A.val.act (OnePoint.some (permutation e)) (A.val.act (atVector v) a) =
    A.val.act (atVector (v ∘ e.symm)) a
  rw [← A.property.composition]
  apply congrArg (fun j => A.val.act j a)
  apply jext
  intro x
  exact ⟨_,(vectorSends v x).comp (renamed _ _ _ (by ext; simp)),vectorSends _ x⟩

include laws in
lemma sphereAdd (v : Std ℂ r) (w : Std ℂ s) :
    let a := unMap.level 0 (sph 0 ⟨unit 0⟩)
    combine q r s (sphere (A := A) a r (OnePoint.some v)) (sphere (A := A) a s (OnePoint.some w)) =
      sphere (A := A) a (r+s) (OnePoint.some (Fin.append v w)) := by
  let a := unMap.level 0 (sph 0 ⟨unit 0⟩)
  have h : q.pair 0 0 a a = a :=
    (laws.right 0 (unit 0) (fun x => (unitReal x).2) a).trans (A.property.identity _ _)
  change A.val.act (regroup r s) (q.pair _ _ (A.val.act (atVector v) a)
    (A.val.act (atVector w) a)) = A.val.act (atVector (Fin.append v w)) a
  rw [q.nat,h,← A.property.composition]
  apply congrArg (fun j => A.val.act j a)
  apply jext
  intro x
  rw [@Subsingleton.elim (V 0) _ x (joinV (0 : V 0) (0 : V 0))]
  exact ⟨_,((vectorSends v _).ds (vectorSends w _)).comp (grouped _ _),vectorSends _ _⟩

include laws in
lemma sphereOne (r : ℕ) (x : orthLevels A r) :
    action A (finCongr (Nat.zero_add r))
      (combine q 0 r (sphere (A := A) (unMap.level 0 (sph 0 ⟨unit 0⟩)) 0 (OnePoint.some 0)) x) = x := by
  rw [sphereZero]
  change A.val.act (OnePoint.some (permutation (finCongr (Nat.zero_add r))))
    (A.val.act (regroup 0 r) (q.pair 0 _ _ x)) = x
  rw [laws.left (2*r) (sw (2*r) 0) (fun y => (unitReal y).1),← A.property.composition (regroup 0 r),← A.property.composition]
  refine Eq.trans ?_ (A.property.identity _ x)
  apply congrArg (fun j => A.val.act j x)
  apply jext
  intro v
  obtain ⟨v,rfl⟩ := (pack r).surjective v
  have e : pack 0 0 = 0 := @Subsingleton.elim (V 0) _ _ _
  have h := ofReal (unitReal (pack r v)).1
  rw [← e] at h
  exact ⟨_,(h.comp (grouped _ _)).comp (renamed _ _ _ (ThomRing.app_zero v)),sUnit _⟩

open PushoutProduct (consV consStd)

omit [MonoidalCategory Sp.{0}] in
lemma pack_cons (z : ℂ) (v : Std ℂ r) :
    pack (r+1) (Fin.cons z v) = consV (adjust z.re) (consV (adjust z.im) (pack r v)) := by
  apply vector_ext
  intro i j
  rw [pack_apply]
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero]
    fin_cases j
    · change part z 0 = consV _ _ 0
      simp [part,consV]
    · change part z 1 = consV _ _ (Fin.succ 0)
      simp [part,consV]
  | succ i =>
    have e : pairIndex i.succ j = (pairIndex i j).succ.succ := by
      apply Fin.ext
      change j.val + 2*(i.val+1) = j.val + 2*i.val + 1 + 1
      omega
    rw [Fin.cons_succ,e]
    simp only [consV,WithLp.ofLp_toLp,Fin.cons_succ]
    exact (pack_apply _ _ _).symm

lemma prepend (z : ℂ) :
    compose (OnePoint.some (permutation (finCongr (Nat.add_comm 1 r))))
      (compose (regroup 1 r)
        (compose (directSum (atVector (fun _ : Fin 1 => z)) (unit (2*r))) (sw (2*r) 0))) =
    compose (OnePoint.some (standard (2*r+1) (adjust z.re)))
      (OnePoint.some (standard (2*r) (adjust z.im))) := by
  apply jext
  intro v
  obtain ⟨v,rfl⟩ := (pack r).surjective v
  refine ⟨pack (r+1) (Fin.cons z v),?_,?_⟩
  · exact (((ofReal (unitReal _).1).comp
      ((vectorSends _ _).ds (sUnit _))).comp (grouped _ _)).comp
      (renamed _ _ _ (Fin.append_left_eq_cons (fun _ : Fin 1 => z) v).symm)
  · rw [pack_cons]
    exact (consStd _ _).comp (consStd _ _)

include laws in
lemma coord (r : ℕ) (t u : I) (ht : t ≠ 0) (ht' : t ≠ 1) (hu : u ≠ 0) (hu' : u ≠ 1)
    (x : orthLevels A r) :
    delta A r (suspMk _ t (suspMk _ u x)) = action A (finCongr (Nat.add_comm 1 r))
      (combine q 1 r (sphere (A := A) (unMap.level 0 (sph 0 ⟨unit 0⟩)) 1
        (OnePoint.some (fun _ => (⟨chart t,chart u⟩ : ℂ)))) x) := by
  let z : ℂ := ⟨chart t,chart u⟩
  let a := unMap.level 0 (sph 0 ⟨unit 0⟩)
  let j := atVector (fun _ : Fin 1 => z)
  have h := q.nat j (unit (2*r)) a x
  erw [A.property.identity,laws.left (2*r) (sw (2*r) 0) (fun y => (unitReal y).1)] at h
  change A.val.act (circle (2*r+1) t) (A.val.act (circle (2*r) u) x) =
    A.val.act (OnePoint.some (permutation (finCongr (Nat.add_comm 1 r))))
      (A.val.act (regroup 1 r) (q.pair _ _ (A.val.act j a) x))
  rw [h,circle_eq _ _ ht ht',circle_eq _ _ hu hu']
  simp only [← A.property.composition]
  exact congrArg (fun i => A.val.act i x) (prepend (r := r) z).symm

theorem evenStages (A : Sp.{0}) : ∃ E, interleaves (orthLevels A) (delta A) E :=
  interpolationTheorem (orthLevels A)
  (fun r => A.property.convenient (2*r)) (delta A)

def middle (laws : BlockLaws sph A unMap q) : Middle where
  X := orthLevels A
  d := delta A
  E := (evenStages A).choose
  stages := (evenStages A).choose_spec
  act := action A
  id := action_id A
  comp := action_comp A
  mul := combine q
  cont := (combine_based q).cont
  left := (combine_based q).left
  right := (combine_based q).right
  natural := combine_natural q
  assoc := combine_assoc q laws
  symm := combine_symm q laws
  η := sphere (A := A) (unMap.level 0 (sph 0 ⟨unit 0⟩))
  equivariant := sphereEquivariant _
  add _ _ := sphereAdd q laws
  one := sphereOne q laws
  coord := coord q laws

omit [MonoidalCategory Sp.{0}] in
lemma actChange {a b : ℕ} (h : a = b) (x : A.val.level a) :
    A.val.act (changeDim h) x = transport (congrArg A.val.level h) x := by
  subst b
  exact A.property.identity _ _

variable [SymmetricCategory Sp.{0}] {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}

include laws in
theorem realize (h : Coherent d sph) :
    ∃ (_ : MonObj A) (_ : IsCommMonObj A) (k : (middle q laws).E ⟶ restrict A),
      second d sph A (middle q laws) k ∧ stableEquivalences k := by
  obtain ⟨m,c,hu,hm⟩ := blockMonoid h A unMap q laws
  obtain ⟨k,hk,he⟩ := comparison A (evenStages A).choose_spec
  refine ⟨m,c,k,?_,hk⟩
  have hb : evenMap (X := (middle q laws).X) (Y := orthLevels A)
      (fun r => ((middle q laws).stages r).1) (fun _ => rfl) k =
      fun _ x => x := by funext r x; exact he r x
  unfold second
  dsimp only
  rw [hb]
  refine ⟨?_,?_,?_⟩
  · intro r t x y
    change combine q r t x y = orthMul d A r t x y
    unfold combine orthMul regroup
    rw [hm,actChange]
  · rw [hu]
    exact sphereZero (A := A) _
  · intro r t e
    exact ⟨permutation e,rfl,perm_apply e,fun _ => rfl⟩

include laws in
theorem ofGeometry (h : Coherent d sph) (T : Thom)
    (D : MappingPath.Data T (middle q laws)) (hc : MappingPath.Compares D) :
    ∃ (_ : MonObj A) (_ : IsCommMonObj A) (B : Middle)
      (f : B.E ⟶ T.E) (g : B.E ⟶ restrict A),
      first B T f ∧ second d sph A B g ∧ stableEquivalences g := by
  obtain ⟨m,c,k,hk,hs⟩ := realize q laws h
  exact ⟨m,c,MappingPath.assemble D hc k hk hs⟩

end IndexGeometry.TOP05.IntegralBordism.Paired

namespace IndexGeometry.TOP05.IntegralBordism.SpherePath
open Paired Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def slide (t : I) (x : ℝ) := (1-t.val)*x + t.val*adjust x

lemma slide_mono (t : I) : StrictMono (slide t) := by
  intro x y h
  have k : adjust x < adjust y := adjustOrder.strictMono h
  unfold slide
  rcases t.property.1.eq_or_lt with e|e
  · rw [← e]; simpa
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr t.property.2))
    (mul_lt_mul_of_pos_left k e)

lemma slide_surj (t : I) : Function.Surjective (slide t) := by
  intro y
  let a := min y (adjust.symm y)
  let b := max y (adjust.symm y)
  have ha : adjust a ≤ y := by
    exact (adjustOrder.monotone (min_le_right y (adjust.symm y))).trans_eq (adjust.apply_symm_apply y)
  have hb : y ≤ adjust b := by
    exact (adjust.apply_symm_apply y).symm.trans_le (adjustOrder.monotone (le_max_right y (adjust.symm y)))
  have hc : Continuous (slide t) := by unfold slide; fun_prop
  have h₁ := sub_nonneg.mpr t.property.2
  have h₂ := t.property.1
  have e : y ∈ Set.Icc (slide t a) (slide t b) := by
    unfold slide
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left (show a ≤ y from min_le_left _ _) h₁,
        mul_le_mul_of_nonneg_left ha h₂]
    · nlinarith [mul_le_mul_of_nonneg_left (show y ≤ b from le_max_left _ _) h₁,
        mul_le_mul_of_nonneg_left hb h₂]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (min_le_max : a ≤ b) hc.continuousOn e
  exact ⟨x,hx⟩

def change (t : I) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ (slide_mono t) (slide_surj t)

lemma contChange : Continuous (fun p : I × ℝ => change p.1 p.2) := by
  change Continuous (fun p : I × ℝ => slide p.1 p.2)
  unfold slide
  fun_prop

lemma contInverse : Continuous (fun p : I × ℝ => (change p.1).symm p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine tendsto_order.2 ⟨fun x hx => ?_,fun x hx => ?_⟩
  · have hc : Continuous (fun q : I × ℝ => change q.1 x) :=
      contChange.comp (continuous_fst.prodMk continuous_const)
    exact ((isOpen_lt hc continuous_snd).eventually_mem ((change p.1).lt_symm_apply.mp hx)).mono
      fun q h => (change q.1).lt_symm_apply.mpr h
  · have hc : Continuous (fun q : I × ℝ => change q.1 x) :=
      contChange.comp (continuous_fst.prodMk continuous_const)
    exact ((isOpen_lt continuous_snd hc).eventually_mem ((change p.1).symm_apply_lt.mp hx)).mono
      fun q h => (change q.1).symm_apply_lt.mpr h

def den (t : I) := (1-t.val)^2 + t.val^2

lemma den_ne (t : I) : den t ≠ 0 := by
  unfold den
  nlinarith [sq_nonneg (2*t.val-1)]

/-- Rotate the middle two real coordinates while changing the input charts.
The extra coordinate begins with a reflection in the real axis coordinate. -/
def turn (t : I) (z w : ℂ) : ℂ × ℂ :=
  (⟨change t z.re, (1-t.val)*change t z.im + t.val*w.re⟩,
   ⟨t.val*change t z.im - (1-t.val)*w.re, w.im⟩)

def undo (t : I) (x y : ℂ) : ℂ × ℂ :=
  (⟨(change t).symm x.re, (change t).symm (((1-t.val)*x.im+t.val*y.re)/den t)⟩,
   ⟨(t.val*x.im-(1-t.val)*y.re)/den t, y.im⟩)

lemma undo_turn (t : I) (z w : ℂ) : undo t (turn t z w).1 (turn t z w).2 = (z,w) := by
  have h := den_ne t
  apply Prod.ext <;> apply Complex.ext <;> simp [undo,turn]
  · apply (change t).injective
    rw [OrderIso.apply_symm_apply]
    field_simp
    unfold den
    ring
  · field_simp
    unfold den
    ring

lemma turn_zero (z w : ℂ) : turn 0 z w = (z,⟨-w.re,w.im⟩) := by
  have h (x : ℝ) : change 0 x = x := by change slide 0 x = _; simp [slide]
  simp [turn,h]

lemma turn_one (z w : ℂ) : turn 1 z w = (⟨adjust z.re,w.re⟩,⟨adjust z.im,w.im⟩) := by
  have h (x : ℝ) : change 1 x = adjust x := by change slide 1 x = _; simp [slide]
  simp [turn,h]

open scoped OnePoint
open Set
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]

def smashFamily (f : I × X × Y → Z) (p : I × OnePoint X × OnePoint Y) : OnePoint Z :=
  p.2.1.elim ∞ fun x => p.2.2.elim ∞ fun y => OnePoint.some (f (p.1,x,y))

lemma continuous_smashFamily (f : I × X × Y → Z) (g : I × Z → X × Y)
    (hf : Continuous f) (hg : Continuous g) (h : ∀ t x y, g (t,f (t,x,y)) = (x,y)) :
    Continuous (smashFamily f) := by
  let i : I × X × Y → I × OnePoint X × OnePoint Y :=
    Prod.map id (Prod.map OnePoint.some OnePoint.some)
  have hi : IsOpenEmbedding i := IsOpenEmbedding.id.prodMap
    (OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe)
  have image (U : Set (OnePoint Z)) (hu : ∞ ∉ U) :
      smashFamily f ⁻¹' U = i '' (f ⁻¹' (OnePoint.some ⁻¹' U)) := by
    ext p
    constructor
    · rcases p with ⟨t,x,y⟩
      intro hp
      cases x using OnePoint.rec with
      | infty => exact (hu hp).elim
      | coe x =>
        cases y using OnePoint.rec with
        | infty => exact (hu hp).elim
        | coe y => exact ⟨(t,x,y),hp,rfl⟩
    · rintro ⟨⟨t,x,y⟩,hp,rfl⟩
      exact hp
  apply continuous_def.mpr
  intro U hU
  by_cases hu : ∞ ∈ U
  · apply isClosed_compl_iff.mp
    rw [← preimage_compl,image _ (notMem_compl_iff.mpr hu)]
    obtain ⟨hcl,hcp⟩ := (OnePoint.isOpen_iff_of_mem hu).mp hU
    apply IsCompact.isClosed
    apply IsCompact.image _ hi.continuous
    apply ((isCompact_univ (X := I) |>.prod hcp).image
      (continuous_fst.prodMk hg)).of_isClosed_subset (hcl.preimage hf)
    rintro ⟨t,x,y⟩ hp
    exact ⟨(t,f (t,x,y)),⟨mem_univ _,hp⟩,Prod.ext rfl (h t x y)⟩
  · rw [image _ hu]
    exact hi.isOpenMap _ ((hU.preimage OnePoint.continuous_coe).preimage hf)

open JointTopology.Bundles.Frames OrthogonalSpec StructuredBordismSpec
variable {r s : ℕ}


lemma vary {B : Type} [TopologicalSpace B] {f : B → I} {g : B → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun b => change (f b) (g b)) :=
  contChange.comp (f := fun b => (f b,g b)) (hf.prodMk hg)

lemma varyInv {B : Type} [TopologicalSpace B] {f : B → I} {g : B → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun b => (change (f b)).symm (g b)) :=
  contInverse.comp (f := fun b => (f b,g b)) (hf.prodMk hg)

lemma turnCont {B : Type} [TopologicalSpace B] {f : B → I} {g h : B → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun p => turn (f p) (g p) (h p)) := by
  have ht := continuous_subtype_val.comp hf
  have hi := vary hf (Complex.continuous_im.comp hg)
  have hr := Complex.continuous_re.comp hh
  exact (complexCont (vary hf (Complex.continuous_re.comp hg))
    (((continuous_const.sub ht).mul hi).add (ht.mul hr))).prodMk
    (complexCont ((ht.mul hi).sub ((continuous_const.sub ht).mul hr)) (Complex.continuous_im.comp hh))

lemma undoCont {B : Type} [TopologicalSpace B] {f : B → I} {g h : B → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun p => undo (f p) (g p) (h p)) := by
  have hd : Continuous den := by unfold den; fun_prop
  have ht := continuous_subtype_val.comp hf
  have hi := Complex.continuous_im.comp hg
  have hr := Complex.continuous_re.comp hh
  exact (complexCont (varyInv hf (Complex.continuous_re.comp hg))
    (varyInv hf ((((continuous_const.sub ht).mul hi).add (ht.mul hr)).div
      (hd.comp hf) (fun _ => den_ne _)))).prodMk
    (complexCont (((ht.mul hi).sub ((continuous_const.sub ht).mul hr)).div
      (hd.comp hf) (fun _ => den_ne _)) (Complex.continuous_im.comp hh))

def row (w : V (2*r)) (i : Fin r) : ℂ :=
  ⟨w (pairIndex i 0),w (pairIndex i 1)⟩

def weave (p : I × Std ℂ r × V (2*r)) : Std ℂ (2*r) := fun k =>
  let ij := (indices r).symm k
  let xy := turn p.1 (p.2.1 ij.1) (row p.2.2 ij.1)
  if ij.2 = 0 then xy.1 else xy.2

lemma weave_apply (t : I) (v : Std ℂ r) (w : V (2*r)) (i : Fin r) (j : Fin 2) :
    weave (t,v,w) (pairIndex i j) =
      if j = 0 then (turn t (v i) (row w i)).1 else (turn t (v i) (row w i)).2 := by
  change weave (t,v,w) (indices r (i,j)) = _
  simp [weave]

def separate (p : I × Std ℂ (2*r)) : Std ℂ r × V (2*r) :=
  let a := fun i : Fin r => undo p.1 (p.2 (pairIndex i 0)) (p.2 (pairIndex i 1))
  (fun i => (a i).1, WithLp.toLp 2 fun k =>
    let ij := (indices r).symm k
    if ij.2 = 0 then (a ij.1).2.re else (a ij.1).2.im)

lemma separate_weave (t : I) (v : Std ℂ r) (w : V (2*r)) :
    separate (t,weave (t,v,w)) = (v,w) := by
  apply Prod.ext
  · funext i
    simp [separate,weave_apply,undo_turn]
  · apply vector_ext
    intro i j
    change (separate (t,weave (t,v,w))).2 (indices r (i,j)) = _
    fin_cases j <;> simp [separate,weave_apply,undo_turn,row]

lemma weaveCont (r : ℕ) : Continuous (weave (r := r)) := by
  have hc (i : Fin r) : Continuous (fun p : I × Std ℂ r × V (2*r) =>
      turn p.1 (p.2.1 i) (row p.2.2 i)) := by
    refine turnCont continuous_fst ((continuous_apply i).comp continuous_snd.fst) ?_
    exact complexCont ((PiLp.continuous_apply 2 _ _).comp continuous_snd.snd)
      ((PiLp.continuous_apply 2 _ _).comp continuous_snd.snd)
  apply continuous_pi
  intro k
  unfold weave
  dsimp only
  split
  · exact (hc _).fst
  · exact (hc _).snd

lemma separateCont (r : ℕ) : Continuous (separate (r := r)) := by
  have hc (i : Fin r) : Continuous (fun p : I × Std ℂ (2*r) =>
      undo p.1 (p.2 (pairIndex i 0)) (p.2 (pairIndex i 1))) :=
    undoCont continuous_fst ((continuous_apply _).comp continuous_snd)
      ((continuous_apply _).comp continuous_snd)
  unfold separate
  apply Continuous.prodMk
  · exact continuous_pi fun i => (hc i).fst
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin (2*r) => ℝ)).comp
    apply continuous_pi
    intro k
    dsimp only
    split
    · exact Complex.continuous_re.comp (hc _).snd
    · exact Complex.continuous_im.comp (hc _).snd

theorem spherePathCont (r : ℕ) : Continuous (smashFamily (weave (r := r))) :=
  continuous_smashFamily _ separate (weaveCont r) (separateCont r) separate_weave


lemma start (v : Std ℂ r) (w : V (2*r)) (i : Fin r) :
    weave (0,v,w) (pairIndex i 0) = v i ∧
    weave (0,v,w) (pairIndex i 1) = ⟨-w (pairIndex i 0),w (pairIndex i 1)⟩ := by
  simp [weave_apply,turn_zero,row]

lemma finish (v : Std ℂ r) (w : V (2*r)) :
    weave (1,v,w) = fun k => (⟨pack r v k,w k⟩ : ℂ) := by
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := (indices r).surjective k
  change weave (1,v,w) (pairIndex i j) = (⟨pack r v (pairIndex i j),w (pairIndex i j)⟩ : ℂ)
  rw [weave_apply,pack_apply,turn_one]
  fin_cases j <;> simp [part,row]

lemma equivariant (t : I) (e : Fin r ≃ Fin s) (v : Std ℂ r) (w : V (2*r)) :
    weave (t,v ∘ e.symm,(permutation e).emb w) ∘ pairs e = weave (t,v,w) := by
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := (indices r).surjective k
  change weave _ (pairs e (pairIndex i j)) = weave _ (pairIndex i j)
  simp only [pairs_apply,weave_apply,Function.comp_apply,Equiv.symm_apply_apply,row,perm_apply]

lemma row_pack (v : Std ℂ r) (i : Fin r) :
    row (pack r v) i = ⟨adjust (v i).re, adjust (v i).im⟩ := by
  simp [row,pack_apply,part]

lemma block (t : I) (v a : Std ℂ r) (u b : Std ℂ s) :
    weave (t,Fin.append v u,pack (r+s) (Fin.append a b)) ∘ finCongr (Nat.mul_add 2 r s).symm =
    Fin.append (weave (t,v,pack r a)) (weave (t,u,pack s b)) := by
  funext k
  cases k using Fin.addCases with
  | left i =>
    obtain ⟨⟨i,j⟩,rfl⟩ := (indices r).surjective i
    rw [Fin.append_left,Function.comp_apply]
    have e : finCongr (Nat.mul_add 2 r s).symm ((indices r (i,j)).castAdd (2*s)) =
        pairIndex (i.castAdd s) j := rfl
    rw [e]
    change weave _ _ = weave _ (pairIndex i j)
    simp only [weave_apply,row_pack,Fin.append_left]
  | right i =>
    obtain ⟨⟨i,j⟩,rfl⟩ := (indices s).surjective i
    rw [Fin.append_right,Function.comp_apply]
    have e : finCongr (Nat.mul_add 2 r s).symm ((indices s (i,j)).natAdd (2*r)) =
        pairIndex (i.natAdd r) j := by
      apply Fin.ext
      change 2*r+(j.val+2*i.val) = j.val+2*(r+i.val)
      omega
    rw [e]
    change weave _ _ = weave _ (pairIndex i j)
    simp only [weave_apply,row_pack,Fin.append_right]


open ThomLevels
open private mapLaw mappingCG from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private continuous_from_kification_id from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

abbrev loops (T : Thom) (n : ℕ) : BasedSpace.{0} :=
  Spaces.mappingSpace (compactify (V n)) (T.A.level n)

theorem loopsCG (T : Thom) (n : ℕ) : IsCGWH (loops T n) :=
  mappingCG (T.A.cg n)

def value (T : Thom) (r : ℕ) (t : I) (x : OnePoint (Std ℂ r)) :
    BasedMap (compactify (V (2*r))) (T.A.level (2*r)) where
  hom := ⟨fun y => T.R.η _ (smashFamily weave (t,x,y)),
    (T.R.η _).hom.continuous.comp ((spherePathCont r).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))⟩
  point_eq := by
    cases x using OnePoint.rec <;> exact (T.R.η _).point_eq

theorem valueCont (T : Thom) (r : ℕ) :
    Continuous (Y := loops T (2*r)) (fun p : I × OnePoint (Std ℂ r) => value T r p.1 p.2) := by
  have : UCompactlyGeneratedSpace.{0} (compactify (V (2*r))) :=
    inferInstanceAs (UCompactlyGeneratedSpace.{0} (OnePoint (V (2*r))))
  apply (mapLaw (X := compactify (V (2*r))) (Y := T.A.level (2*r))
    (fun p : I × OnePoint (Std ℂ r) => value T r p.1 p.2)).mpr
  have hc : Continuous (fun p : OnePoint (V (2*r)) × I × OnePoint (Std ℂ r) =>
      T.R.η (2*r) (smashFamily weave (p.2.1,p.2.2,p.1))) :=
    (T.R.η _).hom.continuous.comp ((spherePathCont r).comp
      (continuous_snd.fst.prodMk (continuous_snd.snd.prodMk continuous_fst)))
  let B := OnePoint (V (2*r)) × I × OnePoint (Std ℂ r)
  exact @Continuous.comp B B (T.A.level (2*r)) (TopologicalSpace.compactlyGenerated.{0} B)
    instTopologicalSpaceProd _ id _ hc (@continuous_from_kification_id.{0} B instTopologicalSpaceProd)

def H (T : Thom) (r : ℕ) (t : I) : BasedMap (compactify (Std ℂ r)) (loops T (2*r)) where
  hom := ⟨value T r t,(valueCont T r).comp (continuous_const.prodMk continuous_id)⟩
  point_eq := by
    change value T r t ∞ = BasedMap.const _ _
    apply BasedMap.ext
    intro w
    exact (T.R.η _).point_eq

lemma H_add (T : Thom) (t : I) (v a : Std ℂ r) (u b : Std ℂ s) :
    T.R.act (finCongr (Nat.mul_add 2 r s).symm)
      (T.R.mul (2*r) (2*s) (value T r t (OnePoint.some v) (OnePoint.some (pack r a)))
        (value T s t (OnePoint.some u) (OnePoint.some (pack s b)))) =
    value T (r+s) t (OnePoint.some (Fin.append v u))
      (OnePoint.some (pack (r+s) (Fin.append a b))) := by
  change T.R.act _ (T.R.mul _ _
    (T.R.η _ (OnePoint.some (weave (t,v,pack r a))))
    (T.R.η _ (OnePoint.some (weave (t,u,pack s b))))) =
    T.R.η _ (OnePoint.some (weave (t,Fin.append v u,pack (r+s) (Fin.append a b))))
  rw [T.R.add,T.R.equivariant,← SpherePath.block]
  congr 2

lemma H_perm (T : Thom) (t : I) (e : Fin r ≃ Fin s) (v : Std ℂ r) (w : V (2*r)) :
    T.R.act (pairs e) (value T r t (OnePoint.some v) (OnePoint.some w)) =
    value T s t (OnePoint.some (v ∘ e.symm)) (OnePoint.some ((permutation e).emb w)) := by
  change T.R.act _ (T.R.η _ (OnePoint.some (weave (t,v,w)))) =
    T.R.η _ (OnePoint.some (weave (t,v ∘ e.symm,(permutation e).emb w)))
  rw [T.R.equivariant,← equivariant t e v w]
  simp [Function.comp_assoc]

lemma H_finish (T : Thom) (v : Std ℂ r) (w : V (2*r)) :
    value T r 1 (OnePoint.some v) (OnePoint.some w) =
      T.R.η _ (OnePoint.some (fun k => (⟨pack r v k,w k⟩ : ℂ))) := by
  exact congrArg (fun a => T.R.η _ (OnePoint.some a)) (finish v w)


def shuffle (r : ℕ) : Fin (r+r) ≃ Fin (2*r) := by
  let f := Fin.append (fun i : Fin r => pairIndex i 0) (fun i : Fin r => pairIndex i 1)
  refine Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨?_,by simp [two_mul]⟩)
  intro k
  obtain ⟨⟨i,j⟩,rfl⟩ := (indices r).surjective k
  fin_cases j
  · exact ⟨i.castAdd r,Fin.append_left _ _ _⟩
  · exact ⟨i.natAdd r,Fin.append_right _ _ _⟩

def extra (r : ℕ) : V (2*r) ≃ₜ Std ℂ r where
  toFun w i := ⟨-w (pairIndex i 0),w (pairIndex i 1)⟩
  invFun v := WithLp.toLp 2 fun k =>
    let ij := (indices r).symm k
    if ij.2 = 0 then -(v ij.1).re else (v ij.1).im
  left_inv w := by
    apply vector_ext
    intro i j
    have e : pairIndex i j = indices r (i,j) := rfl
    rw [e]
    fin_cases j <;> simp [show ∀ j, pairIndex i j = indices r (i,j) from fun _ => rfl]
  right_inv v := by
    funext i
    have e : ∀ j, pairIndex i j = indices r (i,j) := fun _ => rfl
    simp [e]
  continuous_toFun := continuous_pi fun i =>
    complexCont (PiLp.continuous_apply 2 _ _).neg (PiLp.continuous_apply 2 _ _)
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (2*r) => ℝ)).comp
    apply continuous_pi
    intro k
    dsimp only
    split <;> fun_prop

lemma startShuffle (v : Std ℂ r) (w : V (2*r)) :
    weave (0,v,w) ∘ shuffle r = Fin.append v (extra r w) := by
  funext k
  cases k using Fin.addCases with
  | left i =>
    rw [Function.comp_apply,Fin.append_left]
    have h : shuffle r (i.castAdd r) = pairIndex i 0 := Fin.append_left (fun k : Fin r => pairIndex k 0) (fun k : Fin r => pairIndex k 1) i
    rw [h]
    exact (start v w i).1
  | right i =>
    rw [Function.comp_apply,Fin.append_right]
    have h : shuffle r (i.natAdd r) = pairIndex i 1 := Fin.append_right (fun k : Fin r => pairIndex k 0) (fun k : Fin r => pairIndex k 1) i
    rw [h]
    exact (start v w i).2

open private compactlyGenerated_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

def insert (T : Thom) (r : ℕ) (x : T.A.level r) :
    BasedMap (compactify (V (2*r))) (T.A.level (2*r)) where
  hom := ⟨fun w => T.R.act (shuffle r)
    (T.R.mul r r x (T.R.η r ((extra r).onePointCongr w))),by
      have : UCompactlyGeneratedSpace.{0} (compactify (V (2*r))) :=
        inferInstanceAs (UCompactlyGeneratedSpace.{0} (OnePoint (V (2*r))))
      have h := (T.R.η r).hom.continuous.comp (extra r).onePointCongr.continuous
      exact (T.R.act (shuffle r)).hom.continuous.comp
        (pairCont (thomBased T) (continuous_const (y := x)) h)⟩
  point_eq := by
    change T.R.act _ (T.R.mul r r x (T.R.η r (compactify (Std ℂ r)).point)) = _
    rw [BasedMap.point_eq,(thomBased T).right,BasedMap.point_eq]

def j (T : Thom) (r : ℕ) : BasedMap (T.A.level r) (loops T (2*r)) where
  hom := ⟨insert T r,by
    have : UCompactlyGeneratedSpace.{0} (T.A.level r) := (T.A.cg r).1
    have : UCompactlyGeneratedSpace.{0} (compactify (V (2*r))) :=
      inferInstanceAs (UCompactlyGeneratedSpace.{0} (OnePoint (V (2*r))))
    apply (mapLaw (insert T r)).mpr
    let P := Spaces.product (compactify (V (2*r))) (T.A.level r)
    have : UCompactlyGeneratedSpace.{0} P :=
      @compactlyGenerated_kification.{0} (OnePoint (V (2*r)) × T.A.level r) instTopologicalSpaceProd
    have hc : Continuous (X := P) (fun p => ((p.1,p.2) : OnePoint (V (2*r)) × T.A.level r)) :=
      @continuous_from_kification_id.{0} (OnePoint (V (2*r)) × T.A.level r) instTopologicalSpaceProd
    change Continuous (X := P) (fun p => T.R.act (shuffle r) (T.R.mul r r p.2
      (T.R.η r ((extra r).onePointCongr p.1))))
    exact (T.R.act (shuffle r)).hom.continuous.comp
      (pairCont (thomBased T) hc.snd ((T.R.η r).hom.continuous.comp
        ((extra r).onePointCongr.continuous.comp hc.fst)))⟩
  point_eq := by
    change insert T r (T.A.pt r) = BasedMap.const _ _
    apply BasedMap.ext
    intro w
    change T.R.act _ (T.R.mul _ _ (T.A.pt r) (T.R.η _ ((extra r).onePointCongr w))) = _
    rw [T.R.left]
    exact (T.R.act _).point_eq

lemma H_start (T : Thom) (r : ℕ) (v : compactify (Std ℂ r)) :
    H T r 0 v = j T r (T.R.η r v) := by
  change value T r 0 v = insert T r (T.R.η r v)
  apply BasedMap.ext
  intro w
  change OnePoint (V (2*r)) at w
  change OnePoint (Std ℂ r) at v
  cases w using OnePoint.rec with
  | infty => exact (value T r 0 v).point_eq.trans (insert T r (T.R.η r v)).point_eq.symm
  | coe w =>
    cases v using OnePoint.rec with
    | infty =>
      change T.R.η _ (compactify _).point = T.R.act _ (T.R.mul _ _
        (T.R.η _ (compactify _).point) (T.R.η r (OnePoint.some (extra r w))))
      rw [BasedMap.point_eq,BasedMap.point_eq,(thomBased T).left,BasedMap.point_eq]
    | coe v =>
      change T.R.η _ (OnePoint.some (weave (0,v,w))) =
        T.R.act _ (T.R.mul _ _ (T.R.η r (OnePoint.some v)) (T.R.η r (OnePoint.some (extra r w))))
      rw [T.R.add,T.R.equivariant,← startShuffle]
      simp [Function.comp_assoc]


lemma shuffle_left (i : Fin r) : shuffle r (i.castAdd r) = pairIndex i 0 :=
  Fin.append_left (fun k : Fin r => pairIndex k 0) (fun k : Fin r => pairIndex k 1) i

lemma shuffle_right (i : Fin r) : shuffle r (i.natAdd r) = pairIndex i 1 :=
  Fin.append_right (fun k : Fin r => pairIndex k 0) (fun k : Fin r => pairIndex k 1) i

lemma shuffle_natural (e : Fin r ≃ Fin s) :
    (shuffle r).trans (pairs e) = (ThomRingSpec.sum e e).trans (shuffle s) := by
  apply Equiv.ext
  intro i
  cases i using Fin.addCases <;> simp only [Equiv.trans_apply,ThomRingSpec.sum,
    finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_apply,
    Sum.map_inl,Sum.map_inr,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
    shuffle_left,shuffle_right,pairs_apply]

lemma extra_perm (e : Fin r ≃ Fin s) (w : V (2*r)) :
    extra s ((permutation e).emb w) = extra r w ∘ e.symm := by
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [Function.comp_apply,e.symm_apply_apply]
  change (⟨-((permutation e).emb w (pairIndex (e i) 0)),
    (permutation e).emb w (pairIndex (e i) 1)⟩ : ℂ) = _
  rw [perm_apply,perm_apply]
  rfl

lemma insert_perm (T : Thom) (e : Fin r ≃ Fin s) (x : T.A.level r) (w : V (2*r)) :
    T.R.act (pairs e) (insert T r x (OnePoint.some w)) =
    insert T s (T.R.act e x) (OnePoint.some ((permutation e).emb w)) := by
  change T.R.act _ (T.R.act (shuffle r) (T.R.mul r r x (T.R.η r (OnePoint.some (extra r w))))) =
    T.R.act (shuffle s) (T.R.mul s s (T.R.act e x)
      (T.R.η s (OnePoint.some (extra s ((permutation e).emb w)))))
  rw [← T.R.comp,shuffle_natural,T.R.comp,T.R.natural,T.R.equivariant,extra_perm]

lemma fixed_zero (T : Thom) (t : I) :
    H T 0 t (OnePoint.some 0) = H T 0 1 (OnePoint.some 0) := by
  change value T 0 t _ = value T 0 1 _
  apply BasedMap.ext
  intro w
  change OnePoint (V (2*0)) at w
  cases w using OnePoint.rec with
  | infty => exact (value T 0 t _).point_eq.trans (value T 0 1 _).point_eq.symm
  | coe w =>
    have h : weave (t,(0 : Std ℂ 0),w) = weave (1,(0 : Std ℂ 0),w) := by
      funext i
      exact Fin.elim0 i
    exact congrArg (fun z => T.R.η _ (OnePoint.some z)) h

/-- Record how the action relabels the blocks as well as its effect on points. -/
structure Route (T : Thom) {L : Type} {m n : ℕ}
    (x : T.A.level m) (v : Fin m → L) (y : T.A.level n) (w : Fin n → L) : Prop where
  witness : ∃ e : Fin m ≃ Fin n, T.R.act e x = y ∧ w ∘ e = v

namespace Route
variable {T : Thom} {L : Type} {m n k l : ℕ}
  {x : T.A.level m} {y : T.A.level n} {z : T.A.level k} {d : T.A.level l}
  {a : Fin m → L} {b : Fin n → L} {c : Fin k → L} {f : Fin l → L}

lemma refl (x : T.A.level m) (a : Fin m → L) : Route T x a x a :=
  ⟨Equiv.refl _,T.R.id _ _,rfl⟩

lemma trans (h : Route T x a y b) (g : Route T y b z c) : Route T x a z c := by
  obtain ⟨e,he,ea⟩ := h.witness
  obtain ⟨p,hp,pb⟩ := g.witness
  refine ⟨e.trans p,by rw [T.R.comp,he,hp],?_⟩
  change (c ∘ p) ∘ e = _
  rw [pb,ea]

lemma symm (h : Route T x a y b) : Route T y b x a := by
  obtain ⟨e,rfl,rfl⟩ := h.witness
  exact ⟨e.symm,by rw [← T.R.comp,Equiv.self_trans_symm,T.R.id],by simp [Function.comp_assoc]⟩

lemma mul (h : Route T x a y b) (g : Route T z c d f) :
    Route T (T.R.mul m k x z) (Fin.append a c) (T.R.mul n l y d) (Fin.append b f) := by
  obtain ⟨e,rfl,rfl⟩ := h.witness
  obtain ⟨p,rfl,rfl⟩ := g.witness
  exact ⟨_,T.R.natural e p _ _,ThomRing.app_sum e p b f⟩

lemma assoc (x : T.A.level m) (y : T.A.level n) (z : T.A.level k)
    (a : Fin m → L) (b : Fin n → L) (c : Fin k → L) :
    Route T (T.R.mul _ _ (T.R.mul _ _ x y) z) (Fin.append (Fin.append a b) c)
      (T.R.mul _ _ x (T.R.mul _ _ y z)) (Fin.append a (Fin.append b c)) :=
  ⟨_,T.R.assoc _ _ _ _ _ _,ThomRing.app_assoc _ _ _⟩

lemma swap (x : T.A.level m) (y : T.A.level n) (a : Fin m → L) (b : Fin n → L) :
    Route T (T.R.mul _ _ x y) (Fin.append a b) (T.R.mul _ _ y x) (Fin.append b a) :=
  ⟨_,T.R.symm _ _ _ _,ThomRing.app_flip _ _⟩

lemma interchange (x : T.A.level m) (y : T.A.level n) (z : T.A.level k) (d : T.A.level l)
    (a : Fin m → L) (b : Fin n → L) (c : Fin k → L) (f : Fin l → L) :
    Route T (T.R.mul _ _ (T.R.mul _ _ x y) (T.R.mul _ _ z d))
      (Fin.append (Fin.append a b) (Fin.append c f))
      (T.R.mul _ _ (T.R.mul _ _ x z) (T.R.mul _ _ y d))
      (Fin.append (Fin.append a c) (Fin.append b f)) :=
  (assoc _ _ _ _ _ _).symm.trans
    ((((assoc x y z a b c).trans (((refl x a).mul (swap y z b c)).trans
      (assoc x z y a c b).symm)).mul (refl d f)).trans (assoc _ _ _ _ _ _))

lemma end_eq {x y : T.A.level m} (h : Route T x (id : Fin m → Fin m) y id) : x = y := by
  obtain ⟨e,rfl,he⟩ := h.witness
  have : e = Equiv.refl _ := Equiv.ext (congrFun he)
  rw [this,T.R.id]
end Route


lemma rearrange (T : Thom) (x y : T.A.level r) (z d : T.A.level s) :
    T.R.act (finCongr (Nat.mul_add 2 r s).symm)
      (T.R.mul _ _ (T.R.act (shuffle r) (T.R.mul _ _ x y))
        (T.R.act (shuffle s) (T.R.mul _ _ z d))) =
    T.R.act (shuffle (r+s)) (T.R.mul _ _ (T.R.mul _ _ x z) (T.R.mul _ _ y d)) := by
  let a := fun i : Fin r => pairIndex (i.castAdd s) 0
  let b := fun i : Fin r => pairIndex (i.castAdd s) 1
  let c := fun i : Fin s => pairIndex (i.natAdd r) 0
  let f := fun i : Fin s => pairIndex (i.natAdd r) 1
  obtain ⟨e,h,lab⟩ := (Route.interchange (T := T) x y z d a b c f).witness
  have he : ⇑(shuffle (r+s)) = Fin.append (Fin.append a c) (Fin.append b f) := by
    funext i
    cases i using Fin.addCases with
    | left i =>
      rw [shuffle_left,Fin.append_left]
      cases i using Fin.addCases <;> simp [a,c]
    | right i =>
      rw [shuffle_right,Fin.append_right]
      cases i using Fin.addCases <;> simp [b,f]
  have eq : (ThomRingSpec.sum (shuffle r) (shuffle s)).trans (finCongr (Nat.mul_add 2 r s).symm) =
      e.trans (shuffle (r+s)) := by
    apply Equiv.ext
    intro i
    change _ = (shuffle (r+s) ∘ e) i
    rw [he,lab]
    cases i using Fin.addCases with
    | left i =>
      cases i using Fin.addCases <;>
        simp only [Equiv.trans_apply,ThomRingSpec.sum,finSumFinEquiv_symm_apply_castAdd,Equiv.sumCongr_apply,Sum.map_inl,finSumFinEquiv_apply_left,shuffle_left,shuffle_right,Fin.append_left,Fin.append_right] <;> rfl
    | right i =>
      cases i using Fin.addCases <;>
        simp only [Equiv.trans_apply,ThomRingSpec.sum,finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_apply,Sum.map_inr,finSumFinEquiv_apply_right,shuffle_left,shuffle_right,Fin.append_left,Fin.append_right,c,f] <;>
        apply Fin.ext <;> simp [pairIndex,finProdFinEquiv] <;> omega
  rw [← T.R.natural,← T.R.comp,eq,T.R.comp,h]

lemma extra_pack (v : Std ℂ r) (i : Fin r) :
    extra r (pack r v) i = ⟨-adjust (v i).re,adjust (v i).im⟩ := by
  change (⟨-pack r v (pairIndex i 0),pack r v (pairIndex i 1)⟩ : ℂ) = _
  simp [pack_apply,part]

lemma extra_append (v : Std ℂ r) (w : Std ℂ s) :
    Fin.append (extra r (pack r v)) (extra s (pack s w)) =
      extra (r+s) (pack (r+s) (Fin.append v w)) := by
  funext i
  cases i using Fin.addCases <;> simp [extra_pack]

lemma insert_add (T : Thom) (x : T.A.level r) (y : T.A.level s)
    (a : Std ℂ r) (b : Std ℂ s) :
    T.R.act (finCongr (Nat.mul_add 2 r s).symm)
      (T.R.mul _ _ (insert T r x (OnePoint.some (pack r a)))
        (insert T s y (OnePoint.some (pack s b)))) =
    insert T (r+s) (T.R.mul _ _ x y) (OnePoint.some (pack (r+s) (Fin.append a b))) := by
  refine (rearrange T x (T.R.η r (OnePoint.some (extra r (pack r a)))) y
    (T.R.η s (OnePoint.some (extra s (pack s b))))).trans ?_
  rw [T.R.add,extra_append]
  rfl
end IndexGeometry.TOP05.IntegralBordism.SpherePath

namespace IndexGeometry.TOP05.IntegralBordism.LoopThom
open StructuredBordismSpec OrthogonalSpec ConvolutionSpec ThomLevels SpherePath
open IndexGeometry.TOP05.Convolution Topology TopologicalSpace
open scoped OnePoint
open private mapLaw intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private compactlyGenerated_kification continuous_from_kification_id compactlyGenerated_prod_compact
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {T : Thom} {a b c d : ℕ}

abbrev S (a : ℕ) := OnePoint (V a)
abbrev L (T : Thom) (a : ℕ) := BasedMap (compactify (V a)) (T.A.level a)

lemma S_cg (a : ℕ) : UCompactlyGeneratedSpace.{0} (compactify (V a)) :=
  inferInstanceAs (UCompactlyGeneratedSpace.{0} (S a))

variable {P : Type} [TopologicalSpace P] [UCompactlyGeneratedSpace.{0} P]

lemma evalCont {x : P → loops T a} {w : P → S a}
    (hx : Continuous x) (hw : Continuous w) :
    Continuous (fun p => (show L T a from x p) (w p)) := by
  have := S_cg a
  have h := (mapLaw (X := compactify (V a)) (Y := T.A.level a) x).mp hx
  exact @Continuous.comp P (S a × P) (T.A.level a) _ (compactlyGenerated.{0} _) _
    (fun p => (w p,p)) _ h (intoK (hw.prodMk continuous_id))

lemma curryCont (x : P → L T a)
    (hx : Continuous (fun p : P × S a => x p.1 p.2)) :
    Continuous (Y := loops T a) x := by
  have := S_cg a
  apply (mapLaw x).mpr
  exact @Continuous.comp (S a × P) (S a × P) (T.A.level a) (compactlyGenerated.{0} _)
    instTopologicalSpaceProd _ id _ (hx.comp continuous_swap)
    (@continuous_from_kification_id.{0} (S a × P) _)

lemma compactQuotient {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] {f : X → Y} (h : Continuous f) (hs : Function.Surjective f)
    (B : Type) [TopologicalSpace B] : IsQuotientMap (Prod.map (id : B → B) f) := by
  have hp : IsProperMap f := isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨h,h.isClosedMap,fun _ => (isClosed_singleton.preimage h).isCompact⟩
  have hk := (isProperMap_id (X := B)).prodMap hp
  apply hk.isClosedMap.isQuotientMap hk.continuous
  rintro ⟨b,y⟩
  obtain ⟨x,rfl⟩ := hs y
  exact ⟨(b,x),rfl⟩

def merge (p : S a × S b) : S (a+b) :=
  p.1.elim ∞ fun x => p.2.elim ∞ fun y => OnePoint.some (joinV x y)

lemma mergeCont : Continuous (merge (a := a) (b := b)) := by
  let f : I × V a × V b → V (a+b) := fun p => joinV p.2.1 p.2.2
  let g : I × V (a+b) → V a × V b := fun p => (fstV a b p.2,sndV a b p.2)
  have hf : Continuous f := (split a b).symm.continuous.comp
    ((WithLp.prod_continuous_toLp 2 (V a) (V b)).comp continuous_snd)
  have hg : Continuous g := (WithLp.prod_continuous_ofLp 2 (V a) (V b)).comp
    ((split a b).continuous.comp continuous_snd)
  have hc := continuous_smashFamily f g hf hg (by intro t x y; simp [f,g])
  exact hc.comp (f := fun p => ((0 : I),p)) (continuous_const.prodMk continuous_id)

lemma mergeSurj : Function.Surjective (merge (a := a) (b := b)) := by
  intro w
  cases w using OnePoint.rec with
  | infty => exact ⟨(∞,∞),rfl⟩
  | coe w =>
    obtain ⟨x,y,rfl⟩ := decomp w
    exact ⟨(OnePoint.some x,OnePoint.some y),rfl⟩

def productAt (x : L T a) (y : L T b) (w : S (a+b)) : T.A.level (a+b) :=
  w.elim (T.A.level (a+b)).point fun v =>
    T.R.mul a b (x (OnePoint.some (fstV a b v))) (y (OnePoint.some (sndV a b v)))

lemma productAt_merge (x : L T a) (y : L T b) (u : S a) (v : S b) :
    productAt x y (merge (u,v)) = T.R.mul a b (x u) (y v) := by
  cases u using OnePoint.rec with
  | infty =>
    exact ((congrArg (fun z => T.R.mul a b z (y v)) x.point_eq).trans
      ((thomBased T).left _ _ _)).symm
  | coe u =>
    cases v using OnePoint.rec with
    | infty =>
      exact ((congrArg (T.R.mul a b (x (OnePoint.some u))) y.point_eq).trans
        ((thomBased T).right _ _ _)).symm
    | coe v => simp [productAt,merge]

lemma productCont (x : L T a) (y : L T b) : Continuous (productAt x y) := by
  apply ((mergeCont (a := a) (b := b)).isClosedMap.isQuotientMap mergeCont mergeSurj).continuous_iff.mpr
  change Continuous (fun p : S a × S b => productAt x y (merge (p.1,p.2)))
  simp only [productAt_merge]
  exact pairCont (thomBased T) (x.hom.continuous.comp continuous_fst)
    (y.hom.continuous.comp continuous_snd)

def mul (x : loops T a) (y : loops T b) : L T (a+b) :=
  ⟨⟨productAt x y,productCont x y⟩,rfl⟩

lemma mul_join (x : loops T a) (y : loops T b) (u : V a) (v : V b) :
    mul x y (OnePoint.some (joinV u v)) =
      T.R.mul a b ((show L T a from x) (OnePoint.some u)) ((show L T b from y) (OnePoint.some v)) :=
  productAt_merge x y (OnePoint.some u) (OnePoint.some v)

lemma mulCont {x : P → loops T a} {y : P → loops T b} (hx : Continuous x) (hy : Continuous y) :
    Continuous (Y := loops T (a+b)) (fun p => mul (x p) (y p)) := by
  apply curryCont
  apply (compactQuotient (mergeCont (a := a) (b := b)) mergeSurj P).continuous_iff.mpr
  have : UCompactlyGeneratedSpace.{0} (P × S a × S b) := compactlyGenerated_prod_compact _
  change Continuous (fun p : P × S a × S b =>
    productAt (T := T) (x p.1) (y p.1) (merge (p.2.1,p.2.2)))
  simp only [productAt_merge]
  exact pairCont (thomBased T) (evalCont (hx.comp continuous_fst) continuous_snd.fst)
    (evalCont (hy.comp continuous_fst) continuous_snd.snd)

lemma mul_cont (T : Thom) (a b : ℕ) : Continuous (X := Spaces.product (loops T a) (loops T b))
    (Y := loops T (a+b)) (fun p => mul p.1 p.2) := by
  let Q := Spaces.product (loops T a) (loops T b)
  have : UCompactlyGeneratedSpace.{0} Q :=
    @compactlyGenerated_kification.{0} (loops T a × loops T b) instTopologicalSpaceProd
  have h : Continuous (X := Q) (fun p => ((p.1,p.2) : loops T a × loops T b)) :=
    @continuous_from_kification_id.{0} (loops T a × loops T b) instTopologicalSpaceProd
  exact mulCont h.fst h.snd


def get (x : loops T a) (v : V a) := (show L T a from x) (OnePoint.some v)

lemma ext {x y : loops T a} (h : ∀ v, get x v = get y v) : x = y := by
  apply BasedMap.ext
  intro w
  change S a at w
  cases w using OnePoint.rec with
  | infty => exact (show L T a from x).point_eq.trans (show L T a from y).point_eq.symm
  | coe v => exact h v

lemma get_mul (x : loops T a) (y : loops T b) (u : V a) (v : V b) :
    get (a := a+b) (T := T) (mul x y) (joinV u v) = T.R.mul a b (get x u) (get y v) :=
  mul_join x y u v

lemma join_coords (x : V a) (y : V b) :
    (joinV x y).ofLp = Fin.append x.ofLp y.ofLp := by
  funext i
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact Paired.joinLeft _ _ _
  | right i => rw [Fin.append_right]; exact Paired.joinRight _ _ _

def tip (T : Thom) : L T 0 :=
  value T 0 1 (OnePoint.some 0)

lemma get_tip (v : V 0) :
    get (T := T) (a := 0) (tip T) v = T.R.η 0 (OnePoint.some 0) := by
  refine (H_finish T (0 : Fin 0 → ℂ) v).trans ?_
  exact congrArg (fun z : Fin 0 → ℂ => T.R.η 0 (OnePoint.some z)) (Subsingleton.elim _ _)

def reindex (e : Fin a ≃ Fin b) (v : V a) : V b := WithLp.toLp 2 (v.ofLp ∘ e.symm)

lemma reindex_eq {e : Fin a ≃ Fin b} {v : V a} {w : V b}
    (h : w.ofLp ∘ e = v.ofLp) : reindex e v = w := by
  ext i
  change v (e.symm i) = w i
  rw [← h,Function.comp_apply,e.apply_symm_apply]

lemma reindex_surj (e : Fin a ≃ Fin b) : Function.Surjective (reindex e) := by
  intro w
  exact ⟨WithLp.toLp 2 (w.ofLp ∘ e),reindex_eq rfl⟩

def Relabels (j : J a b) (e : Fin a ≃ Fin b) := ∀ v, sends j v (reindex e v)

/-- Data still needed from the action on arbitrary real isometric embeddings. -/
structure Action (T : Thom) where
  act : ∀ {a b}, J a b → loops T a → loops T b
  valid : IsSpectrum ⟨loops T,act⟩
  natural : ∀ {a b c d} (i : J a c) (j : J b d) (x : loops T a) (y : loops T b),
    mul (act i x) (act j y) = act (directSum i j) (mul x y)
  perm : ∀ {a b} (j : J a b) (e : Fin a ≃ Fin b), Relabels j e →
    ∀ x v, get (act j x) (reindex e v) = T.R.act e (get x v)
  origin : ∀ n (v w : V n),
    get (act (OnePoint.some (Paired.origin n v)) (tip T)) w =
      T.R.η n (OnePoint.some (fun k => (⟨v k,w k⟩ : ℂ)))

variable (F : Action T)

def spectrum : Sp.{0} := ⟨⟨loops T,F.act⟩,F.valid⟩

def pairing : Pairing (spectrum F) (spectrum F) (spectrum F) where
  pair _ _ := mul
  cont := mul_cont T
  left := by
    intro a b y
    apply ext (T := T) (a := a+b)
    intro v
    obtain ⟨u,w,rfl⟩ := decomp v
    exact (get_mul (loops T a).point y u w).trans (T.R.left _ _ _)
  right := by
    intro a b x
    apply ext (T := T) (a := a+b)
    intro v
    obtain ⟨u,w,rfl⟩ := decomp v
    exact (get_mul x (loops T b).point u w).trans (T.R.right _ _ _)
  nat := F.natural

lemma byPerm (j : J a b) (e : Fin a ≃ Fin b) (x : loops T a) (y : loops T b)
    (h : ∀ v, ∃ w : V b, sends j v w ∧ w.ofLp ∘ e = v.ofLp ∧
      get y w = T.R.act e (get x v)) : y = F.act j x := by
  have hj : Relabels j e := by
    intro v
    obtain ⟨w,hw,he,_⟩ := h v
    rwa [reindex_eq he]
  apply ext
  intro w
  obtain ⟨v,rfl⟩ := reindex_surj e w
  rw [F.perm j e hj]
  obtain ⟨u,_,he,hu⟩ := h v
  rwa [reindex_eq he]

lemma swap (x : loops T a) (y : loops T b) (j : J (a+b) (b+a))
    (hj : ∀ (u : V a) (v : V b), realizes j (joinV u v) (joinV v u)) :
    (show loops T (b+a) from mul y x) = F.act j (mul x y) := by
  apply byPerm F j finAddFlip
  intro w
  obtain ⟨u,v,rfl⟩ := decomp w
  refine ⟨_,ofReal (hj u v),?_,?_⟩
  · rw [join_coords,join_coords,ThomRing.app_flip]
  · rw [get_mul,get_mul,T.R.symm]

lemma inverse_act (e : Fin a ≃ Fin b) {x : T.A.level a} {y : T.A.level b}
    (h : T.R.act e x = y) : x = T.R.act e.symm y := by
  rw [← h,← T.R.comp,Equiv.self_trans_symm,T.R.id]

lemma reverse_labels (e : Fin a ≃ Fin b) {x : V a} {y : V b}
    (h : y.ofLp ∘ e = x.ofLp) : x.ofLp ∘ e.symm = y.ofLp := by
  rw [← h]
  simp [Function.comp_assoc]

lemma left (x : loops T a) (j : J a (0+a))
    (hj : ∀ v, realizes j v (joinV (0 : V 0) v)) :
    (show loops T (0+a) from mul (a := 0) (tip T) x) = F.act j x := by
  apply byPerm F j (finCongr (Nat.zero_add a)).symm
  intro v
  refine ⟨_,ofReal (hj v),?_,?_⟩
  · apply reverse_labels
    rw [join_coords]
    exact ThomRing.app_zero v.ofLp
  · rw [get_mul,get_tip]
    exact inverse_act (T := T) _ (T.R.one a _)

lemma right (x : loops T a) (j : J a (a+0))
    (hj : ∀ v, realizes j v (joinV v (0 : V 0))) :
    (show loops T (a+0) from mul (b := 0) x (tip T)) = F.act j x := by
  have eq : j = compose (sw 0 a) (sw a 0) := by
    apply jext
    intro v
    exact ⟨_,ofReal (hj v),(ofReal (unitReal v).1).comp (sSw _ _)⟩
  rw [eq]
  refine (swap F (a := 0) (tip T) x (sw 0 a) swReal).trans ?_
  refine (congrArg (F.act (sw 0 a)) (left F x (sw a 0) (fun v => (unitReal v).1))).trans ?_
  exact (F.valid.composition _ _ x).symm

lemma assoc (x : loops T a) (y : loops T b) (z : loops T c)
    (j : J (a+(b+c)) (a+b+c))
    (hj : ∀ (u : V a) (v : V b) (w : V c),
      realizes j (joinV u (joinV v w)) (joinV (joinV u v) w)) :
    (show loops T (a+b+c) from mul (a := a+b) (mul x y) z) =
      F.act j (mul (b := b+c) x (mul y z)) := by
  apply byPerm F j (finCongr (Nat.add_assoc a b c)).symm
  intro l
  obtain ⟨u,l,rfl⟩ := decomp l
  obtain ⟨v,w,rfl⟩ := decomp l
  refine ⟨_,ofReal (hj u v w),?_,?_⟩
  · apply reverse_labels
    simp only [join_coords]
    exact ThomRing.app_assoc _ _ _
  · rw [get_mul,get_mul,get_mul,get_mul]
    exact inverse_act (T := T) _ (T.R.assoc _ _ _ _ _ _)

section
open MonoidalCategory
variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
  {d₀ : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
  {s₀ : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}

theorem laws (h : Coherent d₀ s₀) :
    BlockLaws s₀ (spectrum F) (unitMap h (spectrum F) (tip T)) (pairing F) where
  left a j hj x := by
    rw [unitMap_apply]
    exact left F x j hj
  right a j hj x := by
    rw [unitMap_apply]
    exact right F x j hj
  assoc _ _ _ j hj x y z := assoc F x y z j hj
  swap _ _ j hj x y := (swap F y x j hj).symm
end

lemma sends_unique {i : J a b} {u : V a} {v w : V b} (h : sends i u v) (k : sends i u w) : v = w := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,e,rfl⟩ := k
  cases e
  rfl

open Paired
variable {r s : ℕ}

lemma relabels_change (p : a = b) : Relabels (changeDim p) (finCongr p) := by
  subst b
  intro v
  exact sUnit v

lemma combine_eq (x : loops T (2*r)) (y : loops T (2*s)) (z : loops T (2*(r+s)))
    (h : ∀ u v, T.R.act (finCongr (Nat.mul_add 2 r s).symm)
      (T.R.mul _ _ (get x (pack r u)) (get y (pack s v))) =
      get z (pack (r+s) (Fin.append u v))) :
    combine (pairing F) r s x y = z := by
  let e := finCongr (Nat.mul_add 2 r s).symm
  have hr : Relabels (regroup r s) e := relabels_change _
  apply ext (T := T) (a := 2*(r+s))
  intro w
  obtain ⟨w,rfl⟩ := reindex_surj e w
  obtain ⟨u,v,rfl⟩ := decomp w
  obtain ⟨u,rfl⟩ := (pack r).surjective u
  obtain ⟨v,rfl⟩ := (pack s).surjective v
  change get (F.act (regroup r s) (mul x y)) _ = _
  rw [F.perm _ e hr,get_mul,sends_unique (hr _) (grouped u v)]
  exact h u v

lemma action_eq (e : Fin r ≃ Fin s) (x : loops T (2*r)) (y : loops T (2*s))
    (h : ∀ w, T.R.act (pairs e) (get x w) = get y ((permutation e).emb w)) :
    Paired.action (spectrum F) e x = y := by
  symm
  apply byPerm F _ (pairs e) x y
  intro w
  refine ⟨_,⟨permutation e,rfl,zero_add _⟩,?_,(h w).symm⟩
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := (indices r).surjective k
  change (permutation e).emb w (pairs e (pairIndex i j)) = w (pairIndex i j)
  rw [pairs_apply,perm_apply]

open MonoidalCategory
variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
  {d₀ : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
  {s₀ : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
  (h : Coherent d₀ s₀)

abbrev C := Paired.middle (pairing F) (laws F h)

lemma endSphere (r : ℕ) (v : compactify (JointTopology.Bundles.Frames.Std ℂ r)) :
    H T r 1 v = (C F h).η r v := by
  change OnePoint (JointTopology.Bundles.Frames.Std ℂ r) at v
  cases v using OnePoint.rec with
  | infty => exact (H T r 1).point_eq.trans ((C F h).η r).point_eq.symm
  | coe v =>
    change H T r 1 (OnePoint.some v) = F.act (atVector v)
      ((unitMap h (spectrum F) (tip T)).level 0 (s₀ 0 ⟨unit 0⟩))
    rw [unitMap_apply]
    apply ext (T := T) (a := 2*r)
    intro w
    exact (H_finish T v w).trans (F.origin _ (pack r v) w).symm

def data : MappingPath.Data T (C F h) where
  j := SpherePath.j T
  prod r s x y := (combine_eq F (r := r) (s := s) _ _ _ (insert_add T x y)).symm
  perm {r s} e x := (action_eq F e _ _ (insert_perm T e x)).symm
  H := SpherePath.H T
  cont := valueCont T
  start := H_start T
  finish := endSphere F h
  unit t := (fixed_zero T t).trans (endSphere F h 0 _)
  eqv e t v := action_eq F e _ _ (H_perm T t e v)
  add r s t v w := combine_eq F (r := r) (s := s) _ _ _ (fun a b => H_add T t v a w b)

theorem ofAction (hc : MappingPath.Compares (data F h)) :
    ∃ (_ : MonObj (spectrum F)) (_ : IsCommMonObj (spectrum F)) (B : Middle)
      (f : B.E ⟶ T.E) (g : B.E ⟶ restrict (spectrum F)),
      first B T f ∧ second d₀ s₀ (spectrum F) B g ∧ stableEquivalences g :=
  Paired.ofGeometry (pairing F) (laws F h) h T (data F h) hc
end IndexGeometry.TOP05.IntegralBordism.LoopThom

namespace IndexGeometry.TOP05.IntegralBordism.LoopThom
open StructuredBordismSpec OrthogonalSpec ConvolutionSpec ThomLevels SpherePath
open IndexGeometry.TOP05.Convolution Topology TopologicalSpace
open scoped OnePoint RealInnerProductSpace
open private ev from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched
open private compactlyGenerated_prod_compact from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {T : Thom} {a b c d : ℕ}


lemma closedPerp : IsClosed (perpendicular a b) := by
  unfold perpendicular
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  exact isClosed_eq (continuous_snd.inner
    (ev.comp (continuous_fst.prodMk (continuous_const (y := x))))) continuous_const

instance : LocallyCompactSpace (Doubled a b) := closedPerp.locallyCompactSpace

def project (p : Total a b) (w : V b) : V a :=
  ContinuousLinearMap.adjoint p.emb.toContinuousLinearMap w

lemma project_inner (p : Total a b) (w : V b) (v : V a) :
    ⟪project p w,v⟫ = ⟪w,p.emb v⟫ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

lemma projectCont : Continuous (fun p : Total a b × V b => project p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin a => ℝ)).comp (f := fun p : Total a b × V b => (project p.1 p.2).ofLp)
  apply continuous_pi
  intro i
  have h : Continuous (fun p : Total a b × V b => ⟪p.2,p.1.emb (EuclideanSpace.single i (1 : ℝ))⟫) := (continuous_snd (X := Total a b) (Y := V b)).inner
    (ev.comp (continuous_fst.prodMk (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))))
  simp only [← project_inner, EuclideanSpace.inner_single_right, one_mul,
    starRingEnd_apply, star_trivial] at h
  exact h

def expand (p : Total a b) (w : V b) : Doubled a b :=
  ⟨(p,w - p.emb (project p w)),fun x => by
    change ⟪w - p.emb (project p w),p.emb x⟫ = 0
    rw [inner_sub_left,p.emb.inner_map_map,project_inner,sub_self]⟩


lemma project_restore (D : Doubled a b) (v : V a) :
    project D.val.1 (restore D v) = v := by
  apply ext_inner_right ℝ
  intro x
  rw [project_inner,restore,inner_add_left,D.property,D.val.1.emb.inner_map_map,zero_add]

lemma expand_restore (D : Doubled a b) (v : V a) :
    expand D.val.1 (restore D v) = D := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change restore D v - D.val.1.emb (project D.val.1 (restore D v)) = D.val.2
  rw [project_restore,restore,add_sub_cancel_right]

lemma restore_expand (p : Total a b) (w : V b) : restore (expand p w) (project p w) = w :=
  sub_add_cancel _ _

def decompose (a b : ℕ) : Total a b × V b ≃ₜ Doubled a b × V a where
  toFun p := (expand p.1 p.2,project p.1 p.2)
  invFun p := (p.1.val.1,restore p.1 p.2)
  left_inv p := Prod.ext rfl (restore_expand _ _)
  right_inv p := Prod.ext (expand_restore _ _) (project_restore _ _)
  continuous_toFun := (Continuous.subtype_mk
    (continuous_fst.prodMk (continuous_snd.sub
      (ev.comp (continuous_fst.prodMk projectCont)))) _).prodMk projectCont
  continuous_invFun := by
    have h := continuous_subtype_val.comp (continuous_fst (X := Doubled a b) (Y := V a))
    exact h.fst.prodMk (h.snd.add (ev.comp (h.fst.prodMk continuous_snd)))

lemma restore_comp (E : Doubled b c) (D : Doubled a b) (v : V a) :
    restore (compD E D) v = restore E (restore D v) := by
  change E.val.2 + E.val.1.emb D.val.2 + E.val.1.emb (D.val.1.emb v) =
    E.val.2 + E.val.1.emb (D.val.2 + D.val.1.emb v)
  rw [map_add,add_assoc]

lemma restore_sum (D : Doubled a b) (E : Doubled c d) (v : V a) (w : V c) :
    restore (sumD D E) (joinV v w) = joinV (restore D v) (restore E w) := by
  change joinV D.val.2 E.val.2 + (sumTotal D.val.1 E.val.1).emb (joinV v w) = _
  rw [sum_emb]
  unfold joinV
  rw [← map_add]
  rfl

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]

def collapse (p : OnePoint X × OnePoint Y) : OnePoint (X × Y) :=
  p.1.elim ∞ fun x => p.2.elim ∞ fun y => OnePoint.some (x,y)

lemma collapseCont : Continuous (collapse (X := X) (Y := Y)) := by
  have h := continuous_smashFamily (fun p : I × X × Y => p.2)
    (fun p : I × X × Y => p.2) continuous_snd continuous_snd (fun _ _ _ => rfl)
  exact h.comp (f := fun p => ((0 : I),p)) (continuous_const.prodMk continuous_id)

lemma collapseSurj : Function.Surjective (collapse (X := X) (Y := Y)) := by
  intro z
  cases z using OnePoint.rec with
  | infty => exact ⟨(∞,∞),rfl⟩
  | coe z => exact ⟨(OnePoint.some z.1,OnePoint.some z.2),rfl⟩
end

namespace Extension
variable (R : Extension T)

def applyAt (x : loops T a) (z : OnePoint (Doubled a b × V a)) : T.A.level b :=
  z.elim (T.A.level b).point fun p => R.lift (OnePoint.some p.1) (get x p.2)

lemma applyAt_collapse (x : loops T a) (i : OnePoint (Doubled a b)) (w : S a) :
    R.applyAt x (collapse (i,w)) = R.lift i ((show L T a from x) w) := by
  cases i using OnePoint.rec with
  | infty => exact (R.infinity _ _ _).symm
  | coe i =>
    cases w using OnePoint.rec with
    | infty => exact ((congrArg (R.lift (OnePoint.some i)) (show L T a from x).point_eq).trans
        (R.based _)).symm
    | coe w => rfl

lemma applyAtCont (a b : ℕ) :
    Continuous (fun p : loops T a × OnePoint (Doubled a b × V a) => R.applyAt p.1 p.2) := by
  apply (compactQuotient (collapseCont (X := Doubled a b) (Y := V a))
    collapseSurj (loops T a)).continuous_iff.mpr
  have : UCompactlyGeneratedSpace.{0} (loops T a) := (loopsCG T a).1
  have : UCompactlyGeneratedSpace.{0} (loops T a × OnePoint (Doubled a b) × S a) :=
    compactlyGenerated_prod_compact _
  change Continuous (fun p : loops T a × OnePoint (Doubled a b) × S a =>
    R.applyAt p.1 (collapse (p.2.1,p.2.2)))
  simp only [applyAt_collapse]
  exact (R.cont a b).comp (continuous_snd.fst.prodMk (evalCont continuous_fst continuous_snd.snd))

def raw (i : J a b) (x : loops T a) (w : S b) :=
  R.applyAt x ((decompose a b).onePointCongr (collapse (i,w)))

lemma rawCont (a b : ℕ) :
    Continuous (fun p : (J a b × loops T a) × S b => R.raw p.1.1 p.1.2 p.2) :=
  (R.applyAtCont a b).comp (continuous_fst.snd.prodMk
    ((decompose a b).onePointCongr.continuous.comp
      (collapseCont.comp (continuous_fst.fst.prodMk continuous_snd))))

def act (i : J a b) (x : loops T a) : L T b :=
  ⟨⟨R.raw i x,(R.rawCont a b).comp (f := fun w => ((i,x),w))
    (continuous_const.prodMk continuous_id)⟩,by cases i using OnePoint.rec <;> rfl⟩

lemma actCont (a b : ℕ) :
    Continuous (Y := loops T b) (fun p : J a b × loops T a => R.act p.1 p.2) := by
  have : UCompactlyGeneratedSpace.{0} (loops T a) := (loopsCG T a).1
  have : UCompactlyGeneratedSpace.{0} (J a b × loops T a) := prodCG _
  exact curryCont _ (R.rawCont a b)

lemma evaluate (D : Doubled a b) (x : loops T a) (v : V a) :
    get (T := T) (a := b) (R.act (OnePoint.some D.val.1) x) (restore D v) =
    R.lift (OnePoint.some D) (get x v) := by
  change R.lift (OnePoint.some (expand D.val.1 (restore D v)))
    (get x (project D.val.1 (restore D v))) = _
  rw [expand_restore,project_restore]


def run (i : J a b) (x : loops T a) : loops T b := R.act i x

lemma at_restore (D : Doubled a b) (x : loops T a) (v : V a) :
    get (R.run (OnePoint.some D.val.1) x) (restore D v) =
    R.lift (OnePoint.some D) (get x v) := R.evaluate D x v

lemma at_finite (p : Total a b) (x : loops T a) (w : V b) :
    get (R.run (OnePoint.some p) x) w =
    R.lift (OnePoint.some (expand p w)) (get x (project p w)) := rfl

lemma at_infty (x : loops T a) (w : V b) :
    get (R.run (∞ : J a b) x) w = T.A.pt b := rfl

lemma base (i : J a b) : R.run i (loops T a).point = (loops T b).point := by
  apply ext
  intro w
  cases i using OnePoint.rec with
  | infty => rfl
  | coe p => exact R.based (OnePoint.some (expand p w))

lemma inf (x : loops T a) : R.run (∞ : J a b) x = (loops T b).point :=
  ext (fun _ => rfl)

lemma permute (i : J a b) (e : Fin a ≃ Fin b) (hi : Relabels i e) (x : loops T a) (v : V a) :
    get (R.run i x) (reindex e v) = T.R.act e (get x v) := by
  obtain ⟨p,rfl,_⟩ := hi 0
  have hp : p.vec = 0 := by
    have h := sends_unique (sSome p 0) (hi 0)
    rw [map_zero,add_zero] at h
    exact h.trans (by ext; rfl)
  have hv : restore (noImag p) v = reindex e v := by
    have h := sends_unique (sSome p v) (hi v)
    rw [hp] at h
    exact h
  rw [← hv]
  exact (R.at_restore (noImag p) x v).trans (R.perm p e hi _)

lemma identity (x : loops T a) : R.run (unit a) x = x := by
  apply ext
  intro v
  exact (R.permute (unit a) (Equiv.refl _) sUnit x v).trans (T.R.id _ _)

lemma composition (j : J b c) (i : J a b) (x : loops T a) :
    R.run (compose j i) x = R.run j (R.run i x) := by
  cases j using OnePoint.rec with
  | infty => rw [infty_compose,inf,inf]
  | coe q =>
    cases i using OnePoint.rec with
    | infty => rw [compose_infty,inf,inf,R.base]
    | coe p =>
      apply ext
      intro w
      let E := expand q w
      let D := expand p (project q w)
      let v := project p (project q w)
      have hw : restore (compD E D) v = w := by
        rw [restore_comp]
        unfold E D v
        rw [restore_expand,restore_expand]
      refine (congrArg (get (R.run _ x)) hw.symm).trans ?_
      exact (R.at_restore (compD E D) x v).trans (R.comp E D _)

lemma get_zero (v : V a) : get (loops T a).point v = T.A.pt a := rfl

lemma mul_zero_left (y : loops T b) :
    (show loops T (a+b) from mul (loops T a).point y) = (loops T (a+b)).point := by
  apply ext
  intro w
  obtain ⟨u,v,rfl⟩ := decomp w
  exact (get_mul _ _ _ _).trans (T.R.left _ _ _)

lemma mul_zero_right (x : loops T a) :
    (show loops T (a+b) from mul x (loops T b).point) = (loops T (a+b)).point := by
  apply ext
  intro w
  obtain ⟨u,v,rfl⟩ := decomp w
  exact (get_mul _ _ _ _).trans (T.R.right _ _ _)

lemma natural (i : J a c) (j : J b d) (x : loops T a) (y : loops T b) :
    (show loops T (c+d) from mul (R.run i x) (R.run j y)) =
      R.run (directSum i j) (mul x y) := by
  cases i using OnePoint.rec with
  | infty =>
    rw [R.inf,dsBase _ _ (.inl rfl),R.inf]
    exact mul_zero_left _
  | coe p =>
    cases j using OnePoint.rec with
    | infty =>
      rw [R.inf,dsBase _ _ (.inr rfl),R.inf]
      exact mul_zero_right _
    | coe q =>
      apply ext
      intro w
      obtain ⟨u,v,rfl⟩ := decomp w
      let D := expand p u
      let E := expand q v
      have hw : restore (sumD D E) (joinV (project p u) (project q v)) = joinV u v := by
        rw [restore_sum]
        unfold D E
        rw [restore_expand,restore_expand]
      rw [get_mul,at_finite,at_finite]
      symm
      refine (congrArg (get (R.run _ _)) hw.symm).trans ?_
      refine (R.at_restore (sumD D E) (mul x y) _).trans ?_
      rw [get_mul,R.sum]

def action : Action T where
  act := R.run
  valid := {
    convenient := loopsCG T
    continuous := R.actCont
    infinity := fun _ _ => R.inf
    based := R.base
    identity := fun _ => R.identity
    composition := R.composition }
  natural := R.natural
  perm := R.permute
  origin n v w := by
    have hw : restore (complexOrigin v w) 0 = w := by
      change w + (Paired.origin n v).emb 0 = w
      rw [map_zero,add_zero]
    refine (congrArg (get (R.run _ (tip T))) hw.symm).trans ?_
    refine (R.at_restore (complexOrigin v w) (tip T) 0).trans ?_
    rw [get_tip,R.origin]
end Extension
end IndexGeometry.TOP05.IntegralBordism.LoopThom

open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.IntegralBordism.MappingPath
open StructuredBordismSpec IndexGeometry.TOP05.Sequential
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {T : Thom} {C : Middle} (D : Data T C)
variable {E F : StructuredBordismSpec.Seq} {i : ℤ} {n r : ℕ}

abbrev groups (E : StructuredBordismSpec.Seq) (i : ℤ) := stablePiDiagram E.obj i
abbrev rep (E : StructuredBordismSpec.Seq) (i : ℤ) (n : ℕ) (x : Loop E i n) :
    (groups E i).obj n := Quotient.mk' x

lemma hasLoop (x : (groups E i).obj n) : ∃ a : Loop E i n, rep E i n a = x :=
  Quotient.exists_rep (show HomotopyGroup.Pi (degree i n)
    (E.obj.stage (tailStart i + n)) (E.obj.stage (tailStart i + n)).point from x)

def imageLoop (e : tailStart i + n = 2*r) (x : Loop T.E i n) : Loop C.E i n :=
  stageMap e (identityMiddle T) C (D.j r) x

def liftLoop (e : tailStart i + n = 2*r) (x : Loop T.E i n) : Loop (model D).E i n :=
  stageMap e (identityMiddle T) (model D) (lift (D.j r) (T.A.cg r)) x

lemma liftSurj (e : tailStart i + n = 2*r) (z : (groups (model D).E i).obj n) :
    ∃ a : Loop T.E i n, rep (model D).E i n (liftLoop D e a) = z := by
  obtain ⟨f,hf,ef⟩ := firstLeg D
  have hinj (m : ℕ) (he : m = 2*r) :
      Function.Injective (piMap (f.hom.level m) (excessDegree i + n)) := by
    subst m
    have hc : IsCGWH (C.X r) := by rw [← (C.stages r).1]; exact C.E.property _
    exact (bijectiveAcross ((model D).stages r).1 (T.stages r).1 (f.hom.level _)
      (projection (D.j r)) (congrFun (congrFun ef r)) _ (projectionPi _ (T.A.cg r) hc _)).1
  obtain ⟨x,rfl⟩ := hasLoop z
  refine ⟨push f x,?_⟩
  have h : push f (liftLoop D e (push f x)) = push f x := by
    refine (pushLift D e (identityMiddle T) f (BasedMap.id _) (by rw [ef]; intro; rfl) _).trans ?_
    apply GenLoop.ext
    intro w
    apply transport_inj ((congrArg T.E.obj.stage e).trans (T.stages r).1)
    exact stageEval e (identityMiddle T) (identityMiddle T) (BasedMap.id _) (push f x) w
  exact hinj _ e (congrArg (rep T.E i n) h)

def Detects : Prop := ∀ (i : ℤ) n r (e : tailStart i + n = 2*r) (x y : Loop T.E i n),
    rep C.E i n (imageLoop D e x) = rep C.E i n (imageLoop D e y) →
    @cls T.E i n x = @cls T.E i n y

def Covers : Prop := ∀ (i : ℤ) n r (_ : tailStart i + n = 2*r) (y : Loop C.E i n),
    ∃ (m s : ℕ) (e : tailStart i + m = 2*s) (x : Loop T.E i m),
      @cls C.E i m (imageLoop D e x) = @cls C.E i n y

lemma commonEven (g : E ⟶ F) (x y : G E i)
    (h : (stableGroupFunctor i).map g x = (stableGroupFunctor i).map g y) :
    ∃ n r, tailStart i + n = 2*r ∧ ∃ a b : (groups E i).obj n,
      colimit.ι (groups E i) n a = x ∧ colimit.ι (groups E i) n b = y ∧
      (stablePiNatTrans g.hom i).app n a = (stablePiNatTrans g.hom i).app n b := by
  let A := groups E i
  let B := groups F i
  let t := stablePiNatTrans g.hom i
  obtain ⟨p,u,rfl⟩ := Concrete.colimit_exists_rep A x
  obtain ⟨q,v,rfl⟩ := Concrete.colimit_exists_rep A y
  have he : colimit.ι B p (t.app p u) = colimit.ι B q (t.app q v) :=
    (ConcreteCategory.congr_hom (ι_colimMap t p) u).symm.trans
      (h.trans (ConcreteCategory.congr_hom (ι_colimMap t q) v))
  obtain ⟨k,f,l,hl⟩ := Concrete.colimit_exists_of_rep_eq B _ _ he
  let m := tailStart i + k
  let w : k ⟶ k+m := homOfLE (Nat.le_add_right k m)
  refine ⟨k+m,m,by unfold m; omega,A.map (f ≫ w) u,A.map (l ≫ w) v,
    ConcreteCategory.congr_hom (colimit.w A _) u,ConcreteCategory.congr_hom (colimit.w A _) v,?_⟩
  refine (ConcreteCategory.congr_hom (t.naturality (f ≫ w)) u).trans
    (Eq.trans ?_ (ConcreteCategory.congr_hom (t.naturality (l ≫ w)) v).symm)
  rw [B.map_comp,B.map_comp]
  exact congrArg (fun z => B.map w z) hl

theorem comparesOfStages (hd : Detects D) (hs : Covers D) : Compares D := by
  obtain ⟨f,hf,ef⟩ := firstLeg D
  obtain ⟨g,eg⟩ := endpointLeg D
  intro i
  let p : G (model D).E i ≃ G T.E i := Equiv.ofBijective _
    ((ConcreteCategory.isIso_iff_bijective ((stableGroupFunctor i).map f)).mp (hf.1 i))
  let q : G T.E i → G C.E i := fun x => (stableGroupFunctor i).map g (p.symm x)
  have hp {n r} (e : tailStart i + n = 2*r) (x : Loop T.E i n) :
      p (@cls (model D).E i n (liftLoop D e x)) = @cls T.E i n x := by
    refine (pushClass f (i := i) (n := n) _).trans (congrArg (@cls T.E i n) ?_)
    refine (pushLift D e (identityMiddle T) f (BasedMap.id _) (by rw [ef]; intro; rfl) x).trans ?_
    apply GenLoop.ext
    intro w
    apply transport_inj ((congrArg T.E.obj.stage e).trans (T.stages r).1)
    exact stageEval e (identityMiddle T) (identityMiddle T) (BasedMap.id _) x w
  have hg {n r} (e : tailStart i + n = 2*r) (x : Loop T.E i n) :
      push g (liftLoop D e x) = imageLoop D e x :=
    pushLift D e C g (D.j r) (by rw [eg]; intro; rfl) x
  have hq (n r) (e : tailStart i + n = 2*r) (x : Loop T.E i n) :
      q (@cls T.E i n x) = @cls C.E i n (imageLoop D e x) := by
    unfold q
    rw [← hp e x,p.symm_apply_apply,pushClass,hg]
  refine ⟨Equiv.ofBijective q ⟨?_,?_⟩,hq⟩
  · intro x y h
    obtain ⟨n,r,e,a,b,ha,hb,he⟩ := commonEven g (p.symm x) (p.symm y) h
    obtain ⟨u,rfl⟩ := liftSurj D e a
    obtain ⟨v,rfl⟩ := liftSurj D e b
    change rep C.E i n (push g (liftLoop D e u)) = rep C.E i n (push g (liftLoop D e v)) at he
    rw [hg,hg] at he
    have hx := (congrArg p ha).trans (p.apply_symm_apply x)
    have hy := (congrArg p hb).trans (p.apply_symm_apply y)
    exact hx.symm.trans ((hp e u).trans ((hd i n r e u v he).trans ((hp e v).symm.trans hy)))
  · intro y
    obtain ⟨n,r,e,a,rfl⟩ := evenRepresentatives i y
    obtain ⟨m,s,k,b,hb⟩ := hs i n r e a
    exact ⟨_,(hq m s k b).trans hb⟩

end IndexGeometry.TOP05.IntegralBordism.MappingPath
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.IntegralBordism.MappingPath
open StructuredBordismSpec IndexGeometry.TOP05.Sequential ThomLevels JointTopology.Bundles.Frames
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {E : StructuredBordismSpec.Seq} {i : ℤ} {n r : ℕ}

def advance (x : Loop E i n) : Loop E i (n+1) :=
  mapLoop (E.obj.structureMap (tailStart i+n)) (suspendLoop x)

lemma advanceClass (x : Loop E i n) :
    @cls E i (n+1) (advance x) = @cls E i n x := by
  let A := stablePiDiagram E.obj i
  have h := ConcreteCategory.congr_hom (colimit.w A (homOfLE (Nat.le_succ n)))
    (show A.obj n from Quotient.mk' x)
  change colimit.ι A (n+1) (A.map _ _) = _ at h
  unfold A stablePiDiagram at h
  simp only [Functor.ofSequence_map_homOfLE_succ] at h
  exact h

abbrev Box (n : ℕ) := Fin n → I

def atRank (B : Middle) (e : tailStart i + n = 2*r) (x : Loop B.E i n) :
    Box (degree i n) → B.X r :=
  eval (X := B.X) (fun j => (B.stages j).1) e x

lemma doubleEval (B : Middle) (e : tailStart i + n = 2*r) (x : Loop B.E i n)
    (v : Box (degree i n + 2)) :
    atRank B (n := n+2) (r := r+1) (by omega) (advance (advance x)) v =
    B.d r (suspMk _ (v (Fin.last (degree i n+1))) (suspMk _
      (Fin.init v (Fin.last (degree i n))) (atRank B e x (Fin.init (Fin.init v))))) := by
  suffices ∀ m (em : m = 2*r) (a : B.E.obj.stage m) (t u : I),
      transport ((congrArg B.E.obj.stage (show m+2 = 2*(r+1) by omega)).trans (B.stages (r+1)).1)
        (B.E.obj.structureMap (m+1) (suspMk _ t (B.E.obj.structureMap m (suspMk _ u a)))) =
      B.d r (suspMk _ t (suspMk _ u
        (transport ((congrArg B.E.obj.stage em).trans (B.stages r).1) a))) from
    this _ e (x (Fin.init (Fin.init v))) _ _
  intro m em a t u
  subst m
  refine (shiftAcross (B.stages r).2.1 (B.stages (r+1)).1 (B.stages r).2.2.2 t
    (B.E.obj.structureMap _ (suspMk _ u a))).trans ?_
  rw [shiftAcross (B.stages r).1 (B.stages r).2.1 (B.stages r).2.2.1]
  rfl

def consHomeo (k : ℕ) : ℂ × Std ℂ k ≃ₜ Std ℂ (k+1) where
  toFun z := Fin.cons z.1 z.2
  invFun v := (v 0,Fin.tail v)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by
    apply continuous_pi
    intro j
    cases j using Fin.cases with
    | zero => simpa using (continuous_fst (X := ℂ) (Y := Std ℂ k))
    | succ j => simpa [Function.comp_def] using (continuous_apply j).comp (continuous_snd (X := ℂ) (Y := Std ℂ k))
  continuous_invFun := (continuous_apply _).prodMk (continuous_pi fun j => continuous_apply j.succ)

variable (B : Middle)

lemma blockStep {k : ℕ} (p : Fin (k+r) ≃ Fin (r+k)) :
    ∃ q : Fin ((k+1)+r) ≃ Fin (r+(k+1)), ∀ (z : ℂ) (w : Std ℂ k) (x : B.X r),
      B.act (finCongr (Nat.add_comm 1 (r+k)))
        (B.mul 1 (r+k) (B.η 1 (OnePoint.some (fun _ => z)))
          (B.act p (B.mul k r (B.η k (OnePoint.some w)) x))) =
      B.act q (B.mul (k+1) r (B.η (k+1) (OnePoint.some (Fin.cons z w))) x) := by
  let a := ThomRingSpec.sum (finCongr (Nat.add_comm 1 k)).symm (Equiv.refl (Fin r))
  let b := finCongr (Nat.add_assoc 1 k r)
  let c := ThomRingSpec.sum (Equiv.refl (Fin 1)) p
  let d := finCongr (Nat.add_comm 1 (r+k))
  refine ⟨((a.trans b).trans c).trans d,?_⟩
  intro z w x
  have h : B.act (finCongr (Nat.add_comm 1 k)).symm
      (B.η (k+1) (OnePoint.some (Fin.cons z w))) =
      B.mul 1 k (B.η 1 (OnePoint.some (fun _ => z))) (B.η k (OnePoint.some w)) := by
    rw [B.add,← ThomRing.cons_append,B.equivariant]
    rfl
  rw [B.comp,B.comp,B.comp]
  unfold a b c d
  rw [B.natural,h,B.id,B.assoc,B.natural,B.id]
  rfl

lemma boxEdge {d : ℕ} (v : Box (d+1)) (hv : v ∈ Cube.boundary _) :
    v (Fin.last d) = 0 ∨ v (Fin.last d) = 1 ∨ Fin.init v ∈ Cube.boundary _ := by
  obtain ⟨j,h⟩ := hv
  rcases Fin.eq_castSucc_or_eq_last j with ⟨j,rfl⟩|rfl
  · exact .inr (.inr ⟨j,h⟩)
  · exact h.imp_right Or.inl

theorem iterateBlock (e : tailStart i + n = 2*r) (k : ℕ) :
    ∃ (m : ℕ) (em : tailStart i + m = 2*(r+k))
      (p : Fin (k+r) ≃ Fin (r+k))
      (a : C(Box (degree i m), Box (degree i n)))
      (b : C(Box (degree i m), OnePoint (Std ℂ k))),
      (∀ v ∈ Cube.boundary _, a v ∈ Cube.boundary _ ∨ b v = ∞) ∧
      ∀ x : Loop B.E i n, ∃ y : Loop B.E i m, @cls B.E i m y = @cls B.E i n x ∧
        ∀ v, atRank B em y v =
          B.act p (B.mul k r (B.η k (b v)) (atRank B e x (a v))) := by
  induction k with
  | zero =>
    refine ⟨n,e,finCongr (Nat.zero_add r),ContinuousMap.id _,ContinuousMap.const _ (OnePoint.some 0),
      fun v hv => .inl hv,fun x => ⟨x,rfl,fun v => (B.one r _).symm⟩⟩
  | succ k ih =>
    obtain ⟨m,em,p,a,b,hb,hy⟩ := ih
    obtain ⟨q,hq⟩ := blockStep B p
    obtain ⟨g,hg,eg⟩ := complexLineFormula (Std ℂ k)
    let d := degree i m
    let u : Box (d+2) → I := fun v => Fin.init v (Fin.last d)
    let t : Box (d+2) → I := fun v => v (Fin.last (d+1))
    let f : Box (d+2) → Box d := fun v => Fin.init (Fin.init v)
    have hf : Continuous f := (continuous_init d).comp (continuous_init _)
    let w := fun v => suspMk _ (t v) (suspMk (compactify (Std ℂ k)) (u v) (b (f v)))
    have ht0 : Continuous t := continuous_apply (Fin.last (d+1))
    have hu0 : Continuous u := (continuous_apply (Fin.last d)).comp (continuous_init _)
    have hw : Continuous w := (continuous_suspMk (suspension (compactify (Std ℂ k)))).comp (ht0.prodMk
      ((continuous_suspMk (compactify (Std ℂ k))).comp (hu0.prodMk (b.continuous.comp hf))))
    let c := (consHomeo k).onePointCongr
    have base (v) (h : t v = 0 ∨ t v = 1 ∨ u v = 0 ∨ u v = 1 ∨ b (f v) = ∞) :
        c (g (w v)) = ∞ := by
      have h' : w v = (suspension (suspension (compactify (Std ℂ k)))).point :=
        suspMk_eq_point (h.imp_right fun h => h.imp_right fun h => suspMk_eq_point h)
      rw [h',hg]
      rfl
    refine ⟨m+2,by omega,q,⟨fun v => a (f v),a.continuous.comp hf⟩,
      ⟨fun v => c (g (w v)),c.continuous.comp (g.continuous.comp hw)⟩,?_,?_⟩
    · intro v hv
      by_cases h : t v = 0 ∨ t v = 1 ∨ u v = 0 ∨ u v = 1 ∨ b (f v) = ∞
      · exact .inr (base v h)
      push Not at h
      have h₁ := ((boxEdge (d := d+1) v hv).resolve_left h.1).resolve_left h.2.1
      have h₂ := ((boxEdge (d := d) _ h₁).resolve_left h.2.2.1).resolve_left h.2.2.2.1
      exact .inl ((hb _ h₂).resolve_right h.2.2.2.2)
    · intro x
      obtain ⟨y,ey,fy⟩ := hy x
      refine ⟨advance (advance y),(advanceClass _).trans ((advanceClass y).trans ey),?_⟩
      intro v
      rw [doubleEval B em]
      change B.d _ (suspMk _ (t v) (suspMk _ (u v) (atRank B em y (f v)))) =
        B.act q (B.mul _ _ (B.η _ (c (g (w v)))) (atRank B e x (a (f v))))
      by_cases h : t v = 0 ∨ t v = 1 ∨ u v = 0 ∨ u v = 1
      · rw [doubleEdge _ _ _ _ _ h,base v (by tauto)]
        change _ = B.act q (B.mul _ _ (B.η _ (compactify _).point) _)
        rw [BasedMap.point_eq,B.left,BasedMap.point_eq]
        rfl
      push Not at h
      obtain ⟨ht,ht',hu,hu'⟩ := h
      rw [B.coord _ _ _ ht ht' hu hu',fy]
      cases hval : b (f v) using OnePoint.rec with
      | infty =>
        rw [base v (by tauto)]
        simp only [show (∞ : OnePoint (Std ℂ k)) = (compactify (Std ℂ k)).point from rfl,
          show (∞ : OnePoint (Std ℂ (k+1))) = (compactify (Std ℂ (k+1))).point from rfl,
          BasedMap.point_eq,B.left,B.right]
        rfl
      | coe z =>
        unfold w
        rw [hval,eg _ _ ht ht' hu hu']
        exact hq _ _ _
end IndexGeometry.TOP05.IntegralBordism.MappingPath
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.IntegralBordism.MappingPath
open StructuredBordismSpec IndexGeometry.TOP05.Sequential ThomLevels JointTopology.Bundles.Frames
open SpherePath
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {T : Thom} {i : ℤ} {n r : ℕ}

def move {X Y : BasedSpace.{0}} (h : X = Y) : BasedMap X Y :=
  pull h (BasedMap.id _)

lemma moveApply {X Y : BasedSpace.{0}} (h : X = Y) (x : X) :
    move h x = transport h x := by cases h; rfl

lemma fromRank (B : Middle) (e : tailStart i + n = 2*r) (x y : Loop B.E i n)
    (H : C(I × Box (degree i n), B.X r))
    (h₀ : ∀ v, H (0,v) = atRank B e x v) (h₁ : ∀ v, H (1,v) = atRank B e y v)
    (hb : ∀ t v, v ∈ Cube.boundary _ → H (t,v) = (B.X r).point) :
    @cls B.E i n x = @cls B.E i n y := by
  let h := (congrArg B.E.obj.stage e).trans (B.stages r).1
  have ha (z : Loop B.E i n) (v) : move h.symm (atRank B e z v) = z v :=
    (moveApply _ _).trans (cancelTransport h.symm _)
  apply congrArg (fun z => colimit.ι (stablePiDiagram B.E.obj i) n z)
  apply Quotient.sound
  change GenLoop.Homotopic x y
  refine ⟨{ toFun := fun p => move h.symm (H p)
            continuous_toFun := (move h.symm).hom.continuous.comp H.continuous
            map_zero_left := fun v => (congrArg _ (h₀ v)).trans (ha x v)
            map_one_left := fun v => (congrArg _ (h₁ v)).trans (ha y v)
            prop' := ?_ }⟩
  intro t v hv
  change move h.symm (H (t,v)) = x v
  rw [hb t v hv,BasedMap.point_eq,GenLoop.boundary x v hv]

def unshuffle (T : Thom) (p : Fin (r+r) ≃ Fin (r+r)) : BasedMap (T.A.level (2*r)) (T.A.level (r+r)) :=
  T.R.act (((shuffle r).symm.trans finAddFlip).trans p)

lemma unshuffleInsert (T : Thom) (p : Fin (r+r) ≃ Fin (r+r)) (x : T.A.level r)
    (w : OnePoint (Std ℂ r)) :
    unshuffle T p (SpherePath.insert T r x ((extra r).symm.onePointCongr w)) =
    T.R.act p (T.R.mul r r (T.R.η r w) x) := by
  have h : (extra r).onePointCongr ((extra r).symm.onePointCongr w) = w :=
    (extra r).onePointCongr.apply_symm_apply _
  change T.R.act _ (T.R.act (shuffle r) (T.R.mul _ _ x (T.R.η r _))) = _
  rw [h,T.R.comp,T.R.comp,← T.R.comp (shuffle r) (shuffle r).symm,Equiv.self_trans_symm,T.R.id,T.R.symm]

lemma detectHomotopy (T : Thom) (e : tailStart i + n = 2*r) (x y : Loop T.E i n)
    (H : C(I × Box (degree i n), loops T (2*r)))
    (h₀ : ∀ v, H (0,v) = j T r (atRank (identityMiddle T) e x v))
    (h₁ : ∀ v, H (1,v) = j T r (atRank (identityMiddle T) e y v))
    (hb : ∀ t v, v ∈ Cube.boundary _ → H (t,v) = (loops T (2*r)).point) :
    @cls T.E i n x = @cls T.E i n y := by
  obtain ⟨m,em,p,a,b,hedge,hy⟩ := iterateBlock (identityMiddle T) e r
  obtain ⟨u,hu,eu⟩ := hy x
  obtain ⟨v,hv,ev⟩ := hy y
  let P := I × Box (degree i m)
  let F : P → loops T (2*r) := fun z => H (z.1,a z.2)
  let w : P → LoopThom.S (2*r) := fun z => (extra r).symm.onePointCongr (b z.2)
  have hf : Continuous F := H.continuous.comp (continuous_fst.prodMk (a.continuous.comp continuous_snd))
  have hw : Continuous w := (extra r).symm.onePointCongr.continuous.comp (b.continuous.comp continuous_snd)
  let K : C(P,T.A.level (r+r)) := ⟨fun z => unshuffle T p ((show LoopThom.L T _ from F z) (w z)),
    (unshuffle T p).hom.continuous.comp (LoopThom.evalCont hf hw)⟩
  refine hu.symm.trans (Eq.trans (fromRank (identityMiddle T) em u v K ?_ ?_ ?_) hv)
  · intro z
    rw [eu]
    have h : F (0,z) = j T r (atRank (identityMiddle T) e x (a z)) := h₀ _
    change unshuffle T p ((show LoopThom.L T _ from F (0,z)) _) = _
    rw [h]
    exact unshuffleInsert T p _ _
  · intro z
    rw [ev]
    have h : F (1,z) = j T r (atRank (identityMiddle T) e y (a z)) := h₁ _
    change unshuffle T p ((show LoopThom.L T _ from F (1,z)) _) = _
    rw [h]
    exact unshuffleInsert T p _ _
  · intro t z hz
    change unshuffle T p ((show LoopThom.L T _ from F (t,z)) (w (t,z))) = _
    refine Eq.trans (congrArg (unshuffle T p).hom ?_) (unshuffle T p).point_eq
    rcases hedge z hz with ha|ha
    · rw [show F (t,z) = (loops T (2*r)).point from hb t _ ha]
      rfl
    · have h : w (t,z) = (compactify (OrthogonalSpec.V (2*r))).point := by
        change (extra r).symm.onePointCongr (b z) = _
        rw [ha]
        rfl
      rw [h,BasedMap.point_eq]
end IndexGeometry.TOP05.IntegralBordism.MappingPath

namespace IndexGeometry.TOP05.IntegralBordism.LoopThom
open StructuredBordismSpec IndexGeometry.TOP05.Sequential ThomLevels MappingPath SpherePath
open OrthogonalSpec ConvolutionSpec MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
  {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
  {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
  (h : Coherent d s) {T : Thom} (F : Action T)

theorem detects : Detects (data F h) := by
  intro i n r e x y he
  let B := C F h
  let k : B.E.obj.stage (tailStart i+n) = loops T (2*r) :=
    (congrArg B.E.obj.stage e).trans (B.stages r).1
  let a := imageLoop (data F h) e x
  let b := imageLoop (data F h) e y
  have hh : GenLoop.Homotopic a b := Quotient.exact (show Quotient.mk' a = Quotient.mk' b from he)
  obtain ⟨H⟩ := hh
  refine detectHomotopy T e x y
    ⟨fun z => move k (H z),(move k).hom.continuous.comp H.continuous⟩ ?_ ?_ ?_
  · intro v
    change move k (H (0,v)) = _
    refine (congrArg (move k).hom (H.map_zero_left v)).trans ((moveApply k _).trans ?_)
    exact stageEval e (identityMiddle T) B (j T r) x v
  · intro v
    change move k (H (1,v)) = _
    refine (congrArg (move k).hom (H.map_one_left v)).trans ((moveApply k _).trans ?_)
    exact stageEval e (identityMiddle T) B (j T r) y v
  · intro t v hv
    change move k (H (t,v)) = _
    exact (congrArg (move k).hom ((H.prop t v hv).trans (GenLoop.boundary a v hv))).trans (move k).point_eq

theorem comparisonOfCovers (R : Extension T) (hc : Covers (data R.action h)) :
    ∃ (A : Sp.{0}) (_ : MonObj A) (_ : IsCommMonObj A)
      (B : Middle) (f : B.E ⟶ T.E) (g : B.E ⟶ restrict A),
      first B T f ∧ second d s A B g ∧ stableEquivalences g :=
  ⟨spectrum R.action, ofAction R.action h (comparesOfStages _ (detects h R.action) hc)⟩

end IndexGeometry.TOP05.IntegralBordism.LoopThom

open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.IntegralBordism.MappingPath
open StructuredBordismSpec IndexGeometry.TOP05.Sequential ThomLevels JointTopology.Bundles.Frames
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {T : Thom} {B : Middle} (D : Data T B) {i : ℤ} {n r : ℕ}

def sphereProduct (v : C(Box n,OnePoint (Std ℂ r))) (y : C(Box n,B.X r)) :
    C(Box n,B.X (r+r)) :=
  ⟨fun z => B.mul r r (D.j r (T.R.η r (v z))) (y z),pairCont (middleBased B)
    ((D.j r).hom.continuous.comp ((T.R.η r).hom.continuous.comp v.continuous)) y.continuous⟩

/-- A finite-dimensional homotopy on cubical families, before permutation of the blocks. -/
def Rotation : Prop :=
  ∀ (n r : ℕ) (v : C(Box n,OnePoint (Std ℂ r))) (y : C(Box n,B.X r)),
    (∀ z ∈ Cube.boundary _, v z = ∞ ∨ y z = (B.X r).point) →
    ∃ x : C(Box n,T.A.level (r+r)), (∀ z ∈ Cube.boundary _, x z = T.A.pt (r+r)) ∧
      ((D.j (r+r)).hom.comp x).HomotopicRel (sphereProduct D v y) (Cube.boundary _)

lemma sphereProductHom (v : C(Box n,OnePoint (Std ℂ r))) (y : C(Box n,B.X r))
    (he : ∀ z ∈ Cube.boundary _, v z = ∞ ∨ y z = (B.X r).point) :
    (sphereProduct D v y).HomotopicRel
      (⟨fun z => B.mul r r (B.η r (v z)) (y z),
        pairCont (middleBased B) ((B.η r).hom.continuous.comp v.continuous) y.continuous⟩ :
          C(Box n,B.X (r+r))) (Cube.boundary _) := by
  refine ⟨{ toFun := fun p => B.mul r r (D.H r p.1 (v p.2)) (y p.2)
            continuous_toFun := pairCont (middleBased B)
              ((D.cont r).comp (continuous_fst.prodMk (v.continuous.comp continuous_snd)))
              (y.continuous.comp continuous_snd)
            map_zero_left := fun z => congrArg (fun w => B.mul r r w (y z)) (D.start r (v z))
            map_one_left := fun z => congrArg (fun w => B.mul r r w (y z)) (D.finish r (v z))
            prop' := ?_ }⟩
  intro t z hz
  change B.mul r r (D.H r t (v z)) (y z) = B.mul r r (D.j r (T.R.η r (v z))) (y z)
  rw [← D.start]
  rcases he z hz with hv|hy
  · rw [show v z = (compactify (Std ℂ r)).point from hv,BasedMap.point_eq,BasedMap.point_eq]
  · rw [hy,B.right,B.right]

lemma atRankEdge (B : Middle) (e : tailStart i + n = 2*r) (x : Loop B.E i n)
    (v) (hv : v ∈ Cube.boundary _) : atRank B e x v = (B.X r).point := by
  let h := (congrArg B.E.obj.stage e).trans (B.stages r).1
  exact (moveApply h (x v)).symm.trans
    ((congrArg (move h).hom (GenLoop.boundary x _ hv)).trans (move h).point_eq)

theorem coversOfRotation (hr : Rotation D) : Covers D := by
  intro i n r e y
  obtain ⟨m,em,p,a,b,hedge,hy⟩ := iterateBlock B e r
  obtain ⟨u,hu,eu⟩ := hy y
  let k := (congrArg B.E.obj.stage e).trans (B.stages r).1
  let Y : C(Box (degree i m),B.X r) := (move k).hom.comp (y.val.comp a)
  have hY (z) : Y z = atRank B e y (a z) := moveApply k _
  have edge : ∀ z ∈ Cube.boundary _, b z = ∞ ∨ Y z = (B.X r).point := by
    intro z hz
    exact (hedge z hz).symm.imp_right fun ha => (hY z).trans (atRankEdge B e y _ ha)
  obtain ⟨x,hx,h⟩ := hr _ _ b Y edge
  obtain ⟨H⟩ := ((h.trans (sphereProductHom D b Y edge)).comp_continuousMap (B.act p).hom)
  let j := (congrArg T.E.obj.stage em).trans (T.stages (r+r)).1
  let X : Loop T.E i m := ⟨(move j.symm).hom.comp ((T.R.act p).hom.comp x),by
    intro z hz
    change move j.symm (T.R.act p (x z)) = _
    rw [show x z = (T.A.level (r+r)).point from hx z hz,BasedMap.point_eq,BasedMap.point_eq]⟩
  have hX (z) : atRank (identityMiddle T) em X z = T.R.act p (x z) :=
    (congrArg (transport j) (moveApply j.symm _)).trans (cancelTransport j _)
  have h₀ (z) : H (0,z) = atRank B em (imageLoop D em X) z := by
    refine (H.map_zero_left z).trans ?_
    refine Eq.trans (D.perm p (x z)).symm ?_
    rw [← hX z]
    exact (stageEval em (identityMiddle T) B (D.j _) X z).symm
  refine ⟨m,r+r,em,X,Eq.trans (fromRank B em _ u ⟨_,H.continuous⟩ h₀ ?_ ?_) hu⟩
  · intro z
    refine (H.map_one_left z).trans ?_
    rw [eu]
    exact congrArg (fun w => B.act p (B.mul r r (B.η r (b z)) w)) (hY z)
  · intro t z hz
    exact (H.prop t z hz).trans ((H.map_zero_left z).symm.trans
      ((h₀ z).trans (atRankEdge B em _ _ hz)))

end IndexGeometry.TOP05.IntegralBordism.MappingPath

open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open scoped OnePoint unitInterval RealInnerProductSpace
namespace IndexGeometry.TOP05.IntegralBordism.LoopThom
open StructuredBordismSpec IndexGeometry.TOP05.Sequential OrthogonalSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {T : Thom} {n r : ℕ}
def diff (i j : Fin n) : V n := EuclideanSpace.single i 1 - EuclideanSpace.single j 1
def mirror (v : V n) : Total n n :=
  ⟨(Submodule.reflection (ℝ ∙ v)ᗮ).toLinearIsometry,0,by simp⟩

lemma mirror_apply (v x : V n) :
    (mirror v).emb x = -(2 • (⟪v,x⟫ / (‖v‖ ^ 2)) • v - x) := by
  change Submodule.reflection (ℝ ∙ v)ᗮ x = _
  rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
  rfl

lemma diff_norm {i j : Fin n} (h : i ≠ j) : ‖diff i j‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq]
  rw [diff,inner_sub_left,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_left]
  simp [h,h.symm]
  norm_num

lemma mirror_swap {i j : Fin n} (h : i ≠ j) (x : V n) :
    (mirror (diff i j)).emb x = reindex (Equiv.swap i j) x := by
  rw [mirror_apply,diff_norm h]
  ext k
  change _ = x ((Equiv.swap i j).symm k)
  by_cases a : k = i
  · subst k
    simp [diff,inner_sub_left,EuclideanSpace.inner_single_left,h]
    ring
  by_cases b : k = j
  · subst k
    simp [diff,inner_sub_left,EuclideanSpace.inner_single_left,h.symm]
    ring
  simp [diff,a,b,Equiv.swap_apply_of_ne_of_ne a b]


variable {P : Type} [TopologicalSpace P] (R : Extension T)
lemma mirrorAction {i j : Fin n} (h : i ≠ j) (x : T.A.level n) :
    R.lift (OnePoint.some (noImag (mirror (diff i j)))) x = T.R.act (Equiv.swap i j) x :=
  R.perm _ _ (fun v => ⟨_,rfl,(zero_add _).trans (mirror_swap h v)⟩) x

include R in
lemma swapPath (hn : 1 < n) {i j a b : Fin n} (h : i ≠ j) (k : a ≠ b)
    (x : C(P,T.A.level n)) (s : Set P) (hx : ∀ z ∈ s, x z = T.A.pt n) :
    ((T.R.act (Equiv.swap i j)).hom.comp x).HomotopicRel
      ((T.R.act (Equiv.swap a b)).hom.comp x) s := by
  have hr : 1 < Module.finrank ℝ (V n) := by simpa [V]
  have ne {u v : Fin n} (hu : u ≠ v) : diff u v ≠ 0 := by
    intro e
    have hw := diff_norm hu
    rw [e] at hw
    norm_num at hw
  let J := (isPathConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank hr) 0).joinedIn _ (ne h) _ (ne k)
  have hc : Continuous (fun t => noImag (mirror (J.somePath t))) := by
    apply Continuous.subtype_mk
    refine Continuous.prodMk ?_ continuous_const
    apply continuous_induced_rng.mpr
    refine Continuous.prodMk (continuous_pi fun u => ?_) continuous_const
    change Continuous (fun t => (mirror (J.somePath t)).emb u)
    simp only [mirror_apply]
    have hp := J.somePath.continuous
    have nz : ∀ t, ‖J.somePath t‖ ^ 2 ≠ 0 :=
      fun t => pow_ne_zero _ (norm_ne_zero_iff.mpr (J.somePath_mem t))
    fun_prop
  refine ⟨{ toFun := fun z => R.lift (OnePoint.some (noImag (mirror (J.somePath z.1)))) (x z.2)
            continuous_toFun := (R.cont n n).comp (((OnePoint.continuous_coe.comp hc).comp
              continuous_fst).prodMk (x.continuous.comp continuous_snd))
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro z
    rw [Path.source]
    exact mirrorAction R h _
  · intro z
    rw [Path.target]
    exact mirrorAction R k _
  · intro t z hz
    change R.lift _ (x z) = T.R.act _ (x z)
    rw [show x z = (T.A.level n).point from hx z hz,BasedMap.point_eq]
    exact R.based _

include R in
lemma permPath (hn : 1 < n) {a b : Fin n} (k : a ≠ b)
    (x : C(P,T.A.level n)) (s : Set P) (hx : ∀ z ∈ s, x z = T.A.pt n)
    (p : Equiv.Perm (Fin n)) :
    ∃ e : Equiv.Perm (Fin n), (e = Equiv.refl _ ∨ e = Equiv.swap a b) ∧
      ((T.R.act p).hom.comp x).HomotopicRel ((T.R.act e).hom.comp x) s := by
  induction p using Equiv.Perm.swap_induction_on with
  | one => exact ⟨Equiv.refl _,Or.inl rfl,ContinuousMap.HomotopicRel.refl _⟩
  | swap_mul p i j h ih =>
    obtain ⟨e,he,H⟩ := ih
    have hy : ∀ z ∈ s, ((T.R.act e).hom.comp x) z = T.A.pt n := by
      intro z hz
      change T.R.act _ (x z) = _
      rw [show x z = (T.A.level n).point from hx z hz,BasedMap.point_eq]
      rfl
    refine ⟨e.trans (Equiv.swap a b),?_,?_⟩
    · rcases he with rfl|rfl
      · exact Or.inr rfl
      · exact Or.inl (Equiv.swap_swap _ _)
    have hc (u v : Equiv.Perm (Fin n)) : (T.R.act (u.trans v)).hom.comp x =
        (T.R.act v).hom.comp ((T.R.act u).hom.comp x) :=
      ContinuousMap.ext fun z => T.R.comp u v _
    change ((T.R.act (p.trans (Equiv.swap i j))).hom.comp x).HomotopicRel _ _
    rw [hc,hc e]
    exact (H.comp_continuousMap _).trans (swapPath R hn h k _ s hy)

include R in
lemma align {m : ℕ} (x : C(P,T.A.level (2*r+2*r))) (s : Set P)
    (hx : ∀ z ∈ s, x z = T.A.pt (2*r+2*r))
    (l q : Fin (2*r+2*r) ≃ Fin m) :
    ∃ e : Equiv.Perm (Fin (2*r)), ((T.R.act l).hom.comp x).HomotopicRel
      ((T.R.act ((ThomRingSpec.sum (Equiv.refl _) e).trans q)).hom.comp x) s := by
  have idsum : ThomRingSpec.sum (Equiv.refl (Fin (2*r))) (Equiv.refl (Fin (2*r))) = Equiv.refl _ := by
    ext i
    cases i using Fin.addCases <;> simp [ThomRingSpec.sum]
  by_cases hr : r = 0
  · subst r
    refine ⟨Equiv.refl _,?_⟩
    rw [show l = (ThomRingSpec.sum (Equiv.refl _) (Equiv.refl _)).trans q from
      Equiv.ext fun i => Fin.elim0 i]
    exact ContinuousMap.HomotopicRel.refl _
  let a : Fin (2*r) := ⟨0,by omega⟩
  let b : Fin (2*r) := ⟨1,by omega⟩
  have h : Fin.natAdd (2*r) a ≠ Fin.natAdd (2*r) b := by
    simp [a,b,Fin.ext_iff]
  obtain ⟨u,hu,H⟩ := permPath R (by omega) h x s hx (l.trans q.symm)
  obtain ⟨e,he⟩ : ∃ e : Equiv.Perm (Fin (2*r)), u = ThomRingSpec.sum (Equiv.refl _) e := by
    rcases hu with rfl|rfl
    · exact ⟨_,idsum.symm⟩
    refine ⟨Equiv.swap a b,Equiv.ext fun i => ?_⟩
    cases i using Fin.addCases with
    | left i =>
      simp only [ThomRingSpec.sum,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,Equiv.sumCongr_apply,Sum.map_inl,Equiv.refl_apply,finSumFinEquiv_apply_left,Equiv.swap_apply_def]
      split_ifs <;> simp only [Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd] at * <;> omega
    | right i =>
      simp only [ThomRingSpec.sum,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_apply,Sum.map_inr,finSumFinEquiv_apply_right,Equiv.swap_apply_def]
      split_ifs <;> simp only [Fin.ext_iff,Fin.val_natAdd] at * <;> omega
  subst u
  have hc (v : Equiv.Perm (Fin (2*r+2*r))) : (T.R.act (v.trans q)).hom.comp x =
      (T.R.act q).hom.comp ((T.R.act v).hom.comp x) :=
    ContinuousMap.ext fun z => T.R.comp v q _
  refine ⟨e,?_⟩
  have HH := H.comp_continuousMap (T.R.act q).hom
  rw [← hc,← hc,Equiv.trans_assoc,Equiv.symm_trans_self,Equiv.trans_refl] at HH
  exact HH
end IndexGeometry.TOP05.IntegralBordism.LoopThom

open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.IntegralBordism.LoopThom
open StructuredBordismSpec IndexGeometry.TOP05.Sequential OrthogonalSpec ThomLevels SpherePath
open JointTopology.Bundles.Frames MappingPath TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {T : Thom} {n r : ℕ}
abbrev W (r : ℕ) := Std ℂ r
abbrev WS (r : ℕ) := OnePoint (W r)
abbrev CatW (r : ℕ) : W r × W r ≃ₜ W (r+r) := Fin.appendHomeomorph r r

def twist (p : I × W r × W (r+r)) : W (r+r) × W r :=
  let t := (p.1.val : ℂ)
  let q := (CatW r).symm p.2.2
  (CatW r (q.1, (1-t) • p.2.1 + t • q.2), (1-t) • q.2 - t • p.2.1)

def untwist (p : I × W (r+r) × W r) : W r × W (r+r) :=
  let t := (p.1.val : ℂ)
  let q := (CatW r).symm p.2.1
  let d := ((den p.1 : ℂ))⁻¹
  (d • ((1-t) • q.2 - t • p.2.2), CatW r (q.1,d • (t • q.2 + (1-t) • p.2.2)))

lemma twistCont : Continuous (smashFamily (twist (r := r))) := by
  apply continuous_smashFamily twist untwist
  · unfold twist; fun_prop
  · have h : ∀ p : I × W (r+r) × W r, (den p.1 : ℂ) ≠ 0 :=
      fun p => Complex.ofReal_ne_zero.mpr (den_ne _)
    have hc : Continuous den := by unfold den; fun_prop
    unfold untwist
    dsimp only
    fun_prop (disch := exact fun _ => Complex.ofReal_ne_zero.mpr (den_ne _))
  intro t v w
  obtain ⟨⟨a,b⟩,rfl⟩ := (CatW r).surjective w
  simp only [untwist,twist,Homeomorph.symm_apply_apply]
  have hn : (den t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (den_ne _)
  refine Prod.ext ?_ (congrArg (CatW r) (Prod.ext rfl ?_))
  all_goals
    funext i
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    field_simp
    simp only [den,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one]
    ring

def score (y : loops T (2*r)) (u : WS (r+r)) (b : WS r) : T.A.level (2*r+2*r) :=
  T.R.mul _ _ (T.R.act (finCongr (two_mul r).symm) (T.R.η _ u))
    ((show L T _ from y) ((extra r).symm.onePointCongr b))

def scoreAt (y : loops T (2*r)) (w : OnePoint (W (r+r) × W r)) : T.A.level (2*r+2*r) :=
  w.elim (T.A.pt _) fun z => score y (OnePoint.some z.1) (OnePoint.some z.2)

lemma scoreCollapse (y : loops T (2*r)) (u : WS (r+r)) (b : WS r) :
    scoreAt y (collapse (u,b)) = score y u b := by
  cases u using OnePoint.rec with
  | infty =>
    unfold score
    rw [show (∞ : WS (r+r)) = (compactify (W (r+r))).point from rfl,
      BasedMap.point_eq,BasedMap.point_eq,(thomBased T).left]
    rfl
  | coe u =>
    cases b using OnePoint.rec with
    | infty =>
      unfold score
      rw [show (extra r).symm.onePointCongr ∞ = (compactify (V (2*r))).point from rfl,
        BasedMap.point_eq,(thomBased T).right]
      rfl
    | coe b => rfl

variable {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]

lemma scoreCont (y : C(P,loops T (2*r))) :
    Continuous (fun p : P × OnePoint (W (r+r) × W r) => scoreAt (y p.1) p.2) := by
  apply (compactQuotient collapseCont collapseSurj P).continuous_iff.mpr
  change Continuous fun p : P × WS (r+r) × WS r => scoreAt (y p.1) (collapse (p.2.1,p.2.2))
  simp only [scoreCollapse,score]
  exact pairCont (thomBased T)
    ((T.R.act _).hom.continuous.comp ((T.R.η _).hom.continuous.comp continuous_snd.fst))
    (LoopThom.evalCont (y.continuous.comp continuous_fst)
      ((extra r).symm.onePointCongr.continuous.comp continuous_snd.snd))

def spun (v : C(P,WS r)) (y : C(P,loops T (2*r))) :
    C(I × P × S (2*(r+r)),T.A.level (2*r+2*r)) :=
  ⟨fun z => scoreAt (y z.2.1) (smashFamily twist (z.1,v z.2.1,(extra (r+r)).onePointCongr z.2.2)),
    (scoreCont y).comp (continuous_snd.fst.prodMk (twistCont.comp (continuous_fst.prodMk
      ((v.continuous.comp continuous_snd.fst).prodMk
       ((extra (r+r)).onePointCongr.continuous.comp continuous_snd.snd)))))⟩

def fringe (s : Set P) (k : ℕ) : Set (P × S k) := {z | z.1 ∈ s ∨ z.2 = ∞}

lemma spunBase (v : C(P,WS r)) (y : C(P,loops T (2*r))) (s : Set P)
    (he : ∀ z ∈ s, v z = ∞ ∨ y z = (loops T (2*r)).point)
    (t : I) (z : P × S (2*(r+r))) (hz : z ∈ fringe s _) :
    spun v y (t,z) = T.A.pt _ := by
  rcases z with ⟨z,w⟩
  change scoreAt (y z) (smashFamily twist (t,v z,(extra (r+r)).onePointCongr w)) = _
  change z ∈ s ∨ w = ∞ at hz
  rcases hz with hz|rfl
  · rcases he z hz with h|h
    · rw [h]; rfl
    · rw [h]
      generalize smashFamily twist _ = ξ
      cases ξ using OnePoint.rec with
      | infty => rfl
      | coe q => exact T.R.right _ _ _
  · cases v z using OnePoint.rec <;> rfl

def initialPerm (r : ℕ) : Fin (2*r+2*r) ≃ Fin (2*(r+r)) :=
  (ThomRingSpec.sum (((finCongr (two_mul r).symm).symm.trans finAddFlip).trans (shuffle r))
    (Equiv.refl (Fin (2*r)))).trans (finCongr (Nat.mul_add 2 r r).symm)

def finalPerm (r : ℕ) : Fin (2*r+2*r) ≃ Fin (2*(r+r)) :=
  finAddFlip.trans ((ThomRingSpec.sum (finCongr (two_mul r))
    (finCongr (two_mul r).symm).symm).trans (shuffle (r+r)))

lemma scoreStart (y : loops T (2*r)) (v a b : W r) :
    T.R.act (initialPerm r) (score y (OnePoint.some (Fin.append a v)) (OnePoint.some b)) =
    T.R.act (finCongr (Nat.mul_add 2 r r).symm)
      (T.R.mul _ _ (T.R.act (shuffle r)
        (T.R.mul _ _ (T.R.η r (OnePoint.some v)) (T.R.η r (OnePoint.some a))))
        (get y ((extra r).symm b))) := by
  unfold score initialPerm
  rw [T.R.comp,T.R.natural,T.R.id,T.R.comp,T.R.comp,
    ← T.R.comp (finCongr (two_mul r).symm),Equiv.self_trans_symm,T.R.id,
    ← T.R.add,T.R.symm]
  rfl

def input (e : Equiv.Perm (Fin (2*r))) (y : loops T (2*r)) (v : WS r) : T.A.level (r+r) :=
  T.R.act (finCongr (two_mul r)) (T.R.act e
    ((show L T _ from y) ((extra r).symm.onePointCongr ((Homeomorph.neg _).onePointCongr v))))

def finishPerm (e : Equiv.Perm (Fin (2*r))) :=
  (ThomRingSpec.sum (Equiv.refl (Fin (2*r))) e).trans (finalPerm r)

lemma scoreEnd (e : Equiv.Perm (Fin (2*r))) (y : loops T (2*r)) (v a b : W r) :
    T.R.act (finishPerm e) (score y (OnePoint.some (Fin.append a b)) (OnePoint.some (-v))) =
    T.R.act (shuffle (r+r)) (T.R.mul _ _ (input e y (OnePoint.some v))
      (T.R.η _ (OnePoint.some (Fin.append a b)))) := by
  unfold finishPerm finalPerm score
  rw [T.R.comp,T.R.natural,T.R.id,T.R.comp,T.R.symm,T.R.comp,T.R.natural,
    ← T.R.comp (finCongr (two_mul r).symm),Equiv.self_trans_symm,T.R.id]
  rfl
end IndexGeometry.TOP05.IntegralBordism.LoopThom

open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.IntegralBordism.LoopThom
open StructuredBordismSpec IndexGeometry.TOP05.Sequential OrthogonalSpec ThomLevels SpherePath
open JointTopology.Bundles.Frames MappingPath TopologicalSpace Paired
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {T : Thom} {n r : ℕ}
variable {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]

def flat (x : C(P,loops T n)) : C(P × S n,T.A.level n) :=
  ⟨fun p => (show L T n from x p.1) p.2,LoopThom.evalCont
    (x.continuous.comp continuous_fst) continuous_snd⟩

lemma flatRel {x y : C(P,loops T n)} {s : Set P}
    (H : (flat x).HomotopicRel (flat y) (fringe s n)) : x.HomotopicRel y s := by
  obtain ⟨H⟩ := H
  let K : I × P → L T n := fun p =>
    ⟨⟨fun w => H (p.1,p.2,w),H.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩,
      (H.prop p.1 (p.2,∞) (Or.inr rfl)).trans (show L T n from x p.2).point_eq⟩
  refine ⟨{ toFun := K
            continuous_toFun := curryCont K (H.continuous.comp (continuous_fst.fst.prodMk
              (continuous_fst.snd.prodMk continuous_snd)))
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro z; exact LoopThom.ext fun w => H.map_zero_left (z,OnePoint.some w)
  · intro z; exact LoopThom.ext fun w => H.map_one_left (z,OnePoint.some w)
  · intro t z hz; exact LoopThom.ext fun w => H.prop t (z,OnePoint.some w) (Or.inl hz)

def slice (v : C(P,WS r)) (y : C(P,loops T (2*r))) (t : I) :
    C(P × S (2*(r+r)),T.A.level (2*r+2*r)) :=
  ⟨fun z => spun v y (t,z),(spun v y).continuous.comp (continuous_const.prodMk continuous_id)⟩

lemma spinPath (v : C(P,WS r)) (y : C(P,loops T (2*r))) (s : Set P)
    (he : ∀ z ∈ s, v z = ∞ ∨ y z = (loops T (2*r)).point) :
    (slice v y 0).HomotopicRel (slice v y 1) (fringe s _) := by
  refine ⟨{ toFun := spun v y
            continuous_toFun := (spun v y).continuous
            map_zero_left := fun _ => rfl
            map_one_left := fun _ => rfl
            prop' := fun t z hz => (spunBase v y s he t z hz).trans
              (spunBase v y s he 0 z hz).symm }⟩

lemma inputEdge (e : Equiv.Perm (Fin (2*r))) (v : WS r) (y : loops T (2*r))
    (h : v = ∞ ∨ y = (loops T (2*r)).point) : input e y v = T.A.pt (r+r) := by
  unfold input
  have h' : (show L T _ from y) ((extra r).symm.onePointCongr ((Homeomorph.neg _).onePointCongr v)) =
      (T.A.level (2*r)).point := by
    rcases h with rfl|rfl
    · exact (show L T _ from y).point_eq
    · rfl
  rw [h',BasedMap.point_eq,BasedMap.point_eq]
  rfl

def inputMap (e : Equiv.Perm (Fin (2*r))) (v : C(P,WS r)) (y : C(P,loops T (2*r))) :
    C(P,T.A.level (r+r)) :=
  ⟨fun z => input e (y z) (v z),(T.R.act _).hom.continuous.comp ((T.R.act e).hom.continuous.comp
    (LoopThom.evalCont y.continuous ((extra r).symm.onePointCongr.continuous.comp
      ((Homeomorph.neg _).onePointCongr.continuous.comp v.continuous))))⟩

lemma twistedZero (v a b : W r) :
    twist (0,v,Fin.append a b) = (Fin.append a v,b) := by
  change twist (0,v,CatW r (a,b)) = (CatW r (a,v),b)
  simp [twist]

lemma twistedOne (v a b : W r) :
    twist (1,v,Fin.append a b) = (Fin.append a b,-v) := by
  change twist (1,v,CatW r (a,b)) = (CatW r (a,b),-v)
  simp [twist]

lemma startEval (F : Action T) (v : C(P,WS r)) (y : C(P,loops T (2*r)))
    (z : P) (w : S (2*(r+r))) :
    T.R.act (initialPerm r) (slice v y 0 (z,w)) =
      (show L T _ from combine (pairing F) r r (j T r (T.R.η r (v z))) (y z)) w := by
  cases w using OnePoint.rec with
  | infty =>
    refine Eq.trans (congrArg (T.R.act _).hom (spunBase v y ∅ (by simp) 0 (z,∞) (Or.inr rfl))) ?_
    exact (T.R.act _).point_eq.trans (show L T _ from combine (pairing F) r r
      (j T r (T.R.η r (v z))) (y z)).point_eq.symm
  | coe w =>
    obtain ⟨c,rfl⟩ := (pack (r+r)).surjective w
    obtain ⟨⟨a,b⟩,hc⟩ := (CatW r).surjective c
    change Fin.append a b = c at hc
    subst c
    let l := finCongr (Nat.mul_add 2 r r).symm
    have hr : Relabels (regroup r r) l := relabels_change _
    let x := j T r (T.R.η r (v z))
    change _ = get (F.act (regroup r r) (mul x (y z))) _
    rw [← sends_unique (hr _) (grouped a b),F.perm _ l hr,get_mul]
    rw [sends_unique (hr _) (grouped a b)]
    change T.R.act _ (scoreAt (y z) (smashFamily twist
      (0,v z,OnePoint.some (extra (r+r) (pack (r+r) (Fin.append a b)))))) = _
    rw [← extra_append]
    unfold x
    cases v z using OnePoint.rec with
    | infty =>
      rw [show (∞ : WS r) = (compactify (W r)).point from rfl,BasedMap.point_eq,BasedMap.point_eq]
      change T.R.act _ (T.A.level _).point = T.R.act _ (T.R.mul _ _ (T.A.level _).point _)
      rw [BasedMap.point_eq,(thomBased T).left,BasedMap.point_eq]
    | coe u =>
      change T.R.act _ (scoreAt _ (OnePoint.some (twist (0,u,_)))) = _
      rw [twistedZero]
      have h := scoreStart (y z) u (extra r (pack r a)) (extra r (pack r b))
      rw [Homeomorph.symm_apply_apply] at h
      exact h

lemma endEval (e : Equiv.Perm (Fin (2*r))) (v : C(P,WS r)) (y : C(P,loops T (2*r)))
    (z : P) (w : S (2*(r+r))) :
    T.R.act (finishPerm e) (slice v y 1 (z,w)) =
      (show L T _ from j T (r+r) (input e (y z) (v z))) w := by
  cases w using OnePoint.rec with
  | infty =>
    refine Eq.trans (congrArg (T.R.act _).hom (spunBase v y ∅ (by simp) 1 (z,∞) (Or.inr rfl))) ?_
    exact (T.R.act _).point_eq.trans (insert T _ _).point_eq.symm
  | coe w =>
    change T.R.act _ (scoreAt (y z) (smashFamily twist (1,v z,OnePoint.some (extra (r+r) w)))) =
      T.R.act (shuffle (r+r)) (T.R.mul _ _ (input e (y z) (v z)) (T.R.η _ (OnePoint.some (extra (r+r) w))))
    obtain ⟨⟨a,b⟩,hc⟩ := (CatW r).surjective (extra (r+r) w)
    change Fin.append a b = _ at hc
    rw [← hc]
    cases v z using OnePoint.rec with
    | infty =>
      rw [inputEdge e _ _ (Or.inl rfl),T.R.left]
      exact (T.R.act _).point_eq.trans (T.R.act _).point_eq.symm
    | coe u =>
      change T.R.act _ (scoreAt _ (OnePoint.some (twist (1,u,_)))) = _
      rw [twistedOne]
      exact scoreEnd e (y z) u a b

open MonoidalCategory ConvolutionSpec
variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
  {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
  {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
  (h : Coherent d s)

theorem rotation (R : Extension T) : Rotation (data R.action h) := by
  intro n r v y he
  let Y : C(Box n,loops T (2*r)) := y
  let V : C(Box n,WS r) := v
  let S₀ := Cube.boundary (Fin n)
  have edge : ∀ z ∈ S₀, V z = ∞ ∨ Y z = (loops T (2*r)).point := he
  obtain ⟨e,H⟩ := align R (slice V Y 0) (fringe S₀ _) (spunBase V Y S₀ edge 0)
    (initialPerm r) (finalPerm r)
  let x := inputMap e V Y
  refine ⟨x,fun z hz => inputEdge _ _ _ (edge z hz),?_⟩
  let A : C(Box n,loops T (2*(r+r))) := sphereProduct (data R.action h) v y
  let B : C(Box n,loops T (2*(r+r))) := (j T (r+r)).hom.comp x
  have ha : flat A = (T.R.act (initialPerm r)).hom.comp (slice V Y 0) :=
    ContinuousMap.ext fun z => (startEval R.action V Y z.1 z.2).symm
  have hb : flat B = (T.R.act (finishPerm e)).hom.comp (slice V Y 1) :=
    ContinuousMap.ext fun z => (endEval e V Y z.1 z.2).symm
  change B.HomotopicRel A S₀
  apply ContinuousMap.HomotopicRel.symm
  apply flatRel
  rw [ha,hb]
  exact H.trans ((spinPath V Y S₀ edge).comp_continuousMap (T.R.act (finishPerm e)).hom)


end IndexGeometry.TOP05.IntegralBordism.LoopThom

namespace IndexGeometry.TOP05.IntegralBordism.LoopThom
open StructuredBordismSpec Sequential OrthogonalSpec ConvolutionSpec MonoidalCategory

theorem comparison [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n)
    (h : Coherent d s) (T : Thom) (R : Extension T) :
    ∃ (A : Sp.{0}) (_ : MonObj A) (_ : IsCommMonObj A)
      (B : Middle) (f : B.E ⟶ T.E) (g : B.E ⟶ restrict A),
      first B T f ∧ second d s A B g ∧ stableEquivalences g :=
  comparisonOfCovers h R (MappingPath.coversOfRotation _ (rotation h R))
end IndexGeometry.TOP05.IntegralBordism.LoopThom
