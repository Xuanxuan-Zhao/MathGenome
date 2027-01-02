import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_8
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result2_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorStages

noncomputable section
open CategoryTheory MonoidalCategory
open scoped unitInterval
namespace IndexGeometry.TOP05.ThomFunctor
open BottSpaceSpec ThomFunctorSpec ThomTowerSpec

variable {B : BU} (M : Realization B) (F : BottSystem B)
variable (k : ℕ)

theorem leftPoint (a : Loops k) : F.mul k (Path.refl _,a) = a := by
  apply Path.ext
  funext t
  apply Subtype.ext
  exact (F.pointwise k _ _ t).trans (one_mul _)

theorem rightPoint (a : Loops k) : F.mul k (a,Path.refl _) = a := by
  apply Path.ext
  funext t
  apply Subtype.ext
  exact (F.pointwise k _ _ t).trans (mul_one _)

theorem assocPoint (a b c : Loops k) :
    F.mul k (F.mul k (a,b),c) = F.mul k (a,F.mul k (b,c)) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  rw [F.pointwise k _ _ t,F.pointwise k _ _ t,F.pointwise k _ _ t,
    F.pointwise k _ _ t,mul_assoc]

namespace Exterior

variable {X : Type} [TopologicalSpace X] [T2Space X]

/-- Extend a map from one face to the cylinder in the stable category. -/
theorem extendFace (w : M.Invariance) (f : C(I × X,B.Space)) (t : I)
    {Z : H} (a : M.T (atTime f t) ⟶ Z) :
    ∃ b : M.T (pathBase f) ⟶ Z, M.arrow (face f t) ≫ b = a := by
  haveI : IsIso (M.arrow (face f t)) := w _ (sectionWeak X t)
  exact ⟨inv (M.arrow (face f t)) ≫ a, IsIso.hom_inv_id_assoc _ _⟩

abbrev pairTarget : Base B := ⟨Loops k × Loops k,(F.map k).comp (F.mul k)⟩

/-- Restrict the transported multiplication to a parameter family. -/
theorem restrictProduct (w : M.Invariance) [IsIso (M.arrow (finish F k))]
    {P : Base B} (u : Over P (box F (loops F k) (loops F k)))
    (f : C(I × P.X,B.Space)) (h : ∀ t x, f (t,x) = F.H k (t,u.g x))
    (i : Over P (pathBase f)) (hi : ∀ x, i.g x = (0,x))
    (p : Over (atTime f 1) (loops F k)) (hp : ∀ x, p.g x = F.mul k (u.g x))
    (a : M.T (pathBase f) ⟶ M.T (loops F k))
    (ha : M.arrow (face f 1) ≫ a = M.arrow p) :
    M.arrow u ≫ loopProduct M F k = M.arrow i ≫ a := by
  let j : Over (pathBase f) (cyl F k) :=
    ⟨⟨fun z => (z.1,u.g z.2),continuous_fst.prodMk (u.g.continuous.comp continuous_snd)⟩,
      fun z => (h _ _).symm⟩
  let l : Over (atTime f 1) (pairTarget F k) :=
    ⟨u.g,fun x => ((F.product k (u.g x).1 (u.g x).2).2.symm.trans (h 1 x).symm)⟩
  unfold loopProduct
  rw [← Category.assoc, arrowSquare M u (start F k) i j (fun x => by rw [hi]; rfl),
    Category.assoc]
  congr 1
  haveI : IsIso (M.arrow (face f 1)) := w _ (sectionWeak P.X 1)
  apply (cancel_epi (M.arrow (face f 1))).mp
  rw [ha,← Category.assoc,arrowSquare M (face f 1) j l (finish F k) (fun _ => rfl),
    Category.assoc,IsIso.hom_inv_id_assoc,← arrowThen]
  exact congrArg (fun v => M.arrow v) (overExt (fun x => (hp x).symm))

theorem leftTrace (w : M.Invariance) [IsIso (M.arrow (finish F k))]
    (a : M.T (pathBase (leftPath F (loops F k))) ⟶ M.T (loops F k))
    (ha : M.arrow (face (leftPath F (loops F k)) 1) ≫ a = M.arrow (leftEnd F _)) :
    M.arrow (boxMap F (origin F k) (.id (loops F k))) ≫ loopProduct M F k =
      M.arrow (leftStart F _) ≫ a :=
  restrictProduct M F k w (boxMap F (origin F k) (.id (loops F k))) (leftPath F (loops F k)) (fun t x => (F.traces k x.2 t).1.symm)
    (leftStart F _) (fun _ => rfl) (leftEnd F _) (fun x => (leftPoint F k x.2).symm) _ ha

theorem rightTrace (w : M.Invariance) [IsIso (M.arrow (finish F k))]
    (a : M.T (pathBase (rightPath F (loops F k))) ⟶ M.T (loops F k))
    (ha : M.arrow (face (rightPath F (loops F k)) 1) ≫ a = M.arrow (rightEnd F _)) :
    M.arrow (boxMap F (.id (loops F k)) (origin F k)) ≫ loopProduct M F k =
      M.arrow (rightStart F _) ≫ a :=
  restrictProduct M F k w (boxMap F (.id (loops F k)) (origin F k)) (rightPath F (loops F k)) (fun t x => (F.traces k x.1 t).2.symm)
    (rightStart F _) (fun _ => rfl) (rightEnd F _) (fun x => (rightPoint F k x.1).symm) _ ha

abbrev triple (k : ℕ) := Loops k × Loops k × Loops k
def square (b : Bool) : C(I × I × triple k,B.Space) :=
  ⟨fun z => F.fill k b (z.2.1,z.1,z.2.2),by fun_prop⟩
abbrev mid := atTime (square F k false) 1
def seam : Over (mid F k) (pathBase (square F k true)) :=
  ⟨sectionAt _ 0,fun z => (F.faces k z.2.1 z.2.2.1 z.2.2.2 z.1).2.2.2.1.symm⟩
def top : Over (atTime (square F k true) 1) (loops F k) :=
  ⟨⟨fun z => F.mul k (F.mul k (z.2.1,z.2.2.1),z.2.2.2),by fun_prop⟩,
    fun z => (F.faces k z.2.1 z.2.2.1 z.2.2.2 z.1).2.2.2.2.2.2.symm⟩
local notation "D" => loops F k
def bottom : Over (pathBase (assocPath F D D D)) (pathBase (square F k false)) :=
  ⟨sectionAt _ 0,fun z => (F.faces k z.2.1 z.2.2.1 z.2.2.2 z.1).1⟩
def west : Over (box F (cyl F k) D) (pathBase (square F k false)) :=
  ⟨⟨fun z => (z.1.1,0,z.1.2.1,z.1.2.2,z.2),by fun_prop⟩,
    fun z => (F.faces k z.1.2.1 z.1.2.2 z.2 z.1.1).2.1⟩
def east : Over (box F D (cyl F k)) (pathBase (square F k false)) :=
  ⟨⟨fun z => (z.2.1,1,z.1,z.2.2),by fun_prop⟩,
    fun z => (F.faces k z.1 z.2.2.1 z.2.2.2 z.2.1).2.2.1⟩

def upperLeft : C(I × (Loops k × Loops k) × Loops k,B.Space) :=
  ⟨fun z => F.H k (z.1,F.mul k z.2.1,z.2.2),by fun_prop⟩
def upperRight : C(I × triple k,B.Space) :=
  ⟨fun z => F.H k (z.1,z.2.1,F.mul k z.2.2),by fun_prop⟩
def west' : Over (pathBase (upperLeft F k)) (pathBase (square F k true)) :=
  ⟨⟨fun z => (z.1,0,z.2.1.1,z.2.1.2,z.2.2),by fun_prop⟩,
    fun z => (F.faces k z.2.1.1 z.2.1.2 z.2.2 z.1).2.2.2.2.1⟩
def east' : Over (pathBase (upperRight F k)) (pathBase (square F k true)) :=
  ⟨⟨fun z => (z.1,1,z.2),by fun_prop⟩,
    fun z => (F.faces k z.2.1 z.2.2.1 z.2.2.2 z.1).2.2.2.2.2.1⟩

def westMid : Over (box F (pairTarget F k) D) (mid F k) :=
  ⟨⟨fun z => (0,z.1.1,z.1.2,z.2),by fun_prop⟩,fun z =>
    (F.faces k z.1.1 z.1.2 z.2 1).2.1.trans
      (congrArg (fun x => F.sum (x,F.map k z.2)) (F.product k z.1.1 z.1.2).2)⟩
def eastMid : Over (box F D (pairTarget F k)) (mid F k) :=
  ⟨sectionAt _ 1,fun z =>
    (F.faces k z.1 z.2.1 z.2.2 1).2.2.1.trans
      (congrArg (fun x => F.sum (F.map k z.1,x)) (F.product k z.2.1 z.2.2).2)⟩

set_option maxHeartbeats 1200000 in
theorem filling (w : M.Invariance) [IsIso (M.arrow (finish F k))] :
    ∃ a : M.T (pathBase (square F k false)) ⟶ M.T D,
      M.arrow (boxMap F (finish F k) (.id D)) ≫ M.arrow (west F k) ≫ a =
        M.arrow (boxMap F (multiply F k) (.id D)) ≫ loopProduct M F k ∧
      M.arrow (boxMap F (.id D) (finish F k)) ≫ M.arrow (east F k) ≫ a =
        M.arrow (boxMap F (.id D) (multiply F k)) ≫ loopProduct M F k := by
  obtain ⟨b,hb⟩ := extendFace M w (square F k true) 1 (M.arrow (top F k))
  obtain ⟨a,ha⟩ := extendFace M w (square F k false) 1 (M.arrow (seam F k) ≫ b)
  refine ⟨a,?_,?_⟩
  · let i : Over (box F (pairTarget F k) D) (pathBase (upperLeft F k)) :=
      ⟨sectionAt _ 0,fun z => (F.product k (F.mul k z.1) z.2).1⟩
    let j : Over (atTime (upperLeft F k) 1) (atTime (square F k true) 1) :=
      ⟨⟨fun z => (0,z.1.1,z.1.2,z.2),by fun_prop⟩,
        fun z => (F.faces k z.1.1 z.1.2 z.2 1).2.2.2.2.1⟩
    rw [← Category.assoc,arrowSquare M _ (west F k) (westMid F k)
      (face (square F k false) 1) (fun _ => rfl),Category.assoc,ha,← Category.assoc,
      arrowSquare M _ (seam F k) i (west' F k) (fun _ => rfl),Category.assoc]
    symm
    apply restrictProduct M F k w (boxMap F (multiply F k) (.id D)) (upperLeft F k) (fun _ _ => rfl) i (fun _ => rfl)
      (j.thenMap (top F k)) (fun _ => rfl)
    rw [← Category.assoc,arrowSquare M _ (west' F k) j (face (square F k true) 1)
      (fun _ => rfl),Category.assoc,hb,arrowThen]
  · let i : Over (box F D (pairTarget F k)) (pathBase (upperRight F k)) :=
      ⟨sectionAt _ 0,fun z => (F.product k z.1 (F.mul k z.2)).1⟩
    let j : Over (atTime (upperRight F k) 1) (atTime (square F k true) 1) :=
      ⟨sectionAt _ 1,fun z => (F.faces k z.1 z.2.1 z.2.2 1).2.2.2.2.2.1⟩
    rw [← Category.assoc,arrowSquare M _ (east F k) (eastMid F k)
      (face (square F k false) 1) (fun _ => rfl),Category.assoc,ha,← Category.assoc,
      arrowSquare M _ (seam F k) i (east' F k) (fun _ => rfl),Category.assoc]
    symm
    apply restrictProduct M F k w (boxMap F (.id D) (multiply F k)) (upperRight F k) (fun _ _ => rfl) i (fun _ => rfl)
      (j.thenMap (top F k)) (fun z => assocPoint F k z.1 z.2.1 z.2.2)
    rw [← Category.assoc,arrowSquare M _ (east' F k) j (face (square F k true) 1)
      (fun _ => rfl),Category.assoc,hb,arrowThen]

variable (e : H ≌ SH) [MonoidalCategory SH]
local notation "T" => (fun P => e.functor.obj (M.T P))
namespace Comparison
variable {M F e} (c : Comparison M F e)
include c

theorem natR {P Q} (u : Over P Q) (R : Base B) :
    (e.functor.map (M.arrow u) ▷ T R) ≫ (c.ext Q R).hom =
    (c.ext P R).hom ≫ e.functor.map (M.arrow (boxMap F u (.id R))) := by
  have h := c.natural u (.id R)
  have i : M.arrow (.id R) = 𝟙 _ := by unfold Realization.arrow; rw [M.identity,L.map_id]; rfl
  rwa [i,e.functor.map_id,tensorHom_id] at h

theorem natL (P : Base B) {Q R} (v : Over Q R) :
    (T P ◁ e.functor.map (M.arrow v)) ≫ (c.ext P R).hom =
    (c.ext P Q).hom ≫ e.functor.map (M.arrow (boxMap F (.id P) v)) := by
  have h := c.natural (.id P) v
  have i : M.arrow (.id P) = 𝟙 _ := by unfold Realization.arrow; rw [M.identity,L.map_id]; rfl
  rwa [i,e.functor.map_id,id_tensorHom] at h

variable (w : M.Invariance) [IsIso (M.arrow (finish F k))]
include w

theorem loopLeft :
    ((c.unit.hom ≫ e.functor.map (M.arrow (origin F k))) ▷ T D) ≫
      (c.ext D D).hom ≫ e.functor.map (loopProduct M F k) = (λ_ _).hom := by
  obtain ⟨a,ha⟩ := extendFace M w (leftPath F D) 1 (M.arrow (leftEnd F D))
  rw [comp_whiskerRight,Category.assoc,← Category.assoc _ (c.ext D D).hom,
    c.natR,Category.assoc,← e.functor.map_comp,leftTrace M F k w a ha]
  exact c.left D a ha

theorem loopRight :
    (T D ◁ (c.unit.hom ≫ e.functor.map (M.arrow (origin F k)))) ≫
      (c.ext D D).hom ≫ e.functor.map (loopProduct M F k) = (ρ_ _).hom := by
  obtain ⟨a,ha⟩ := extendFace M w (rightPath F D) 1 (M.arrow (rightEnd F D))
  rw [whiskerLeft_comp,Category.assoc,← Category.assoc _ (c.ext D D).hom,
    c.natL,Category.assoc,← e.functor.map_comp,rightTrace M F k w a ha]
  exact c.right D a ha

omit w in
theorem moveR (a : M.T (box F (cyl F k) D) ⟶ M.T D)
    (ha : M.arrow (boxMap F (finish F k) (.id D)) ≫ a =
      M.arrow (boxMap F (multiply F k) (.id D)) ≫ loopProduct M F k) :
    (e.functor.map (loopProduct M F k) ▷ T D) ≫ (c.ext D D).hom ≫
      e.functor.map (loopProduct M F k) =
    (c.ext (box F D D) D).hom ≫ e.functor.map (M.arrow (boxMap F (start F k) (.id D)) ≫ a) := by
  have h : (e.functor.map (inv (M.arrow (finish F k)) ≫ M.arrow (multiply F k)) ▷ T D) ≫
      (c.ext D D).hom ≫ e.functor.map (loopProduct M F k) =
      (c.ext (cyl F k) D).hom ≫ e.functor.map a := by
    apply (cancel_epi (e.functor.map (M.arrow (finish F k)) ▷ T D)).mp
    rw [← Category.assoc,← comp_whiskerRight,← e.functor.map_comp,IsIso.hom_inv_id_assoc,
      ← Category.assoc,c.natR,Category.assoc,← e.functor.map_comp,← ha,
      ← Category.assoc,c.natR,Category.assoc,← e.functor.map_comp]
  have split : e.functor.map (loopProduct M F k) = e.functor.map (M.arrow (start F k)) ≫
      e.functor.map (inv (M.arrow (finish F k)) ≫ M.arrow (multiply F k)) :=
    e.functor.map_comp _ _
  conv_lhs => lhs; rw [split]
  rw [comp_whiskerRight,Category.assoc,h,← Category.assoc,
    c.natR,Category.assoc,← e.functor.map_comp]

omit w in
theorem moveL (a : M.T (box F D (cyl F k)) ⟶ M.T D)
    (ha : M.arrow (boxMap F (.id D) (finish F k)) ≫ a =
      M.arrow (boxMap F (.id D) (multiply F k)) ≫ loopProduct M F k) :
    (T D ◁ e.functor.map (loopProduct M F k)) ≫ (c.ext D D).hom ≫
      e.functor.map (loopProduct M F k) =
    (c.ext D (box F D D)).hom ≫ e.functor.map (M.arrow (boxMap F (.id D) (start F k)) ≫ a) := by
  have h : (T D ◁ e.functor.map (inv (M.arrow (finish F k)) ≫ M.arrow (multiply F k))) ≫
      (c.ext D D).hom ≫ e.functor.map (loopProduct M F k) =
      (c.ext D (cyl F k)).hom ≫ e.functor.map a := by
    apply (cancel_epi (T D ◁ e.functor.map (M.arrow (finish F k)))).mp
    rw [← Category.assoc,← whiskerLeft_comp,← e.functor.map_comp,IsIso.hom_inv_id_assoc,
      ← Category.assoc,c.natL,Category.assoc,← e.functor.map_comp,← ha,
      ← Category.assoc,c.natL,Category.assoc,← e.functor.map_comp]
  have split : e.functor.map (loopProduct M F k) = e.functor.map (M.arrow (start F k)) ≫
      e.functor.map (inv (M.arrow (finish F k)) ≫ M.arrow (multiply F k)) :=
    e.functor.map_comp _ _
  conv_lhs => lhs; rw [split]
  rw [whiskerLeft_comp,Category.assoc,h,← Category.assoc,
    c.natL,Category.assoc,← e.functor.map_comp]

set_option maxHeartbeats 1600000 in
theorem loopAssoc :
    let m := (c.ext D D).hom ≫ e.functor.map (loopProduct M F k)
    (m ▷ T D) ≫ m = (α_ _ _ _).hom ≫ (T D ◁ m) ≫ m := by
  obtain ⟨a,l,r⟩ := filling M F k w
  have westEq := arrowSquare M (boxMap F (start F k) (.id D)) (west F k)
    (assocLeft F D D D) (bottom F k) (fun _ => rfl)
  have eastEq := arrowSquare M (boxMap F (.id D) (start F k)) (east F k)
    (assocRight F D D D) (bottom F k) (fun _ => rfl)
  dsimp only
  rw [comp_whiskerRight,whiskerLeft_comp,Category.assoc,
    Category.assoc (T D ◁ (c.ext D D).hom),c.moveR k _ l,c.moveL k _ r,
    ← Category.assoc _ (M.arrow (west F k)),westEq,Category.assoc (M.arrow (assocLeft F D D D)),
    ← Category.assoc _ (M.arrow (east F k)),eastEq,Category.assoc (M.arrow (assocRight F D D D)),
    e.functor.map_comp (M.arrow (assocLeft F D D D)),
    e.functor.map_comp (M.arrow (assocRight F D D D))]
  simpa only [Category.assoc] using congrArg
    (fun z => z ≫ e.functor.map (M.arrow (bottom F k) ≫ a)) (c.assoc D D D)

omit w c in
def products (c : Comparison M F e) (h : M.Invariance) : Products F M e := by
  letI : ∀ k, IsIso (M.arrow (finish F k)) := finishIso M F h
  exact {
    unit := c.unit
    external := c.ext
    natural := c.natural
    transport := finishIso M F h
    mul := fun n => (c.ext _ _).hom ≫ e.functor.map (loopProduct M F n)
    formula := fun _ => rfl
    left := fun n => c.loopLeft n h
    right := fun n => c.loopRight n h
    assoc := fun n => c.loopAssoc n h
    stable := fun n u hu => productStable M F e c.unit c.ext c.natural n u hu }

end Comparison

omit [MonoidalCategory SH] in
theorem productsOfComparison : reduction := by
  intro B M F e inst c w
  exact ⟨c.products w,rfl,rfl⟩

open OrthogonalComparison OrthogonalSpec ConvolutionSpec HomotopicalAlgebra

omit [MonoidalCategory SH] in
/-- It suffices to construct the geometric comparison for the Day tensor
and its descent, with the fixed prolongation equivalence. -/
theorem ofComparison (w : M.Invariance)
    (build : ∀ [ModelCategory Sp.{0}] [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
      [(cofibrantObjects Sp.{0}).IsMonoidal]
      [MonoidalCategory SH] [SymmetricCategory SH]
      [(CofibrantObject.ι ⋙ orthQ.{0}).Braided]
      (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)),
      weakEquivalences Sp.{0} = orthWeak →
      cofibrations Sp.{0} = LevelSpec.cof LevelSpec.orth →
      (∀ {A B C N : Sp.{0}} (i : A ⟶ B) (j : C ⟶ N),
        PushoutProductSpec.induced (d A C) (d B N) i j (i ⊗ₘ j)) →
      Nonempty (Comparison M F stableComparison)) : Multiplicative F M := by
  obtain ⟨mc,t,s,_,cm,d,_,_,_,maps,hw,hc,_,_,t',s',br,_⟩ := DerivedSmash.result.{0}
  obtain ⟨c⟩ := build d hw hc maps
  refine ⟨stableComparison,mc,t,s,cm,t',s',br,d,hw,hc,maps,?_,⟨c.products w⟩⟩
  exact ⟨Localization.fac _ invertRestriction orthQ⟩

end Exterior
end IndexGeometry.TOP05.ThomFunctor

namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open JointGeometry.Spectra.Specs OrthogonalComparison OrthogonalSpec ConvolutionSpec
open HomotopicalAlgebra Enriched ThomFunctorSpec BottSpaceSpec
open scoped OnePoint

abbrev zeroSpace : Spaces.Objects.{0} := ⟨Triangles.S0,Triangles.sphereSeq.property 0⟩

/-- The representable orthogonal unit is free on the based two-point space.
The generator corresponds to the identity of the zero-dimensional space. -/
def freeUnit (U : Sp.{0}) (s : ∀ n, homSpace.{0} 0 n ≃ₜ U.val.level n)
    (base : ∀ n, s n ⟨∞⟩ = (U.val.level n).point)
    (act : ∀ m n (j : OrthogonalSpec.J m n) k, U.val.act j (s m ⟨k⟩) = s n ⟨compose j k⟩) :
    U ≅ Enriched.F zeroSpace 0 := by
  letI : DiscreteTopology zeroSpace.val := inferInstanceAs (DiscreteTopology (ULift.{0} Bool))
  let p : BasedMap zeroSpace.val (U.val.level 0) :=
    ⟨⟨fun x : ULift.{0} Bool => if x.down then s 0 ⟨unit 0⟩ else (U.val.level 0).point,
      continuous_of_discreteTopology⟩,rfl⟩
  let f : Map U (Enriched.F zeroSpace 0) := {
    level n := ⟨⟨fun z => cell zeroSpace ((s n).symm z).down ⟨true⟩,
      (cellQ zeroSpace).continuous.comp
        ((Homeomorph.ulift.continuous.comp (s n).symm.continuous).prodMk continuous_const)⟩,
      by
        change cell zeroSpace ((s n).symm (U.val.level n).point).down ⟨true⟩ = _
        erw [← base n,Homeomorph.symm_apply_apply]
        exact cellBase _ _ _ (.inl rfl)⟩
    natural := by
      intro m n j z
      obtain ⟨⟨k⟩,rfl⟩ := (s m).surjective z
      change cell zeroSpace ((s n).symm _).down ⟨true⟩ =
        (free 0 zeroSpace).act j (cell zeroSpace ((s m).symm _).down ⟨true⟩)
      erw [act,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
      rfl }
  have hf (n) (j : OrthogonalSpec.J 0 n) : f.level n (s n ⟨j⟩) = cell zeroSpace j ⟨true⟩ := by
    change cell zeroSpace ((s n).symm (s n ⟨j⟩)).down ⟨true⟩ = _
    erw [Homeomorph.symm_apply_apply]
  have hg (n) (j : OrthogonalSpec.J 0 n) : (freeLift p).level n (cell zeroSpace j ⟨true⟩) = s n ⟨j⟩ := by
    change U.val.act j (s 0 ⟨unit 0⟩) = _
    rw [act,compose_unit]
  refine ⟨f,freeLift p,?_,?_⟩
  · apply Map.ext
    funext n
    apply BasedMap.ext
    intro z
    obtain ⟨⟨j⟩,rfl⟩ := (s n).surjective z
    exact (congrArg ((freeLift p).level n) (hf n j)).trans (hg n j)
  · apply Map.ext
    funext n
    apply BasedMap.ext
    intro z
    obtain ⟨⟨j,x⟩,rfl⟩ := (cellQ zeroSpace (a := 0) (b := n)).surjective z
    change ULift.{0} Bool at x
    rcases x with ⟨_|_⟩
    · change f.level n (U.val.act j (U.val.level 0).point) = cell zeroSpace j ⟨false⟩
      rw [U.property.based,(f.level n).point_eq]
      exact (cellBase _ _ _ (.inr rfl)).symm
    · exact (congrArg (f.level n) (hg n j)).trans (hf n j)

variable {B : BU} (M : Realization B)

theorem pointRestriction : Nonempty (M.T (point B) ≅
    L.obj (restriction.obj (Enriched.F zeroSpace 0))) := by
  obtain ⟨S,h,⟨e⟩⟩ := sphere M
  have eq : S = Enriched.S zeroSpace := by
    exact CategoryTheory.ObjectProperty.FullSubcategory.ext h
  obtain ⟨v⟩ := suspensionIso zeroSpace
  exact ⟨e ≪≫ L.mapIso (eqToIso eq ≪≫ v)⟩

theorem derivedUnit [ModelCategory Sp.{0}] [MonoidalCategory Sp.{0}]
    [(cofibrantObjects Sp.{0}).IsMonoidal] [MonoidalCategory SH]
    [(CofibrantObject.ι ⋙ orthQ.{0}).Monoidal]
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n)
    (base : ∀ n, s n ⟨∞⟩ = ((𝟙_ Sp.{0}).val.level n).point)
    (act : ∀ m n (j : OrthogonalSpec.J m n) k, (𝟙_ Sp.{0}).val.act j (s m ⟨k⟩) = s n ⟨compose j k⟩) :
    Nonempty (𝟙_ SH ≅ stableComparison.functor.obj (M.T (point B))) := by
  obtain ⟨v⟩ := pointRestriction M
  let Y := Enriched.F zeroSpace 0
  let a : orthQ ⋙ stableComparison.inverse ≅ restriction ⋙ L :=
    Localization.fac _ invertRestriction orthQ
  let b : 𝟙_ SH ≅ orthQ.obj (𝟙_ Sp.{0}) :=
    Functor.Monoidal.εIso (CofibrantObject.ι ⋙ orthQ.{0})
  exact ⟨b ≪≫ orthQ.mapIso (freeUnit _ s base act) ≪≫
    (stableComparison.counitIso.app (orthQ.obj Y)).symm ≪≫
    stableComparison.functor.mapIso (a.app Y ≪≫ v.symm)⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior

namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec P202.Topology
variable {B : BU} (M : Realization B) (F : BottSystem B) (w : M.Invariance)
variable {P Q : Base B}


def leftTransport (w : M.Invariance) (P : Base B) :
    M.T (box F (point B) P) ≅ M.T P := by
  haveI : IsIso (M.arrow (leftStart F P)) := w _ (sectionWeak _ 0)
  haveI : IsIso (M.arrow (face (leftPath F P) 1)) := w _ (sectionWeak _ 1)
  haveI : IsIso (M.arrow (leftEnd F P)) :=
    w _ (homeomorph_weakHomotopyEquivalence (Homeomorph.uniqueProd Unit P.X))
  exact asIso (M.arrow (leftStart F P)) ≪≫ (asIso (M.arrow (face (leftPath F P) 1))).symm ≪≫
    asIso (M.arrow (leftEnd F P))

theorem leftTransport_eq (w : M.Invariance) (P : Base B)
    (a : M.T (pathBase (leftPath F P)) ⟶ M.T P)
    (ha : M.arrow (face (leftPath F P) 1) ≫ a = M.arrow (leftEnd F P)) :
    (leftTransport M F w P).hom = M.arrow (leftStart F P) ≫ a := by
  haveI : IsIso (M.arrow (face (leftPath F P) 1)) := w _ (sectionWeak _ 1)
  change M.arrow (leftStart F P) ≫ inv (M.arrow (face (leftPath F P) 1)) ≫
    M.arrow (leftEnd F P) = _
  rw [← ha,IsIso.inv_hom_id_assoc]

theorem leftTransport_natural (w : M.Invariance) (u : Over P Q) :
    M.arrow (boxMap F (.id (point B)) u) ≫ (leftTransport M F w Q).hom =
      (leftTransport M F w P).hom ≫ M.arrow u := by
  let i : Over (pathBase (leftPath F P)) (pathBase (leftPath F Q)) :=
    ⟨⟨fun z => (z.1,z.2.1,u.g z.2.2),by fun_prop⟩,
      fun z => congrArg (fun x => F.left (z.1,x)) (u.over z.2.2)⟩
  let j : Over (atTime (leftPath F P) 1) (atTime (leftPath F Q) 1) :=
    ⟨(boxMap F (.id (point B)) u).g, fun z => i.over (1,z)⟩
  obtain ⟨a,ha⟩ := extendFace M w (leftPath F P) 1 (M.arrow (leftEnd F P))
  obtain ⟨b,hb⟩ := extendFace M w (leftPath F Q) 1 (M.arrow (leftEnd F Q))
  rw [leftTransport_eq M F w Q b hb,leftTransport_eq M F w P a ha,
    ← Category.assoc,arrowSquare M _ (leftStart F Q) (leftStart F P) i (fun _ => rfl),
    Category.assoc,Category.assoc]
  congr 1
  haveI : IsIso (M.arrow (face (leftPath F P) 1)) := w _ (sectionWeak _ 1)
  apply (cancel_epi (M.arrow (face (leftPath F P) 1))).mp
  rw [← Category.assoc,arrowSquare M _ i j (face (leftPath F Q) 1) (fun _ => rfl),
    Category.assoc,hb,← Category.assoc _ a,ha]
  exact arrowSquare M _ _ _ _ (fun _ => rfl)


def rightTransport (w : M.Invariance) (P : Base B) :
    M.T (box F P (point B)) ≅ M.T P := by
  haveI : IsIso (M.arrow (rightStart F P)) := w _ (sectionWeak _ 0)
  haveI : IsIso (M.arrow (face (rightPath F P) 1)) := w _ (sectionWeak _ 1)
  haveI : IsIso (M.arrow (rightEnd F P)) :=
    w _ (homeomorph_weakHomotopyEquivalence (Homeomorph.prodUnique P.X Unit))
  exact asIso (M.arrow (rightStart F P)) ≪≫ (asIso (M.arrow (face (rightPath F P) 1))).symm ≪≫
    asIso (M.arrow (rightEnd F P))

theorem rightTransport_eq (w : M.Invariance) (P : Base B)
    (a : M.T (pathBase (rightPath F P)) ⟶ M.T P)
    (ha : M.arrow (face (rightPath F P) 1) ≫ a = M.arrow (rightEnd F P)) :
    (rightTransport M F w P).hom = M.arrow (rightStart F P) ≫ a := by
  haveI : IsIso (M.arrow (face (rightPath F P) 1)) := w _ (sectionWeak _ 1)
  change M.arrow (rightStart F P) ≫ inv (M.arrow (face (rightPath F P) 1)) ≫
    M.arrow (rightEnd F P) = _
  rw [← ha,IsIso.inv_hom_id_assoc]

theorem rightTransport_natural (w : M.Invariance) (u : Over P Q) :
    M.arrow (boxMap F u (.id (point B))) ≫ (rightTransport M F w Q).hom =
      (rightTransport M F w P).hom ≫ M.arrow u := by
  let i : Over (pathBase (rightPath F P)) (pathBase (rightPath F Q)) :=
    ⟨⟨fun z => (z.1,u.g z.2.1,z.2.2),by fun_prop⟩,
      fun z => congrArg (fun x => F.right (z.1,x)) (u.over z.2.1)⟩
  let j : Over (atTime (rightPath F P) 1) (atTime (rightPath F Q) 1) :=
    ⟨(boxMap F u (.id (point B))).g, fun z => i.over (1,z)⟩
  obtain ⟨a,ha⟩ := extendFace M w (rightPath F P) 1 (M.arrow (rightEnd F P))
  obtain ⟨b,hb⟩ := extendFace M w (rightPath F Q) 1 (M.arrow (rightEnd F Q))
  rw [rightTransport_eq M F w Q b hb,rightTransport_eq M F w P a ha,
    ← Category.assoc,arrowSquare M _ (rightStart F Q) (rightStart F P) i (fun _ => rfl),
    Category.assoc,Category.assoc]
  congr 1
  haveI : IsIso (M.arrow (face (rightPath F P) 1)) := w _ (sectionWeak _ 1)
  apply (cancel_epi (M.arrow (face (rightPath F P) 1))).mp
  rw [← Category.assoc,arrowSquare M _ i j (face (rightPath F Q) 1) (fun _ => rfl),
    Category.assoc,hb,← Category.assoc _ a,ha]
  exact arrowSquare M _ _ _ _ (fun _ => rfl)


variable (e : H ≌ SH) [MonoidalCategory SH]
variable (u : 𝟙_ SH ≅ e.functor.obj (M.T (point B)))

def leftExterior (w : M.Invariance) (u : 𝟙_ SH ≅ e.functor.obj (M.T (point B))) (P : Base B) :
    e.functor.obj (M.T (point B)) ⊗ e.functor.obj (M.T P) ≅
      e.functor.obj (M.T (box F (point B) P)) :=
  whiskerRightIso u.symm _ ≪≫ λ_ _ ≪≫ e.functor.mapIso (leftTransport M F w P).symm

def rightExterior (w : M.Invariance) (u : 𝟙_ SH ≅ e.functor.obj (M.T (point B))) (P : Base B) :
    e.functor.obj (M.T P) ⊗ e.functor.obj (M.T (point B)) ≅
      e.functor.obj (M.T (box F P (point B))) :=
  whiskerLeftIso _ u.symm ≪≫ ρ_ _ ≪≫ e.functor.mapIso (rightTransport M F w P).symm

theorem leftExterior_unit (w : M.Invariance) (P : Base B)
    (a : M.T (pathBase (leftPath F P)) ⟶ M.T P)
    (ha : M.arrow (face (leftPath F P) 1) ≫ a = M.arrow (leftEnd F P)) :
    (u.hom ▷ _) ≫ (leftExterior M F e w u P).hom ≫
      e.functor.map (M.arrow (leftStart F P) ≫ a) = (λ_ _).hom := by
  rw [← leftTransport_eq M F w P a ha]
  simp [leftExterior]

theorem rightExterior_unit (w : M.Invariance) (P : Base B)
    (a : M.T (pathBase (rightPath F P)) ⟶ M.T P)
    (ha : M.arrow (face (rightPath F P) 1) ≫ a = M.arrow (rightEnd F P)) :
    (_ ◁ u.hom) ≫ (rightExterior M F e w u P).hom ≫
      e.functor.map (M.arrow (rightStart F P) ≫ a) = (ρ_ _).hom := by
  rw [← rightTransport_eq M F w P a ha]
  simp [rightExterior]


theorem leftExterior_natural (w : M.Invariance) (v : Over P Q) :
    (_ ◁ e.functor.map (M.arrow v)) ≫ (leftExterior M F e w u Q).hom =
    (leftExterior M F e w u P).hom ≫ e.functor.map (M.arrow (boxMap F (.id (point B)) v)) := by
  have h := leftTransport_natural M F w v
  simp only [leftExterior,Iso.trans_hom,whiskerRightIso_hom,Iso.symm_hom,Functor.mapIso_hom,
    Category.assoc,whisker_exchange_assoc,leftUnitor_naturality_assoc]
  rw [← e.functor.map_comp,← e.functor.map_comp]
  congr 3
  symm
  apply (Iso.inv_comp_eq _).mpr
  rw [← Category.assoc,← h,Category.assoc,Iso.hom_inv_id,Category.comp_id]

theorem rightExterior_natural (w : M.Invariance) (v : Over P Q) :
    (e.functor.map (M.arrow v) ▷ _) ≫ (rightExterior M F e w u Q).hom =
    (rightExterior M F e w u P).hom ≫ e.functor.map (M.arrow (boxMap F v (.id (point B)))) := by
  have h := rightTransport_natural M F w v
  simp only [rightExterior,Iso.trans_hom,whiskerLeftIso_hom,Iso.symm_hom,Functor.mapIso_hom,
    Category.assoc,← whisker_exchange_assoc,rightUnitor_naturality_assoc]
  rw [← e.functor.map_comp,← e.functor.map_comp]
  congr 3
  symm
  apply (Iso.inv_comp_eq _).mpr
  rw [← Category.assoc,← h,Category.assoc,Iso.hom_inv_id,Category.comp_id]


theorem pointTransports (w : M.Invariance) :
    leftTransport M F w (point B) = rightTransport M F w (point B) := by
  let a : Over (pathBase (leftPath F (point B))) (point B) :=
    ⟨.const _ (),fun z => (F.units.2 z.1).1.symm⟩
  let b : Over (pathBase (rightPath F (point B))) (point B) :=
    ⟨.const _ (),fun z => (F.units.2 z.1).2.symm⟩
  apply Iso.ext
  rw [leftTransport_eq M F w _ (M.arrow a) (by
        rw [← arrowThen]
        exact congrArg (fun t => M.arrow t) (overExt (fun _ => rfl))),
      rightTransport_eq M F w _ (M.arrow b) (by
        rw [← arrowThen]
        exact congrArg (fun t => M.arrow t) (overExt (fun _ => rfl)))]
  exact arrowSquare M _ _ _ _ (fun _ => rfl)

/-- Both prescriptions for the zero-rank pair give the same exterior map. -/
theorem pointExterior (w : M.Invariance) :
    leftExterior M F e w u (point B) = rightExterior M F e w u (point B) := by
  have h : (u.inv ▷ _) ≫ (λ_ _).hom = (_ ◁ u.inv) ≫ (ρ_ _).hom := by
    apply (cancel_mono u.inv).mp
    rw [Category.assoc,Category.assoc,← leftUnitor_naturality,← rightUnitor_naturality,
      whisker_exchange_assoc,unitors_equal]
  apply Iso.ext
  simp only [leftExterior,rightExterior,pointTransports M F w,Iso.trans_hom,
    whiskerRightIso_hom,whiskerLeftIso_hom,Iso.symm_hom]
  rw [← Category.assoc,h,Category.assoc]

open OrthogonalComparison OrthogonalSpec ConvolutionSpec HomotopicalAlgebra

/-- Exterior comparison in which the two restrictions at the point
are prescribed by the unit transports. -/
structure Normalized (w : M.Invariance) (u : 𝟙_ SH ≅ e.functor.obj (M.T (point B))) where
  ext : ∀ P Q, e.functor.obj (M.T P) ⊗ e.functor.obj (M.T Q) ≅
    e.functor.obj (M.T (box F P Q))
  natural : ∀ {P Q R S} (a : Over P Q) (b : Over R S),
    (e.functor.map (M.arrow a) ⊗ₘ e.functor.map (M.arrow b)) ≫ (ext Q S).hom =
    (ext P R).hom ≫ e.functor.map (M.arrow (boxMap F a b))
  left : ∀ P, ext (point B) P = leftExterior M F e w u P
  right : ∀ P, ext P (point B) = rightExterior M F e w u P
  assoc : ∀ P Q R,
    ((ext P Q).hom ▷ _) ≫ (ext _ _).hom ≫ e.functor.map (M.arrow (assocLeft F P Q R)) =
    (α_ _ _ _).hom ≫ (_ ◁ (ext Q R).hom) ≫ (ext _ _).hom ≫
      e.functor.map (M.arrow (assocRight F P Q R))

def Normalized.toComparison (w : M.Invariance) (c : Normalized M F e w u) : Comparison M F e where
  unit := u
  ext := c.ext
  natural := c.natural
  left P a ha := by rw [c.left]; exact leftExterior_unit M F e u w P a ha
  right P a ha := by rw [c.right]; exact rightExterior_unit M F e u w P a ha
  assoc := c.assoc

end IndexGeometry.TOP05.ThomFunctor.Exterior

namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec HomotopicalAlgebra

variable {B : BU} (M : Realization B) (F : BottSystem B)

/-- Supply the unit from the representable Day unit, retaining both its point
restrictions when constructing the geometric pairing. -/
theorem ofNormalized (w : M.Invariance)
    (build : ∀ [ModelCategory Sp.{0}] [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
      [(cofibrantObjects Sp.{0}).IsMonoidal]
      [MonoidalCategory SH] [SymmetricCategory SH]
      [(CofibrantObject.ι ⋙ orthQ.{0}).Braided]
      (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)),
      weakEquivalences Sp.{0} = orthWeak →
      cofibrations Sp.{0} = LevelSpec.cof LevelSpec.orth →
      (∀ {A B C D : Sp.{0}} (i : A ⟶ B) (j : C ⟶ D),
        PushoutProductSpec.induced (d A C) (d B D) i j (i ⊗ₘ j)) →
      ∀ u : 𝟙_ SH ≅ stableComparison.functor.obj (M.T (point B)),
      Nonempty (Normalized M F stableComparison w u)) : Multiplicative F M := by
  obtain ⟨mc,t,s,_,cm,d,z,base,act,maps,hw,hc,_,_,t',s',br,_⟩ := DerivedSmash.result.{0}
  obtain ⟨u⟩ := derivedUnit M z base act
  obtain ⟨c⟩ := build d hw hc maps u
  let a := Normalized.toComparison M F stableComparison u w c
  refine ⟨stableComparison,mc,t,s,cm,t',s',br,d,hw,hc,maps,?_,⟨a.products w⟩⟩
  exact ⟨Localization.fac _ invertRestriction orthQ⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior

namespace IndexGeometry.TOP05.ThomFunctor.Block
open JointGeometry.Spectra.Specs JointTopology.Bundles.Grass JointTopology.Bundles.Frames
open Topology TopologicalSpace ThomLevels ThomFunctorSpec BottSpaceSpec
open private continuous_kprod_lift_left continuous_kprod_lift_right continuous_to_kification eq_collapse from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

variable {B : BU} {P Q : Base B} {A : Utower} {r s : ℕ}
variable {R : ThomRingSpec.Ring A} {z : C(P.X × Q.X,B.Space)}

variable (h : Compatible R P Q r s z)

def raw (h : Compatible R P Q r s z) :
    Raw P A r → Raw Q A s → level (target P Q z) A (r+s)
  | .inl a, .inl b => mk _ _ _ (a.val.1,b.val.1) (R.mul r s a.val.2 b.val.2)
      (h _ _ _ _ a.property b.property)
  | _, _ => (level _ _ _).point

theorem rawLeft (h : Compatible R P Q r s z) (a b) (ha : infinity P A r a) :
    raw h a b = (level _ _ _).point := by
  rcases a with a|a <;> rcases b with b|b
  · apply q_pt (z := .inl ⟨(_,R.mul r s a.val.2 b.val.2),h _ _ _ _ a.property b.property⟩)
    change a.val.2 = A.pt r at ha
    exact (congrArg (fun t => R.mul r s t b.val.2) ha).trans (R.left _ _ _)
  all_goals rfl

theorem rawRight (h : Compatible R P Q r s z) (a b) (hb : infinity Q A s b) :
    raw h a b = (level _ _ _).point := by
  rcases a with a|a <;> rcases b with b|b
  · apply q_pt (z := .inl ⟨(_,R.mul r s a.val.2 b.val.2),h _ _ _ _ a.property b.property⟩)
    change b.val.2 = A.pt s at hb
    exact (congrArg (R.mul r s a.val.2) hb).trans (R.right _ _ _)
  all_goals rfl

def pair (h : Compatible R P Q r s z) :
    level P A r → level Q A s → level (target P Q z) A (r+s) :=
  Quot.lift (fun a => Quot.lift (raw h a) (fun b c k =>
    (rawRight h a b k.1).trans (rawRight h a c k.2).symm)) (by
      intro a b k
      funext y
      induction y using Quot.inductionOn with
      | _ y => exact (rawLeft h a y k.1).trans (rawLeft h b y k.2).symm)

theorem pairZero (h : Compatible R P Q r s z) (a : level P A r) (b : level Q A s)
    (e : a = (level P A r).point ∨ b = (level Q A s).point) :
    pair h a b = (level _ _ _).point := by
  rcases e with rfl|rfl
  · induction b using Quot.inductionOn with
    | _ b => exact rawLeft h (.inr ()) b trivial
  · induction a using Quot.inductionOn with
    | _ a => exact rawRight h a (.inr ()) trivial

def fillBase (P : Base B) (A : Utower) (r : ℕ) (x : P.X) : Raw P A r → Supported P A r :=
  Sum.elim id (fun _ => ⟨(x,A.pt r),.inl rfl⟩)

theorem fillCont (x : P.X) : Continuous (fillBase P A r x) :=
  continuous_sum_dom.mpr ⟨continuous_id,continuous_const⟩

theorem pairCont (h : Compatible R P Q r s z) :
    Continuous (X := Spaces.product (level P A r) (level Q A s))
      (fun p => pair h p.1 p.2) := by
  have l : IsQuotientMap (q P A r) := isQuotientMap_quot_mk
  have k : IsQuotientMap (q Q A s) := isQuotientMap_quot_mk
  apply continuous_kprod_lift_left l
  apply continuous_kprod_lift_right k
  apply continuous_from_compactlyGenerated
  intro T g
  cases isEmpty_or_nonempty P.X with
  | inl emp =>
    apply (continuous_const (y := (level (target P Q z) A (r+s)).point)).congr
    intro t
    symm
    change raw h (outK (g t).1) (outK (g t).2) = _
    apply rawLeft
    cases outK (g t).1 with
    | inl a => exact isEmptyElim a.val.1
    | inr => trivial
  | inr hp =>
    cases isEmpty_or_nonempty Q.X with
    | inl emp =>
      apply (continuous_const (y := (level (target P Q z) A (r+s)).point)).congr
      intro t
      symm
      change raw h (outK (g t).1) (outK (g t).2) = _
      apply rawRight
      cases outK (g t).2 with
      | inl b => exact isEmptyElim b.val.1
      | inr => trivial
    | inr hq =>
      obtain ⟨x⟩ := hp
      obtain ⟨y⟩ := hq
      let a := fun t => fillBase P A r x (outK (g t).1)
      let b := fun t => fillBase Q A s y (outK (g t).2)
      have ca : Continuous a := (fillCont x).comp (forget.comp g.continuous.fst)
      have cb : Continuous b := (fillCont y).comp (forget.comp g.continuous.snd)
      let d : T → Raw (target P Q z) A (r+s) := fun t =>
        .inl ⟨(((a t).val.1,(b t).val.1),R.mul r s (a t).val.2 (b t).val.2),
          h _ _ _ _ (a t).property (b t).property⟩
      have c : Continuous d := by
        have u := continuous_subtype_val.comp ca
        have v := continuous_subtype_val.comp cb
        have j : Continuous (Y := Spaces.product (A.level r) (A.level s))
            (fun t => ((a t).val.2,(b t).val.2)) :=
          continuous_to_kification (K := T) ⟨_,u.snd.prodMk v.snd⟩
        exact continuous_inl.comp (((u.fst.prodMk v.fst).prodMk
          ((R.cont r s).comp j)).subtype_mk _)
      have cq : Continuous (q (target P Q z) A (r+s)) := continuous_quot_mk
      apply (cq.comp (continuous_to_kification (K := T) ⟨d,c⟩)).congr
      intro t
      change raw h (.inl (a t)) (.inl (b t)) = raw h (outK (g t).1) (outK (g t).2)
      unfold a b
      cases outK (g t).1 with
      | inr => exact rawLeft h _ _ rfl
      | inl p =>
        cases outK (g t).2 with
        | inl => rfl
        | inr => exact rawRight h _ _ rfl

def smashPair (h : Compatible R P Q r s z) :
    BasedMap (smash (level P A r) (level Q A s)) (level (target P Q z) A (r+s)) :=
  ⟨⟨Quot.lift (fun p => pair h p.1 p.2) (fun a b e =>
      (pairZero h _ _ e.1).trans (pairZero h _ _ e.2).symm),
    @continuous_quot_lift (level P A r × level Q A s) _ (compactlyGenerated.{0} _) _
      _ _ _ (pairCont h)⟩,rfl⟩


theorem coords {x : P.X} {N : ℕ} {a : Frame ℂ r N} (ha : At P x a)
    {t : A.level r} (ht : Supports P A r x t) (hn : t ≠ A.pt r) :
    ∃ v, t = A.rep a v := by
  obtain ⟨M,b,w,hb,rfl⟩ := ht.resolve_left hn
  have eq : LinearMap.range a.eval = LinearMap.range b.eval :=
    congrArg Plane.space ((B.tower.emb r).injective (Eq.trans (Eq.symm ha) hb))
  obtain ⟨v,hv⟩ := (show b.eval w ∈ LinearMap.range a.eval from eq.symm ▸
    (show b.eval w ∈ LinearMap.range b.eval from ⟨w,rfl⟩))
  refine ⟨v,?_⟩
  rw [← ThomRing.extend_rep A (Nat.le_add_right M N) b w,
    ← ThomRing.extend_rep A (Nat.le_add_left N M) a v]
  exact ThomRing.equalComplex eq.symm hv.symm

theorem Placed.compatible (p : Placed R P Q r s z) : Compatible R P Q r s z := by
  intro x y t u ht hu
  by_cases et : t = A.pt r
  · subst t
    exact .inl (R.left _ _ _)
  by_cases eu : u = A.pt s
  · subst u
    exact .inl (R.right _ _ _)
  obtain ⟨N,M,L,a,b,c,i,ha,hb,hc,_,mul⟩ := p x y
  obtain ⟨v,rfl⟩ := coords ha ht et
  obtain ⟨w,rfl⟩ := coords hb hu eu
  exact .inr ⟨L,c,_,hc,mul v w⟩

def entry (A : Utower) {x : P.X} {N : ℕ} {a : Frame ℂ r N}
    (ha : At P x a) (v : Std ℂ r) : level P A r :=
  mk P A r x (A.rep a v) (.inr ⟨N,a,v,ha,rfl⟩)

theorem entry_inj {x : P.X} {N : ℕ} {a : Frame ℂ r N} (ha : At P x a) :
    Function.Injective (entry A ha) := by
  intro v w e
  have h : A.rep a v = A.rep a w := congrArg (vector P A r) e
  exact a.inj (congrArg (fun t : Utotal r N => t.vector.val)
    (OnePoint.coe_injective (((A.U r).emb N).injective h)))

theorem pair_entry (h : Compatible R P Q r s z) {x : P.X} {y : Q.X} {N M L : ℕ}
    {a : Frame ℂ r N} {b : Frame ℂ s M} {c : Frame ℂ (r+s) L}
    (ha : At P x a) (hb : At Q y b) (hc : At (target P Q z) (x,y) c)
    (mul : ∀ v w, R.mul r s (A.rep a v) (A.rep b w) = A.rep c (Fin.append v w))
    (v w) : pair h (entry A ha v) (entry A hb w) = entry A hc (Fin.append v w) := by
  have k (d : A.level (r+s)) (hd : Supports (target P Q z) A (r+s) (x,y) d)
      (e : d = A.rep c (Fin.append v w)) :
      mk (target P Q z) A (r+s) (x,y) d hd = entry A hc (Fin.append v w) := by
    subst d
    rfl
  exact k _ (h x y _ _ (.inr ⟨N,a,v,ha,rfl⟩) (.inr ⟨M,b,w,hb,rfl⟩)) (mul v w)

theorem onto (p : Placed R P Q r s z) :
    Function.Surjective (smashPair p.compatible) := by
  intro t
  rcases levelCases t with rfl|⟨⟨x,y⟩,d,hd,rfl⟩
  · exact ⟨_,(smashPair p.compatible).point_eq⟩
  by_cases ed : d = A.pt (r+s)
  · exact ⟨_,(smashPair p.compatible).point_eq.trans
      (q_pt (P := target P Q z) (z := .inl ⟨((x,y),d),hd⟩) ed).symm⟩
  obtain ⟨N,M,L,a,b,c,i,ha,hb,hc,_,mul⟩ := p x y
  obtain ⟨v,rfl⟩ := coords hc hd ed
  let l := fun j => v (Fin.castAdd s j)
  let k := fun j => v (Fin.natAdd r j)
  refine ⟨pairClass (X := level P A r) (Y := level Q A s) (entry A ha l) (entry A hb k),?_⟩
  exact (pair_entry p.compatible ha hb hc mul l k).trans
    (congrArg (entry A hc) Fin.append_castAdd_natAdd)

def input (A : Utower) {x : P.X} {y : Q.X} {N M : ℕ}
    {a : Frame ℂ r N} {b : Frame ℂ s M} (ha : At P x a) (hb : At Q y b)
    (v : Std ℂ (r+s)) : source P Q A r s :=
  pairClass (X := level P A r) (Y := level Q A s)
    (entry A ha (fun j => v (Fin.castAdd s j))) (entry A hb (fun j => v (Fin.natAdd r j)))

theorem source_cases (t : source P Q A r s) :
    t = (source P Q A r s).point ∨
    ∃ (x : P.X) (y : Q.X) (d : A.level r) (e : A.level s)
      (hd : Supports P A r x d) (he : Supports Q A s y e),
    d ≠ A.pt r ∧ e ≠ A.pt s ∧ t = pairClass (X := level P A r) (Y := level Q A s)
      (mk P A r x d hd) (mk Q A s y e he) := by
  induction t using Quot.inductionOn with
  | _ t =>
    obtain ⟨u,v⟩ := t
    by_cases zero : u = (level P A r).point ∨ v = (level Q A s).point
    · exact .inl (Quot.sound ⟨zero,.inl rfl⟩)
    obtain ⟨x,d,hd,rfl⟩ := (levelCases u).resolve_left (fun e => zero (.inl e))
    obtain ⟨y,e,he,rfl⟩ := (levelCases v).resolve_left (fun f => zero (.inr f))
    exact .inr ⟨x,y,d,e,hd,he,fun h => zero (.inl (q_pt (z := .inl ⟨(x,d),hd⟩) h)),
      fun h => zero (.inr (q_pt (z := .inl ⟨(y,e),he⟩) h)),rfl⟩

theorem detect (p : Placed R P Q r s z) (t : source P Q A r s)
    {x : P.X} {y : Q.X} {N M L : ℕ}
    {a : Frame ℂ r N} {b : Frame ℂ s M} {c : Frame ℂ (r+s) L}
    (ha : At P x a) (hb : At Q y b) (hc : At (target P Q z) (x,y) c)
    (mul : ∀ v w, R.mul r s (A.rep a v) (A.rep b w) = A.rep c (Fin.append v w))
    (v : Std ℂ (r+s)) (ht : smashPair p.compatible t = entry A hc v) :
    t = input A ha hb v := by
  have hn : entry A hc v ≠ (level (target P Q z) A (r+s)).point :=
    fun e => ThomRing.rep_ne A c v (congrArg (vector _ _ _) e)
  rcases source_cases t with rfl|⟨x',y',d,e,hd,he,nd,ne,rfl⟩
  · exact (hn (ht.symm.trans (smashPair p.compatible).point_eq)).elim
  have param : (x',y') = (x,y) := by
    let a' : Raw (target P Q z) A (r+s) :=
      .inl ⟨((x',y'),R.mul r s d e),p.compatible _ _ _ _ hd he⟩
    let b' : Raw (target P Q z) A (r+s) :=
      .inl ⟨((x,y),A.rep c v),.inr ⟨L,c,v,hc,rfl⟩⟩
    rcases (eq_collapse (infinity _ _ _) a' b').mp ht with h|h
    · exact congrArg (fun t : Supported (target P Q z) A (r+s) => t.val.1) (Sum.inl.inj h)
    exact (ThomRing.rep_ne A c v h.2).elim
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj param
  obtain ⟨w,rfl⟩ := coords ha hd nd
  obtain ⟨u,rfl⟩ := coords hb he ne
  have ev := entry_inj hc ((pair_entry p.compatible ha hb hc mul w u).symm.trans ht)
  subst v
  unfold input
  simp only [Fin.append_left,Fin.append_right]
  rfl

theorem bijective (p : Placed R P Q r s z) :
    Function.Bijective (smashPair p.compatible) := by
  refine ⟨?_,onto p⟩
  have cancel (t q : source P Q A r s) (ht : t ≠ (source P Q A r s).point)
      (eq : smashPair p.compatible t = smashPair p.compatible q) : t = q := by
    obtain ⟨x,y,d,e,hd,he,nd,ne,rfl⟩ := (source_cases t).resolve_left ht
    obtain ⟨N,M,L,a,b,c,i,ha,hb,hc,_,mul⟩ := p x y
    obtain ⟨w,rfl⟩ := coords ha hd nd
    obtain ⟨u,rfl⟩ := coords hb he ne
    have g := pair_entry p.compatible ha hb hc mul w u
    exact (detect p _ ha hb hc mul _ g).trans (detect p q ha hb hc mul _ (eq.symm.trans g)).symm
  intro t q e
  by_cases ht : t = (source P Q A r s).point
  · by_cases hq : q = (source P Q A r s).point
    · exact ht.trans hq.symm
    exact (cancel q t hq e.symm).symm
  exact cancel t q ht e


open JointTopology.Bundles

theorem planeHaus (r N : ℕ) : T2Space (Plane ℂ r ↑N) := by
  cases r with
  | zero =>
    let := ((Schubert.start ℂ).1 (↑N)).some
    infer_instance
  | succ n => exact (Charts.planesT2 ℂ _ (Nat.succ_pos n)).1 N

theorem blockOnPlanes (r s N M L : ℕ) (i : Fin (N+M) ↪ Fin L) :
    ∃ f : C(Plane ℂ r ↑N × Plane ℂ s ↑M, Plane ℂ (r+s) ↑L),
      ∀ (a : Frame ℂ r N) (b : Frame ℂ s M),
        f (spanMap a,spanMap b) = spanMap (blockFrame i a b) := by
  letI : CompactSpace (Frame ℂ r N) := frameCompact
  letI : CompactSpace (Frame ℂ s M) := frameCompact
  letI := planeHaus r N
  letI := planeHaus s M
  let g : Frame ℂ r N × Frame ℂ s M → Plane ℂ r ↑N × Plane ℂ s ↑M :=
    fun p => (spanMap p.1,spanMap p.2)
  have cg : Continuous g :=
    ((show Continuous (@spanMap ℂ _ r ↑N) from continuous_coinduced_rng).comp continuous_fst).prodMk
      ((show Continuous (@spanMap ℂ _ s ↑M) from continuous_coinduced_rng).comp continuous_snd)
  have sur : Function.Surjective g := by
    intro p
    obtain ⟨a,ha⟩ := Charts.span_surjective p.1
    obtain ⟨b,hb⟩ := Charts.span_surjective p.2
    exact ⟨(a,b),Prod.ext ha hb⟩
  choose k hk using fun t => sur t
  let f := fun p => spanMap (blockFrame i (k p).1 (k p).2)
  have eq (a : Frame ℂ r N) (b : Frame ℂ s M) :
      f (spanMap a,spanMap b) = spanMap (blockFrame i a b) :=
    actBlock_span (coordinateFrame i) (congrArg Prod.fst (hk (spanMap a,spanMap b)))
      (congrArg Prod.snd (hk (spanMap a,spanMap b)))
  refine ⟨⟨f,(cg.isClosedMap.isQuotientMap cg sur).continuous_iff.mpr ?_⟩,eq⟩
  have c : Continuous (fun p : Frame ℂ r N × Frame ℂ s M =>
      actBlock (coordinateFrame i) p.1 p.2) :=
    continuous_actBlock.comp (continuous_const.prodMk continuous_id)
  exact ((show Continuous (@spanMap ℂ _ (r+s) ↑L) from continuous_coinduced_rng).comp c).congr
    (fun p => (eq p.1 p.2).symm)

theorem joined_eq {N M L : ℕ} {i : Fin (N+M) ↪ Fin L}
    {a : Frame ℂ r N} {b : Frame ℂ s M} {c : Frame ℂ (r+s) L} (hc : joined i a b c) :
    c = blockFrame i a b := by
  apply Charts.columns_injective
  suffices e : ∀ v, c.eval v = (blockFrame i a b).eval v from funext fun j => e _
  intro v
  obtain ⟨⟨u,w⟩,rfl⟩ := (appendEquiv (r := r) (s := s)).surjective v
  funext j
  by_cases hj : j < L
  · exact (hc u w ⟨j,hj⟩).trans (blockFrame_spec i a b u w ⟨j,hj⟩).symm
  exact (ThomRing.outside c _ (le_of_not_gt hj)).trans
    (ThomRing.outside _ _ (le_of_not_gt hj)).symm

theorem placement (R : ThomRingSpec.Ring A) {N M : ℕ}
    (f : C(P.X,Plane ℂ r ↑N)) (g : C(Q.X,Plane ℂ s ↑M))
    (hf : ∀ x, P.f x = B.tower.inc r (extendPlane le_top (f x)))
    (hg : ∀ y, Q.f y = B.tower.inc s (extendPlane le_top (g y))) :
    ∃ z : C(P.X × Q.X,B.Space), Placed R P Q r s z := by
  obtain ⟨L,i,m⟩ := R.product r s N M
  obtain ⟨l,hl⟩ := blockOnPlanes r s N M L i
  let z : C(P.X × Q.X,B.Space) :=
    ⟨fun p => B.tower.inc (r+s) (extendPlane le_top (l (f p.1,g p.2))),
      (B.tower.emb _).continuous.comp ((StableGrass.extendCont _ _).comp
        (l.continuous.comp ((f.continuous.comp continuous_fst).prodMk
          (g.continuous.comp continuous_snd))))⟩
  refine ⟨z,?_⟩
  intro x y
  obtain ⟨a,ha⟩ := Charts.span_surjective (f x)
  obtain ⟨b,hb⟩ := Charts.span_surjective (g y)
  obtain ⟨c,hc,hm⟩ := m a b
  refine ⟨N,M,L,a,b,c,i,?_,?_,?_,hc,hm⟩
  · unfold At
    rw [ha,hf]
  · unfold At
    rw [hb,hg]
  · change B.tower.inc (r+s) (extendPlane le_top (l (f x,g y))) = _
    rw [← ha,← hb,hl,joined_eq hc]


open scoped OnePoint
open Set
/-- Compact parameter sets in a finite Grassmann stage admit compact
families covering every vector, including the collapsed section. -/
theorem compactCover (A : Utower) {N : ℕ} (f : C(P.X,Plane ℂ r ↑N))
    (hf : ∀ x, P.f x = B.tower.inc r (extendPlane le_top (f x)))
    (K : CompHaus.{0}) (x : C(K,P.X)) :
    ∃ (D : CompHaus.{0}) (a : C(D,level P A r)),
      (level P A r).point ∈ range a ∧
      ∀ k v h, mk P A r (x k) v h ∈ range a := by
  letI := planeHaus r N
  letI : CompactSpace (Frame ℂ r N) := frameCompact
  letI : T2Space (Frame ℂ r N) := frameHausdorff
  letI := A.haus r N
  letI : T2Space (Utotal r N) := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  letI : LocallyCompactSpace (Utotal r N) := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let S : Set (K × Frame ℂ r N) := {p | spanMap p.2 = f (x p.1)}
  have hs : IsClosed S := isClosed_eq
    ((show Continuous (@spanMap ℂ _ r ↑N) from continuous_coinduced_rng).comp continuous_snd)
    (f.continuous.comp (x.continuous.comp continuous_fst))
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hs.isCompact
  let D := S × OnePoint (Std ℂ r)
  let v : D → A.level r := fun t =>
    (A.U r).inc N (OnePoint.map (fun u => evaluate (t.1.val.2,u)) t.2)
  have cv : Continuous v := ((A.U r).emb N).continuous.comp
    ((properFamily _ (properEvaluation (Models.standard ℂ r N) inferInstance)).comp
      ((continuous_subtype_val.comp continuous_fst).snd.prodMk continuous_snd))
  have supp (t : D) : Supports P A r (x t.1.val.1) (v t) := by
    obtain ⟨a,u⟩ := t
    induction u using OnePoint.rec with
    | infty => exact .inl (A.basedInc r N)
    | coe u =>
      refine .inr ⟨N,a.val.2,u,?_,rfl⟩
      exact (hf (x a.val.1)).trans (congrArg (fun w => B.tower.inc r (extendPlane le_top w))
        (show spanMap a.val.2 = f (x a.val.1) from a.property).symm)
  let d : D → Raw P A r := fun t => .inl ⟨(x t.1.val.1,v t),supp t⟩
  have cd : Continuous d := continuous_inl.comp (((x.continuous.comp
    (continuous_subtype_val.comp continuous_fst).fst).prodMk cv).subtype_mk _)
  let a : C(D ⊕ Unit,level P A r) := ⟨Sum.elim (q P A r ∘ inK ∘ d) (fun _ => (level P A r).point),
    continuous_sum_dom.mpr ⟨(show Continuous (q P A r) from continuous_quot_mk).comp
      (continuous_to_kification (K := CompHaus.of D) ⟨d,cd⟩),continuous_const⟩⟩
  refine ⟨CompHaus.of (D ⊕ Unit),a,⟨.inr (),rfl⟩,?_⟩
  intro k y h
  by_cases hy : y = A.pt r
  · exact ⟨.inr (),(q_pt (P := P) (z := .inl ⟨(x k,y),h⟩) hy).symm⟩
  obtain ⟨b,hb⟩ := Charts.span_surjective (f (x k))
  have e : At P (x k) b := by unfold At; rw [hb,hf]
  obtain ⟨w,rfl⟩ := coords e h hy
  exact ⟨.inl (⟨(k,b),hb⟩,OnePoint.some w),rfl⟩

set_option maxHeartbeats 1600000 in
theorem probeCover (p : Placed R P Q r s z) {N M : ℕ}
    (f : C(P.X,Plane ℂ r ↑N)) (g : C(Q.X,Plane ℂ s ↑M))
    (hf : ∀ x, P.f x = B.tower.inc r (extendPlane le_top (f x)))
    (hg : ∀ y, Q.f y = B.tower.inc s (extendPlane le_top (g y)))
    (K : CompHaus.{0}) (t : C(K,KSpace (Raw (target P Q z) A (r+s)))) :
    ∃ (D : CompHaus.{0}) (a : C(D,source P Q A r s)),
      ∀ k, ∃ d, smashPair p.compatible (a d) = q _ _ _ (t k) := by
  cases isEmpty_or_nonempty (P.X × Q.X) with
  | inl emp =>
    refine ⟨CompHaus.of Unit, .const _ (source P Q A r s).point,fun k => ⟨(),?_⟩⟩
    apply (smashPair p.compatible).point_eq.trans
    symm
    apply q_pt
    change infinity _ _ _ (outK (t k))
    cases outK (t k) with
    | inl a => exact isEmptyElim (show P.X × Q.X from a.val.1)
    | inr => trivial
  | inr hp =>
    obtain ⟨b⟩ := hp
    let xy : C(K,P.X × Q.X) :=
      ⟨fun k => (fillBase (target P Q z) A (r+s) b (outK (t k))).val.1,
        (continuous_subtype_val.comp ((fillCont (P := target P Q z) (A := A) (r := r+s) b).comp (forget.comp t.continuous))).fst⟩
    obtain ⟨D,a,⟨a₀,ha₀⟩,ha⟩ := compactCover A f hf K (ContinuousMap.fst.comp xy)
    obtain ⟨E,c,⟨c₀,hc₀⟩,hc⟩ := compactCover A g hg K (ContinuousMap.snd.comp xy)
    let m : C(D × E,source P Q A r s) :=
      ⟨fun v => pairClass (X := level P A r) (Y := level Q A s) (a v.1) (c v.2),
        @Continuous.comp (D × E) (Spaces.product (level P A r) (level Q A s))
          (source P Q A r s) _ _ _ _ (fun v => pairClass (X := level P A r) (Y := level Q A s) v.1 v.2)
          (@continuous_quot_mk (level P A r × level Q A s) (compactlyGenerated.{0} _) _)
          (continuous_to_kification (K := CompHaus.of (D × E))
            ⟨_,(a.continuous.comp continuous_fst).prodMk (c.continuous.comp continuous_snd)⟩)⟩
    refine ⟨CompHaus.of (D × E),m,?_⟩
    intro k
    have zero : ∃ d, smashPair p.compatible (m d) = (level _ _ _).point :=
      ⟨(a₀,c₀),pairZero p.compatible (a a₀) (c c₀) (.inl ha₀)⟩
    let u := fillBase (target P Q z) A (r+s) b (outK (t k))
    have eq : q _ _ _ (t k) = mk (target P Q z) A (r+s) (xy k) u.val.2 u.property := by
      change q (target P Q z) A (r+s) (inK (outK (t k))) = q (target P Q z) A (r+s) (.inl u)
      unfold u
      cases outK (t k) with
      | inl => rfl
      | inr v =>
        cases v
        exact (q_pt (P := target P Q z) (A := A) (r := r+s)
          (z := .inl ⟨(b,A.pt _),.inl rfl⟩) rfl).symm
    rw [eq]
    by_cases hu : u.val.2 = A.pt (r+s)
    · rw [show mk (target P Q z) A (r+s) (xy k) u.val.2 u.property = _ from
        q_pt (P := target P Q z) (A := A) (r := r+s) (z := .inl u) hu]
      exact zero
    obtain ⟨N',M',L',a',b',c',i,h₁,h₂,h₃,_,hm⟩ := p (xy k).1 (xy k).2
    obtain ⟨v,hv⟩ := coords h₃ u.property hu
    let l := fun j => v (Fin.castAdd s j)
    let j := fun i => v (Fin.natAdd r i)
    obtain ⟨d,hd⟩ := ha k (A.rep a' l) (.inr ⟨N',a',l,h₁,rfl⟩)
    obtain ⟨e,he⟩ := hc k (A.rep b' j) (.inr ⟨M',b',j,h₂,rfl⟩)
    refine ⟨(d,e),?_⟩
    change pair p.compatible (a d) (c e) = _
    change a d = entry A h₁ l at hd
    change c e = entry A h₂ j at he
    rw [hd,he,pair_entry p.compatible h₁ h₂ h₃ hm]
    apply (congrArg (entry A h₃) (show Fin.append l j = v from Fin.append_castAdd_natAdd)).trans
    have same (w : A.level (r+s)) (hw : Supports (target P Q z) A (r+s) (xy k) w)
        (h : w = A.rep c' v) : entry A h₃ v = mk (target P Q z) A (r+s) (xy k) w hw := by
      subst w
      rfl
    exact same _ _ hv

theorem homeoByProbes {X : BasedSpace.{0}} (m : BasedMap X (level P A r))
    (bij : Function.Bijective m)
    (cover : ∀ (K : CompHaus.{0}) (t : C(K,KSpace (Raw P A r))),
      ∃ (D : CompHaus.{0}) (a : C(D,X)), ∀ k, ∃ d, m (a d) = q P A r (t k)) :
    viaHomeo m := by
  have closed : IsClosedMap m := by
    intro S hS
    have hq : IsQuotientMap (q P A r) := isQuotientMap_quot_mk
    apply hq.isClosed_preimage.mp
    refine UCompactlyGeneratedSpace.isClosed fun K t => ?_
    obtain ⟨D,a,ha⟩ := cover K t
    let H : Set (K × D) := {v | q P A r (t v.1) = m (a v.2)}
    have hH : IsClosed H := (levelCG P A r).2 (CompHaus.of (K × D))
      ⟨_,hq.continuous.comp (t.continuous.comp continuous_fst)⟩
      ⟨_,m.hom.continuous.comp (a.continuous.comp continuous_snd)⟩
    have e : t ⁻¹' (q P A r ⁻¹' (m '' S)) =
        Prod.fst '' (H ∩ Prod.snd ⁻¹' (a ⁻¹' S)) := by
      ext k
      constructor
      · rintro ⟨u,hu,eq⟩
        obtain ⟨d,hd⟩ := ha k
        have ed : a d = u := bij.1 (hd.trans eq.symm)
        exact ⟨(k,d),⟨hd.symm,show a d ∈ S from ed.symm ▸ hu⟩,rfl⟩
      · rintro ⟨⟨k,d⟩,⟨h,hs⟩,rfl⟩
        exact ⟨a d,hs,Eq.symm h⟩
    rw [e]
    exact ((hH.inter ((hS.preimage a.continuous).preimage continuous_snd)).isCompact.image
      continuous_fst).isClosed
  exact ⟨(Equiv.ofBijective m bij).toHomeomorphOfContinuousClosed m.hom.continuous closed,
    fun _ => rfl⟩


set_option maxHeartbeats 1000000 in
theorem homeo (p : Placed R P Q r s z) {N M : ℕ}
    (f : C(P.X,Plane ℂ r ↑N)) (g : C(Q.X,Plane ℂ s ↑M))
    (hf : ∀ x, P.f x = B.tower.inc r (extendPlane le_top (f x)))
    (hg : ∀ y, Q.f y = B.tower.inc s (extendPlane le_top (g y))) :
    viaHomeo (smashPair p.compatible) := by
  exact homeoByProbes _ (bijective p) (probeCover p f g hf hg)

theorem vector_pair (h : Compatible R P Q r s z) (a : level P A r) (b : level Q A s) :
    vector (target P Q z) A (r+s) (pair h a b) =
      R.mul r s (vector P A r a) (vector Q A s b) := by
  rcases levelCases a with rfl|⟨x,d,hd,rfl⟩
  · rw [pairZero h _ _ (.inl rfl)]
    exact (R.left _ _ _).symm
  rcases levelCases b with rfl|⟨y,e,he,rfl⟩
  · rw [pairZero h _ _ (.inr rfl)]
    exact (R.right _ _ _).symm
  rfl

theorem natural {P' Q' : Base B} {z' : C(P'.X × Q'.X,B.Space)}
    (h : Compatible R P Q r s z) (h' : Compatible R P' Q' r s z')
    (i : Over P P') (j : Over Q Q') (l : Over (target P Q z) (target P' Q' z'))
    (hl : ∀ x y, l.g (x,y) = (i.g x,j.g y))
    {a : BasedMap (level P A r) (level P' A r)} {b : BasedMap (level Q A s) (level Q' A s)}
    {c : BasedMap (level (target P Q z) A (r+s)) (level (target P' Q' z') A (r+s))}
    (ha : Acts i a) (hb : Acts j b) (hc : Acts l c) (u : level P A r) (v : level Q A s) :
    c (pair h u v) = pair h' (a u) (b v) := by
  rcases levelCases u with rfl|⟨x,d,hd,rfl⟩
  · rw [a.point_eq,pairZero h _ _ (.inl rfl),c.point_eq,pairZero h' _ _ (.inl rfl)]
  rcases levelCases v with rfl|⟨y,e,he,rfl⟩
  · rw [b.point_eq,pairZero h _ _ (.inr rfl),c.point_eq,pairZero h' _ _ (.inr rfl)]
  obtain ⟨_,ea⟩ := ha x d hd
  obtain ⟨_,eb⟩ := hb y e he
  obtain ⟨k,ec⟩ := hc (x,y) _ (h x y d e hd he)
  rw [ea,eb]
  apply ec.trans
  clear ec
  revert k
  rw [hl]
  intro
  rfl

theorem orderedTriple {W : Base B} {t : ℕ}
    {k : C(Q.X × W.X,B.Space)} {l : C((P.X × Q.X) × W.X,B.Space)}
    {m : C(P.X × Q.X × W.X,B.Space)}
    (h : Compatible R P Q r s z) (i : Compatible R Q W s t k)
    (j : Compatible R (target P Q z) W (r+s) t l)
    (n : Compatible R P (target Q W k) r (s+t) m)
    (a : level P A r) (b : level Q A s) (c : level W A t) :
    R.act (finCongr (Nat.add_assoc r s t))
      (vector _ _ _ (pair j (pair h a b) c)) =
    vector _ _ _ (pair n a (pair i b c)) := by
  rw [vector_pair,vector_pair,vector_pair,vector_pair,R.assoc]

/-- Rankwise exterior homeomorphisms for every pair of finite-stage
presentations, all using the ring of the realization's universal spectrum. -/
theorem finiteProducts (M : Realization B) [T2Space B.Space] :
    ∃ (R : ThomRingSpec.Ring M.A)
      (d : ∀ r, BasedMap (suspension (suspension (M.A.level r))) (M.A.level (r+1)))
      (E : Sequential.SequentialSpectrum.{0}),
      M.A.finiteReduction ∧ M.A.blocks ∧ ThomRingSpec.comparison R ∧
      ThomRingSpec.swapHomotopy R ∧ interleaves M.A.level d E ∧
      (∀ r (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
        d r (suspMk _ t (suspMk _ u x)) = ThomRingSpec.shift R r ⟨chart t, chart u⟩ x) ∧
      Nonempty (M.T (universal B) ≅ L.obj E) ∧
      ∀ (P Q : Base B) (r s N J : ℕ) (f : C(P.X,Plane ℂ r ↑N)) (g : C(Q.X,Plane ℂ s ↑J)),
        (∀ x, P.f x = B.tower.inc r (extendPlane le_top (f x))) →
        (∀ y, Q.f y = B.tower.inc s (extendPlane le_top (g y))) →
        ∃ (z : C(P.X × Q.X,B.Space)) (p : Placed R P Q r s z),
          viaHomeo (smashPair p.compatible) := by
  obtain ⟨R,d,E,fr,bl,co,sw,st,line,iso⟩ := Ambient.universalMU M
  refine ⟨R,d,E,fr,bl,co,sw,st,line,iso,?_⟩
  intro P Q r s N J f g hf hg
  obtain ⟨z,p⟩ := placement R f g hf hg
  exact ⟨z,p,homeo p f g hf hg⟩


section Classification
open StableGrass GrassSpec BundleGroup PlaneBundle Transport
variable {X : Type} [TopologicalSpace X] {E G : PlaneBundle ℂ X} {N M L : ℕ}

def blockEmb (j : Emb E N) (k : Emb G M) (i : Fin (N+M) ↪ Fin L) :
    Emb (E.sum G) L where
  i x := (place i).comp (appendEquiv.toLinearMap.comp
    (((j.i x).prodMap (k.i x)).comp (join E G x).symm.toLinearMap))
  inj x := by
    have h : Function.Injective (place (K := ℂ) i) := by
      intro v w e
      funext n
      change Function.extend i v 0 = Function.extend i w 0 at e
      simpa only [i.injective.extend_apply] using congrFun e (i n)
    exact h.comp (appendEquiv.injective.comp
      ((Function.Injective.prodMap (j.inj x) (k.inj x)).comp (join E G x).symm.injective))
  cont := by
    let T := E.sum G
    have h := (parts E G _ (proj_cont T) _).mp (taut T)
    exact (place (K := ℂ) i).continuous_of_finiteDimensional.comp
      ((appendEquiv (K := ℂ) (r := N) (s := M)).toLinearMap.continuous_of_finiteDimensional.comp
        ((j.good _ _ h.1).prodMk (k.good _ _ h.2)))

def Covers (j : Emb E N) (x : X) (a : Frame ℂ r N) :=
  range a.eval = range (fun v => pad (j.i x v))

lemma cutRange {j : Emb E N} {x : X} {a : Frame ℂ r N} (h : Covers j x a) :
    range (fun v => fun n : Fin N => a.eval v n.val) = range (j.i x) := by
  have e : (fun z : ℕ → ℂ => cut N z) '' range a.eval =
      cut N '' range (fun v => pad (j.i x v)) := congrArg (Set.image (cut N)) h
  rw [← range_comp,← range_comp] at e
  have hp : cut N ∘ (fun v => pad (j.i x v)) = j.i x := by
    funext v n
    change pad (j.i x v) n.val = _
    simp [pad]
  rw [hp] at e
  exact e

theorem coversBlock (i : Fin (N+M) ↪ Fin L) {j : Emb E N} {k : Emb G M}
    {x : X} {a : Frame ℂ r N} {b : Frame ℂ s M} (ha : Covers j x a) (hb : Covers k x b) :
    Covers (blockEmb j k i) x (blockFrame i a b) := by
  let l := fun v => fun n : Fin N => a.eval v n.val
  let m := fun v => fun n : Fin M => b.eval v n.val
  have e (v w) : (blockFrame i a b).eval (Fin.append v w) =
      pad (place i (Fin.append (l v) (m w))) := by
    funext n
    by_cases hn : n < L
    · rw [pad,dif_pos hn]
      exact blockFrame_spec i a b v w ⟨n,hn⟩
    rw [ThomRing.outside _ _ (le_of_not_gt hn),pad,dif_neg hn]
  have hl : range l = range (j.i x) := cutRange ha
  have hm : range m = range (k.i x) := cutRange hb
  ext y
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨⟨v,w⟩,rfl⟩ := (appendEquiv (r := r) (s := s)).surjective u
    obtain ⟨v',hv⟩ := (show l v ∈ range (j.i x) by rw [← hl]; exact mem_range_self _)
    obtain ⟨w',hw⟩ := (show m w ∈ range (k.i x) by rw [← hm]; exact mem_range_self _)
    refine ⟨join E G x (v',w'),?_⟩
    let t := join E G x
    change pad (place i (Fin.append (j.i x (t.symm (t (v',w'))).1)
      (k.i x (t.symm (t (v',w'))).2))) = (blockFrame i a b).eval (Fin.append v w)
    rw [LinearEquiv.symm_apply_apply,hv,hw,e]
  · rintro ⟨u,rfl⟩
    obtain ⟨⟨v,w⟩,rfl⟩ := (join E G x).surjective u
    obtain ⟨v',hv⟩ := (show j.i x v ∈ range l by rw [hl]; exact mem_range_self _)
    obtain ⟨w',hw⟩ := (show k.i x w ∈ range m by rw [hm]; exact mem_range_self _)
    refine ⟨Fin.append v' w',?_⟩
    let t := join E G x
    change _ = pad (place i (Fin.append (j.i x (t.symm (t (v,w))).1)
      (k.i x (t.symm (t (v,w))).2)))
    rw [LinearEquiv.symm_apply_apply,e,hv,hw]

lemma changeRank {n : ℕ} (e : n = r) (l : C(X,Plane ℂ n ↑N)) :
    ∃ f : C(X,Plane ℂ r ↑N), ∀ x, (f x).space = (l x).space := by
  subst r
  exact ⟨l,fun _ => rfl⟩

theorem presentation {j : Emb E N} {u : C(X,B.Space)}
    (d : Displays B.tower j r (liftMap B u)) :
    ∃ f : C(X,Plane ℂ r ↑N), ∀ x, u x = B.tower.inc r (extendPlane le_top (f x)) ∧
      ((f x).space : Set (ℕ → ℂ)) = range (fun v => pad (j.i x v)) := by
  have h (x : X) : E.rank x = r := by
    have h : (0 : ℤ) = (E.rank x : ℤ) - r := (d x).1
    omega
  let t : C(X,Level E.rank r) := ⟨fun x => ⟨x,h x⟩,continuous_id.subtype_mk _⟩
  obtain ⟨l,hl⟩ := (@Grassmann.images (Level E.rank r) _ N).1 ℂ (E.part r) (j.level r)
  obtain ⟨f,hf⟩ := changeRank (E.dimension r) (l.comp t)
  refine ⟨f,?_⟩
  intro x
  have e : ((f x).space : Set (ℕ → ℂ)) =
      range (fun v => pad ((j.level r).i (t x) v)) := by
    rw [hf]
    exact congrArg SetLike.coe (Grassmann.imageRange _ hl (t x))
  refine ⟨fromLevel d (t x) (extendPlane le_top (f x)) rfl e,e.trans ?_⟩
  exact (Set.range_comp (f := (atLevel E r (t x)).symm)
    (g := fun v => pad (j.i x v))).trans (by
      rw [(atLevel E r (t x)).symm.surjective.range_eq,Set.image_univ])

end Classification


theorem Presented.pull {P' : Base B} (h : Presented P r) (u : Over P' P) :
    Presented P' r := by
  obtain ⟨N,f,hf⟩ := h
  exact ⟨N,f.comp u.g,fun x => (u.over x).symm.trans (hf _)⟩

theorem compactFactor (P : Base B) (h : Presented P r) :
    ∃ (S : Base B), CompactSpace S.X ∧ Nonempty (Over P S) := by
  obtain ⟨N,f,hf⟩ := h
  letI := planeHaus r N
  letI : CompactSpace (Frame ℂ r N) := frameCompact
  have c : Continuous (@spanMap ℂ _ r ↑N) := continuous_coinduced_rng
  have k : CompactSpace (Plane ℂ r ↑N) := Charts.span_surjective.compactSpace c
  let S : Base B := ⟨Plane ℂ r ↑N,⟨fun t => B.tower.inc r (extendPlane le_top t),
    (B.tower.emb _).continuous.comp (StableGrass.extendCont r N)⟩⟩
  exact ⟨S,k,⟨⟨f,fun x => (hf x).symm⟩⟩⟩

section Restriction
variable {P' Q' : Base B} (u : Over P' P) (v : Over Q' Q)

theorem Placed.pull (p : Placed R P Q r s z) :
    Placed R P' Q' r s (z.comp (onPair u v)) := by
  intro x y
  obtain ⟨N,M,L,a,b,c,i,ha,hb,hc,j,m⟩ := p (u.g x) (v.g y)
  exact ⟨N,M,L,a,b,c,i,(u.over x).symm.trans ha,(v.over y).symm.trans hb,hc,j,m⟩

theorem pullHomotopy (F : BottSystem B) (H : z.Homotopic (box F P Q).f) :
    (z.comp (onPair u v)).Homotopic (box F P' Q').f := by
  have h : (box F P Q).f.comp (onPair u v) = (box F P' Q').f :=
    ContinuousMap.ext (boxMap F u v).over
  exact h ▸ H.comp (.refl (onPair u v))

end Restriction

open StableGrass GrassSpec BundleKSpec
lemma displayRank {X : Type} [TopologicalSpace X] {E : PlaneBundle ℂ X}
    {N : ℕ} {j : Emb E N} {u : C(X,B.Space)}
    (h : Displays B.tower j r (liftMap B u)) (x : X) : E.rank x = r := by
  have e : (0 : ℤ) = (E.rank x : ℤ) - r := (h x).1
  omega

theorem displaySum {X : Type} [TopologicalSpace X] {E G : PlaneBundle ℂ X}
    {N M L : ℕ} {j : Emb E N} {k : Emb G M} (i : Fin (N+M) ↪ Fin L)
    {u v w : C(X,B.Space)}
    (h : Displays B.tower j r (liftMap B u))
    (h' : Displays B.tower k s (liftMap B v))
    (p : ∀ x, ∃ (a : Frame ℂ r N) (b : Frame ℂ s M), Covers j x a ∧ Covers k x b ∧
      w x = B.tower.inc (r+s) (extendPlane le_top (spanMap (blockFrame i a b)))) :
    Classifies B (diff E r + diff G s) w := by
  apply StableGrass.addition B.tower E G r s L (blockEmb j k i)
  intro x
  have hr : (E.sum G).rank x = r+s := (rank_sum E G x).trans
    (congrArg₂ Nat.add (displayRank h x) (displayRank h' x))
  obtain ⟨a,b,ha,hb,hw⟩ := p x
  obtain ⟨t,ht,hs⟩ := reindex B.tower hr.symm (extendPlane le_top (spanMap (blockFrame i a b)))
  refine ⟨?_,t,hw.trans ht,?_⟩
  · change (0 : ℤ) = _
    rw [hr,sub_self]
  · rw [hs]
    exact coversBlock i ha hb

lemma pullDisplay {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {E : PlaneBundle ℂ X} {N : ℕ} {j : Emb E N} {u : C(X,B.Space)}
    (h : Displays B.tower j r (liftMap B u)) (g : C(Y,X)) :
    Displays B.tower (j.pull g) r (liftMap B (u.comp g)) := fun y => h (g y)

lemma classOfDisplay {X : Type} [TopologicalSpace X] {E : PlaneBundle ℂ X}
    {N : ℕ} {j : Emb E N} {u : C(X,B.Space)}
    (h : Displays B.tower j r (liftMap B u)) :
    Classifies B (diff E r) u :=
  ⟨E,r,rfl,N,j,_,h,.refl _⟩

set_option maxHeartbeats 1600000 in
/-- On compact bases, the block target and the given Bott sum classify
the same virtual bundle. The homotopy is obtained after forming the
external direct sum of the two actual displayed embeddings. -/
theorem displayBlock (F : BottSystem B) (R : ThomRingSpec.Ring A)
    (P Q : Base B) [CompactSpace P.X] [CompactSpace Q.X]
    {E : PlaneBundle ℂ P.X} {G : PlaneBundle ℂ Q.X}
    {N M : ℕ} {j : Emb E N} {k : Emb G M}
    (hj : Displays B.tower j r (liftMap B P.f))
    (hk : Displays B.tower k s (liftMap B Q.f)) :
    ∃ (z : C(P.X × Q.X,B.Space)) (p : Placed R P Q r s z),
      Presented P r ∧ Presented Q s ∧ Presented (target P Q z) (r+s) ∧
      viaHomeo (smashPair p.compatible) ∧ z.Homotopic (box F P Q).f := by
  obtain ⟨f,hf⟩ := presentation (B := B) hj
  obtain ⟨g,hg⟩ := presentation (B := B) hk
  obtain ⟨L,i,m⟩ := R.product r s N M
  obtain ⟨l,hl⟩ := blockOnPlanes r s N M L i
  let z : C(P.X × Q.X,B.Space) :=
    ⟨fun p => B.tower.inc (r+s) (extendPlane le_top (l (f p.1,g p.2))),
      (B.tower.emb _).continuous.comp ((StableGrass.extendCont _ _).comp
        (l.continuous.comp ((f.continuous.comp continuous_fst).prodMk
          (g.continuous.comp continuous_snd))))⟩
  have p : Placed R P Q r s z := by
    intro x y
    obtain ⟨a,ha⟩ := Charts.span_surjective (f x)
    obtain ⟨b,hb⟩ := Charts.span_surjective (g y)
    obtain ⟨c,hc,hm⟩ := m a b
    refine ⟨N,M,L,a,b,c,i,?_,?_,?_,hc,hm⟩
    · unfold At
      rw [ha]
      exact (hf x).1
    · unfold At
      rw [hb]
      exact (hg y).1
    · change B.tower.inc (r+s) (extendPlane le_top (l (f x,g y))) = _
      rw [← ha,← hb,hl,joined_eq hc]
  refine ⟨z,p,⟨N,f,fun x => (hf x).1⟩,⟨M,g,fun y => (hg y).1⟩,⟨L,l.comp ⟨fun a : P.X × Q.X => (f a.1,g a.2),
    (f.continuous.comp continuous_fst).prodMk (g.continuous.comp continuous_snd)⟩,fun _ => rfl⟩,
    homeo p f g (fun x => (hf x).1) (fun y => (hg y).1),?_⟩
  have hj' := pullDisplay (B := B) hj (ContinuousMap.fst : C(P.X × Q.X,P.X))
  have hk' := pullDisplay (B := B) hk (ContinuousMap.snd : C(P.X × Q.X,Q.X))
  have hz : Classifies B (diff (E.pullback (ContinuousMap.fst : C(P.X × Q.X,P.X))) r +
      diff (G.pullback (ContinuousMap.snd : C(P.X × Q.X,Q.X))) s) z := by
    apply displaySum i hj' hk'
    rintro ⟨x,y⟩
    obtain ⟨a,ha⟩ := Charts.span_surjective (f x)
    obtain ⟨b,hb⟩ := Charts.span_surjective (g y)
    refine ⟨a,b,?_,?_,?_⟩
    · exact (congrArg (fun t : Plane ℂ r ↑N => (t.space : Set (ℕ → ℂ))) ha).trans (hf x).2
    · exact (congrArg (fun t : Plane ℂ s ↑M => (t.space : Set (ℕ → ℂ))) hb).trans (hg y).2
    · change B.tower.inc (r+s) (extendPlane le_top (l (f x,g y))) = _
      rw [← ha,← hb,hl]
  have hs := F.add _ _ _ _ (classOfDisplay (B := B) hj') (classOfDisplay (B := B) hk')
  have e := ((F.grass (Y := P.X × Q.X)).1.2.2.1 _ _ _ _ hz hs).mp rfl
  exact (ContinuousMap.Homotopic.refl
    (ContinuousMap.snd : C(StableGrass.Target B.tower,B.Space))).comp e

theorem compactCofinal (F : BottSystem B) (R : ThomRingSpec.Ring A)
    (P Q : Base B) [CompactSpace P.X] [CompactSpace Q.X] :
    ∃ (a b : ℕ), ∀ (r s : ℕ), a ≤ r → b ≤ s →
    ∃ (z : C(P.X × Q.X,B.Space)) (p : Placed R P Q r s z),
      Presented P r ∧ Presented Q s ∧ Presented (target P Q z) (r+s) ∧
      viaHomeo (smashPair p.compatible) ∧ z.Homotopic (box F P Q).f := by
  obtain ⟨E,a,N,j,hj⟩ := (F.grass (Y := P.X)).2.2 P.f
  obtain ⟨G,b,M,k,hk⟩ := (F.grass (Y := Q.X)).2.2 Q.f
  refine ⟨a,b,?_⟩
  intro r s hr hs
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨_,_,hj'⟩ := StableGrass.addTriv B.stages hj u
  obtain ⟨_,_,hk'⟩ := StableGrass.addTriv B.stages hk v
  exact displayBlock F R P Q hj' hk'

theorem compactBlock (F : BottSystem B) (R : ThomRingSpec.Ring A)
    (P Q : Base B) [CompactSpace P.X] [CompactSpace Q.X] :
    ∃ (r s : ℕ) (z : C(P.X × Q.X,B.Space)) (p : Placed R P Q r s z),
      Presented P r ∧ Presented Q s ∧
      viaHomeo (smashPair p.compatible) ∧ z.Homotopic (box F P Q).f := by
  obtain ⟨a,b,h⟩ := compactCofinal F R P Q
  obtain ⟨z,p,i,j,_,k,l⟩ := h a b le_rfl le_rfl
  exact ⟨a,b,z,p,i,j,k,l⟩

theorem compactTransport (F : BottSystem B) (M : Realization B) (w : M.Invariance)
    (R : ThomRingSpec.Ring M.A) (P Q : Base B) [CompactSpace P.X] [CompactSpace Q.X] :
    ∃ (r s : ℕ) (z : C(P.X × Q.X,B.Space)) (p : Placed R P Q r s z),
      viaHomeo (smashPair p.compatible) ∧
      Nonempty (M.T (target P Q z) ≅ M.T (box F P Q)) := by
  obtain ⟨r,s,z,p,_,_,h,e⟩ := compactBlock F R P Q
  exact ⟨r,s,z,p,h,ThomFunctor.transport M w (.id _)
    (P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl _)) e⟩

/-- No compactness of either base is needed if both maps factor
through finite Grassmannians. The two output ranks can differ from
the input presentation ranks. -/
theorem boundedCofinal (F : BottSystem B) (R : ThomRingSpec.Ring A)
    (hp : Presented P r) (hq : Presented Q s) :
    ∃ (m n : ℕ), ∀ (a b : ℕ), m ≤ a → n ≤ b →
    ∃ (z : C(P.X × Q.X,B.Space)) (p : Placed R P Q a b z),
      Presented P a ∧ Presented Q b ∧
      viaHomeo (smashPair p.compatible) ∧ z.Homotopic (box F P Q).f := by
  obtain ⟨S,hS,⟨u⟩⟩ := compactFactor P hp
  obtain ⟨T,hT,⟨v⟩⟩ := compactFactor Q hq
  obtain ⟨m,n,c⟩ := compactCofinal F R S T
  refine ⟨m,n,?_⟩
  intro a b ha hb
  obtain ⟨z,p,hs,ht,_,_,h⟩ := c a b ha hb
  have i := hs.pull u
  have j := ht.pull v
  refine ⟨_,Placed.pull u v p,i,j,?_,pullHomotopy u v F h⟩
  obtain ⟨_,f,hf⟩ := i
  obtain ⟨_,g,hg⟩ := j
  exact homeo (Placed.pull u v p) f g hf hg

theorem boundedBlock (F : BottSystem B) (R : ThomRingSpec.Ring A)
    (hp : Presented P r) (hq : Presented Q s) :
    ∃ (a b : ℕ) (z : C(P.X × Q.X,B.Space)) (p : Placed R P Q a b z),
      Presented P a ∧ Presented Q b ∧
      viaHomeo (smashPair p.compatible) ∧ z.Homotopic (box F P Q).f := by
  obtain ⟨m,n,h⟩ := boundedCofinal F R hp hq
  exact ⟨m,n,h m n le_rfl le_rfl⟩

theorem boundedTransport (F : BottSystem B) (M : Realization B) (w : M.Invariance)
    (R : ThomRingSpec.Ring M.A) (hp : Presented P r) (hq : Presented Q s) :
    ∃ (a b : ℕ) (z : C(P.X × Q.X,B.Space)) (p : Placed R P Q a b z),
      viaHomeo (smashPair p.compatible) ∧
      Nonempty (M.T (target P Q z) ≅ M.T (box F P Q)) := by
  obtain ⟨a,b,z,p,_,_,h,e⟩ := boundedBlock F R hp hq
  exact ⟨a,b,z,p,h,ThomFunctor.transport M w (.id _)
    (P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl _)) e⟩


section Transport
open Exterior
variable {F : BottSystem B} (M : Realization B) (w : M.Invariance)
    (D : ContinuousMap.Homotopy z (box F P Q).f)

def sumIso (w : M.Invariance) (D : ContinuousMap.Homotopy z (box F P Q).f) :
    M.T (target P Q z) ≅ M.T (box F P Q) := by
  haveI : IsIso (M.arrow (firstFace D)) := w _ (sectionWeak _ 0)
  haveI : IsIso (M.arrow (lastFace D)) := w _ (sectionWeak _ 1)
  exact asIso (M.arrow (firstFace D)) ≪≫ (asIso (M.arrow (lastFace D))).symm

theorem sumIso_face (w : M.Invariance) (D : ContinuousMap.Homotopy z (box F P Q).f) :
    (sumIso M w D).hom ≫ M.arrow (lastFace D) = M.arrow (firstFace D) := by
  haveI : IsIso (M.arrow (lastFace D)) := w _ (sectionWeak _ 1)
  change (M.arrow (firstFace D) ≫ inv (M.arrow (lastFace D))) ≫ _ = _
  rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]

variable {P' Q' : Base B} (u : Over P' P) (v : Over Q' Q)

theorem sumIso_natural (w : M.Invariance) (D : ContinuousMap.Homotopy z (box F P Q).f)
    (u : Over P' P) (v : Over Q' Q) :
    M.arrow (mapTarget u v z) ≫ (sumIso M w D).hom =
      (sumIso M w (restrictSum D u v)).hom ≫ M.arrow (boxMap F u v) := by
  let i : Over (pathBase (restrictSum D u v).toContinuousMap) (pathBase D.toContinuousMap) :=
    ⟨⟨fun x => (x.1,onPair u v x.2),
      continuous_fst.prodMk ((onPair u v).continuous.comp continuous_snd)⟩,fun _ => rfl⟩
  haveI : IsIso (M.arrow (lastFace D)) := w _ (sectionWeak _ 1)
  apply (cancel_mono (M.arrow (lastFace D))).mp
  rw [Category.assoc,sumIso_face,Category.assoc,
    arrowSquare M (boxMap F u v) _ (lastFace (restrictSum D u v)) i (fun _ => rfl),
    ← Category.assoc,sumIso_face]
  exact arrowSquare M _ _ _ _ (fun _ => rfl)

end Transport

section Suspension
open private lineCoord_mono lineCoord_surj from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels

lemma chartUnique {t u : I} (ht : t ≠ 0) (ht' : t ≠ 1) (hu : u ≠ 0) (hu' : u ≠ 1)
    (e : chart t = chart u) : t = u := by
  exact congrArg Subtype.val (lineCoord_mono.injective
    (a₁ := ⟨t,lt_of_le_of_ne bot_le ht.symm,lt_of_le_of_ne le_top ht'⟩)
    (a₂ := ⟨u,lt_of_le_of_ne bot_le hu.symm,lt_of_le_of_ne le_top hu'⟩) e)

lemma chartOnto (x : ℝ) : ∃ t : I, t ≠ 0 ∧ t ≠ 1 ∧ chart t = x := by
  obtain ⟨t,h⟩ := lineCoord_surj x
  exact ⟨t.val,t.property.1.ne',t.property.2.ne,h⟩

lemma Presented.frame (h : Presented P r) (x : P.X) : ∃ N, ∃ a : Frame ℂ r N, At P x a := by
  obtain ⟨N,f,hf⟩ := h
  obtain ⟨a,e⟩ := Charts.span_surjective (f x)
  exact ⟨N,a,by unfold At; rw [e,hf]⟩

lemma twiceCases (a : twice (level P A r)) :
    a = (twice (level P A r)).point ∨
    ∃ (x : P.X) (v : A.level r) (h : Supports P A r x v) (t u : I),
      t ≠ 0 ∧ t ≠ 1 ∧ u ≠ 0 ∧ u ≠ 1 ∧ v ≠ A.pt r ∧
      a = insert _ t u (mk P A r x v h) := by
  rcases splitSusp _ a with e|⟨t,b,ht,ht',hb,rfl⟩
  · exact .inl e
  rcases splitSusp _ b with e|⟨u,c,hu,hu',hc,rfl⟩
  · exact (hb e).elim
  rcases levelCases c with e|⟨x,v,h,rfl⟩
  · exact (hc e).elim
  exact .inr ⟨x,v,h,t,u,ht,ht',hu,hu',fun e =>
    hc (q_pt (P := P) (A := A) (r := r) (z := .inl ⟨(x,v),h⟩) e),rfl⟩

variable (D : RankModel P A)
lemma stepFrame {x : P.X} {N : ℕ} {a : Frame ℂ r N} (h : At P x a) :
    ∃ (b : Frame ℂ (r+1) (N+1)) (k : At P x b),
    ∀ t u : I, t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ v,
      D.d r (insert _ t u (entry A h v)) =
        entry A k (Fin.cons (⟨chart t,chart u⟩ : ℂ) v) := by
  obtain ⟨b,hb,m⟩ := D.line r N a
  refine ⟨b,Eq.trans h (BottSpace.fixedLine B _ _ hb).symm,?_⟩
  intro t u ht ht' hu hu' v
  exact (m x h t u ht ht' hu hu' v (.inr ⟨N,a,v,h,rfl⟩)).choose_spec

lemma stepSurjAt (hp : Presented P r) (x : P.X) (v : A.level (r+1))
    (h : Supports P A (r+1) x v) (hv : v ≠ A.pt (r+1)) :
    ∃ (t u : I) (y : A.level r) (k : Supports P A r x y),
      D.d r (insert _ t u (mk P A r x y k)) = mk P A (r+1) x v h := by
  obtain ⟨N,a,ha⟩ := hp.frame x
  obtain ⟨b,hb,m⟩ := stepFrame D ha
  obtain ⟨w,rfl⟩ := coords hb h hv
  obtain ⟨t,ht,ht',et⟩ := chartOnto (w 0).re
  obtain ⟨u,hu,hu',eu⟩ := chartOnto (w 0).im
  let l := Fin.tail w
  refine ⟨t,u,A.rep a l,.inr ⟨N,a,l,ha,rfl⟩,?_⟩
  change D.d r (insert _ t u (entry A ha l)) = entry A hb w
  rw [m t u ht ht' hu hu',et,eu,Complex.eta]
  exact congrArg _ (Fin.cons_self_tail w)

lemma entryParam {x y : P.X} {N M : ℕ} {a : Frame ℂ r N} {b : Frame ℂ r M}
    {ha : At P x a} {hb : At P y b} {v w}
    (e : entry A ha v = entry A hb w) : x = y := by
  let l : Raw P A r := .inl ⟨(x,A.rep a v),.inr ⟨N,a,v,ha,rfl⟩⟩
  let m : Raw P A r := .inl ⟨(y,A.rep b w),.inr ⟨M,b,w,hb,rfl⟩⟩
  rcases (eq_collapse (infinity _ _ _) l m).mp e with h|h
  · exact congrArg (fun t : Supported P A r => t.val.1) (Sum.inl.inj h)
  exact (ThomRing.rep_ne A a v h.1).elim

lemma stepInj (hp : Presented P r) : Function.Injective (D.d r) := by
  have nz (a : twice (level P A r)) (h : D.d r a = (level P A (r+1)).point) :
      a = (twice (level P A r)).point := by
    rcases twiceCases a with e|⟨x,v,hv,t,u,i,j,k,l,n,rfl⟩
    · exact e
    obtain ⟨N,d,hd⟩ := hp.frame x
    obtain ⟨b,hb,m⟩ := stepFrame D hd
    obtain ⟨w,rfl⟩ := coords hd hv n
    have e := (m t u i j k l w).symm.trans h
    exact (ThomRing.rep_ne A b _ (congrArg (vector _ _ _) e)).elim
  intro a b h
  rcases twiceCases a with rfl|⟨x,v,hv,t,u,i,j,k,l,n,rfl⟩
  · exact (nz _ (h.symm.trans (D.d r).point_eq)).symm
  rcases twiceCases b with rfl|⟨y,w,hw,t',u',i',j',k',l',n',rfl⟩
  · exact nz _ (h.trans (D.d r).point_eq)
  obtain ⟨N,d,hd⟩ := hp.frame x
  obtain ⟨c,hc,m⟩ := stepFrame D hd
  obtain ⟨p,rfl⟩ := coords hd hv n
  have xy : x = y := by
    obtain ⟨M,f,hf⟩ := hp.frame y
    obtain ⟨g,hg,m'⟩ := stepFrame D hf
    obtain ⟨q,rfl⟩ := coords hf hw n'
    exact entryParam (((m t u i j k l p).symm.trans h).trans (m' t' u' i' j' k' l' q))
  subst y
  obtain ⟨q,rfl⟩ := coords hd hw n'
  have e := entry_inj hc (((m t u i j k l p).symm.trans h).trans (m t' u' i' j' k' l' q))
  have z : (⟨chart t,chart u⟩ : ℂ) = ⟨chart t',chart u'⟩ := congrFun e 0
  have et := chartUnique i j i' j' (congrArg Complex.re z)
  have eu := chartUnique k l k' l' (congrArg Complex.im z)
  have ep : p = q := funext fun i => by simpa using congrFun e i.succ
  subst t'; subst u'; subst q
  rfl


theorem stepOnto (hp : Presented P r) : Function.Surjective (D.d r) := by
  intro a
  rcases levelCases a with rfl|⟨x,v,h,rfl⟩
  · exact ⟨_,(D.d r).point_eq⟩
  by_cases hv : v = A.pt (r+1)
  · exact ⟨_,(D.d r).point_eq.trans (q_pt (P := P) (A := A) (r := r+1)
      (z := .inl ⟨(x,v),h⟩) hv).symm⟩
  obtain ⟨t,u,y,k,e⟩ := stepSurjAt D hp x v h hv
  exact ⟨_,e⟩

theorem stepHomeo (hp : Presented P r) : viaHomeo (D.d r) := by
  apply homeoByProbes (D.d r) ⟨stepInj D hp,stepOnto D hp⟩
  intro K t
  cases isEmpty_or_nonempty P.X with
  | inl emp =>
    refine ⟨CompHaus.of Unit,.const _ (twice (level P A r)).point,fun k => ⟨(),?_⟩⟩
    apply (D.d r).point_eq.trans
    symm
    apply q_pt
    change infinity _ _ _ (outK (t k))
    cases outK (t k) with
    | inl a => exact isEmptyElim (show P.X from a.val.1)
    | inr => trivial
  | inr ne =>
    obtain ⟨b⟩ := ne
    let x : C(K,P.X) :=
      ⟨fun k => (fillBase P A (r+1) b (outK (t k))).val.1,
        (continuous_subtype_val.comp ((fillCont (P := P) (A := A) (r := r+1) b).comp
          (forget.comp t.continuous))).fst⟩
    obtain ⟨N,f,hf⟩ := id hp
    obtain ⟨E,a,⟨d,hd⟩,ha⟩ := compactCover A f hf K x
    let m : C(I × I × E,twice (level P A r)) :=
      ⟨fun v => insert _ v.1 v.2.1 (a v.2.2),
        (continuous_suspMk _).comp (continuous_fst.prodMk
          ((continuous_suspMk _).comp (continuous_snd.fst.prodMk
            (a.continuous.comp continuous_snd.snd))))⟩
    refine ⟨CompHaus.of (I × I × E),m,?_⟩
    intro k
    let u := fillBase P A (r+1) b (outK (t k))
    have eq : q P A (r+1) (t k) = mk P A (r+1) (x k) u.val.2 u.property := by
      change q P A (r+1) (inK (outK (t k))) = q P A (r+1) (.inl u)
      unfold u
      cases outK (t k) with
      | inl => rfl
      | inr v =>
        cases v
        exact (q_pt (P := P) (A := A) (r := r+1)
          (z := .inl ⟨(b,A.pt _),.inl rfl⟩) rfl).symm
    rw [eq]
    by_cases hu : u.val.2 = A.pt (r+1)
    · have em : m (0,0,d) = (twice (level P A r)).point := suspMk_eq_point (.inl rfl)
      exact ⟨(0,0,d),(congrArg (D.d r) em).trans ((D.d r).point_eq.trans
        (q_pt (P := P) (A := A) (r := r+1) (z := .inl u) hu).symm)⟩
    obtain ⟨i,j,y,l,e⟩ := stepSurjAt D hp (x k) _ u.property hu
    obtain ⟨c,hc⟩ := ha k y l
    refine ⟨(i,j,c),?_⟩
    change D.d r (insert _ i j (a c)) = _
    rw [hc,e]

theorem Presented.next (h : Presented P r) : Presented P (r+1) := by
  obtain ⟨N,f,hf⟩ := h
  letI : CompactSpace (Frame ℂ r N) := frameCompact
  letI := planeHaus r N
  have c : Continuous (@spanMap ℂ _ r ↑N) := continuous_coinduced_rng
  choose k hk using fun p : Plane ℂ r ↑N => Charts.span_surjective p
  let g := fun p => spanMap (addFrame (k p))
  have e (a : Frame ℂ r N) : g (spanMap a) = spanMap (addFrame a) :=
    (addFrame_span_iff _ _).mpr (hk _)
  have cg : Continuous g := by
    apply (c.isClosedMap.isQuotientMap c Charts.span_surjective).continuous_iff.mpr
    rw [show g ∘ spanMap = spanMap ∘ (@addFrame ℂ _ r N) from funext e]
    exact continuous_coinduced_rng.comp continuous_addFrame
  refine ⟨N+1,⟨g ∘ f,cg.comp f.continuous⟩,fun x => ?_⟩
  change P.f x = B.tower.inc _ (extendPlane le_top (g (f x)))
  rw [hf]
  exact (congrArg (fun p => B.tower.inc r (extendPlane le_top p)) (hk (f x)).symm).trans
    (BottSpace.fixedLine B _ _ (addFrame_spec _)).symm

theorem Presented.later (h : Presented P r) (k : r ≤ s) : Presented P s := by
  induction k with
  | refl => exact h
  | step _ ih => exact ih.next

end Suspension
end IndexGeometry.TOP05.ThomFunctor.Block

namespace IndexGeometry.TOP05.ThomFunctor.Block
open JointGeometry.Spectra.Specs Topology TopologicalSpace ThomLevels ThomFunctorSpec BottSpaceSpec
open private compactlyGenerated_interval_prod continuous_kprod_lift_left
  continuous_kprod_swap continuous_to_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

section Geometry
variable {X Y Z W : BasedSpace.{0}}

private theorem zeroPair {x : X} {y : Y} (h : x = X.point ∨ y = Y.point) :
    pairClass (X := X) (Y := Y) x y = (smash X Y).point :=
  Quot.sound ⟨h,.inl rfl⟩

private theorem pairQuot (X Y : BasedSpace.{0}) :
    IsQuotientMap (X := Spaces.product X Y) (Y := smash X Y)
      (fun p => pairClass (X := X) (Y := Y) p.1 p.2) :=
  @isQuotientMap_quot_mk (X × Y) (compactlyGenerated.{0} _) _

private def pullTime (X Y : BasedSpace.{0}) (y : Y) : suspension X → suspension (smash X Y) :=
  let f := fun p : I × X => suspMk (smash X Y) p.1 (pairClass (X := X) (Y := Y) p.2 y)
  have h (p : I × X) (k : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point) :
      f p = (suspension (smash X Y)).point :=
    suspMk_eq_point (k.imp_right (Or.imp_right fun e => zeroPair (.inl e)))
  Quot.lift f (fun a b k => (h a k.1).trans (h b k.2).symm)

private def pushTime (X Y : BasedSpace.{0}) (t : I) : smash X Y → smash (suspension X) Y :=
  let f := fun p : X × Y => pairClass (X := suspension X) (Y := Y) (suspMk X t p.1) p.2
  have h (p : X × Y) (k : p.1 = X.point ∨ p.2 = Y.point) :
      f p = (smash (suspension X) Y).point :=
    zeroPair (k.imp_left fun e => suspMk_eq_point (.inr (.inr e)))
  Quot.lift f (fun a b k => (h a k.1).trans (h b k.2).symm)

private theorem slide (hx : IsCGWH X) (Y : BasedSpace.{0}) :
    ∃ e : smash (suspension X) Y ≃ₜ suspension (smash X Y),
      ∀ t x y, e (pairClass (X := suspension X) (Y := Y) (suspMk X t x) y) =
        suspMk _ t (pairClass (X := X) (Y := Y) x y) := by
  letI := hx.1
  letI : UCompactlyGeneratedSpace.{0} (I × X) := compactlyGenerated_interval_prod
  have hq : IsQuotientMap (fun p : I × X => suspMk X p.1 p.2) := isQuotientMap_quot_mk
  let f : BasedMap (smash (suspension X) Y) (suspension (smash X Y)) :=
    Convolution.smashDesc (fun a y => pullTime X Y y a) (by
      apply continuous_kprod_lift_left hq
      apply continuous_from_compactlyGenerated
      intro K g
      have h : Continuous (Y := Spaces.product X Y) (fun k => ((g k).1.2,(g k).2)) :=
        continuous_to_kification (K := K) ⟨_,g.continuous.fst.snd.prodMk g.continuous.snd⟩
      exact (continuous_suspMk _).comp
        (g.continuous.fst.fst.prodMk ((pairQuot X Y).continuous.comp h)))
      (fun y => suspMk_eq_point (.inl rfl)) (by
        intro a
        induction a using Quot.inductionOn with
        | _ p => exact suspMk_eq_point (.inr (.inr (zeroPair (.inr rfl)))))
  let g : BasedMap (suspension (smash X Y)) (smash (suspension X) Y) :=
    suspDesc ⟨fun p => pushTime X Y p.1 p.2,by
      apply (pairQuot X Y).continuous_lift_prod_right
      letI : UCompactlyGeneratedSpace.{0} (I × KSpace (X × Y)) := compactlyGenerated_interval_prod
      have h : Continuous (fun p : I × KSpace (X × Y) => (suspMk X p.1 (outK p.2).1,(outK p.2).2)) :=
        ((continuous_suspMk X).comp (continuous_fst.prodMk (forget.comp continuous_snd).fst)).prodMk
          (forget.comp continuous_snd).snd
      have hc := intoK h
      exact @Continuous.comp (I × KSpace (X × Y)) (Spaces.product (suspension X) Y) _ _ _ _ _ _ (pairQuot (suspension X) Y).continuous hc⟩ (by
        rintro ⟨t,a⟩ h
        change t = 0 ∨ t = 1 ∨ a = (smash X Y).point at h
        rcases h with h|h
        · induction a using Quot.inductionOn with
          | _ p => exact zeroPair (.inl (suspMk_eq_point (.inl h)))
        rcases h with h|rfl
        · induction a using Quot.inductionOn with
          | _ p => exact zeroPair (.inl (suspMk_eq_point (.inr (.inl h))))
        exact zeroPair (.inr rfl))
  refine ⟨⟨⟨f,g,?_,?_⟩,f.hom.continuous,g.hom.continuous⟩,fun _ _ _ => rfl⟩
  · rintro ⟨⟨t,x⟩,y⟩
    rfl
  · rintro ⟨t,⟨x,y⟩⟩
    rfl

private theorem flipPair (X Y : BasedSpace.{0}) :
    ∃ e : smash X Y ≃ₜ smash Y X,
      ∀ x y, e (pairClass (X := X) (Y := Y) x y) = pairClass (X := Y) (Y := X) y x := by
  let f (A B : BasedSpace.{0}) : BasedMap (smash A B) (smash B A) :=
    Convolution.smashDesc (fun x y => pairClass (X := B) (Y := A) y x)
      (@Continuous.comp (Spaces.product A B) (Spaces.product B A) _ _ _ _ _ _ (pairQuot B A).continuous continuous_kprod_swap)
      (fun _ => zeroPair (.inr rfl)) (fun _ => zeroPair (.inl rfl))
  exact ⟨⟨⟨f X Y,f Y X,fun a => Quot.inductionOn a fun _ => rfl,
    fun a => Quot.inductionOn a fun _ => rfl⟩,(f X Y).hom.continuous,(f Y X).hom.continuous⟩,
    fun _ _ => rfl⟩

private theorem changeLeft (m : BasedMap X W) (hm : viaHomeo m) (Y : BasedSpace.{0}) :
    ∃ e : smash X Y ≃ₜ smash W Y,
      ∀ x y, e (pairClass (X := X) (Y := Y) x y) = pairClass (X := W) (Y := Y) (m x) y := by
  obtain ⟨e,h⟩ := hm
  have ep := (h X.point).trans m.point_eq
  let n : BasedMap W X := ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr ep.symm⟩
  let l {A B : BasedSpace.{0}} (k : BasedMap A B) : BasedMap (smash A Y) (smash B Y) :=
    Convolution.smashDesc (fun x y => pairClass (X := B) (Y := Y) (k x) y)
      ((pairQuot B Y).continuous.comp (Convolution.kpMap k (BasedMap.id Y)))
      (fun _ => zeroPair (.inl k.point_eq)) (fun _ => zeroPair (.inr rfl))
  refine ⟨⟨⟨l m,l n,?_,?_⟩,(l m).hom.continuous,(l n).hom.continuous⟩,fun _ _ => rfl⟩
  · rintro ⟨x,y⟩
    exact congrArg (fun t => pairClass (X := X) (Y := Y) t y)
      ((congrArg e.symm (h x).symm).trans (e.symm_apply_apply x))
  · rintro ⟨x,y⟩
    exact congrArg (fun t => pairClass (X := W) (Y := Y) t y)
      ((h (e.symm x)).symm.trans (e.apply_symm_apply x))

private theorem liftOnce (hx : IsCGWH X) (f : BasedMap (smash X Y) Z) (hf : viaHomeo f) :
    ∃ g : BasedMap (smash (suspension X) Y) (suspension Z), viaHomeo g ∧
      ∀ t x y, g (pairClass (X := suspension X) (Y := Y) (suspMk X t x) y) =
        suspMk Z t (f (pairClass (X := X) (Y := Y) x y)) := by
  obtain ⟨l,hl⟩ := slide hx Y
  obtain ⟨e,he⟩ := hf
  let a := suspCongr (X := smash X Y) (Y := Z) e ((he _).trans f.point_eq)
  let g := l.trans a
  have h (t x y) : g (pairClass (X := suspension X) (Y := Y) (suspMk X t x) y) =
        suspMk Z t (f (pairClass (X := X) (Y := Y) x y)) := by
    rw [← he]
    exact congrArg a (hl t x y)
  have p : g (smash (suspension X) Y).point = (suspension Z).point :=
    (h 0 X.point Y.point).trans (suspMk_eq_point (.inl rfl))
  exact ⟨⟨⟨g,g.continuous⟩,p⟩,⟨g,fun _ => rfl⟩,h⟩

private theorem leftStep {V : BasedSpace.{0}} (hx : IsCGWH X)
    (f : BasedMap (smash X Y) Z) (hf : viaHomeo f)
    (a : BasedMap (twice X) W) (ha : viaHomeo a)
    (b : BasedMap (twice Z) V) (hb : viaHomeo b) :
    ∃ g : BasedMap (smash W Y) V, viaHomeo g ∧
      ∀ t u x y, g (pairClass (X := W) (Y := Y) (a (insert X t u x)) y) =
        b (insert Z t u (f (pairClass (X := X) (Y := Y) x y))) := by
  obtain ⟨l,hl⟩ := changeLeft a ha Y
  obtain ⟨m,hm,h⟩ := liftOnce hx f hf
  obtain ⟨n,⟨d,hd⟩,k⟩ := liftOnce (suspension_isCGWH X hx) m hm
  obtain ⟨e,he⟩ := hb
  let g := l.symm.trans (d.trans e)
  have h' (t u x y) : g (pairClass (X := W) (Y := Y) (a (insert X t u x)) y) =
        b (insert Z t u (f (pairClass (X := X) (Y := Y) x y))) := by
    rw [← hl]
    simp only [g,Homeomorph.trans_apply,Homeomorph.symm_apply_apply,he,hd,insert,k,h]
  have p : g (smash W Y).point = V.point := by
    have q := h' 0 0 X.point Y.point
    change g (pairClass (X := W) (Y := Y) (a (twice X).point) Y.point) =
      b (insert Z 0 0 (f (smash X Y).point)) at q
    rw [a.point_eq,f.point_eq] at q
    exact q.trans b.point_eq
  exact ⟨⟨⟨g,g.continuous⟩,p⟩,⟨g,fun _ => rfl⟩,h'⟩

private theorem reverseFactors (f : BasedMap (smash X Y) Z) (hf : viaHomeo f) :
    ∃ g : BasedMap (smash Y X) Z, viaHomeo g ∧
      ∀ x y, g (pairClass (X := Y) (Y := X) y x) = f (pairClass (X := X) (Y := Y) x y) := by
  obtain ⟨e,he⟩ := flipPair Y X
  obtain ⟨l,hl⟩ := hf
  have h (x y) : (e.trans l) (pairClass (X := Y) (Y := X) y x) =
      f (pairClass (X := X) (Y := Y) x y) := (congrArg l (he y x)).trans (hl _)
  exact ⟨⟨⟨e.trans l,(e.trans l).continuous⟩,(h X.point Y.point).trans f.point_eq⟩,
    ⟨e.trans l,fun _ => rfl⟩,h⟩

end Geometry

variable {B : BU} {P Q S T U : Base B} {A : Utower} {r s a : ℕ}
variable {z : C(P.X × Q.X,B.Space)}

theorem liftLeft (D : RankModel P A) (E : RankModel U A)
    (hp : Presented P r) (hu : Presented U a)
    (f : BasedMap (source P Q A r s) (level U A a)) (hf : viaHomeo f) (i : ℕ) :
    ∃ g : BasedMap (source P Q A (r+i) s) (level U A (a+i)), viaHomeo g ∧
      ∀ t x y, g (pairClass (X := level P A (r+i)) (Y := level Q A s)
        (raiseBy D r t x i) y) =
        raiseBy E a t (f (pairClass (X := level P A r) (Y := level Q A s) x y)) i := by
  induction i with
  | zero => exact ⟨f,hf,fun _ _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨g,hg,h⟩ := ih
    obtain ⟨l,hl,k⟩ := leftStep (levelCG P A (r+i)) g hg (D.d _)
      (stepHomeo D (hp.later (Nat.le_add_right r i))) (E.d _)
      (stepHomeo E (hu.later (Nat.le_add_right a i)))
    refine ⟨l,hl,fun t x y => ?_⟩
    simp only [raiseBy,k,h]

theorem liftRight (D : RankModel Q A) (E : RankModel U A)
    (hq : Presented Q s) (hu : Presented U a)
    (f : BasedMap (source P Q A r s) (level U A a)) (hf : viaHomeo f) (j : ℕ) :
    ∃ g : BasedMap (source P Q A r (s+j)) (level U A (a+j)), viaHomeo g ∧
      ∀ u x y, g (pairClass (X := level P A r) (Y := level Q A (s+j))
        x (raiseBy D s u y j)) =
        raiseBy E a u (f (pairClass (X := level P A r) (Y := level Q A s) x y)) j := by
  obtain ⟨l,hl,k⟩ := reverseFactors f hf
  obtain ⟨m,hm,h⟩ := liftLeft (Q := P) (s := r) D E hq hu l hl j
  obtain ⟨n,hn,e⟩ := reverseFactors m hm
  exact ⟨n,hn,fun u x y => by rw [e,h,k]⟩

variable (M : Realization B) {R : ThomRingSpec.Ring M.A}

theorem familyOfPlacement (hp : Presented P r) (hq : Presented Q s)
    (hz : Presented (target P Q z) (r+s)) (p : Placed R P Q r s z) :
    ∃ f : Family M P Q r s z, Ordered M R P Q r s z f ∧ f 0 0 = smashPair p.compatible := by
  have hh : viaHomeo (smashPair p.compatible) := by
    obtain ⟨_,a,ha⟩ := hp
    obtain ⟨_,b,hb⟩ := hq
    exact homeo p a b ha hb
  let E := M.obj (target P Q z)
  choose g hg h using liftRight (M.obj Q) E hq hz (smashPair p.compatible) hh
  choose f hf k using fun i j => liftLeft (M.obj P) E hp
    (hz.later (Nat.le_add_right _ j)) (g j) (hg j) i
  let l : Family M P Q r s z := f
  have init : l 0 0 = smashPair p.compatible := by
    apply BasedMap.ext
    rintro ⟨x,y⟩
    let t : Times := fun _ => (0,0)
    exact (k 0 0 t x y).trans (h 0 t x y)
  refine ⟨l,⟨hf,?_,?_⟩,init⟩
  · rw [init]
    exact fun x y a b ha hb => ⟨p.compatible x y a b ha hb,rfl⟩
  · intro i j t u x y
    rw [init]
    exact (k i j t x _).trans (congrArg (fun b => raiseBy E _ t b i) (h j u x y))

/-- Extract the actual even component, retaining its rank-model type. -/
def component (u : Over S P) (r : ℕ) : BasedMap (level S M.A r) (level P M.A r) :=
  (M.formula u r).choose

theorem componentActs (u : Over S P) (r : ℕ) : Acts u (component M u r) :=
  (M.formula u r).choose_spec.2.2

theorem componentStep (u : Over S P) (r : ℕ) (t v : I) (x : level S M.A r) :
    component M u (r+1) ((M.obj S).d r (insert _ t v x)) =
      (M.obj P).d r (insert _ t v (component M u r x)) := by
  let E := (M.obj S).E.obj
  let G := (M.obj P).E.obj
  have a := (M.obj S).stages
  have b := (M.obj P).stages
  have w : 2*r+1+1 = 2*(r+1) := by omega
  have h : HEq ((M.map u).hom.level (2*r+1+1)) (component M u (r+1)) := by
    rw [w]
    exact (M.formula u _).choose_spec.1
  exact ThomFunctor.square (a r).2.1.symm (b r).2.1.symm
    ((congrArg E.stage w).trans (a _).1).symm ((congrArg G.stage w).trans (b _).1).symm
    (M.formula u r).choose_spec.2.1.symm h.symm (a r).2.2.2.symm (b r).2.2.2.symm
    ((M.map u).hom.commute (2*r+1)) t (suspMk _ v x)

theorem componentRaise (u : Over S P) (r : ℕ) (t : Times) (x : level S M.A r) (i : ℕ) :
    component M u (r+i) (raiseBy (M.obj S) r t x i) =
      raiseBy (M.obj P) r t (component M u r x) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [raiseBy,raiseBy]
    exact (componentStep M u (r+i) _ _ _).trans
      (congrArg (fun y => (M.obj P).d (r+i) (insert _ _ _ y)) ih)

theorem raiseAgree (D : RankModel P A) (x : level P A r) (i : ℕ) (t u : Times)
    (h : ∀ k, k < i → t k = u k) : raiseBy D r t x i = raiseBy D r u x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [raiseBy,raiseBy,h i (by omega),ih (fun k hk => h k (by omega))]

theorem raiseOnto (D : RankModel P A) (hp : Presented P r) (i : ℕ)
    (x : level P A (r+i)) : ∃ (t : Times) (y : level P A r), raiseBy D r t y i = x := by
  induction i with
  | zero => exact ⟨fun _ => (0,0),x,rfl⟩
  | succ i ih =>
    obtain ⟨a,rfl⟩ := stepOnto D (hp.later (Nat.le_add_right r i)) x
    induction a using Quot.inductionOn with
    | _ p =>
      obtain ⟨v,b⟩ := p
      induction b using Quot.inductionOn with
      | _ q =>
        obtain ⟨w,c⟩ := q
        obtain ⟨t,y,e⟩ := ih c
        let u : Times := Function.update t i (v,w)
        have l : u i = (v,w) := Function.update_self ..
        have k : raiseBy D r u y i = c := (raiseAgree D y i u t
          (fun j hj => Function.update_of_ne (ne_of_lt hj) _ _)).trans e
        refine ⟨u,y,?_⟩
        rw [raiseBy,l,k]
        rfl

theorem familyNatural (hp : Presented S r) (hq : Presented T s)
    (u : Over S P) (v : Over T Q) (p : Placed R P Q r s z)
    {f : Family M P Q r s z} {g : Family M S T r s (z.comp (onPair u v))}
    (hf : Ordered M R P Q r s z f) (hg : Ordered M R S T r s _ g)
    (ef : f 0 0 = smashPair p.compatible)
    (eg : g 0 0 = smashPair (Placed.pull u v p).compatible)
    (i j : ℕ) (a : BasedMap (level S M.A (r+i)) (level P M.A (r+i)))
    (b : BasedMap (level T M.A (s+j)) (level Q M.A (s+j)))
    (c : BasedMap (level (target S T (z.comp (onPair u v))) M.A (r+s+j+i))
        (level (target P Q z) M.A (r+s+j+i)))
    (ha : actsAt u a) (hb : actsAt v b) (hc : actsAt (mapTarget u v z) c)
    (x : level S M.A (r+i)) (y : level T M.A (s+j)) :
    c (g i j (pairClass (X := level S M.A (r+i)) (Y := level T M.A (s+j)) x y)) =
      f i j (pairClass (X := level P M.A (r+i)) (Y := level Q M.A (s+j)) (a x) (b y)) := by
  obtain ⟨t,x,rfl⟩ := raiseOnto (M.obj S) hp i x
  obtain ⟨w,y,rfl⟩ := raiseOnto (M.obj T) hq j y
  have e := natural (Placed.pull u v p).compatible p.compatible u v (mapTarget u v z)
    (fun _ _ => rfl) (componentActs M u r) (componentActs M v s)
    (componentActs M (mapTarget u v z) (r+s)) x y
  rw [acts_unique (u := u) ha (componentActs M u _),
    acts_unique (u := v) hb (componentActs M v _),
    acts_unique (u := mapTarget u v z) hc (componentActs M _ _),
    componentRaise,componentRaise,hg.2.2,hf.2.2,componentRaise,componentRaise,eg,ef]
  exact congrArg (fun d => raiseBy (M.obj (target P Q z)) (r+s+j) t
    (raiseBy (M.obj (target P Q z)) (r+s) w d j) i) e

theorem comparisonOfPlacement (F : BottSystem B) (w : M.Invariance)
    (hp : Presented P r) (hq : Presented Q s) (hz : Presented (target P Q z) (r+s))
    (p : Placed R P Q r s z) (D : ContinuousMap.Homotopy z (box F P Q).f) :
    ComparisonAt M F R P Q r s := by
  obtain ⟨f,hf,ef⟩ := familyOfPlacement M hp hq hz p
  refine ⟨z,D,f,sumIso M w D,hp,hq,hz,p,hf,sumIso_face M w D,?_⟩
  intro S T u v
  have h := hz.pull (mapTarget u v z)
  have q := Placed.pull u v p
  obtain ⟨g,hg,eg⟩ := familyOfPlacement M (hp.pull u) (hq.pull v) h q
  exact ⟨g,sumIso M w (restrictSum D u v),q,h,hg,sumIso_face M w _,
    sumIso_natural M w D u v,familyNatural M (hp.pull u) (hq.pull v) u v p hf hg ef eg⟩

theorem compactSource (P : Base B) (h : CompactSpace P.X ∨ ∃ r, Presented P r) :
    ∃ S : Base B, CompactSpace S.X ∧ Nonempty (Over P S) := by
  rcases h with h|⟨r,h⟩
  · exact ⟨P,h,⟨.id P⟩⟩
  exact compactFactor P h

/-- Choose the ambient spectrum and ring only once. The target of each pair
is chosen at its initial ranks and then held fixed in both directions. -/
theorem stabilized : stabilizedSpec := by
  intro B F M w
  letI : T2Space B.Space := B.tower.cw.hausdorff
  obtain ⟨R,d,E,fr,bl,co,sw,st,line,iso⟩ := Ambient.universalMU M
  refine ⟨R,d,E,fr,bl,co,sw,st,line,iso,?_⟩
  intro P Q hp hq
  obtain ⟨S,hS,⟨u⟩⟩ := compactSource P hp
  obtain ⟨T,hT,⟨v⟩⟩ := compactSource Q hq
  obtain ⟨r,s,k⟩ := compactCofinal F R S T
  obtain ⟨z,p,i,j,hz,_,⟨D⟩⟩ := k r s le_rfl le_rfl
  exact ⟨r,s,comparisonOfPlacement M F w (i.pull u) (j.pull v)
    (hz.pull (mapTarget u v z)) (Placed.pull u v p) (restrictSum D u v)⟩


section Consequences
variable {M} {f : Family M P Q r s z}

/-- The initial component of any such family is the quotient block map. -/
theorem Ordered.initial (h : Ordered M R P Q r s z f) (p : Placed R P Q r s z) :
    f 0 0 = smashPair p.compatible := by
  apply BasedMap.ext
  rintro ⟨x,y⟩
  change f 0 0 (pairClass (X := level P M.A r) (Y := level Q M.A s) x y) =
    smashPair p.compatible (pairClass (X := level P M.A r) (Y := level Q M.A s) x y)
  rcases levelCases x with rfl|⟨x,a,ha,rfl⟩
  · erw [zeroPair (X := level P M.A r) (Y := level Q M.A s) (.inl rfl),(f 0 0).point_eq,(smashPair _).point_eq]
    rfl
  rcases levelCases y with rfl|⟨y,b,hb,rfl⟩
  · erw [zeroPair (X := level P M.A r) (Y := level Q M.A s) (.inr rfl),(f 0 0).point_eq,(smashPair _).point_eq]
    rfl
  exact (h.2.1 x y a b ha hb).choose_spec

/-- A single new left line is outermost. -/
theorem Ordered.leftLine (h : Ordered M R P Q r s z f)
    (hp : Presented P r) (hq : Presented Q s) (i j : ℕ) (v w : I)
    (x : level P M.A (r+i)) (y : level Q M.A (s+j)) :
    f (i+1) j (pairClass (X := level P M.A (r+i+1)) (Y := level Q M.A (s+j))
      ((M.obj P).d (r+i) (insert _ v w x)) y) =
    (M.obj (target P Q z)).d (r+s+j+i) (insert _ v w
      (f i j (pairClass (X := level P M.A (r+i)) (Y := level Q M.A (s+j)) x y))) := by
  obtain ⟨t,x,rfl⟩ := raiseOnto (M.obj P) hp i x
  obtain ⟨u,y,rfl⟩ := raiseOnto (M.obj Q) hq j y
  let b : Times := Function.update t i (v,w)
  have l : b i = (v,w) := Function.update_self ..
  have a : ∀ k, k < i → b k = t k := fun k hk => Function.update_of_ne (ne_of_lt hk) _ _
  have e := h.2.2 (i+1) j b u x y
  rw [raiseBy,raiseBy,l,raiseAgree _ _ i b t a,raiseAgree _ _ i b t a] at e
  rw [h.2.2 i j]
  exact e

/-- Inserting a right line moves its two coordinates past all i left
lines, preserving the order within each pair. -/
theorem Ordered.rightLine (h : Ordered M R P Q r s z f)
    (hq : Presented Q s) (i j : ℕ) (t : Times) (v w : I)
    (x : level P M.A r) (y : level Q M.A (s+j)) :
    f i (j+1) (pairClass (X := level P M.A (r+i)) (Y := level Q M.A (s+j+1))
      (raiseBy (M.obj P) r t x i) ((M.obj Q).d (s+j) (insert _ v w y))) =
    raiseBy (M.obj (target P Q z)) (r+s+j+1) t
      ((M.obj (target P Q z)).d (r+s+j) (insert _ v w
        (f 0 j (pairClass (X := level P M.A r) (Y := level Q M.A (s+j)) x y)))) i := by
  obtain ⟨u,y,rfl⟩ := raiseOnto (M.obj Q) hq j y
  let b : Times := Function.update u j (v,w)
  have l : b j = (v,w) := Function.update_self ..
  have a : ∀ k, k < j → b k = u k := fun k hk => Function.update_of_ne (ne_of_lt hk) _ _
  have e := h.2.2 i (j+1) t b x y
  rw [raiseBy,raiseBy,l,raiseAgree _ _ j b u a,raiseAgree _ _ j b u a] at e
  have e' := h.2.2 0 j t u x y
  simp only [raiseBy] at e'
  rw [e']
  exact e

end Consequences
end IndexGeometry.TOP05.ThomFunctor.Block
