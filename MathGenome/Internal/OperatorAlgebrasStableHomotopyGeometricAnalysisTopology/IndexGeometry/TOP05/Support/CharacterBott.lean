import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CharacterBott
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CharacterOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.KuRelativeTensor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_4
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular P202Specs.CupProduct
open scoped unitInterval
namespace IndexGeometry.TOP05.CharacterBott
open CharacterSpec ChernSpec PeriodicTheory
open BottSpec (S2)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

open private compact_meets_finitely_many_cells from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology

private theorem finite_cells (X : Type) [TopologicalSpace X] [CompactSpace X] [CWStructure X] :
    Finite (KuTensor.Cells.Idx X) := by
  apply Set.finite_univ_iff.mp
  apply (compact_meets_finitely_many_cells (Set.univ : Set X) isCompact_univ).subset
  intro d _
  exact ⟨_,Set.mem_univ _,⟨⟨0,Metric.mem_ball_self (by norm_num)⟩,rfl⟩⟩

private theorem product_cells (X : Type) [TopologicalSpace X] [CompactSpace X]
    (h : Nonempty (CWStructure X)) (k : Nonempty (CWStructure S2)) :
    Nonempty (CWStructure (X × S2)) := by
  let := h.some
  let := k.some
  let := finite_cells X
  let := finite_cells S2
  exact ⟨KuRelativeTensor.productCW X S2⟩

private theorem arc_surj : Function.Surjective CharacterOrientation.arc := by
  intro z
  induction z using Quot.inductionOn with
  | h a =>
    obtain ⟨t,x⟩ := a
    rcases x with ⟨⟩|⟨⟩
    · exact ⟨t,rfl⟩
    · have h : CharacterOrientation.arc 0 = Loop.point := suspMk_eq_point (.inl rfl)
      exact ⟨0,h.trans (suspMk_eq_point (X := S0) (t := t)
        (x := S0.point) (.inr (.inr rfl))).symm⟩

section
variable (ν : QRing)
open CategoryTheory in
private theorem pb_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y,Z)) (f : C(X,Y)) (x : Q Z) :
    pb ν f (pb ν g x) = pb ν (g.comp f) x := by
  let := (ν.ring (TopCat.of X)).gradedRing
  let := (ν.ring (TopCat.of Y)).gradedRing
  let := (ν.ring (TopCat.of Z)).gradedRing
  let := (ν.ring (TopCat.of X)).algebra
  let := (ν.ring (TopCat.of Y)).algebra
  let := (ν.ring (TopCat.of Z)).algebra
  unfold pb
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | of n a =>
    rw [ν.pullback_homogeneous,ν.pullback_homogeneous,ν.pullback_homogeneous]
    change _ = DirectSum.of _ _ (hPullback ℚ (TopCat.ofHom f ≫ TopCat.ofHom g) n a)
    simp only [hPullback,op_comp,Functor.map_comp]
    rfl
private theorem pb_times (ν : QRing) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (a b : Q Y) : pb ν f (times ν a b) = times ν (pb ν f a) (pb ν f b) := by
  let := (ν.ring (TopCat.of X)).gradedRing
  let := (ν.ring (TopCat.of Y)).gradedRing
  exact map_mul (ν.pullback _) _ _


private def pairLoops (X : Type) [TopologicalSpace X] : C(Loop × (Loop × X),Loop × Loop) :=
  ⟨fun p => (p.1,p.2.1),by fun_prop⟩

private def rearrange (X : Type) [TopologicalSpace X] (F : C(Loop × Loop,S2)) :
    C(Loop × (Loop × X),X × S2) :=
  ⟨fun p => (p.2.2,F (p.1,p.2.1)),by fun_prop⟩

private theorem ordered (X : Type) [TopologicalSpace X] (F : C(Loop × Loop,S2))
    (u : Q Loop) (b : Q S2) (x : Q X) (hb : pb ν F b = box ν u u) :
    pb ν (rearrange X F) (times ν (pb ν ContinuousMap.snd b) (pb ν ContinuousMap.fst x)) =
      box ν u (box ν u x) := by
  have eq : (ContinuousMap.snd.comp (rearrange X F)) = F.comp (pairLoops X) := rfl
  rw [pb_times,pb_comp,pb_comp,eq,← pb_comp,hb]
  unfold box
  rw [pb_times,pb_times,pb_comp,pb_comp,pb_comp,pb_comp]
  let := (ν.ring (TopCat.of (Loop × (Loop × X)))).gradedRing
  unfold times
  exact mul_assoc _ _ _

end

/-- Pull back the quotient identity along the inverse chart before using
naturality. This only evaluates the character on the product and suspensions. -/
theorem double_suspension : CharacterBottSpec.double_suspension := by
  let ν := Top03Specs.AbsoluteProductAlgebra.cupRing ℚ
  intro u hu
  obtain ⟨μ,F,hF,hβ⟩ := CharacterOrientation.orientation u hu
  refine ⟨μ,?_⟩
  intro t a ht ha X c d c' d' _ e he z h k f g hf _ hg _
  obtain ⟨j,hj⟩ := ha.2.2.2
  have l := product_cells X h j
  let P := BottProductSpec.wedge X.point
  obtain ⟨A,_,hA,H⟩ := he
  let : CompactSpace (BundleKSpec.suspended 2 X) := c'
  let : T2Space (BundleKSpec.suspended 2 X) := d'
  let : CompactSpace (Products.space P) := A.compactSpace
  let : T2Space (Products.space P) := A.t2Space
  let i : C(suspension (suspension X),Products.space P) := ⟨A,A.continuous⟩
  let π : C(X × S2,Products.space P) := GluingSpec.collapse P.sub P.closed
  let q : C(X × S2,suspension (suspension X)) := (⟨A.symm,A.symm.continuous⟩ : C(Products.space P,suspension (suspension X))).comp π
  let p₁ : C(X × S2,X) := ContinuousMap.fst
  let p₂ : C(X × S2,S2) := ContinuousMap.snd
  obtain ⟨w,hw,hw'⟩ := H (Products.pb i) (Products.pb p₁) (Products.pb p₂)
    (Products.pb π) (Products.pb_of i) (Products.pb_of p₁) (Products.pb_of p₂)
    (Products.pb_of π) z
  have iq : i.comp q = π := by
    apply ContinuousMap.ext
    intro v
    exact A.apply_symm_apply (π v)
  have pull : Products.pb q (e z).val =
      t _ (Products.pb p₂ BottSpec.beta) (Products.pb p₁ z.val) := by
    have comp := Products.pb_comp q i w.val
    rw [iq] at comp
    exact (congrArg (Products.pb q) hw).trans (comp.trans (hw'.trans (ht.comm _ _)))
  have sq : g.comp ((ContinuousMap.id Loop).prodMap f) = q.comp (rearrange X F) := by
    apply ContinuousMap.ext
    rintro ⟨s,r,x⟩
    obtain ⟨s,rfl⟩ := arc_surj s
    obtain ⟨r,rfl⟩ := arc_surj r
    apply A.injective
    change A (g (suspMk S0 s (Sum.inl ()),f (suspMk S0 r (Sum.inl ()),x))) =
      A (A.symm (π (x,F (suspMk S0 s (Sum.inl ()),suspMk S0 r (Sum.inl ())))))
    rw [hf,hg,hA,A.apply_symm_apply,hF]
    rfl
  rw [sq,← pb_comp,← ha.2.2.1 l k q _ (Products.pb_of q),pull,
    (ha.2.1 _ l).2.2,ha.2.2.1 l j p₂ _ (Products.pb_of p₂),
    ha.2.2.1 l h p₁ _ (Products.pb_of p₁)]
  exact ordered ν X F u _ _ (hβ _ hj)

end IndexGeometry.TOP05.CharacterBott
