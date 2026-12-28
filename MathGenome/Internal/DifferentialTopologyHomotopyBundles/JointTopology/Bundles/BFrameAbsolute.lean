import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameTwistedSigns
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace JointTopology.Bundles.FrameNatural.Twisted
open P202.Cellular P202Specs.Topology CategoryTheory HomologicalComplex
open P202.Homology.CellLocalization JointTopology.Homotopy HObCo.Spec
open C3_10.Spec HCellularCover Stages.FirstGroup
open private connectivity emptyPart empty_carrier from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure Y]
    {E : Type u} [TopologicalSpace E] {f : C(Y,X)} {p : C(E,X)} {n : ℕ}
    {L : System f p n} {a : Points f p} {y : Y} [orig : CWStructure (HCover.Spec.Total y)]
    {A : Subcomplex Y} {R : Lifted A y}

lemma class_cycle (U : C3_7.Model R (coeff L a)) (q : U.co.cycles (n+3)) :
    ClassOf U (n+3) (U.hom.hom.f _ (U.co.iCycles _ q)) (U.co.homologyπ _ q) := by
  refine ⟨cyclesMap U.hom.hom _ q,?_,?_⟩
  · rw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply]
  · rw [← ModuleCat.comp_apply,homologyπ_naturality,ModuleCat.comp_apply]

lemma homologous {K : CochainComplex (ModuleCat.{u} ℤ) ℕ} {m : ℕ}
    (v w : K.cycles (m+1)) (h : K.homologyπ _ v = K.homologyπ _ w) :
    ∃ b, K.d m (m+1) b = K.iCycles _ v - K.iCycles _ w := by
  have hu : K.homologyπ _ (v-w) = 0 := by rw [map_sub,h,sub_self]
  have ex := (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ (K.sc (m+1)) _).mp hu
  change ∃ b, K.d ((ComplexShape.up ℕ).prev (m+1)) (m+1) b =
    K.iCycles (m+1) (v-w) at ex
  rwa [map_sub,ComplexShape.prev_eq' _ (show (ComplexShape.up ℕ).Rel m (m+1) from rfl)] at ex

def idCells (Z : Type u) [TopologicalSpace Z] [CWStructure Z] : CellularMap Z Z :=
  ⟨ContinuousMap.id _,fun _ _ h => h⟩

variable [ConnectedSpace Y] [HCG.Spec.Generated E] [HCG.Spec.Generated X]
abbrev BigCo (L : System f p n) (a : Points f p) (i : ℕ) :=
    LocalSystems.Cochain (X:=TopCat.of Y) (coeff L a) i

def BigSame (L : System f p n) (a : Points f p)
    (v w : BigCo L a (n+3)) : Prop :=
  ∃ t : BigCo L a (n+2), LocalSystems.coboundary (X:=TopCat.of Y) (coeff L a) (n+2) t = v - w

lemma common_class (other : Y) (hp : C1_5.Spec.IsHurewiczFibration.{u,u,u} p)
    (hc : ∀ x, ConnectedThrough (HTransport.Spec.Fiber p x) (n+2))
    (U : C3_7.Model R (coeff L a))
    (Q : HObChange.Spec.Orientation (n+2)) (e : Ori.{u} (n+3))
    (s t : LiftOn f p (stage A (n+3)))
    (v w : U.co.X (n+3)) (hv : U.co.d (n+3) (n+4) v = 0) (hw : U.co.d (n+3) (n+4) w = 0)
    (sv : C3_10.Spec.Realizes U Q e s (U.hom.hom.f _ v)) (tw : C3_10.Spec.Realizes U Q e t (U.hom.hom.f _ w)) :
    BigSame L a (U.z _ v).val (U.z _ w).val := by
  let B := emptyPart Y
  let g := idCells Y
  let L' := induced L g
  let a' : Points (f.comp g.map) p := fun y => a (g.map y)
  have hB : B.carrier = ∅ := empty_carrier
  have h : Set.MapsTo g.map B.carrier A.carrier := by rw [hB];intro x hx; exact False.elim hx
  obtain ⟨_,_,_,_,pr⟩ := C3_10.primary (f.comp g.map) p hp n hc
  obtain ⟨cs,⟨S⟩⟩ := (pr L' a' B other).1
  obtain ⟨W,hW⟩ := @(pr L' a' B other).2 cs S
  obtain ⟨k,hk,hn⟩ := @C3_10.natural Y Y _ _ _ _ _ _ E X _ _ _ _ f p hp n hc L a A B g h y other orig cs R S U W
  have pre : LiftOn (f.comp g.map) p B.carrier := by
    rw [hB]
    exact ⟨⟨fun t => False.elim t.property,continuous_of_discreteTopology⟩,fun t => False.elim t.property⟩
  obtain ⟨α,hα,_⟩ := (hW Q e).2.2.2.2 pre
  have push (s : LiftOn f p (stage A (n+3))) (v : U.co.X (n+3))
      (hv : U.co.d (n+3) (n+4) v = 0)
      (sv : C3_10.Spec.Realizes U Q e s (U.hom.hom.f _ v)) :
      ∃ b : W.co.cycles (n+3), W.co.iCycles _ b = k.f _ v ∧ W.co.homologyπ _ b = α := by
    let q := U.co.cyclesMk v (n+4) ((ComplexShape.up ℕ).next_eq' rfl) hv
    have eq : U.co.iCycles _ q = v := U.co.i_cyclesMk _ _ _ _
    let s' := HObNatural.Spec.pull g h s
    obtain ⟨z,hz⟩ := (hW Q e).2.1 s'
    have hv' := class_cycle U q
    rw [eq] at hv'
    have hc' := hn Q e s _ z _ sv hz hv'
    have hf := hα s' z (by intro w;exact False.elim (show w.val ∈ (∅ : Set Y) from hB ▸ w.property)) hz
    refine ⟨cyclesMap k _ q,?_,?_⟩
    · rw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply,eq]
    · rw [←ModuleCat.comp_apply,←homologyπ_naturality,ModuleCat.comp_apply]
      exact ((hW Q e).2.2.1 _ z hz).2.2.unique hc' hf
  obtain ⟨v',ev,pv⟩ := push s v hv sv
  obtain ⟨w',ew,pw⟩ := push t w hw tw
  obtain ⟨b,hb⟩ := homologous v' w' (pv.trans pw.symm)
  rw [ev,ew] at hb
  have eq := W.dz (n+2) b
  rw [hb,map_sub,hk,hk] at eq
  have dd := congrArg Subtype.val eq.symm
  refine ⟨(W.z _ b).val,?_⟩
  exact dd

section Comparison
open Loop.Obstruction.Naturality ConeGeometry P202Specs.SingularChains
variable [CWStructure X] (V : VBundle ℝ X) (m : V.Metric) {j : ℕ}
    (g : C(Y,X)) (T : System g (projection V m j) n) (b : Points g (projection V m j))

def IsClosedCo {m : ℕ} (z : BigCo L a m) : Prop :=
  LocalSystems.coboundary (X:=TopCat.of Y) (coeff L a) m z = 0

omit [ConnectedSpace Y] [HCG.Spec.Generated E] [HCG.Spec.Generated X] [CWStructure X] in
lemma closed_co (U : C3_7.Model R (coeff L a)) (w : U.co.X (n+3))
    (hw : U.co.d (n+3) (n+4) w = 0) : IsClosedCo (L:=L) (a:=a) (U.z _ w).val := by
  have h := U.dz (n+3) w
  rw [hw,map_zero] at h
  exact congrArg Subtype.val h.symm

def Valid (s : Loop.Section (pullInc (inc V m j) g) (n+2))
    (v : BigCo T b (n+3)) :=
  IsClosedCo (L:=T) (a:=b) v ∧
  (∀ t : Simplex (TopCat.of Y) (n+3), (∀ d, simplexEquiv _ _ t d ∈ skeletonLT Y (n+3)) →
    v t = 0) ∧ ∀ Q, Evaluates V m g T b s Q v


omit [HCG.Spec.Generated X] in
theorem connected (hr : V.rank = j+(n+3))
    (s₀ : Loop.Section (pullInc (inc V m j) g) (n+2)) :
    ∃ z : BigCo T b (n+3), IsClosedCo (L:=T) (a:=b) z ∧
    ∀ s : Loop.Section (pullInc (inc V m j) g) (n+2),
      ∃ w : BigCo T b (n+3), BigSame T b w z ∧ Valid V m g T b s w := by
  let := C1_6.cwGenerated X
  let := CWParacompact.base X
  let y := Classical.choice (inferInstance : Nonempty Y)
  let B := skeletalSubcomplex Y (n+3)
  obtain ⟨_,_,⟨Q⟩,_,pr⟩ := connected_primary V m stiefel hr g
  obtain ⟨cs,⟨S⟩⟩ := (pr T b B y).1
  obtain ⟨W,hW⟩ := @(pr T b B y).2 cs S
  obtain ⟨e,t,ht,he⟩ := ConeGeometry.fundamental.{u} n Q
  obtain ⟨v,hv,hv',_⟩ := relative_obstruction W Q e (hW Q e) (sectionLift V m g s₀)
  refine ⟨(W.z _ v).val,closed_co W v hv,?_⟩
  intro s
  obtain ⟨w,hw,hw',h0,_⟩ := relative_obstruction W Q e (hW Q e) (sectionLift V m g s)
  have same := common_class y (fibration V m j) (connectivity V m stiefel hr)
    W Q e _ _ w v hw hv hw' hv'
  refine ⟨(W.z _ w).val,same,closed_co W w hw,h0,?_⟩
  refine independently V m g hr W s w hw Q ?_
  intro c F
  have hc : c ∉ B.cells (n+3) := by simp [B,skeletalSubcomplex]
  obtain ⟨k,d,i,hk,hi,hv⟩ := oriented_value Q e t ht he W _ w hw hw' ⟨c,hc⟩
  exact move_constant g T Q i hi (chart_transport V m g s c F k hk) _ hv
end Comparison

end JointTopology.Bundles.FrameNatural.Twisted
end
