import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_17
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_15
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_16
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_6
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointTopology.Homotopy JointTopology.Homotopy.HHopf Topology P202Specs.Topology
open JointGeometry.StableExact JointGeometry.RelativeExcision.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05
namespace FirstStem
open HopfSpec FirstStemSpec
open WhiteheadSpec (base)
open private sphereIdentityLoop_eq_point sphereIdentityLoop_surj_or_point sphereIdentityLoop_fibers
  sphereStageCW sphereStageCW_space sphereStageCW_connectivity from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
open private pull_homotopy from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_1
open private rotatePole from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev D := stablePiDiagram sphereSpectrum.{0} 1
abbrev A (n : ℕ) := sphereSpectrum.{0}.stage n
abbrev Q (n : ℕ) := sphereIdentityLoop.{0} n

lemma range (n : ℕ) (hn : 1 ≤ n) :
    Function.Surjective (D.map (homOfLE (Nat.le_succ n))) ∧
    (2 ≤ n → Function.Injective (D.map (homOfLE (Nat.le_succ n)))) := by
  unfold D stablePiDiagram
  rw [Functor.ofSequence_map_homOfLE_succ]
  let X := A (tailStart 1 + n)
  let k := excessDegree 1 + n
  let f := fun a : HomotopyGroup.Pi (k + 2) X X.point =>
      piMap (BasedMap.id (suspension X)) (k + 1) (suspendPi X k a)
  have he : f = suspendPositive X (k+1) := by
    funext a
    refine Quotient.inductionOn a fun g => ?_
    exact congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
  change Function.Surjective f ∧ (2 ≤ n → Function.Injective f)
  rw [he]
  unfold X A
  rw [← sphereStageCW_space]
  have h := sphereStageCW_connectivity.{0} (tailStart 1 + n) (by unfold tailStart; omega)
  obtain ⟨b,s⟩ := JointGeometry.RelativeExcision.suspensionRange _ _ h
  have hb (h2 : 2 ≤ n) := b (k+1) (by unfold k excessDegree tailStart; omega)
  refine ⟨?_,fun h2 => (hb h2).1⟩
  by_cases h2 : 2 ≤ n
  · exact (hb h2).2
  exact s _ (by unfold k excessDegree tailStart; omega)

lemma compat {i j : ℕ} (s : i ⟶ j) (a : D.obj i) :
    colimit.ι D j (D.map s a) = colimit.ι D i a := by
  rw [← ConcreteCategory.comp_apply,colimit.w]

lemma onto : Function.Surjective (colimit.ι D 1) := by
  intro x
  obtain ⟨n,a,rfl⟩ := Concrete.colimit_exists_rep D x
  induction n with
  | zero => exact ⟨_,compat (homOfLE (Nat.le_succ 0)) a⟩
  | succ n ih =>
    by_cases h : 1 ≤ n
    · obtain ⟨b,rfl⟩ := (range n h).1 a
      rw [compat]
      exact ih b
    · have : n = 0 := by omega
      subst n
      exact ⟨a,rfl⟩

lemma faithful : Function.Injective (colimit.ι D 2) := by
  intro a b h
  obtain ⟨n,s,t,he⟩ := Concrete.colimit_exists_of_rep_eq D a b h
  rw [Subsingleton.elim t s] at he
  suffices ∀ m, ∀ u : (2 : ℕ) ⟶ m, Function.Injective (D.map u) from this n s he
  intro m u
  have hm := leOfHom u
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Subsingleton.elim u (𝟙 _),D.map_id]
    exact Function.injective_id
  | succ m hm ih =>
    rw [Subsingleton.elim u (homOfLE hm ≫ homOfLE (Nat.le_succ m)),D.map_comp]
    exact ((range m (by omega)).2 hm).comp (ih _)

instance t2 (n : ℕ) : T2Space (A n) := by
  unfold A
  rw [← sphereStageCW_space]
  exact (sphereStageCW n).hausdorff

lemma qsurj (n : ℕ) : Function.Surjective (Q (n+1)) := by
  intro x
  rcases sphereIdentityLoop_surj_or_point (n+1) x with rfl | h
  · exact ⟨fun _ => 0, GenLoop.boundary _ _ ⟨0,Or.inl rfl⟩⟩
  exact h

lemma chart (n : ℕ) (p : P202.Cellular.Sphere (n+2)) :
    ∃ e : P202.Cellular.Sphere (n+2) ≃ₜ A (n+1), e p = (A (n+1)).point := by
  obtain ⟨b,q,hq,hb,hf,_⟩ := C1_1.spheres.{0} n
  obtain ⟨r,hr⟩ := rotatePole p b
  let a := Q (n+1)
  have fac : Function.FactorsThrough a.val q := by
    intro v w h
    rcases hf v w h with rfl|hv
    · rfl
    exact (GenLoop.boundary a v ((hb v).mp hv)).trans
      (GenLoop.boundary a w ((hb w).mp (h.symm.trans hv))).symm
  let g := hq.lift a.val fac
  have eq (v) : g (q v) = a v := ContinuousMap.congr_fun (hq.lift_comp a.val fac) v
  have bij : Function.Bijective g := by
    constructor
    · intro x y h
      obtain ⟨v,rfl⟩ := hq.surjective x
      obtain ⟨w,rfl⟩ := hq.surjective y
      rw [eq,eq] at h
      rcases sphereIdentityLoop_fibers _ _ _ h with rfl|⟨hv,hw⟩
      · rfl
      exact ((hb v).mpr hv).trans ((hb w).mpr hw).symm
    · intro y
      obtain ⟨v,rfl⟩ := qsurj n y
      exact ⟨_,eq v⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g bij) g.continuous
  refine ⟨r.trans e,?_⟩
  change g (r p) = _
  rw [hr]
  obtain ⟨v,hv⟩ := hq.surjective b
  rw [← hv,eq]
  exact GenLoop.boundary _ _ ((hb v).mp hv)

open CofiberSpec (cls)
variable {X Y Z : BasedSpace.{0}}

lemma piComp (g : BasedMap Y Z) (f : BasedMap X Y)
    (a : HomotopyGroup.Pi 3 X X.point) :
    piMap (g.comp f) 1 a = piMap g 1 (piMap f 1 a) := by
  induction a using Quotient.inductionOn with
  | _ a => rfl

lemma suspComp (g : BasedMap Y Z) (f : BasedMap X Y) :
    suspMap (g.comp f) = (suspMap g).comp (suspMap f) :=
  BasedMap.ext (Cofiber.susInd X fun _ _ => rfl)

lemma nullPost (g : BasedMap Y Z) (f : BasedMap X Y) (h : cls f = cls (.const _ _)) :
    cls (g.comp f) = cls (.const _ _) := by
  have e : g.comp (.const X Y) = BasedMap.const _ _ := BasedMap.ext fun _ => g.point_eq
  rw [← e]
  exact Quotient.sound ((Cofiber.hom h).comp_continuousMap g.hom)

lemma succClass (f : BasedMap X levelTwo) (a : CubicalLoop 3 X) :
    D.map (homOfLE (Nat.le_succ 1)) (Additive.ofMul (piMap f 1 (Quotient.mk _ a))) =
      Additive.ofMul (piMap (suspMap f) 2 (Quotient.mk _ (suspendLoop a))) := by
  unfold D stablePiDiagram
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

lemma kills (f : BasedMap X levelTwo) (h : cls (suspMap f) = cls (.const _ _))
    (a : HomotopyGroup.Pi 3 X X.point) : stabilize (piMap f 1 a) = 0 := by
  obtain ⟨b,rfl⟩ := Quotient.exists_rep a
  unfold stabilize
  rw [← compat (homOfLE (Nat.le_succ 1)),succClass]
  have eq := P202.Topology.higherBasedHomotopy 3 _ _ _ _
    (⟨(suspMap f).hom,(suspMap f).point_eq⟩ : PointedMap (suspension X)
      (suspension levelTwo) (suspension X).point (suspension levelTwo).point)
    ⟨(BasedMap.const _ _).hom,rfl⟩ (Cofiber.hom h)
  have e := congrArg MulOpposite.unop (DFunLike.congr_fun eq (cubeClass (suspendLoop b)))
  change piMap (suspMap f) 2 (Quotient.mk _ (suspendLoop b)) = 1 at e
  rw [e]
  change colimit.ι D 2 0 = 0
  rw [map_zero]

lemma detects (f : BasedMap (A 3) levelTwo)
    (h : stabilize (piMap f 1 (Quotient.mk _ (Q 3))) = 0) :
    cls (suspMap f) = cls (.const _ _) := by
  have he : D.map (homOfLE (Nat.le_succ 1))
      (Additive.ofMul (piMap f 1 (Quotient.mk _ (Q 3)))) = 0 := by
    apply faithful
    rw [compat,map_zero]
    exact h
  rw [succClass] at he
  have hq : IsQuotientMap (Q 4).val :=
    .of_surjective_continuous (qsurj 3) (Q 4).val.continuous
  have hb (t) : (Q 4).val t = (A 4).point ↔ t ∈ CubeBoundary 4 :=
    ⟨sphereIdentityLoop_eq_point 4 t,GenLoop.boundary _ _⟩
  have hf (s t) (e : (Q 4).val s = (Q 4).val t) : s = t ∨ (Q 4).val s = (A 4).point :=
    (sphereIdentityLoop_fibers _ s t e).imp_right fun k => (hb s).mpr k.1
  apply Quotient.sound
  apply (pull_homotopy hq hb hf
    (⟨(suspMap f).hom,(suspMap f).point_eq⟩ :
      PointedMap (A 4) (A 3) (A 4).point (A 3).point)
    ⟨(BasedMap.const (A 4) (A 3)).hom,rfl⟩).mp
  exact Quotient.exact (show (Quotient.mk _ (mapLoop (suspMap f) (suspendLoop (Q 3))) :
    HomotopyGroup.Pi 4 (A 3) (A 3).point) = Quotient.mk _ GenLoop.const from he)

def forward {U V : BasedSpace.{0}} (e : U ≃ₜ V) (h : e U.point = V.point) :
    BasedMap U V := ⟨⟨e,e.continuous⟩,h⟩

def back {U V : BasedSpace.{0}} (e : U ≃ₜ V) (h : e U.point = V.point) :
    BasedMap V U := ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr h.symm⟩

lemma survive (p : C(S,L)) (hp : Projection p)
    (j : BasedMap (target p base) levelTwo) (r : BasedMap levelTwo (target p base))
    (hj : ∀ x, r (j x) = x) :
    ¬ ∀ a : HomotopyGroup.Pi 3 S base, stabilize (piMap (j.comp (eta p base)) 1 a) = 0 := by
  intro zero
  obtain ⟨e⟩ := HHopf.sphere3
  obtain ⟨c,hc⟩ := chart 2 (e base)
  let d : source base ≃ₜ A 3 := e.trans c
  have hd : d (source base).point = (A 3).point := hc
  let i := forward (U := source base) (V := A 3) d hd
  let l := back (U := source base) (V := A 3) d hd
  let f := (j.comp (eta p base)).comp l
  have hz : cls (suspMap f) = cls (.const _ _) := by
    apply detects
    unfold f
    rw [piComp]
    exact zero _
  have ht : cls ((suspMap f).comp (suspMap i)) = cls (.const _ _) :=
    congrArg (CofiberSpec.pull (suspMap i) _) hz
  rw [← suspComp] at ht
  have hu := nullPost (suspMap r) _ ht
  rw [← suspComp] at hu
  have eq : r.comp (f.comp i) = eta p base := by
    apply BasedMap.ext
    intro x
    change r (j (eta p base (d.symm (d x)))) = _
    rw [d.symm_apply_apply,hj]
  rw [eq] at hu
  exact (HopfCone.detection.2 p hp base).2 1 (Cofiber.hom hu)

lemma powers (a : HomotopyGroup.Pi 3 levelTwo levelTwo.point) (k : ℤ) :
    stabilize (a ^ k) = k • stabilize a := by
  unfold stabilize
  let x : D.obj 1 := a
  exact map_zsmul (colimit.ι D 1).hom k x

lemma dichotomy {G : Type} [AddCommGroup G] {a : G} (ha : a + a = 0)
    (k : ℤ) : k • a = 0 ∨ k • a = a := by
  have h : (2 : ℤ) • a = 0 := by rw [two_zsmul,ha]
  have e : k • a = (k % 2) • a := by
    calc
      _ = (k % 2 + k / 2 * 2) • a := by congr 1; omega
      _ = _ := by rw [add_smul,mul_smul,h,smul_zero,add_zero]
  rw [e]
  rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h'|h' <;> simp [h']

end FirstStem
open FirstStem HopfSpec FirstStemSpec
open WhiteheadSpec (base)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem firstStableStem : FirstStemSpec.statement := by
  obtain ⟨_,p,hp,⟨b⟩,_⟩ := Hopf.fibration
  obtain ⟨c,hc⟩ := chart 1 (b (p base))
  let e : L ≃ₜ levelTwo := b.trans c
  have h : e (p base) = levelTwo.point := hc
  let j := forward (U := target p base) (V := levelTwo) e h
  let r := back (U := target p base) (V := levelTwo) e h
  obtain ⟨_,u,hu,hpows,_,test,_⟩ := Hopf.classification p hp base
  let v := MulOpposite.unop u
  have hv : Function.Bijective (fun k : ℤ => v ^ k) := by
    simpa only [Function.comp_def,MulOpposite.unop_zpow,v] using
      MulOpposite.unop_bijective.comp hu
  refine ⟨p,hp,e,h,v,hv,?_⟩
  let f := j.comp (eta p base)
  let a := piMap f 1 v
  change stabilize a ≠ 0 ∧ stabilize a + stabilize a = 0 ∧
    ∀ y : stem, y = 0 ∨ y = stabilize a
  have gen (y : HomotopyGroup.Pi 3 levelTwo levelTwo.point) : ∃ k : ℤ, a ^ k = y := by
    obtain ⟨k,hk⟩ := hpows.2 (MulOpposite.op (piMap r 1 y))
    have eq := congrArg MulOpposite.unop hk
    rw [MulOpposite.unop_zpow] at eq
    change piMap (eta p base) 1 v ^ k = piMap r 1 y at eq
    refine ⟨k,?_⟩
    unfold a f
    rw [piComp,← map_zpow,eq,← piComp]
    have id : j.comp r = BasedMap.id _ := BasedMap.ext (fun x => e.apply_symm_apply x)
    rw [id]
    induction y using Quotient.inductionOn with
    | _ w => rfl
  have nz : stabilize a ≠ 0 := by
    intro ha
    apply survive p hp j r (fun x => e.symm_apply_apply x)
    intro w
    obtain ⟨k,hk⟩ := gen (piMap f 1 w)
    change stabilize (piMap f 1 w) = 0
    rw [← hk,powers,ha,smul_zero]
  have dbl : stabilize a + stabilize a = 0 := by
    obtain ⟨w,_,⟨g,hg,hw⟩,hs⟩ := whiteheadSquare p hp
    have deg := congrArg MulOpposite.unop ((test g 2).mp hg)
    rw [MulOpposite.unop_zpow] at deg
    change piMap g 1 v = v ^ (2 : ℤ) at deg
    have eq : CofiberSpec.cls (suspMap ((eta p base).comp g)) =
        CofiberSpec.cls (.const _ _) := by
      have hw' : CofiberSpec.cls w = CofiberSpec.cls ((eta p base).comp g) :=
        Quotient.sound hw
      exact (FiniteMaps.step_mk _).symm.trans
        ((congrArg (FiniteMaps.step _ _) hw'.symm).trans
          ((FiniteMaps.step_mk w).trans (Quotient.sound hs)))
    have z := nullPost (suspMap j) _ eq
    rw [← suspComp] at z
    have zz := kills (f.comp g) z v
    rw [piComp,deg,map_zpow,powers,two_zsmul] at zz
    exact zz
  refine ⟨nz,dbl,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := onto y
  obtain ⟨k,hk⟩ := gen x
  change stabilize x = 0 ∨ stabilize x = stabilize a
  rw [← hk,powers]
  exact dichotomy dbl k

end IndexGeometry.TOP05
