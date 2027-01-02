import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result2_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Convolution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Linearize

noncomputable section
open JointGeometry.Spectra.Specs CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
open scoped OnePoint
namespace IndexGeometry.TOP05.EM
open OrthogonalSpec ConvolutionSpec EMSpec IndexGeometry.TOP05.Convolution
open LinearizeSpec (S symbol evaluate Words Shape push)
open Linearize (T q)
open private continuous_kprod_lift_left continuous_kprod_lift_right continuous_from_kification_id from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
universe u
set_option maxHeartbeats 300000
variable {A M B : Type u} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup B]
variable {a b c d : ℕ}

abbrev H (B : Type u) [AddCommGroup B] := HSp (Linearize.spectrum B)

def dot (A M : Type u) [Ring A] [AddCommGroup M] [Module A M] (a b : ℕ) :
    coeff A a →+ coeff M b →+ coeff M (a+b) :=
  Finsupp.liftAddHom fun v =>
    { toFun := fun x => Finsupp.liftAddHom fun w =>
        (symbol M (S (a+b)).point ⟨directSum v.val.down w.val.down⟩).comp (smulAddHom A M x)
      map_zero' := by simp; rfl
      map_add' := by
        intro x y
        simp only [map_add,AddMonoidHom.comp_add]
        rw [← map_add]
        rfl }

theorem gen_inf (n : ℕ) (x : B) : gen n ∞ x = 0 := by
  change symbol B (S n).point (S n).point x = 0
  simp

theorem gen_single (v : J 0 a) (h : v ≠ ∞) (x : B) :
    gen a v x = Finsupp.single (⟨⟨v⟩,fun e => h (congrArg ULift.down e)⟩ :
      {y : S.{u} a // y ≠ (S a).point}) x :=
  Linearize.symbol_ne B (S a).point ⟨v⟩ _ x

theorem dot_gen (v : J 0 a) (w : J 0 b) (x : A) (y : M) :
    dot A M a b (gen a v x) (gen b w y) = gen _ (directSum v w) (x • y) := by
  by_cases hv : v = ∞
  · subst v
    rw [dsInfL,gen_inf,gen_inf,map_zero]
    rfl
  by_cases hw : w = ∞
  · subst w
    rw [dsInfR,gen_inf,gen_inf,map_zero]
  rw [gen_single v hv,gen_single w hw,dot,
    Finsupp.liftAddHom_apply_single]
  simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,Finsupp.liftAddHom_apply_single]
  rfl

def trans (B : Type u) [AddCommGroup B] (i : J a b) : coeff B a →+ coeff B b :=
  push B _ _ (Linearize.move i)

theorem trans_gen (i : J a b) (v : J 0 a) (x : B) :
    trans B i (gen _ v x) = gen _ (compose i v) x :=
  Linearize.push_symbol B _ _ _ (Linearize.move_base i) _ _

theorem bySymbols {P : coeff B a → Prop} (x : coeff B a)
    (hz : P 0) (hs : ∀ v b, P (gen a v b)) (ha : ∀ x y, P x → P y → P (x+y)) : P x := by
  induction x using Finsupp.induction with
  | zero => exact hz
  | single_add z b y _ _ ih =>
    apply ha _ _ _ ih
    have h := hs z.val.down b
    unfold gen at h
    change P (symbol B (S a).point z.val b) at h
    rw [Linearize.symbol_ne B _ z.val z.property] at h
    exact h

theorem dot_nat (i : J a c) (j : J b d) (x : coeff A a) (y : coeff M b) :
    dot A M c d (trans A i x) (trans M j y) =
    trans M (directSum i j) (dot A M a b x y) := by
  induction x using bySymbols with
  | hz => simp
  | ha x z hx hz => simp only [map_add,AddMonoidHom.add_apply,hx,hz]
  | hs v x =>
    induction y using bySymbols with
    | hz => simp
    | ha y z hy hz => simp only [map_add,hy,hz]
    | hs w y => rw [trans_gen,trans_gen,dot_gen,dot_gen,trans_gen,interchange]


theorem dot_fixed (s : Shape A) (t : Shape M) (a b : ℕ) :
    Continuous (Y := (H M).val.level (a+b))
      (fun p : (Fin s.1 → T.{u} a) × (Fin t.1 → T.{u} b) =>
        dot A M a b (q A a ⟨s,p.1⟩) (q M b ⟨t,p.2⟩)) := by
  let e : Fin s.1 × Fin t.1 ≃ Fin (s.1*t.1) := finProdFinEquiv
  let r : Shape M := ⟨s.1*t.1,fun k => s.2 (e.symm k).1 • t.2 (e.symm k).2⟩
  let g : (Fin s.1 → T.{u} a) × (Fin t.1 → T.{u} b) → Fin r.1 → T.{u} (a+b) :=
    fun p k => ⟨directSum (p.1 (e.symm k).1).down (p.2 (e.symm k).2).down⟩
  have hg : Continuous g := by
    apply continuous_pi
    intro k
    exact continuous_uliftUp.comp (Enriched.dsC.comp
      ((continuous_uliftDown.comp ((continuous_apply _).comp continuous_fst)).prodMk
       (continuous_uliftDown.comp ((continuous_apply _).comp continuous_snd))))
  apply ((Linearize.quotient M (a+b)).continuous.comp
    (continuous_sigmaMk (σ := fun s : Shape M => Fin s.1 → T.{u} (a+b)) (i := r) |>.comp hg)).congr
  intro p
  change evaluate M (S _).point ⟨r,g p⟩ =
    dot A M a b (evaluate A (S a).point ⟨s,p.1⟩) (evaluate M (S b).point ⟨t,p.2⟩)
  simp only [evaluate,map_sum]
  have aux (f : Fin s.1 → coeff M b →+ coeff M (a+b)) (x : coeff M b) : (∑ i, f i) x = ∑ i, f i x :=
    map_sum (AddMonoidHom.eval x) f _
  simp only [aux]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin t.1))]
  rw [← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv e
  intro k
  simp only [r,g,e.symm_apply_apply]
  exact dot_gen _ _ _ _

private theorem contSigma {I J : Type u} {X : I → Type u} {Y : J → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ j, TopologicalSpace (Y j)]
    {Z : Type u} [TopologicalSpace Z] {f : Sigma X × Sigma Y → Z}
    (h : ∀ i j, Continuous (fun p : X i × Y j => f (⟨i,p.1⟩,⟨j,p.2⟩))) :
    Continuous f := by
  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  intro i
  apply (Homeomorph.prodComm _ _).isQuotientMap.continuous_iff.mpr
  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  intro j
  exact (h i j).comp continuous_swap

theorem dot_words (a b : ℕ) :
    Continuous (Y := (H M).val.level (a+b))
      (fun p : Words A (T.{u} a) × Words M (T.{u} b) =>
        dot A M a b (q A a p.1) (q M b p.2)) := by
  exact contSigma (fun s t => dot_fixed s t a b)

def actionPair (A M : Type u) [Ring A] [AddCommGroup M] [Module A M] :
    Pairing (H A) (H M) (H M) where
  pair a b x y := dot A M a b x y
  left a b y := by change dot A M a b 0 y = 0; rw [map_zero]; rfl
  right a b x := by change dot A M a b x 0 = 0; simp
  nat i j x y := dot_nat i j x y
  cont a b := by
    apply continuous_kprod_lift_left.{u} (Linearize.quotient A a)
    apply continuous_kprod_lift_right.{u} (Linearize.quotient M b)
    exact @Continuous.comp _ _ _ (compactlyGenerated.{u} (Words A (T.{u} a) × Words M (T.{u} b))) instTopologicalSpaceProd _ _ _ (dot_words (A := A) (M := M) a b)
      (@continuous_from_kification_id.{u} (Words A (T.{u} a) × Words M (T.{u} b)) _)

theorem zeroPerm {i : J 0 0} {x y : V 0} (h : sends i x y) : i = unit 0 := by
  apply jext
  intro z
  rw [Subsingleton.elim x z,Subsingleton.elim y z] at h
  exact ⟨z,h,sUnit z⟩

theorem swapGen (v : J 0 a) (w : J 0 b) :
    compose (sw a b) (directSum v w) = directSum w v := by
  rw [swNat,show sw 0 0 = unit 0 from zeroPerm (sSw (0 : V 0) (0 : V 0))]
  exact (Enriched.indexing.2.1 _ _ _).2.1

theorem regroup (v : J 0 a) (w : J 0 b) (t : J 0 c) :
    compose (re a b c) (directSum v (directSum w t)) = directSum (directSum v w) t := by
  rw [reNat,show re 0 0 0 = unit 0 from zeroPerm (sRe (0 : V 0) (0 : V 0) (0 : V 0))]
  exact (Enriched.indexing.2.1 _ _ _).2.1

theorem assocDot (x : coeff A a) (y : coeff A b) (z : coeff M c) :
    dot A M _ _ (dot A A _ _ x y) z =
    trans M (re a b c) (dot A M _ _ x (dot A M _ _ y z)) := by
  induction x using bySymbols with
  | hz => simp
  | ha x y hx hy => simp only [map_add,AddMonoidHom.add_apply,hx,hy]
  | hs v x =>
    induction y using bySymbols with
    | hz => simp
    | ha y t hy ht => simp only [map_add,AddMonoidHom.add_apply,hy,ht]
    | hs w y =>
      induction z using bySymbols with
      | hz => simp
      | ha z t hz ht => simp only [map_add,hz,ht]
      | hs t z =>
        simp only [dot_gen,trans_gen,regroup,smul_eq_mul,mul_smul]

theorem commDot (h : ∀ x y : A, x*y=y*x) (x : coeff A a) (y : coeff A b) :
    trans A (sw b a) (dot A A _ _ y x) = dot A A _ _ x y := by
  induction x using bySymbols with
  | hz => simp
  | ha x z hx hz => simp only [map_add,AddMonoidHom.add_apply,hx,hz]
  | hs v x =>
    induction y using bySymbols with
    | hz => simp
    | ha y t hy ht => simp only [map_add,AddMonoidHom.add_apply,hy,ht]
    | hs w y => rw [dot_gen,dot_gen,trans_gen,swapGen,smul_eq_mul,smul_eq_mul,h]

theorem leftDot (A : Type u) [Ring A] [Module A M] (x : coeff M a) :
    dot A M 0 a (gen _ (unit 0) 1) x = trans M (sw a 0) x := by
  induction x using bySymbols with
  | hz => simp
  | ha x y hx hy => simp only [map_add,hx,hy]
  | hs v x =>
    rw [dot_gen,one_smul]
    have e := swapGen v (unit 0)
    rw [dsZero] at e
    exact (congrArg (fun j => gen (0+a) j x) e.symm).trans (trans_gen (sw a 0) v x).symm

theorem rightDot (x : coeff A a) :
    dot A A a 0 x (gen _ (unit 0) 1) = x := by
  induction x using bySymbols with
  | hz => simp
  | ha x y hx hy => simp only [map_add,AddMonoidHom.add_apply,hx,hy]
  | hs v x => rw [dot_gen,smul_eq_mul,mul_one,dsZero]; rfl

open Linearize (fundamental characteristic)
theorem groupsH (B : Type u) [AddCommGroup B] : groups (Linearize.spectrum B) := by
  let E := (restrict (H B)).obj
  let F := stablePiDiagram E 0
  have hi : Function.Bijective (colimit.ι F 0) := by
    apply Linearize.initial_bijective
    intro n
    simp only [F,stablePiDiagram,Functor.ofSequence_map_homOfLE_succ]
    have step (k m : ℕ) (hm : k+2=m) :
        Function.Bijective (((piMap (E.structureMap m) (k+1)).comp
          (suspendPi (E.stage m) k)).toAdditive) := by
      subst m
      let g := (piMap (E.structureMap (k+2)) (k+1)).comp (suspendPi (E.stage (k+2)) k)
      change Function.Bijective (⇑g)
      have he : (⇑g) ∘ fundamental (B := B) (k+2) = fundamental (k+3) := rfl
      apply (Function.Bijective.of_comp_iff (⇑g) (Linearize.sphere_groups B (k+1)).1).mp
      rw [he]
      exact (Linearize.sphere_groups B (k+2)).1
    exact step (excessDegree 0 + n) (tailStart 0 + n) (by have := tail_degree 0 n; omega)
  let f : B →+ Additive (Spaces.pi 2 (E.stage 2)) := AddMonoidHom.mk'
    (fun b => Additive.ofMul (fundamental 2 b)) (by
      intro x y
      apply congrArg Additive.ofMul
      change fundamental 2 (x+y) = fundamental 2 x * fundamental 2 y
      rw [add_comm, Linearize.fundamental_trans (0 : Fin 2)]
      exact (HomotopyGroup.mul_spec (i := (0 : Fin 2))
        (p := characteristic x 2) (q := characteristic y 2)).symm)
  have hf : Function.Bijective f := (Linearize.sphere_groups B 1).1
  exact ⟨⟨(AddEquiv.ofBijective f hf).trans (AddEquiv.ofBijective (colimit.ι F 0).hom hi),
    fun _ => rfl⟩,(Linearize.stable B (Linearize.spectrum B)).2.2⟩

def eta (A : Type u) [Ring A] : Map IndexGeometry.TOP05.Convolution.sphere (H A) where
  level n := ⟨⟨fun v => gen _ v.down 1,by
    let s : Shape A := ⟨1,fun _ => 1⟩
    have hc : Continuous (fun v : T.{u} n =>
        (⟨s,fun _ => v⟩ : Words A (T.{u} n))) :=
      continuous_sigmaMk.comp (continuous_pi fun _ => continuous_id)
    apply ((Linearize.quotient A n).continuous.comp hc).congr
    intro v
    change evaluate A (S n).point ⟨s,fun _ => v⟩ = _
    simp [evaluate,s,gen]⟩,by
      change symbol A (S n).point (S n).point 1 = 0
      simp⟩
  natural i v := (trans_gen i v.down (1 : A)).symm

def act (A M : Type u) [Ring A] [AddCommGroup M] [Module A M] :
    Map (day (H A) (H M)) (H M) :=
  liftPair (canonical _ _) (actionPair A M)

theorem actP (a b : ℕ) (x : (H A).val.level a) (y : (H M).val.level b) :
    (act A M).level _ (p (H A) (H M) a b x y) = dot A M a b x y :=
  liftP (canonical _ _) (actionPair A M) _ _ _ _

theorem assocAct (A M : Type u) [Ring A] [AddCommGroup M] [Module A M] :
    thenMap (mul (act A A) (one (H M))) (act A M) =
    thenMap (assocF (H A) (H A) (H M)) (thenMap (mul (one (H A)) (act A M)) (act A M)) := by
  apply extL
  intro a b c x y z
  rw [thenP,mulP,oneP,actP,actP,thenP,assocP,Map.natural,thenP,mulP,oneP,actP,actP]
  exact assocDot x y z

theorem commAct (h : ∀ x y : A, x*y=y*x) :
    thenMap (braid (H A) (H A)) (act A A) = act A A := by
  apply extDay
  intro a b x y
  rw [thenP,braidP,Map.natural,actP,actP]
  exact commDot h x y

theorem rightAct (A : Type u) [Ring A] :
    thenMap (mul (one (H A)) (eta A)) (act A A) = rho (H A) := by
  apply extUnit
  intro a x
  change (thenMap (mul (one (H A)) (eta A)) (act A A)).level (a+0)
    (p (H A) IndexGeometry.TOP05.Convolution.sphere a 0 x tip) =
    (rho (H A)).level (a+0) (p (H A) IndexGeometry.TOP05.Convolution.sphere a 0 x tip)
  rw [thenP,mulP,oneP,actP,rhoP]
  exact rightDot x

theorem leftAct (A M : Type u) [Ring A] [AddCommGroup M] [Module A M] :
    thenMap (mul (eta A) (one (H M))) (act A M) =
      thenMap (braid IndexGeometry.TOP05.Convolution.sphere (H M)) (rho (H M)) := by
  apply extDay
  intro b a y x
  obtain ⟨j,rfl⟩ := tipGen y
  rw [pL,Map.natural,Map.natural]
  apply congrArg
  rw [thenP,mulP,oneP,actP,lambdaP]
  exact leftDot A x

theorem rep (A M : Type u) [Ring A] [AddCommGroup M] [Module A M] :
    represents (Linearize.spectrum A) (Linearize.spectrum M) (· • ·) (actionPair A M) := by
  refine ⟨fun a b => ⟨dot A M a b,fun _ _ => rfl,fun v w x y => dot_gen v w x y⟩,?_⟩
  intro x y
  exact (dot_gen (unit 0) (unit 0) x y).trans
    (congrArg (fun v => gen 0 v (x • y)) (dsUnit 0 0))

theorem result : EMSpec.result.{u} := by
  refine ⟨mon,sym,canonical,fun _ => Homeomorph.refl _,fun _ => rfl,fun _ _ _ _ => rfl,
    fun _ _ _ _ f g => mulP f g,?_⟩
  intro A inst
  refine ⟨Linearize.spectrum A,eta A,act A A,actionPair A A,groupsH A,rep A A,
    fun _ _ => rfl,liftP _ _,leftAct A A,rightAct A,assocAct A A,fun h => commAct h,?_⟩
  intro M ab mod
  exact ⟨Linearize.spectrum M,act A M,actionPair A M,groupsH M,rep A M,liftP _ _,
    leftAct A M,assocAct A M⟩
end IndexGeometry.TOP05.EM
