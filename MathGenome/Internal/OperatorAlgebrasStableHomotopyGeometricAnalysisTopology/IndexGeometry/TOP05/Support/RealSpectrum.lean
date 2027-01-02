import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealSpectrum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealGluingCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Pencil

noncomputable section
namespace IndexGeometry.TOP05.RealSpectrum
open RealSpec RealGluingSpec RealPencilSpec RealGluing Filter Topology unitInterval
open scoped ComplexConjugate
universe u
variable {X : Type u} [TopologicalSpace X] {t : Action X}
  {E V P Q : RealBundle t} {n : ℕ}
set_option maxHeartbeats 800000

private lemma tupleHEq {x y : X} (h : x = y) {v : Tuple E n x} {w : Tuple E n y}
    (e : ∀ i, HEq (v i) (w i)) : HEq v w := by
  subst y
  exact heq_of_eq (funext fun i => eq_of_heq (e i))

def tuples (E : RealBundle t) (n : ℕ) : RealBundle t where
  F x := {carrier := Tuple E n x}
  U := E.U
  isOpen := E.isOpen
  mem := E.mem
  put i x := LinearMap.pi fun k => (E.put i x).comp (LinearMap.proj k)
  get i x := LinearMap.pi fun k => (E.get i x).comp (LinearMap.proj k)
  left i x h v := funext fun k => E.left i x h (v k)
  right i x h v := funext fun k => E.right i x h (v k)
  changeChart i j v := continuousOn_pi.mpr fun k => E.changeChart i j (v k)
  lift x := {
    toFun v k := E.lift x (v k)
    map_add' v w := funext fun k => map_add _ (v k) (w k)
    map_smul' c v := funext fun k => map_smulₛₗ _ c (v k) }
  square x v := tupleHEq (E := E) (n := n) (t.square x) (fun k => E.square x (v k))
  continuous i j v := continuousOn_pi.mpr fun k => E.continuous i j (v k)

def lead (E : RealBundle t) (n : ℕ) (x : X) : Module.End ℂ (Tuple E n x) := LinearMap.pi fun j => Fin.lastCases (0 : Tuple E n x →ₗ[ℂ] E.F x)
    (fun i => -LinearMap.proj i.succ) j

def leading (E : RealBundle t) (n : ℕ) : Morph (tuples E n) (tuples E n) where
  m := lead E n
  real x v := by
    revert v
    change ∀ v : Tuple E n x, _
    intro v
    change lead E n (t.act x) (fun k => E.lift x (v k)) =
      fun k => E.lift x (lead E n x v k)
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [lead]
  cont i j v := by
    apply continuousOn_pi.mpr
    intro k
    change ContinuousOn (fun y => E.get j y (lead E n y (fun l => E.put i y (v l)) k)) (E.U i ∩ E.U j)
    refine Fin.lastCases ?_ (fun l => ?_) k
    · simp [lead, continuousOn_const]
    · simp [lead]
      exact (E.changeChart i j (v l.succ)).neg

def trail (a : Coeff E n) (x : X) : Module.End ℂ (Tuple E n x) := LinearMap.pi fun j => Fin.lastCases
    (∑ i : Fin (n+1), ((a i.rev).m x).comp (LinearMap.proj i))
    (fun i => LinearMap.proj i.castSucc) j

def trailing (a : Coeff E n) : Morph (tuples E n) (tuples E n) where
  m := trail a
  real x v := by
    revert v
    change ∀ v : Tuple E n x, _
    intro v
    change trail a (t.act x) (fun k => E.lift x (v k)) =
      fun k => E.lift x (trail a x v k)
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;>
      simp [trail,LinearMap.sum_apply,map_sum,Morph.real]
  cont i j v := by
    apply continuousOn_pi.mpr
    intro k
    change ContinuousOn (fun y => E.get j y (trail a y (fun l => E.put i y (v l)) k)) (E.U i ∩ E.U j)
    refine Fin.lastCases ?_ (fun l => ?_) k
    · simp only [trail, LinearMap.pi_apply, Fin.lastCases_last, LinearMap.sum_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
      exact continuousOn_finsetSum _ fun l _ => (a l.rev).cont i j (v l)
    · simpa [trail] using E.changeChart i j (v l.castSucc)

def realize (a : Coeff E n) : Realization a (tuples E n) where
  c _ := LinearEquiv.refl _ _
  real _ _ := rfl
  cont i j v := continuousOn_pi.mpr fun k => E.changeChart i j (v k)
  back i j v l := E.changeChart i j (v l)
  A := leading E n
  B := trailing a
  eqn x w v := by
    change (w : ℂ) • lead E n x v + trail a x v = pencil a x w v
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;>
      simp [lead,trail,pencil,sub_eq_add_neg,add_comm]

lemma companionRegular (a : Coeff E n) (x : X) (w : Circle)
    (h : Function.Bijective (poly a x w)) : Function.Bijective (pencil a x w) := by
  suffices hi : Function.Injective (pencil a x w) from
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have row (i : Fin n) := congrFun hv i.castSucc
  simp [pencil,sub_eq_zero] at row
  have aux (i : Fin (n+1)) : v i.rev = (w : ℂ)^i.val • v (Fin.last n) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [Fin.rev_succ, row, ← Fin.rev_castSucc, ih, Fin.val_succ, pow_succ', ← mul_smul]
      rfl
  have last := congrFun hv (Fin.last n)
  simp [pencil, LinearMap.sum_apply] at last
  have hz : v (Fin.last n) = 0 := by
    apply h.1
    rw [map_zero, ← last]
    simp only [poly,LinearMap.sum_apply,LinearMap.smul_apply]
    exact Fintype.sum_equiv Fin.revPerm _ _ (fun i => by simp [aux])
  funext i
  simpa [hz] using aux i.rev

open Pencil (spectralCompl diskSet)
variable (D : Morph V V)

def pr (S : Set ℂ) (x : X) : Module.End ℂ (V.F x) :=
  Submodule.projection _ _ (spectralCompl (D.m x) S)

lemma spectralLift (S : Set ℂ) (hs : ∀ z ∈ S, conj z ∈ S) (x : X) :
    Pencil.spectral (D.m x) S ≤ (Pencil.spectral (D.m (t.act x)) S).comap (V.lift x) := by
  apply iSup₂_le
  intro z hz v hv
  apply (show Module.End.maxGenEigenspace (D.m (t.act x)) (conj z) ≤
      Pencil.spectral (D.m (t.act x)) S from le_iSup₂_of_le _ (hs z hz) le_rfl)
  obtain ⟨k,hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hv
  refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k,?_⟩
  have he (m : ℕ) :
      ((D.m (t.act x) - conj z • (1 : Module.End ℂ (V.F (t.act x)))) ^ m) (V.lift x v) =
      V.lift x (((D.m x - z • (1 : Module.End ℂ (V.F x))) ^ m) v) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih]
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
        D.real,map_sub,map_smulₛₗ]
  rw [he,hk,map_zero]

lemma prReal (S : Set ℂ) (hs : ∀ z, conj z ∈ S ↔ z ∈ S) (x : X) (v : V.F x) :
    pr D S (t.act x) (V.lift x v) = V.lift x (pr D S x v) := by
  let f := Submodule.prodEquivOfIsCompl _ _ (spectralCompl (D.m x) S)
  obtain ⟨⟨a,b⟩,rfl⟩ := f.surjective v
  change pr D S _ (V.lift x (a.val + b.val)) = V.lift x (pr D S x (a.val + b.val))
  have ha := spectralLift D S (fun z => (hs z).mpr) x a.property
  have hb := spectralLift D Sᶜ (fun z => (hs z).not.mpr) x b.property
  change V.lift x a.val ∈ Pencil.spectral (D.m (t.act x)) S at ha
  change V.lift x b.val ∈ Pencil.spectral (D.m (t.act x)) Sᶜ at hb
  unfold pr
  rw [map_add,map_add,map_add,Submodule.projection_apply_of_mem_left _ a.property,
    Submodule.projection_apply_of_mem_right _ b.property,
    Submodule.projection_apply_of_mem_left _ ha,Submodule.projection_apply_of_mem_right _ hb,
    add_zero,add_zero]

lemma prSum (x : X) (v : V.F x) : pr D diskSet x v + pr D diskSetᶜ x v = v := by
  unfold pr
  simp only [compl_compl]
  exact Submodule.projection_add_projection_eq_self (spectralCompl (D.m x) diskSet) v

def Regular (A B : Morph V V) := ∀ x (w : Circle),
  Function.Bijective ((w : ℂ) • A.m x + B.m x)

def Avoids (D : Morph V V) := ∀ x (w : Circle),
  Function.Bijective ((w : ℂ) • (1 : Module.End ℂ (V.F x)) + D.m x)

lemma denomBij (h : Avoids D) (x : X) (z : ℂ) (hz : ‖z‖ = 1) :
    Function.Bijective (z • (1 : Module.End ℂ (V.F x)) - D.m x) := by
  have e := Pencil.scale_bijective (-1) (by norm_num) _ (h x
    ⟨-z,mem_sphere_zero_iff_norm.mpr ((norm_neg _).trans hz)⟩)
  change Function.Bijective ((-1 : ℂ) • ((-z) • (1 : Module.End ℂ (V.F x)) + D.m x)) at e
  rwa [neg_one_smul,neg_smul,neg_add,neg_neg,← sub_eq_add_neg] at e

variable {N : ℕ} (J : RealGluing.Split V N)

lemma trivialCont (m : Morph (trivial t N) (trivial t N)) (v : Vec N) :
    Continuous (fun x => m.m x v) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (m.cont x x v).continuousAt (by simp [RealGluingSpec.trivial])

def den (x : X) (z : ℂ) := Pencil.ambientMap (J.incl x) (J.proj x)
  (z • (1 : Module.End ℂ (V.F x)) - D.m x)

def response (x : X) (z : ℂ) : V.F x →ₗ[ℂ] Vec N :=
  z • (Ring.inverse (den D J x z)).toLinearMap.comp (J.incl x)

lemma respEq (h : Avoids D) (x : X) (z : ℂ) (hz : ‖z‖ = 1) (v : V.F x) :
    response D J x z (z • v - D.m x v) = z • J.incl x v :=
  congrArg (fun w : Vec N => z • w) (Pencil.ambientInv _ _ (J.left x) _
    (denomBij D h x z hz) v)

lemma respCont (h : Avoids D) (v : Vec N) :
    Continuous (fun p : X × Circle => response D J p.1 p.2 (J.proj p.1 v)) := by
  let a := fun p : X × Circle => den D J p.1 p.2
  have ci (w : Vec N) : Continuous (fun p : X × Circle => J.incl p.1 (J.proj p.1 w)) :=
    (trivialCont (Ops.comp J.i J.r) w).comp continuous_fst
  have ca : Continuous (fun p => Ring.inverse (a p)) := by
    apply Pencil.continuousInv a (fun p => Pencil.ambientUnit _ _ (J.left _) _
      (denomBij D h _ _ p.2.norm_coe))
    intro w
    have cd : Continuous (fun p : X × Circle => J.incl p.1 (D.m p.1 (J.proj p.1 w))) :=
      (trivialCont (Ops.comp J.i (Ops.comp D J.r)) w).comp continuous_fst
    simp only [a,den,Pencil.ambientApply,LinearMap.sub_apply,LinearMap.smul_apply,
      Module.End.one_apply,map_sub,map_smul]
    exact (((continuous_subtype_val.comp continuous_snd).smul (ci w)).sub cd).add
      (continuous_const.sub (ci w))
  exact (continuous_subtype_val.comp continuous_snd).smul (ca.clm_apply (ci v))

open Real
lemma integralPr (h : Avoids D) (x : X) (v : V.F x) :
    circleAverage (fun z => response D J x z v) 0 1 = J.incl x (pr D diskSet x v) := by
  have hi (u : V.F x) : CircleIntegrable (fun z => response D J x z u) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    rw [continuousOn_iff_continuous_domRestrict]
    have hc := (respCont D J h (J.incl x u)).comp
      ((continuous_const (y := x)).prodMk (continuous_id (X := Circle)))
    simp only [Function.comp_def, id_eq, J.proj_incl] at hc
    exact hc
  let f := Submodule.prodEquivOfIsCompl _ _ (spectralCompl (D.m x) diskSet)
  obtain ⟨⟨a,b⟩,rfl⟩ := f.surjective v
  have hp : pr D diskSet x (f (a,b)) = a.val := by
    change (f.symm (f (a,b))).1.val = _
    rw [LinearEquiv.symm_apply_apply]
  rw [hp]
  change circleAverage (fun z => response D J x z (a.val + b.val)) 0 1 = _
  simp_rw [map_add]
  rw [circleAverage_fun_add (hi a) (hi b),
    Pencil.resolventInner _ _ _ (respEq D J h x) _ a.property,
    Pencil.resolventOuter _ _ _ (respEq D J h x) (fun z hz => (denomBij D h x z hz).1)
      _ b.property,add_zero]

def embedded (S : Set ℂ) (x : X) : Vec N →L[ℂ] Vec N :=
  ((J.incl x).comp ((pr D S x).comp (J.proj x))).toContinuousLinearMap

lemma innerCont (h : Avoids D) : Continuous (embedded D J diskSet) := by
  apply continuous_clm_apply.mpr
  intro v
  have hc : Continuous (fun x =>
      circleAverage (fun z => response D J x z (J.proj x v)) 0 1) := by
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) (f := fun x s => response D J x
        (circleMap 0 1 s) (J.proj x v)) ?_ 0 (2 * π)).const_smul ((2 * π)⁻¹)
    let w : ℝ → Circle := fun s => ⟨circleMap 0 1 s,mem_sphere_zero_iff_norm.mpr (by simp)⟩
    have cw : Continuous w := by unfold w; fun_prop
    exact (respCont D J h v).comp (continuous_fst.prodMk (cw.comp continuous_snd))
  simp_rw [integralPr D J h] at hc
  exact hc

lemma outerCont (h : Avoids D) : Continuous (embedded D J diskSetᶜ) := by
  apply continuous_clm_apply.mpr
  intro v
  apply ((trivialCont (Ops.comp J.i J.r) v).sub
    (continuous_clm_apply.mp (innerCont D J h) v)).congr
  intro x
  change J.incl x (J.proj x v) - J.incl x (pr D diskSet x (J.proj x v)) =
    J.incl x (pr D diskSetᶜ x (J.proj x v))
  rw [← map_sub]
  exact congrArg (J.incl x) (sub_eq_iff_eq_add'.mpr (prSum D x _).symm)

structure Part (S : Set ℂ) where
  B : RealBundle t
  i : Morph B V
  r : Morph V B
  left : ∀ x v, r.m x (i.m x v) = v
  right : ∀ x v, i.m x (r.m x v) = pr D S x v

open RealGluing.Image in
def makePart (S : Set ℂ) (hs : ∀ z, conj z ∈ S ↔ z ∈ S)
    (hc : Continuous (embedded D J S)) : Part D S := by
  let K : Image.Projector t N := {
    P := embedded D J S
    cont := hc
    idem := by
      intro x v
      change J.incl x (pr D S x (J.proj x (J.incl x (pr D S x (J.proj x v))))) = _
      rw [J.proj_incl]
      exact congrArg (J.incl x) (Submodule.projection_apply_of_mem_left _
        (Submodule.projection_apply_mem _ _))
    real := by
      intro x v
      change J.i.m _ (pr D S _ (J.r.m _ ((trivial t N).lift x v))) =
        (trivial t N).lift x (J.i.m _ (pr D S _ (J.r.m x v)))
      erw [J.r.real x v,prReal D S hs,J.i.real] }
  let i : Morph (bundle K) (trivial t N) := {
    m := inc K
    real := fun _ _ => rfl
    cont := fun a _ v => (K.cont.clm_apply (continuous_const (y := inc K a v))).continuousOn }
  let r : Morph (trivial t N) (bundle K) := {
    m := project K
    real := fun x v => inc_inj K _ (K.real x v)
    cont := fun _ j v _ h => (get_cont K (ContinuousMap.id X) j h.2
      (fun y => project K y v) (K.cont.continuousAt.clm_apply continuousAt_const)).continuousWithinAt }
  refine ⟨bundle K,Ops.comp J.r i,Ops.comp r J.i,?_,?_⟩
  · intro x v
    apply inc_inj K
    change K.P x (J.incl x (J.proj x (inc K x v))) = inc K x v
    have he (w) : K.P x (J.incl x w) = J.incl x (pr D S x w) := by
      change J.incl x (pr D S x (J.proj x (J.incl x w))) = _
      rw [J.proj_incl]
    rw [he]
    exact fix_inc K x v
  · intro x v
    change J.proj x (J.incl x (pr D S x (J.proj x (J.incl x v)))) = _
    rw [J.proj_incl,J.proj_incl]

variable {D} {S : Set ℂ}
namespace Part
variable (U : Part D S)
def op := Ops.comp U.r (Ops.comp D U.i)

lemma mem (x) (v : U.B.F x) : U.i.m x v ∈ Pencil.spectral (D.m x) S := by
  apply (Submodule.projection_eq_self_iff (spectralCompl (D.m x) S) _).mp
  exact (U.right x _).symm.trans (congrArg (U.i.m x) (U.left x v))

lemma intertwine (x) (v : U.B.F x) : U.i.m x (U.op.m x v) = D.m x (U.i.m x v) :=
  (U.right x _).trans (Submodule.projection_apply_of_mem_left (spectralCompl (D.m x) S)
    (Pencil.spectralStable _ _ _ (U.mem x v)))

def equiv (x : X) : U.B.F x ≃ₗ[ℂ] Pencil.spectral (D.m x) S :=
  { (U.i.m x).codRestrict _ (U.mem x) with
    invFun := fun v => U.r.m x v.val
    left_inv := U.left x
    right_inv := fun v => Subtype.ext ((U.right x v.val).trans
      (Submodule.projection_apply_of_mem_left (spectralCompl (D.m x) S) v.property)) }

lemma bij (x) (z : ℂ)
    (h : Function.Bijective (z • (1 : Module.End ℂ (Pencil.spectral (D.m x) S)) -
      Pencil.block (D.m x) S)) :
    Function.Bijective (z • (1 : Module.End ℂ (U.B.F x)) - U.op.m x) := by
  have he : (U.equiv x).toLinearMap.comp
      (z • (1 : Module.End ℂ (U.B.F x)) - U.op.m x) =
      (z • (1 : Module.End ℂ (Pencil.spectral (D.m x) S)) - Pencil.block (D.m x) S).comp
        (U.equiv x).toLinearMap := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change U.i.m x (z • v - U.op.m x v) = z • U.i.m x v - D.m x (U.i.m x v)
    rw [map_sub,map_smul,U.intertwine]
  have hi := h.comp (U.equiv x).bijective
  have hj : Function.Bijective ((U.equiv x).toLinearMap.comp
      (z • (1 : Module.End ℂ (U.B.F x)) - U.op.m x)) := he.symm ▸
        (show Function.Bijective ((z • (1 : Module.End ℂ (Pencil.spectral (D.m x) S)) -
          Pencil.block (D.m x) S).comp (U.equiv x).toLinearMap) from hi)
  exact ⟨fun _ _ e => hj.1 (congrArg (U.equiv x) e),fun y => by
    obtain ⟨v,hv⟩ := hj.2 (U.equiv x y)
    exact ⟨v,(U.equiv x).injective hv⟩⟩
end Part

structure Blocks (D : Morph V V) where
  P : RealBundle t
  Q : RealBundle t
  e : Iso (directSum P Q) V
  d : Morph P P
  g : Morph Q Q
  p : Morph V V
  proj : ∀ x (u : P.F x) (v : Q.F x), p.m x (e.e x (u,v)) = e.e x (u,0)
  diagEq : ∀ x, (e.e x).conj ((d.m x).prodMap (g.m x)) = D.m x
  inner : ∀ x (z : ℂ), 1 ≤ ‖z‖ → Function.Bijective (z • (1 : Module.End ℂ (P.F x)) - d.m x)
  outer : ∀ x (z : ℂ), ‖z‖ ≤ 1 → Function.Bijective (z • (1 : Module.End ℂ (Q.F x)) - g.m x)

def blocks (D : Morph V V) (h : Avoids D) (J : RealGluing.Split V N) : Blocks D := by
  have hs (z : ℂ) : conj z ∈ diskSet ↔ z ∈ diskSet := by simp [Pencil.diskSet]
  let U := makePart D J diskSet hs (innerCont D J h)
  let W := makePart D J diskSetᶜ (fun z => (hs z).not) (outerCont D J h)
  let m := Ops.add (Ops.comp U.i (Ops.fst U.B W.B)) (Ops.comp W.i (Ops.snd U.B W.B))
  let f (x : X) := ((U.equiv x).prodCongr (W.equiv x)).trans
    (Submodule.prodEquivOfIsCompl _ _ (spectralCompl (D.m x) diskSet))
  let e := isoOfBijective m (fun x => (f x).bijective)
  refine ⟨U.B,W.B,e,U.op,W.op,Ops.comp U.i U.r,?_,?_,?_,?_⟩
  · intro x u v
    change U.i.m x (U.r.m x (U.i.m x u + W.i.m x v)) = U.i.m x u + W.i.m x 0
    rw [U.right,map_add,map_zero]
    unfold pr
    rw [Submodule.projection_apply_of_mem_left _ (U.mem x u),
      Submodule.projection_apply_of_mem_right _ (W.mem x v)]
  · intro x
    exact Pencil.conjugateSum (U := U.B.F x) (V := W.B.F x) (e.e x) _ _ _ (U.i.m x) (W.i.m x) (fun _ _ => rfl)
      (U.intertwine x) (W.intertwine x)
  · exact fun x z hz => U.bij x z ((Pencil.blockBounds _ (h x)).1 z hz)
  · exact fun x z hz => W.bij x z ((Pencil.blockBounds _ (h x)).2 z hz)

def scale (r : ℝ) (A : Morph V V) : Morph V V where
  m x := (r : ℂ) • A.m x
  real x v := by simp only [LinearMap.smul_apply,map_smulₛₗ,A.real,Complex.conj_ofReal]
  cont i j v := by
    simp only [LinearMap.smul_apply,map_smul]
    exact continuousOn_const.smul (A.cont i j v)

def Good (A B : Morph V V) (r : ℝ) := 0 ≤ r ∧ r < 1 ∧
  ∀ s ∈ Set.Icc r 1, ∀ x, Function.Bijective (A.m x + (s : ℂ) • B.m x)

lemma goodExists [CompactSpace X] (A B : Morph V V) (h : Regular A B) : ∃ r, Good A B r := by
  let s : Action (ℝ × X) := ⟨fun p => (p.1,t.act p.2),
    continuous_fst.prodMk (t.cont.comp continuous_snd), fun _ => Prod.ext rfl (t.square _)⟩
  let W := pull V (show Map s t from ⟨ContinuousMap.snd,fun _ => rfl⟩)
  let m : Morph W W := {
    m p := A.m p.2 + (p.1 : ℂ) • B.m p.2
    real p v := by
      change A.m _ (V.lift p.2 v) + (p.1 : ℂ) • B.m _ (V.lift p.2 v) =
        V.lift p.2 (A.m _ v + (p.1 : ℂ) • B.m _ v)
      erw [A.real p.2 v,B.real p.2 v,map_add,map_smulₛₗ,Complex.conj_ofReal]
      rfl
    cont i j v := by
      change ContinuousOn (fun p : ℝ × X => V.get j.2 p.2
        (A.m p.2 (V.put i.2 p.2 v) + (p.1 : ℂ) • B.m p.2 (V.put i.2 p.2 v))) _
      simp only [map_add,map_smul]
      exact ((A.cont i.2 j.2 v).comp continuous_snd.continuousOn (fun _ h => h)).add
        ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.smul
          ((B.cont i.2 j.2 v).comp continuous_snd.continuousOn (fun _ h => h))) }
  apply Pencil.tube _ (open_bijective m)
  intro x
  change Function.Bijective (A.m x + ((1 : ℝ) : ℂ) • B.m x)
  simpa using h x 1

variable (A B : Morph V V) (r : ℝ) (hr : Good A B r)
def changeOfBasis (hr : Good A B r) : Iso V V :=
  isoSymm (isoOfBijective (Ops.add A (scale r B)) (hr.2.2 r ⟨le_rfl,hr.2.1.le⟩))

def normalized (hr : Good A B r) := Ops.comp (Ops.add (scale r A) B)
  (Ops.ofIso (changeOfBasis A B r hr))

lemma cancelLeading (x) (v : V.F x) :
    (A.m x + (r : ℂ) • B.m x) ((changeOfBasis A B r hr).e x v) = v :=
  (LinearEquiv.ofBijective _ (hr.2.2 r ⟨le_rfl,hr.2.1.le⟩ x)).apply_symm_apply v

lemma normalizedEq (x) : ((normalized A B r hr).m x).comp (A.m x + (r : ℂ) • B.m x) =
    (r : ℂ) • A.m x + B.m x := by
  apply LinearMap.ext
  intro v
  exact congrArg ((r : ℂ) • A.m x + B.m x)
    ((LinearEquiv.ofBijective _ (hr.2.2 r ⟨le_rfl,hr.2.1.le⟩ x)).symm_apply_apply v)

lemma normalizedAvoids (h : Regular A B) : Avoids (normalized A B r hr) := by
  intro x w
  let c := changeOfBasis A B r hr
  have he : (w : ℂ) • (1 : Module.End ℂ (V.F x)) + (normalized A B r hr).m x =
      ((w : ℂ) • (A.m x + (r : ℂ) • B.m x) + ((r : ℂ) • A.m x + B.m x)).comp
        (c.e x).toLinearMap := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
      Module.End.one_apply,LinearEquiv.coe_coe]
    change _ = (w : ℂ) • ((A.m x + (r : ℂ) • B.m x) (c.e x v)) + _
    rw [cancelLeading A B r hr]
    rfl
  rw [he]
  exact (Pencil.transform _ _ (h x) r hr.1 hr.2.1 w).comp (c.e x).bijective

def liftCyl (m : Morph V V) : Morph (cylE V) (cylE V) where
  m p := m.m p.1
  real p v := m.real p.1 v
  cont i j v := (m.cont i.1 j.1 v).comp continuous_fst.continuousOn (fun _ h => h)

def vary (f : I → ℝ) (hf : Continuous f) (m : Morph V V) : Morph (cylE V) (cylE V) where
  m p := (scale (f p.2) m).m p.1
  real p v := (scale (f p.2) m).real p.1 v
  cont i j v := by
    change ContinuousOn (fun p : X × I => V.get j.1 p.1
      ((f p.2 : ℂ) • m.m p.1 (V.put i.1 p.1 v))) _
    simp only [map_smul]
    exact (Complex.continuous_ofReal.comp (hf.comp continuous_snd)).continuousOn.smul
      ((m.cont i.1 j.1 v).comp continuous_fst.continuousOn (fun _ h => h))

lemma loopOfRegular (h : Regular A B) :
    Loop (E := V) (fun x w => (w : ℂ) • A.m x + B.m x) := by
  refine ⟨h,?_,?_⟩
  · intro x w v
    simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smulₛₗ,
      Circle.coe_inv_eq_conj,A.real,B.real]
  · intro i j v
    simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
    exact ((continuous_subtype_val.comp continuous_snd).continuousOn.smul
      ((A.cont i j v).comp continuous_fst.continuousOn (fun _ h => h))).add
      ((B.cont i j v).comp continuous_fst.continuousOn (fun _ h => h))

open Pencil (firstTime secondTime stageA stageB)
def pathCoeff (a b c q : Morph V V) (r : ℝ) : Morph (cylE V) (cylE V) :=
  Ops.add (Ops.comp (Ops.add (liftCyl a) (vary (firstTime r) (by unfold firstTime; fun_prop) b))
    (liftCyl c)) (vary (fun s => -secondTime s) (by unfold secondTime; fun_prop) q)

lemma pathCoeffEq (a b c q : Morph V V) (x : X) (s : I) :
    (pathCoeff a b c q r).m (x,s) =
      (a.m x + (firstTime r s : ℂ) • b.m x).comp (c.m x) + (-(secondTime s : ℂ)) • q.m x := by
  rw [← Complex.ofReal_neg]
  rfl

lemma deform (h : Regular A B) (K : Blocks (normalized A B r hr)) :
    PathOf (E := V)
      (fun x w => ((w : ℂ) • A.m x + B.m x).comp ((changeOfBasis A B r hr).e x).toLinearMap)
      (fun x w => (K.e.e x).conj (((w : ℂ) • (1 : Module.End ℂ (K.P.F x))).prodMap
        (K.g.m x))) false := by
  let c := Ops.ofIso (changeOfBasis A B r hr)
  let d := normalized A B r hr
  let a := pathCoeff A B c (Ops.sub (Ops.ident V) K.p) r
  let b := pathCoeff B A c (Ops.comp d K.p) r
  let f (x) : (K.P.F x × K.Q.F x) ≃ₗ[ℂ] V.F x := K.e.e x
  have ha (x s) : a.m (x,s) = stageA (A.m x) (B.m x) (c.m x) (K.p.m x) r s :=
    pathCoeffEq r A B c _ x s
  have hb (x s) : b.m (x,s) = stageB (A.m x) (B.m x) (c.m x) (K.p.m x) (d.m x) r s :=
    pathCoeffEq r B A c _ x s
  have reg : Regular a b := by
    rintro ⟨x,s⟩ w
    erw [ha,hb]
    rcases le_total (2*s.val) 1 with hs|hs
    · exact Pencil.firstRegular _ _ _ _ _ r hr.1 hr.2.1 (h x)
        ((changeOfBasis A B r hr).e x).bijective s hs w
    · exact Pencil.secondRegular _ _ _ _ _ r (f x) (K.d.m x) (K.g.m x)
        (cancelLeading A B r hr x) (normalizedEq A B r hr x) (K.proj x) (K.diagEq x)
        (K.inner x) (K.outer x) s hs w
  refine ⟨_,loopOfRegular a b reg,?_,?_,by simp⟩
  · intro x w
    erw [ha,hb]
    have h0 : firstTime r 0 = 0 := by simp [Pencil.firstTime]
    have h1 : secondTime 0 = 0 := by norm_num [Pencil.secondTime]
    simp only [stageA,stageB,h0,h1,Complex.ofReal_zero,neg_zero,zero_smul,add_zero]
    rfl
  · intro x w
    erw [ha,hb]
    apply LinearMap.ext
    intro y
    obtain ⟨⟨u,v⟩,rfl⟩ := (f x).surjective y
    have hs := Pencil.secondAction (A.m x) (B.m x) (c.m x) (K.p.m x) (d.m x) r
      (f x) (K.d.m x) (K.g.m x) (cancelLeading A B r hr x) (normalizedEq A B r hr x)
      (K.proj x) (K.diagEq x) 1 (by norm_num) u v
    have h1 : secondTime 1 = 1 := by norm_num [Pencil.secondTime]
    dsimp only at hs
    rw [h1,sub_self,Complex.ofReal_zero,zero_smul,zero_smul] at hs
    change ((w : ℂ) • stageA (A.m x) (B.m x) (c.m x) (K.p.m x) r 1 +
      stageB (A.m x) (B.m x) (c.m x) (K.p.m x) (d.m x) r 1) (f x (u,v)) =
      (f x).conj (((w : ℂ) • (1 : Module.End ℂ (K.P.F x))).prodMap (K.g.m x)) (f x (u,v))
    rw [LinearMap.add_apply,LinearMap.smul_apply,hs.1,hs.2,← map_smul,← map_add,
      LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,LinearMap.prodMap_apply]
    simp [Prod.smul_mk,Prod.mk_add_mk]

theorem spectral : RealPencilSpec.spectralType.{u} := by
  intro X _ _ _ t E n a h
  let V := tuples E n
  let L := realize a
  have reg : Regular L.A L.B := by
    intro x w
    have he : (w : ℂ) • L.A.m x + L.B.m x = (L.c x).conj (pencil a x w) := by
      apply LinearMap.ext
      intro v
      obtain ⟨u,rfl⟩ := (L.c x).surjective v
      rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
      exact L.eqn x w u
    rw [he]
    exact (L.c x).bijective.comp ((companionRegular a x w (h x w)).comp (L.c x).symm.bijective)
  obtain ⟨r,hr⟩ := goodExists L.A L.B reg
  obtain ⟨N,i,j,hj⟩ := RealGluing.retract V
  let K := blocks _ (normalizedAvoids L.A L.B r hr reg) (N := N) ⟨i,j,hj⟩
  refine ⟨V,L,K.P,K.Q,K.e,K.g,⟨r,K.d,hr.1,hr.2.1,hr.2.2,?_,K.inner,K.outer⟩,
    changeOfBasis L.A L.B r hr,deform L.A L.B r hr reg K⟩
  intro x v
  have he := LinearMap.congr_fun (normalizedEq L.A L.B r hr x) v
  rw [← K.diagEq x] at he
  exact he

end IndexGeometry.TOP05.RealSpectrum
