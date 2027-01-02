import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Interval
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.SixTerm
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.ScalarK

noncomputable section
namespace IndexGeometry.AN10.D01.Interval
open StableData.Spec StableOperations ProjectionNormal Groups Basics
open Suspension.Spec SuspendedMatrices IndexMap SuspendedBoundary Algebra GrothendieckAddGroup
open BottMap.Spec (phase circle)
open InvertiblePicture (uc)
open Star.Spec (inclusion)
open IndexGeometry.AN10.D01.Interval.Spec
set_option maxHeartbeats 4000000

def ramp (s : C(unitInterval,unitInterval)) : A :=
  ⟨fun t => ((s t).val : ℂ), by fun_prop⟩

def left : C(unitInterval,unitInterval) := ⟨unitInterval.symm, by fun_prop⟩
def right : C(unitInterval,unitInterval) := ContinuousMap.id _

lemma extension : IsExtension inc ends := by
  refine ⟨fun _ _ e => Subtype.ext e, Set.ext fun f => ?_, ?_⟩
  · constructor
    · rintro ⟨g,rfl⟩
      exact Prod.ext (g.property 0 (by simp)) (g.property 1 (by simp))
    · intro e
      change (f 0, f 1) = (0,0) at e
      refine ⟨⟨f,?_⟩,rfl⟩
      rintro t (rfl|ht)
      · exact congrArg Prod.fst e
      · change t = 1 at ht
        subst t
        exact congrArg Prod.snd e
  · rintro ⟨a,b⟩
    refine ⟨a • ramp left + b • ramp right, ?_⟩
    change (a * ↑(unitInterval.symm 0).val + b * ↑(0 : unitInterval).val,
      a * ↑(unitInterval.symm 1).val + b * ↑(1 : unitInterval).val) = (a,b)
    simp

def L : ℂ →⋆ₙₐ[ℂ] D where
  toFun x := (x,0)
  map_zero' := rfl
  map_add' _ _ := Prod.ext rfl (zero_add _).symm
  map_mul' _ _ := Prod.ext rfl (zero_mul _).symm
  map_star' _ := Prod.ext rfl (star_zero _).symm
  map_smul' _ _ := Prod.ext rfl (smul_zero _).symm

def R : ℂ →⋆ₙₐ[ℂ] D where
  toFun x := (0,x)
  map_zero' := rfl
  map_add' _ _ := Prod.ext (zero_add _).symm rfl
  map_mul' _ _ := Prod.ext (zero_mul _).symm rfl
  map_star' _ := Prod.ext (star_zero _).symm rfl
  map_smul' _ _ := Prod.ext (smul_zero _).symm rfl

abbrev sndMap := NonUnitalStarAlgHom.snd ℂ ℂ ℂ

lemma splitExt : IsExtension L sndMap := by
  refine ⟨fun _ _ e => congrArg Prod.fst e, Set.ext fun x => ?_, fun y => ⟨R y,rfl⟩⟩
  constructor
  · rintro ⟨a,rfl⟩
    rfl
  · exact fun e => ⟨x.1,Prod.ext rfl (Eq.symm e)⟩

def scalar : ℤ ≃+ K0 ℂ :=
  ((kernelEquiv ℂ).trans (AddEquiv.ofBijective ScalarK.rankMap
    ⟨ScalarK.rank_injective,ScalarK.rank_surjective⟩)).symm

def pairMap : ℤ × ℤ →+ K0 D :=
  ((kZero L).comp scalar.toAddMonoidHom).coprod ((kZero R).comp scalar.toAddMonoidHom)

lemma pairBij : Function.Bijective pairMap := by
  obtain ⟨inj,ker,_,sec⟩ := Split.zeroSplit splitExt (s:=R) (fun _ => rfl)
  have kill (a : K0 ℂ) := (ker (kZero L a)).mpr ⟨a,rfl⟩
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ e
    change kZero L (scalar a) + kZero R (scalar b) = kZero L (scalar c) + kZero R (scalar d) at e
    have h := congrArg (kZero sndMap) e
    rw [map_add,map_add,kill,kill,sec _,sec _,zero_add,zero_add] at h
    have := scalar.injective h
    subst d
    exact Prod.ext (scalar.injective (inj (add_right_cancel e))) rfl
  · intro y
    obtain ⟨x,hx⟩ := (ker (y - kZero R (kZero sndMap y))).mp (by rw [map_sub,sec _,sub_self])
    refine ⟨(scalar.symm x,scalar.symm (kZero sndMap y)),?_⟩
    change kZero L (scalar (scalar.symm x)) + kZero R (scalar (scalar.symm _)) = y
    rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,hx,sub_add_cancel]

abbrev basis := AddEquiv.ofBijective pairMap pairBij
abbrev wind := scalar.trans (Bott.bottIso ℂ)
abbrev P := amp (inclusion ℂ) (1 : M ℂ 1)
lemma proj : Projection (U ℂ) P := ampP _ po

lemma scalarOne : (scalar 1).val = of (v proj) := by
  have e : scalar.symm ( (kernelEquiv ℂ).symm (of (v (po (C:=ℂ) (n:=1)))) ) = 1 := by
    change ScalarK.rankMap (kernelEquiv ℂ ((kernelEquiv ℂ).symm _)) = 1
    rw [AddEquiv.apply_symm_apply,ScalarK.rank_of]
    change ((1 : Matrix (Fin 1) (Fin 1) ℂ).rank : ℤ) = 1
    simp [Matrix.rank_one]
  rw [← e,AddEquiv.apply_symm_apply]
  exact gv_of (inclusion ℂ) (po (n:=1))

lemma normal {B : Type} [NonUnitalCStarAlgebra B] {x : AugMat B 1}
    (hx : Projection (U B) x) (h : eps x = 0) :
    of (v hx) = of (v hx) - of (v (liftP (A:=B) (epsP hx))) := by
  rw [vcongr (liftP (A:=B) (epsP hx)) pz (by rw [h,map_zero]),vz,map_zero,sub_zero]

lemma pointEq (f : ℂ →⋆ₙₐ[ℂ] D) : push f P = point (f 1) := by
  apply CStarMatrix.ext
  intro i j
  have : i = j := Subsingleton.elim _ _
  subst j
  change Unitization.starMap f ↑((1 : M ℂ 1) i i) =
    ↑((Matrix.diagonal (fun _ : Fin 1 => f 1)) i i)
  rw [Unitization.starMap_inr,CStarMatrix.one_apply,ite_eq_left rfl,Matrix.diagonal_apply_eq]

lemma coord (f : ℂ →⋆ₙₐ[ℂ] D) :
    ∃ hp : Projection (U D) (point (f 1)), (kZero f (scalar 1)).val = of (v hp) := by
  have hp := ampP (unitMap f) proj
  have h : Projection (U D) (point (f 1)) := pointEq f ▸ (show Projection (U D) (push f P) from hp)
  refine ⟨h,?_⟩
  change gvMap (unitMap f) (scalar 1).val = _
  rw [scalarOne,gv_of]
  exact congrArg of (vcongr _ _ (pointEq f))

abbrev loop := BottMap.loop proj
lemma loopPhase (t : unitInterval) : atTime 1 t loop = phase P t := by
  rw [loop,BottMap.atLoop,BottMap.normalized,show eps P = 0 from rfl,map_zero]
  simp [phase]

lemma windOne : wind 1 = uc loop (BottMap.loopRel proj) :=
  BottMap.formula (scalar 1) proj (scalarOne.trans (normal proj rfl))

def evaluate (t : unitInterval) : A →⋆ₙₐ[ℂ] ℂ where
  toFun f := f t
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

def liftRamp (s : C(unitInterval,unitInterval)) : AugMat A 1 :=
  amp (inclusion A) (CStarMatrix.ofMatrix (Matrix.diagonal fun _ => ramp s))

lemma selfRamp (s : C(unitInterval,unitInterval)) : star (liftRamp s) = liftRamp s := by
  unfold liftRamp
  rw [← map_star]
  apply congrArg
  apply CStarMatrix.ext
  intro i j
  have : i = j := Subsingleton.elim _ _
  subst j
  rw [CStarMatrix.star_apply]
  change star (Matrix.diagonal (fun _ : Fin 1 => ramp s) i i) = Matrix.diagonal _ i i
  rw [Matrix.diagonal_apply_eq]
  apply ContinuousMap.ext
  intro t
  change star ((s t).val : ℂ) = ((s t).val : ℂ)
  simp

lemma endRamp (s : C(unitInterval,unitInterval)) :
    push ends (liftRamp s) = point (ends (ramp s)) := by
  apply CStarMatrix.ext
  intro i j
  have : i = j := Subsingleton.elim _ _
  subst j
  change Unitization.starMap ends ↑(Matrix.diagonal (fun _ : Fin 1 => ramp s) i i) =
    ↑(Matrix.diagonal (fun _ : Fin 1 => ends (ramp s)) i i)
  rw [Unitization.starMap_inr,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]

lemma evalRamp (s : C(unitInterval,unitInterval)) (t : unitInterval) :
    push (evaluate t) (liftRamp s) = ((s t).val : ℂ) • P := by
  apply CStarMatrix.ext
  intro i j
  have : i = j := Subsingleton.elim _ _
  subst j
  change Unitization.starMap (evaluate t) ↑(Matrix.diagonal (fun _ : Fin 1 => ramp s) i i) =
    ((s t).val : ℂ) • inclusion ℂ ((1 : M ℂ 1) i i)
  rw [Unitization.starMap_inr,Matrix.diagonal_apply_eq,CStarMatrix.one_apply,ite_eq_left rfl,
    ← map_smul,smul_eq_mul,mul_one]
  rfl

lemma boundary (s : C(unitInterval,unitInterval)) (b : K0 D)
    (hp : Projection (U D) (point (ends (ramp s)))) (hb : b.val = of (v hp))
    {y : AugMat (SA ℂ) 1} (hy : StableOperations.Rel y)
    (e : ∀ t, atTime 1 t y = phase P (s t)) :
    delta extension b = uc _ hy := by
  obtain ⟨w,hw,eq,h⟩ := SixTerm.exponential extension b hp (hb.trans (normal hp rfl))
    (liftRamp s) (selfRamp s) (endRamp s) rfl
  refine h.trans (ucCongr _ _ (loopExt ?_))
  intro t
  rw [e,← SixTerm.expProjection proj]
  change push (ev t) w = _
  have comp : (evaluate t).comp inc = ev t := rfl
  rw [← comp]
  change amp (unitMap ((evaluate t).comp inc)) w = _
  rw [ampComp]
  change push (evaluate t) (push inc w) = _
  rw [eq,SixTerm.expPush,evalRamp,smul_smul]
  rfl

set_option maxHeartbeats 600000
open scoped ComplexConjugate
lemma reversePhase (t : unitInterval) :
    atTime 1 t (star loop) = phase P (left t) := by
  have hc : star (circle t) = circle (left t) := by
    change conj (Complex.exp (SixTerm.angle t)) =
      Complex.exp (2 * Real.pi * Complex.I * (((1 - t.val : ℝ)) : ℂ))
    rw [← Complex.exp_conj,Complex.ofReal_sub,Complex.ofReal_one,mul_sub,mul_one,
      Complex.exp_sub,Complex.exp_two_pi_mul_I,one_div,← Complex.exp_neg]
    simp [SixTerm.angle,map_ofNat]
  rw [map_star,loopPhase]
  unfold phase
  rw [star_add,star_sub,star_one,star_smul,proj.1,hc]

lemma negative :
    uc (star loop) (rel_star (BottMap.loopRel proj)) = - wind 1 := by
  rw [windOne]
  apply eq_neg_of_add_eq_zero_left
  rw [← Split.ucMul]
  exact (ucCongr _ rel_one (BottMap.loopRel proj).1.1).trans ucZero

lemma leftEnd : ends (ramp left) = (1,0) := by
  change (((unitInterval.symm 0).val : ℂ), ((unitInterval.symm 1).val : ℂ)) = (1,0)
  simp

lemma rightEnd : ends (ramp right) = (0,1) := by
  change (((0 : unitInterval).val : ℂ), ((1 : unitInterval).val : ℂ)) = (0,1)
  simp

lemma compute (hl : delta extension (basis (1,0)) = -wind 1)
    (hr : delta extension (basis (0,1)) = wind 1) (m n : ℤ) :
    delta extension (basis (m,n)) = wind (n-m) := by
  have pair : (m,n) = m • ((1,0) : ℤ × ℤ) + n • ((0,1) : ℤ × ℤ) := by
    ext <;> simp
  rw [pair,map_add,map_add,map_zsmul,map_zsmul,map_zsmul,map_zsmul,hl,hr,
    smul_neg,← map_zsmul,← map_zsmul,map_sub]
  rw [zsmul_eq_mul,zsmul_eq_mul,mul_one,mul_one,Int.cast_id,Int.cast_id,sub_eq_add_neg,add_comm]

theorem interval : IndexGeometry.AN10.D01.Interval.Spec.interval := by
  obtain ⟨l,el⟩ := coord L
  obtain ⟨r,er⟩ := coord R
  have bl : basis (1,0) = kZero L (scalar 1) := by
    change kZero L (scalar 1) + kZero R (scalar 0) = _
    rw [map_zero,map_zero,add_zero]
  have br : basis (0,1) = kZero R (scalar 1) := by
    change kZero L (scalar 0) + kZero R (scalar 1) = _
    rw [map_zero,map_zero,zero_add]
  have vl : (basis (1,0)).val = of (v l) := (congrArg Subtype.val bl).trans el
  have vr : (basis (0,1)).val = of (v r) := (congrArg Subtype.val br).trans er
  refine ⟨extension,projectionMonoid,scalarRank,unitaryGroup,basis,wind,delta extension,l,r,
    vl,vr,⟨loop,BottMap.loopRel proj,windOne,fun t =>
      (BottMap.valueEq loop t).trans (loopPhase t)⟩,?_,?_⟩
  · intro b n x hx hp hz a sa ha hs
    exact SixTerm.exponential extension b hx hz a sa ha hs
  · apply compute
    · have h : ∃ hp : Projection (U D) (point (ends (ramp left))),
          (basis (1,0)).val = of (v hp) := by
        rw [leftEnd]
        exact ⟨l,vl⟩
      obtain ⟨hp,hb⟩ := h
      exact (boundary left _ hp hb (rel_star (BottMap.loopRel proj)) reversePhase).trans negative
    · have h : ∃ hp : Projection (U D) (point (ends (ramp right))),
          (basis (0,1)).val = of (v hp) := by
        rw [rightEnd]
        exact ⟨r,vr⟩
      obtain ⟨hp,hb⟩ := h
      exact (boundary right _ hp hb (BottMap.loopRel proj) loopPhase).trans windOne.symm

end IndexGeometry.AN10.D01.Interval
