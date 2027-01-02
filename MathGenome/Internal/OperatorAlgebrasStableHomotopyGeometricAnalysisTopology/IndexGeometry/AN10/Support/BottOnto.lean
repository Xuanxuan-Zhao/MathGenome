import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.BottOnto
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.BottMap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.LinearLoop
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Linearize
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
namespace IndexGeometry.AN10.BottOnto
open StableData.Spec Suspension.Spec StableOperations D01.Groups D01.Basics
open SuspendedMatrices InvertiblePicture BottMap.Spec
open Specs.IndexGeometry.AN10.BasedLoop (IsLoop IsHomotopy polynomialValue laurentValue stabilize)
open scoped CStarAlgebra Real
universe u
set_option maxHeartbeats 160000
variable {C : Type u} [CStarAlgebra C] {n : ℕ}
abbrev T := unitInterval
abbrev Mx (C : Type u) (n : ℕ) := Matrix (Fin n) (Fin n) C

def wind (t : T) := Circle.exp (2 * π * t.val)

lemma windC : Continuous wind := by unfold wind; fun_prop

lemma windVal (t : T) : (wind t : ℂ) = circle t := by
  rw [wind,Circle.coe_exp,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  change Complex.exp _ = Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ))
  congr 1
  ring

lemma windEnd (t : T) (h : t ∈ ({0,1} : Set T)) : wind t = 1 := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl <;> simp [wind]

lemma windSurj : Function.Surjective wind := by
  intro w
  obtain ⟨a,⟨ha,hb⟩,e⟩ := Circle.surjOn_exp_neg_pi_pi (Set.mem_univ w)
  have hp := Real.two_pi_pos
  have h : ∃ b : ℝ, 0 ≤ b ∧ b ≤ 2*π ∧ Circle.exp b = w := by
    by_cases l : 0 ≤ a
    · exact ⟨a,l,by linarith,e⟩
    exact ⟨a+2*π,by linarith,by linarith,(Circle.exp_add_two_pi a).trans e⟩
  obtain ⟨b,hb,hc,rfl⟩ := h
  exact ⟨⟨b/(2*π),div_nonneg hb hp.le,(div_le_one hp).mpr hc⟩,
    congrArg Circle.exp (mul_div_cancel₀ b hp.ne')⟩

def view (x : AugMat (SA C) n) (t : T) := down (atTime n t x)

lemma windEq {X : Type*} [One X] (v : T → X)
    (ends : ∀ t : T, t ∈ ({0,1} : Set T) → v t = 1)
    (s t : T) (he : wind s = wind t) : v s = v t := by
  have aux (s : T) : ∃ a : T, a.val < 1 ∧ wind a = wind s ∧ v a = v s := by
    rcases s.property.2.eq_or_lt with h|h
    · have : s = 1 := Subtype.ext h
      subst s
      exact ⟨0,zero_lt_one,(windEnd 0 (by simp)).trans (windEnd 1 (by simp)).symm,
        (ends 0 (by simp)).trans (ends 1 (by simp)).symm⟩
    exact ⟨s,h,rfl,rfl⟩
  obtain ⟨a,ha,ea,va⟩ := aux s
  obtain ⟨b,hb,eb,vb⟩ := aux t
  have mem (r : T) (hr : r.val < 1) : 2*π*r.val ∈ Set.Ico 0 (2*π) :=
    ⟨mul_nonneg Real.two_pi_pos.le r.property.1,mul_lt_of_lt_one_right Real.two_pi_pos hr⟩
  have m := Circle.exp_injOn_Ico (by simp : 2*π - 0 ≤ 2*π) (mem a ha) (mem b hb)
    (ea.trans (he.trans eb.symm))
  have ab : a = b := Subtype.ext (mul_left_cancel₀ Real.two_pi_pos.ne' m)
  rw [← va,← vb,ab]

lemma descend (v : T → Mx C n) (cv : Continuous v)
    (ends : ∀ t : T, t ∈ ({0,1} : Set T) → v t = 1) (iv : ∀ t, IsUnit (v t)) :
    ∃ f : Circle → Mx C n, IsLoop C n f ∧ ∀ t, f (wind t) = v t := by
  obtain ⟨r,hr⟩ := windSurj.hasRightInverse
  have E : (v ∘ r) ∘ wind = v := funext fun t => windEq v ends _ _ (hr (wind t))
  refine ⟨v ∘ r,⟨?_,?_,fun w => iv (r w)⟩,congrFun E⟩
  · apply (windC.isClosedMap.isQuotientMap windC windSurj).continuous_iff.mpr
    rw [E]
    exact cv
  · rw [← windEnd 0 (by simp)]
    exact (congrFun E 0).trans (ends 0 (by simp))

lemma asCircle {x : AugMat (SA C) n} (hx : I x) :
    ∃ f : Circle → Mx C n, IsLoop C n f ∧ ∀ t, f (wind t) = view x t := by
  have ends (t : T) (h : t ∈ ({0,1} : Set T)) : view x t = 1 := by
    have e : eps x = 1 := hx.2
    have l : scalarLift C (1 : Mat ℂ n) = 1 := ProjectionNormal.liftOne
    rw [view,endpoint x t h,e,l,d1]
  exact descend (fun t => CStarMatrix.ofMatrix.symm (view x t))
    (CStarMatrix.ofMatrixL.symm.continuous.comp (cdown.comp (loops n x).continuous))
    (fun t h => congrArg CStarMatrix.ofMatrix.symm (ends t h))
    (fun t => (downI ((invertible x).mp hx t)).map CStarMatrix.ofMatrixRingEquiv.symm)

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

lemma viewExt {x y : AugMat (SA C) n} (a : eps x = 1) (b : eps y = 1)
    (h : ∀ t, view x t = view y t) : x = y := by
  apply loopExt
  intro t
  apply split_ext (h t)
  rw [scalarAt,scalarAt,a,b]

lemma follow {x : AugMat (SA C) n} (hx : I x) {f g : Circle → Mx C n}
    {F : T → Circle → Mx C n} (h : IsHomotopy C n f g F)
    (a : ∀ t, view x t = f (wind t)) :
    ∃ y : AugMat (SA C) n, I y ∧ PathIn I x y ∧ ∀ t, view y t = g (wind t) := by
  let H := fun st : T × T => CStarMatrix.ofMatrix (F st.1 (wind st.2))
  have c : Continuous H := CStarMatrix.ofMatrixL.continuous.comp (h.1.comp (continuous_fst.prodMk (windC.comp continuous_snd)))
  have b (s t : T) (ht : t ∈ ({0,1} : Set T)) :
      H (s,t) = amplify (algebraMap ℂ C) (1 : Mat ℂ n) := by
    change CStarMatrix.ofMatrix (F s (wind t)) = _
    rw [windEnd t ht,(h.2.2.2 s).2.1]
    change (1 : Mat C n) = _
    apply CStarMatrix.ext
    intro i j
    change _ = algebraMap ℂ C ((1 : Mat ℂ n) i j)
    simp [CStarMatrix.one_apply]
  obtain ⟨p,⟨cp,ep,hp⟩,_⟩ := liftOrdinary 1 H c b
  have ip (s : T) : I (p s) := by
    apply (invertible _).mpr
    intro t
    apply (splitUnit _ ((scalarAt _ t).trans (ep s))).2.mpr
    rw [hp]
    exact ((h.2.2.2 s).2.2 (wind t)).map CStarMatrix.ofMatrixRingEquiv
  have e (s t : T) : view (p s) t = F s (wind t) := hp s t
  refine ⟨_,ip 1,⟨p,cp,viewExt (ep 0) hx.2 ?_,rfl,ip⟩,?_⟩
  · intro t
    rw [e,h.2.1,a]
  · intro t
    rw [e,h.2.2.1]

def shift (m : ℕ) (f : Circle → Mx C n) (w : Circle) := (w : ℂ)^m • f w

lemma shiftLoop (m : ℕ) {f : Circle → Mx C n} (h : IsLoop C n f) :
    IsLoop C n (shift m f) := by
  refine ⟨(continuous_subtype_val.pow m).smul h.1,by simp [shift,h.2.1],?_⟩
  intro w
  rw [shift,Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr (pow_ne_zero m (Circle.coe_ne_zero w))).map
    (algebraMap ℂ (Mx C n))).mul (h.2.2 w)

lemma shiftPoly (m : ℕ) (a : ℤ → Mx C n) :
    shift m (laurentValue C n m a) =
      polynomialValue C n (2*m) (fun j => a ((j : ℤ) - m)) := by
  funext w
  unfold shift laurentValue polynomialValue
  rw [Finset.smul_sum]
  symm
  refine Finset.sum_bij (fun j _ => (j : ℤ) - m) ?_ ?_ ?_ ?_
  · simp only [Finset.mem_range,Finset.mem_Icc]
    intros
    omega
  · intros
    omega
  · simp only [Finset.mem_Icc,Finset.mem_range]
    intro j hj
    exact ⟨(j+m).toNat,by omega,by omega⟩
  · intro j _
    rw [smul_smul,← zpow_natCast (w : ℂ) m,← zpow_add₀ (Circle.coe_ne_zero w),
      add_sub_cancel, zpow_natCast]

open D01.LinearLoop (loop projection admissible)

lemma reduceLinear {x : AugMat (SA C) n} (hx : I x) (b : Mat C n)
    (hb : admissible b) (ex : ∀ t, view x t = loop b (wind t)) :
    ∃ (p : Mat C n), Projection C p ∧ ∃ y : AugMat (SA C) n,
      I y ∧ PathIn I x y ∧ ∀ t, view y t = phase p t := by
  obtain ⟨_,hp,hs,F,c,i,based,start,stop⟩ :=
    (D01.LinearLoop.linearLoop (Mat C n)).2 b hb
  let G := fun (s : T) (w : Circle) => CStarMatrix.ofMatrix.symm (F (s,w))
  have h : IsHomotopy C n (fun w => CStarMatrix.ofMatrix.symm (loop b w))
      (fun w => CStarMatrix.ofMatrix.symm (loop (projection b) w)) G := by
    refine ⟨CStarMatrix.ofMatrixL.symm.continuous.comp c,
      funext fun w => congrArg CStarMatrix.ofMatrix.symm (start w),
      funext fun w => congrArg CStarMatrix.ofMatrix.symm (stop w),fun s => ⟨?_,?_,?_⟩⟩
    · exact CStarMatrix.ofMatrixL.symm.continuous.comp
        (c.comp (continuous_const.prodMk continuous_id))
    · exact congrArg CStarMatrix.ofMatrix.symm (based s)
    · exact fun w => (i (s,w)).map CStarMatrix.ofMatrixRingEquiv.symm
  obtain ⟨y,iy,path,ey⟩ := follow hx h ex
  refine ⟨_,⟨hs,hp⟩,y,iy,path,fun t => (ey t).trans ?_⟩
  change loop (projection b) (wind t) = phase (projection b) t
  rw [loop,phase,windVal,sub_smul,one_smul]
  abel

lemma viewBlock (x : AugMat (SA C) n) (k : ℕ) (t : T) :
    view (B x (1 : AugMat (SA C) k)) t = B (view x t) (1 : Mat C k) := by
  have e : atTime (n+k) t (B x (1 : AugMat (SA C) k)) =
      B (atTime n t x) (atTime k t 1) := ampB (unitMap (ev (A:=C) t)) _ _
  rw [view,e,map_one,db,d1]
  rfl

lemma reducePoly [Nontrivial C] {x : AugMat (SA C) n} (hx : I x)
    (d : ℕ) (a : ℕ → Mx C n) (ha : IsLoop C n (polynomialValue C n d a))
    (ex : ∀ t, view x t = polynomialValue C n d a (wind t)) :
    ∃ (p : Mat C (n+d*n)), Projection C p ∧ ∃ y : AugMat (SA C) (n+d*n),
      I y ∧ PathIn I (B x (1 : AugMat (SA C) (d*n))) y ∧ ∀ t, view y t = phase p t := by
  obtain ⟨b,H,_,_,spec⟩ := D01.linearize.2.2 C
    ⟨inferInstance,inferInstance,inferInstance⟩ n d
  obtain ⟨e,h,_⟩ := spec ⟨a,ha⟩
  have ix := iB hx (inc (rel_one (A:=SA C) (n:=d*n)))
  obtain ⟨y,iy,path,ey⟩ := follow ix h (by
    intro t
    rw [viewBlock,ex]
    rfl)
  let r : Mat C (n+d*n) := CStarMatrix.ofMatrix (b ⟨a,ha⟩)
  have hr : admissible r := by
    intro w
    have hw := (h.2.2.2 1).2.2 w
    rw [h.2.2.1,(e w).2] at hw
    exact hw.map CStarMatrix.ofMatrixRingEquiv
  obtain ⟨p,hp,z,iz,q,ez⟩ := reduceLinear iy r hr
    (fun t => (ey t).trans (congrArg CStarMatrix.ofMatrix (e (wind t)).2))
  exact ⟨p,hp,z,iz,ij.mpr ((ij.mp path).trans (ij.mp q)),ez⟩


lemma viewFormula (x : AugMat (SA C) n) (t : T) :
    view x t = amplify (fun a : Star.Spec.ForcedUnitization C => a.snd + a.fst • (1 : C))
      (value x t) := by
  rw [BottMap.valueEq]
  exact CStarMatrix.ext fun i j => congrArg Prod.fst (coord_apply (atTime n t x i j))

lemma shiftRep {x u : AugMat (SA C) n} (hx : R x) (hu : R u)
    (eu : ∀ t, view u t = phase (1 : Mat C n) t) (m : ℕ) :
    ∃ (w : AugMat (SA C) n) (hw : R w), uc w hw = m • uc u hu + uc x hx ∧
      ∀ t, view w t = (circle t)^m • view x t := by
  induction m with
  | zero => exact ⟨x,hx,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨w,hw,e,h⟩ := ih
    refine ⟨_,rel_mul hu hw,?_,?_⟩
    · rw [uprod (Classical.choice (unitaryGroup (SA C))) hu hw,e,succ_nsmul]
      abel
    · intro t
      have l : view (u*w) t = view u t * view w t := by rw [view,map_mul,dm]; rfl
      rw [l,eu,h,phase,sub_self,zero_add,smul_mul_assoc,one_mul,smul_smul,pow_succ']

lemma shiftApprox {x u : AugMat (SA C) n} (hx : R x) (hu : R u)
    (eu : ∀ t, view u t = phase (1 : Mat C n) t) :
    ∃ (m : ℕ) (w : AugMat (SA C) n) (hw : R w), uc w hw = m • uc u hu + uc x hx ∧
      ∃ (y : AugMat (SA C) n), I y ∧ PathIn I w y ∧
      ∃ (d : ℕ) (a : ℕ → Mx C n), IsLoop C n (polynomialValue C n d a) ∧
        ∀ t, view y t = polynomialValue C n d a (wind t) := by
  obtain ⟨f,hf,ef⟩ := asCircle (inc hx)
  obtain ⟨g,⟨m,hg,a,ea⟩,_,F,hF⟩ := D01.linearize.1 C n f hf 1 zero_lt_one
  obtain ⟨w,hw,e,h⟩ := shiftRep hx hu eu m
  have hom : IsHomotopy C n (shift m f) (shift m g) (fun s => shift m (F s)) :=
    ⟨((continuous_subtype_val.comp continuous_snd).pow m).smul hF.1,
      congrArg (shift m) hF.2.1,congrArg (shift m) hF.2.2.1,
      fun s => shiftLoop m (hF.2.2.2 s)⟩
  obtain ⟨y,iy,path,ey⟩ := follow (inc hw) hom (by
    intro t
    rw [h,shift,windVal,ef]
    rfl)
  refine ⟨m,w,hw,e,y,iy,path,2*m,fun j => a ((j : ℤ) - m),?_⟩
  rw [← shiftPoly,← ea]
  exact ⟨shiftLoop m hg,ey⟩


lemma projectionClass [Nontrivial C] {x u : AugMat (SA C) n} (hx : R x) (hu : R u)
    (eu : ∀ t, view u t = phase (1 : Mat C n) t) :
    ∃ (m k : ℕ) (p : Mat C k), Projection C p ∧
      ∀ (v : AugMat (SA C) k) (hv : R v), (∀ t, view v t = phase p t) →
        uc v hv = m • uc u hu + uc x hx := by
  obtain ⟨m,w,hw,e,y,iy,path,d,a,ha,ey⟩ := shiftApprox hx hu eu
  obtain ⟨p,hp,z,iz,q,ez⟩ := reducePoly iy d a ha ey
  refine ⟨m,_,p,hp,?_⟩
  intro v hv ev
  have zv : z = v := viewExt iz.2 hv.2 (fun t => (ez t).trans (ev t).symm)
  subst z
  have constPath : PathIn I (1 : AugMat (SA C) (d*n)) 1 :=
    ⟨fun _ => 1,continuous_const,rfl,rfl,fun _ => inc rel_one⟩
  have joint := ij.mpr ((ij.mp (ibPath path constPath)).trans (ij.mp q))
  have eq := ucPath (rel_B hw rel_one) hv (InvertiblePicture.liftP (rel_B hw rel_one) hv joint)
  rw [ucAdd hw rel_one,ucZero,add_zero,e] at eq
  exact eq.symm

theorem onto : Spec.onto.{u} := by
  intro l r g C _ β e formula a
  obtain ⟨⟨n,x,hx⟩,rfl⟩ := Quot.exists_rep a
  change ∃ b, β b = uc x hx
  cases subsingleton_or_nontrivial C with
  | inl h =>
    refine ⟨0,?_⟩
    rw [map_zero,← ucZero (A:=SA C) (n:=n)]
    exact ucCongr rel_one hx (viewExt eps_one hx.2
      (fun t => CStarMatrix.ext fun _ _ => Subsingleton.elim _ _))
  | inr h =>
    have oneP : Projection C (1 : Mat C n) := ⟨star_one _,one_mul _⟩
    obtain ⟨u,hu,bu,eu⟩ := formula oneP
    obtain ⟨m,k,p,hp,cls⟩ := projectionClass hx hu
      (fun t => (viewFormula u t).trans (eu t))
    obtain ⟨v,hv,bv,ev⟩ := formula hp
    have eq := cls v hv (fun t => (viewFormula v t).trans (ev t))
    refine ⟨e (D01.Basics.Spec.gen l hp) - m • e (D01.Basics.Spec.gen l oneP),?_⟩
    rw [map_sub,map_nsmul,bv,bu]
    exact sub_eq_iff_eq_add.mpr (eq.trans (add_comm _ _))

/-- Specialization to the map constructed in the upstream Bott module. -/
theorem beta_surjective (C : Type u) [CStarAlgebra C] :
    Function.Surjective (BottMap.beta C) := by
  apply onto projectionMonoid scalarRank unitaryGroup C (BottMap.beta C) (kernelEquiv C).symm
  intro n x hx
  refine ⟨_,BottMap.loopRel (ampP (Star.Spec.inclusion C) hx),?_,BottMap.intrinsic hx⟩
  change BottMap.extension C (gvMap (Star.Spec.inclusion C)
    (Algebra.GrothendieckAddGroup.of (ProjectionNormal.v hx))) = _
  rw [gv_of,BottMap.onGen]
end IndexGeometry.AN10.BottOnto
