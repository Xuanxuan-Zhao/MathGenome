import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.BottMap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.SuspendedMatrices
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Frame

noncomputable section
namespace IndexGeometry.AN10.BottMap
open StableData.Spec Suspension.Spec StableOperations D01.Groups D01.Basics
open ProjectionNormal SuspendedMatrices Algebra GrothendieckAddGroup
open InvertiblePicture (uc ep)
open Spec (phase circle)
open scoped ComplexConjugate CStarAlgebra
universe u
set_option maxHeartbeats 280000
variable {C : Type u} [CStarAlgebra C] {m n : ℕ}
variable {A D : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]

lemma circleStar (t : unitInterval) : star (circle t) * circle t = 1 := by
  change conj (Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ))) * Complex.exp _ = 1
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp [map_ofNat]

lemma phaseUnit {x : Mat C n} (hx : Projection C x) (t : unitInterval) :
    phase x t ∈ unitary _ := by
  have h (a b : ℂ) (e : a*b = 1) :
      (1-x+a • x)*(1-x+b • x) = 1 := by
    have l : (1-x)*x = 0 := by rw [sub_mul,one_mul,hx.2,sub_self]
    have r : x*(1-x) = 0 := by rw [mul_sub,mul_one,hx.2,sub_self]
    rw [add_mul,mul_add,mul_add,(complP hx).2,mul_smul_comm,l,smul_zero,
      smul_mul_assoc,r,smul_zero,smul_mul_assoc,mul_smul_comm,hx.2,smul_smul,e,
      one_smul,add_zero,zero_add,sub_add_cancel]
  constructor <;> simp only [phase,star_add,star_sub,star_one,star_smul,hx.1]
  · exact h _ _ (circleStar t)
  · exact h _ _ ((mul_comm _ _).trans (circleStar t))

def normalized (x : AugMat A n) (t : unitInterval) :=
  phase x t * star (phase (liftM A (eps x)) t)

lemma normalizedRel {x : AugMat A n} (hx : Projection (U A) x) (t : unitInterval) :
    Rel (normalized x t) := by
  have h := phaseUnit (liftP (A:=A) (epsP hx)) t
  refine ⟨mul_mem (phaseUnit hx t) (show star (phase (liftM A (eps x)) t) ∈ unitary _ from ⟨by rw [star_star]; exact h.2, by rw [star_star]; exact h.1⟩),?_⟩
  change ep A n (normalized x t) = 1
  unfold normalized phase
  simp only [map_mul,map_star,map_add,map_sub,map_one,map_smul]
  exact (phaseUnit (epsP hx) t).2

lemma contNorm {X : Type*} [TopologicalSpace X] {p : X → AugMat A n}
    {t : X → unitInterval} (hp : Continuous p) (ht : Continuous t) :
    Continuous (fun s => normalized (p s) (t s)) := by
  have he : Continuous (fun s => liftM A (eps (p s))) := by
    change Continuous (fun s => fun i j => algebraMap ℂ (U A) (eps (p s) i j))
    have hc : Continuous (fun s => fun i j => eps (p s) i j) := contEps.comp hp
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_algebraMap ℂ (U A)).comp ((continuous_apply j).comp ((continuous_apply i).comp hc))
  have hz := circle.continuous.comp ht
  exact ((continuous_const.sub hp).add (hz.smul hp)).mul
    ((continuous_const.sub he).add (hz.smul he)).star

lemma existsLoop {x : AugMat A n} (hx : Projection (U A) x) :
    ∃ y : AugMat (SA A) n, ∀ t, atTime n t y = normalized x t := by
  let f : C(unitInterval,AugMat A n) := ⟨normalized x,contNorm continuous_const continuous_id⟩
  have b (t : unitInterval) (ht : t ∈ ({0,1} : Set unitInterval)) :
      f t = scalarLift A 1 := by
    have h : circle t = 1 := by
      change Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ)) = 1
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
      rcases ht with rfl|rfl <;> simp [Complex.exp_two_pi_mul_I]
    change normalized x t = liftM A 1
    simp [normalized,phase,h,liftOne]
  obtain ⟨y,_,e⟩ := (fiber 1 f).mpr ⟨fun t => (normalizedRel hx t).2,b⟩
  exact ⟨y,fun t => DFunLike.congr_fun e t⟩

def loop {x : AugMat A n} (hx : Projection (U A) x) := (existsLoop hx).choose
lemma atLoop {x : AugMat A n} (hx : Projection (U A) x) (t : unitInterval) :
    atTime n t (loop hx) = normalized x t := (existsLoop hx).choose_spec t

lemma loopRel {x : AugMat A n} (hx : Projection (U A) x) : Rel (loop hx) :=
  (unitaryAt _).mpr fun t => by rw [atLoop]; exact normalizedRel hx t

lemma phaseB (x : Mat C m) (y : Mat C n) (t : unitInterval) :
    phase (B x y) t = B (phase x t) (phase y t) := by
  ext i j : 1
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [phase,CStarMatrix.one_apply]
  all_goals intro h; have := congrArg Fin.val h; simp at this; omega

lemma normB (x : AugMat A m) (y : AugMat A n) (t : unitInterval) :
    normalized (B x y) t = B (normalized x t) (normalized y t) := by
  have e : liftM A (B (eps x) (eps y)) = B (liftM A (eps x)) (liftM A (eps y)) :=
    by
      ext i j : 1
      change algebraMap ℂ (U A) (B (eps x) (eps y) i j) = _
      obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
      cases i <;> cases j <;> simp <;> rfl
  unfold normalized
  rw [eps_B,e,phaseB,phaseB,Bstar,Bmul]

lemma normZero (t : unitInterval) : normalized (0 : AugMat A n) t = 1 := by
  simp [normalized,eps_zero,phase]

lemma normPad (x : AugMat A m) (h : m ≤ n) (t : unitInterval) :
    normalized (zeroPad (U A) h x) t = identityPad (U A) h (normalized x t) := by
  have tr {k : ℕ} (e : k = n) (y : AugMat A k) :
      normalized (trM e y) t = trM e (normalized y t) := by cases e; rfl
  change normalized (trM (Nat.add_sub_of_le h) (B x (0 : AugMat A (n-m)))) t =
    trM (Nat.add_sub_of_le h) (B (normalized x t) (1 : AugMat A (n-m)))
  rw [tr,normB,normZero]

def rep (x : Projections (U A)) : K1 (SA A) := uc _ (loopRel x.2.property)

lemma sound (x y : Projections (U A)) (h : StableEquivalent (U A) x y) :
    rep x = rep y := by
  obtain ⟨N,a,b,p,c,e,d,hp⟩ := (D01.Frame.stableIff _ _).mp h
  apply Quot.sound
  refine ⟨N,a,b,fun s => loop (hp s),?_,?_,?_,fun s => loopRel (hp s)⟩
  · apply (iso A N).isEmbedding.continuous_iff.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun st : unitInterval × unitInterval => atTime N st.2 (loop (hp st.1)))
    simp only [atLoop]
    exact contNorm (c.comp continuous_fst) continuous_snd
  · apply loopExt
    intro t
    rw [atLoop,e,normPad]
    exact (congrArg (identityPad (U A) a) (atLoop x.2.property t).symm).trans
      (ampIdPad (ev (A:=A) t) a _).symm
  · apply loopExt
    intro t
    rw [atLoop,d,normPad]
    exact (congrArg (identityPad (U A) b) (atLoop y.2.property t).symm).trans
      (ampIdPad (ev (A:=A) t) b _).symm

def onV (A : Type u) [NonUnitalCStarAlgebra A] : V (U A) →+ K1 (SA A) where
  toFun := Quot.lift rep sound
  map_zero' := by
    rw [← vz (C:=U A) (n:=0),← ucZero (A:=SA A) (n:=0)]
    apply ucCongr (loopRel pz) rel_one
    apply loopExt
    intro t
    rw [atLoop,normZero,map_one]
  map_add' a b := by
    obtain ⟨⟨i,x,hx⟩,rfl⟩ := Quot.exists_rep a
    obtain ⟨⟨j,y,hy⟩,rfl⟩ := Quot.exists_rep b
    change Quot.lift rep sound (v hx + v hy) = uc _ (loopRel hx) + uc _ (loopRel hy)
    rw [← vadd,← ucAdd]
    apply ucCongr (loopRel (projB hx hy)) _
    apply loopExt
    intro t
    rw [atLoop,normB]
    exact (congrArg₂ B (atLoop hx t).symm (atLoop hy t).symm).trans
      (ampB (unitMap (ev (A:=A) t)) _ _).symm

def extension (A : Type u) [NonUnitalCStarAlgebra A] : GV (U A) →+ K1 (SA A) :=
  lift (onV A)

lemma onGen {x : AugMat A n} (hx : Projection (U A) x) :
    extension A (of (v hx)) = uc _ (loopRel hx) :=
  DFunLike.congr_fun (lift.symm_apply_apply (onV A)) (v hx)

def beta (A : Type u) [NonUnitalCStarAlgebra A] : K0 A →+ K1 (SA A) :=
  (extension A).comp (epsilonStar A).ker.subtype

lemma formula (a : K0 A) {x : AugMat A n} (hx : Projection (U A) x)
    (e : a.val = of (v hx) - of (v (liftP (A:=A) (epsP hx)))) :
    beta A a = uc _ (loopRel hx) := by
  change extension A a.val = _
  rw [e,map_sub,onGen,onGen]
  have h : loop (liftP (A:=A) (epsP hx)) = 1 := by
    apply loopExt
    intro t
    rw [atLoop,map_one,normalized,epsLift]
    exact (phaseUnit (liftP (A:=A) (epsP hx)) t).2
  rw [ucCongr _ rel_one h,ucZero,sub_zero]

lemma normMap (f : A →⋆ₙₐ[ℂ] D) (x : AugMat A n) (t : unitInterval) :
    normalized (amp (unitMap f) x) t = amp (unitMap f) (normalized x t) := by
  have e : amp (unitMap f) (liftM A (eps x)) = liftM D (eps x) :=
    CStarMatrix.ext fun i j => (Unitization.starMap f).commutes (eps x i j)
  unfold normalized phase
  rw [epsAmp,map_mul,map_star,map_add,map_add,map_sub,map_sub,map_smul,map_smul,
    ampOne,e]

lemma loopMap (f : A →⋆ₙₐ[ℂ] D) {x : AugMat A n} (hx : Projection (U A) x) :
    loop (ampP (unitMap f) hx) = amp (unitMap (mapSA f)) (loop hx) := by
  apply loopExt
  intro t
  rw [atLoop,normMap,← atLoop hx]
  change amp (unitMap f) (amp (unitMap (ev (A:=A) t)) _) =
    amp (unitMap (ev (A:=D) t)) (amp (unitMap (mapSA f)) _)
  rw [← ampComp,← ampComp]
  rfl

lemma natural (f : A →⋆ₙₐ[ℂ] D) (a : K0 A) :
    beta D (kZero f a) = kOne (mapSA f) (beta A a) := by
  have h {k} {x : AugMat A k} (hx : Projection (U A) x) :
      extension D (gvMap (unitMap f) (of (v hx))) =
        kOne (mapSA f) (extension A (of (v hx))) := by
    rw [gv_of,onGen,onGen]
    exact ucCongr _ (ampU (mapSA f) (loopRel hx)) (loopMap f hx)
  change extension D (gvMap (unitMap f) a.val) = kOne (mapSA f) (extension A a.val)
  generalize a.val = w
  induction w using gv_ind with
  | diff hx hy => rw [map_sub,map_sub,h hx,h hy,map_sub,map_sub]

lemma valueEq (y : AugMat (SA A) n) (t : unitInterval) :
    Spec.value y t = atTime n t y := by
  apply CStarMatrix.ext
  intro i j
  exact Unitization.ext (coords (y i j) t).1.symm (coords (y i j) t).2.symm

open InvertiblePicture (coord coord_apply down d1)
lemma intrinsic {x : Mat C n} (hx : Projection C x) (t : unitInterval) :
    amplify (fun a : U C => a.snd + a.fst • (1 : C))
      (Spec.value (loop (ampP (Star.Spec.inclusion C) hx)) t) = phase x t := by
  have e (w : AugMat C n) :
      amplify (fun a : U C => a.snd + a.fst • (1 : C)) w = amp (firstMap C) w :=
    CStarMatrix.ext fun i j => congrArg Prod.fst (coord_apply (w i j)).symm
  have h : amp (firstMap C) (1 : AugMat C n) = 1 := d1
  have k : amp (firstMap C) (amp (Star.Spec.inclusion C) x) = x := downInc x
  rw [e,valueEq,atLoop,normalized,epsInc,map_zero]
  simp only [phase,sub_zero,smul_zero,add_zero,star_one,mul_one,map_add,map_sub,map_smul,h,k]

theorem bott : Spec.bott.{u} := by
  refine ⟨projectionMonoid,scalarRank,unitaryGroup,beta,?_,?_,?_⟩
  · intro A _ a n x hx hP h
    exact ⟨_,loopRel hx,formula a hx h,fun t => (valueEq _ t).trans (atLoop hx t)⟩
  · intro C _
    refine ⟨(kernelEquiv C).symm,?_⟩
    intro n x hx
    refine ⟨⟨ampP (Star.Spec.inclusion C) hx,gv_of _ hx⟩,
      _,loopRel (ampP (Star.Spec.inclusion C) hx),?_,intrinsic hx⟩
    change extension C (gvMap (Star.Spec.inclusion C) (of (v hx))) = _
    rw [gv_of,onGen]
  · intro A D _ _ f
    refine ⟨kZero f,kOne (mapSA f),?_,?_,natural f⟩
    · intro a m n x y hx hy h
      refine ⟨ampP (unitMap f) hx,ampP (unitMap f) hy,?_⟩
      change a.val = of (v hx) - of (v hy) at h
      change gvMap (unitMap f) a.val = _
      rw [h,map_sub,gv_of,gv_of]
      rfl
    · intro n y hy
      exact ⟨ampU (mapSA f) hy,rfl⟩

end IndexGeometry.AN10.BottMap
