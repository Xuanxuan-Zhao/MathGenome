import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C06.Amplification
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.DyadicAmplifiedTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.DyadicFactor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.FiniteTraceProjection
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.C06
open C05.Spec Star.Spec Projections.Spec TraceData.Spec DyadicAmplification
open scoped ENNReal InnerProductSpace ComplexOrder
open private under under' mkUnder from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.ProjectionDefinition
open private fullSupport from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.TypeSplitting
universe v
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R : StarSubalgebra ℂ (Operator H)} {N : StarSubalgebra ℂ (Operator (Vectors H))}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private def block (i : ℕ) (a : Operator H) : Operator (Vectors H) :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => H) 2 i).comp
    (a.comp (lp.evalCLM ℂ (fun _ : ℕ => H) 2 0))

private lemma block_apply (i : ℕ) (a : Operator H) (x : Vectors H) :
    block i a x = inc i (a (x 0)) := rfl

private lemma block_entry (i : ℕ) (a : Operator H) (j k : ℕ) :
    entry (block i a) j k = if j = i ∧ k = 0 then a else 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change inc i (a (inc k x 0)) j = _
  by_cases h : j = i <;> by_cases g : k = 0 <;>
    simp [inc, lp.single_apply, h, g, eq_comm (a := (0 : ℕ))]

private lemma block_zero (i : ℕ) : block i (0 : Operator H) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  simp [block_apply,inc]

private lemma block_mul (a b : Operator H) : block 0 a * block 0 b = block 0 (a*b) := by
  apply ContinuousLinearMap.ext
  intro x
  change inc 0 (a (inc 0 (b (x 0)) 0)) = inc 0 (a (b (x 0)))
  simp [inc]

private lemma block_star (a : Operator H) : star (block 0 a) = block 0 (star a) := by
  apply entries_ext
  intro i j
  rw [entry_star,block_entry,block_entry]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi,hj]

private lemma block_inj : Function.Injective (block 0 (H := H)) := by
  intro a b h
  simpa [block_entry] using congrArg (fun X => entry X 0 0) h

variable (he : ∀ X, X ∈ N ↔ ∀ i j, entry X i j ∈ R)
include he

private lemma block_mem (i : ℕ) {a : Operator H} (ha : a ∈ R) : block i a ∈ N := by
  apply (he _).2
  intro j k
  rw [block_entry]
  split
  · exact ha
  · exact R.zero_mem

private lemma matrixFactor (hr : isFactor H R) (hn : isVonNeumann (Vectors H) N) :
    isFactor (Vectors H) N := by
  have nz : block 0 (1 : Operator H) ≠ 0 :=
    fun h => hr.2.1 (block_inj (h.trans (block_zero 0).symm))
  refine ⟨hn,fun h => nz (by rw [← one_mul (block _ _),h,zero_mul]),?_⟩
  ext X
  constructor
  · rintro ⟨hx,hc⟩
    let b := entry X 0 0
    have e (i : ℕ) (a : Operator H) (ha : a ∈ R) (x : H) :
        X (inc i (a x)) = inc i (a (b x)) := by
      have g := DFunLike.congr_fun (hc _ (block_mem he i ha)) (inc 0 x)
      change X (inc i (a (inc 0 x 0))) = inc i (a (b x)) at g
      simpa [inc] using g
    have z : b ∈ (R : Set (Operator H)) ∩ commutant H R := by
      refine ⟨(he _).1 hx 0 0,?_⟩
      intro a ha
      apply ContinuousLinearMap.ext
      intro x
      change X (inc 0 (a x)) 0 = a (b x)
      rw [e 0 a ha]
      simp [inc]
    rw [hr.2.2] at z
    obtain ⟨c,hc'⟩ := z
    change c • (1 : Operator H) = b at hc'
    refine ⟨c,?_⟩
    apply lp.ext_continuousLinearMap (by norm_num)
    intro i
    apply ContinuousLinearMap.ext
    intro x
    change c • inc i x = X (inc i x)
    simpa [← hc',inc] using (e i 1 R.one_mem x).symm
  · rintro ⟨c,rfl⟩
    refine ⟨N.smul_mem N.one_mem c,?_⟩
    intro a _
    rw [smul_mul_assoc,mul_smul_comm,one_mul,mul_one]

private lemma matrixII (hr : isTypeII₁Factor H R) (hn : isFactor (Vectors H) N)
    (t : R →L[ℂ] ℂ) (T : Cone N → ℝ≥0∞)
    (formula : ∀ x : Cone N, ∃ h : ∀ j, entry x.val.val j j ∈ R,
      T x = ∑' j, ENNReal.ofReal (t ⟨entry x.val.val j j, h j⟩).re)
    (ht : IsTrace N T) (hf : IsFaithful N T) : isTypeII (Vectors H) N := by
  let p := block 0 (1 : Operator H)
  have hp : isProjection _ N p :=
    ⟨block_mem he _ R.one_mem,by simp [p,block_star],by simp [p,block_mul]⟩
  have np : p ≠ 0 := fun h => hr.1.2.1 (block_inj (h.trans (block_zero 0).symm))
  have one : isProjection _ N 1 := ⟨N.one_mem,star_one _,one_mul _⟩
  have fp : isFinite _ N p := by
    have pos : 0 ≤ p := by simpa [hp.2.1,hp.2.2] using star_mul_self_nonneg p
    let x : Cone N := ⟨⟨p,hp.1⟩,pos⟩
    apply FiniteTraceProjection.finite_of_trace_lt_top _ N T ht hf x hp
    obtain ⟨h,e⟩ := formula x
    rw [e,tsum_eq_single 0]
    · exact ENNReal.ofReal_lt_top
    intro j hj
    have z : (⟨entry x.val.val j j,h j⟩ : R) = 0 := by
      apply Subtype.ext
      change entry (block 0 (1 : Operator H)) j j = 0
      simp [block_entry,hj]
    rw [z,map_zero]
    simp
  obtain ⟨⟨a,_,_,ua,_,da,_⟩,⟨s,_,_,us,_,ds,_⟩⟩ := CentralTypes.centralRegions _ N hn.1
  have es := under (us p fp)
  change s * Projections.centralSupport _ N p = Projections.centralSupport _ N p at es
  rw [fullSupport hn hp np,mul_one] at es
  subst s
  refine ⟨hn.1,one,fun q hq nq => ⟨?_,ds q hq nq⟩⟩
  intro ab
  have ea := under (ua q ab)
  change a * Projections.centralSupport _ N q = Projections.centralSupport _ N q at ea
  rw [fullSupport hn hq.1 nq,mul_one] at ea
  subst a
  obtain ⟨r,h,nr,ar⟩ := da p (mkUnder one hp (one_mul _)) np
  let b := entry r 0 0
  have br : block 0 b = r := by
    have e : block 0 b = p * r * p := by
      apply ContinuousLinearMap.ext
      intro x
      change inc 0 (r (inc 0 (x 0)) 0) = inc 0 (r (inc 0 (x 0)) 0)
      rfl
    rw [e,under h,under' h]
  have hb : isProjection H R b := by
    refine ⟨(he _).1 h.1.1 0 0,block_inj ?_,block_inj ?_⟩
    · rw [← block_star,br,h.1.2.1]
    · rw [← block_mul,br,h.1.2.2]
  have nb : b ≠ 0 := fun e => nr (by rw [← br,e,block_zero])
  apply (hr.2.1.2.2 b (mkUnder hr.2.2.1 hb (one_mul _)) nb).1
  refine ⟨hb,?_⟩
  have liftCorner (x) (hx : x ∈ corner H R b) : block 0 x ∈ corner _ N r := by
    refine ⟨block_mem he _ hx.1,?_⟩
    rw [← br,block_mul,block_mul,hx.2]
  intro x hx y hy
  apply block_inj
  rw [← block_mul,← block_mul,ar.2 _ (liftCorner x hx) _ (liftCorner y hy)]

omit he in
private def backShift : Operator (Vectors H) :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => x (i+1), by
        have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
        exact (memℓp_gen_iff hp).2 (((lp.memℓp x).summable hp).comp_injective Nat.succ_injective)⟩
      map_add' := fun _ _ => lp.ext (funext fun _ => rfl)
      map_smul' := fun _ _ => lp.ext (funext fun _ => rfl) }
    1 (fun x => by
      rw [one_mul]
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      apply lp.norm_le_of_forall_sum_le hp (norm_nonneg _)
      intro s
      have h := lp.sum_rpow_le_norm_rpow hp x (s.image Nat.succ)
      rw [Finset.sum_image Nat.succ_injective.injOn] at h
      exact h)

omit he in
private lemma shift_inc (j : ℕ) (x : H) :
    star backShift (inc j x) = inc (j+1) x := by
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  exact (lp.inner_single_left (𝕜 := ℂ) j x (backShift y)).trans
    (lp.inner_single_left (𝕜 := ℂ) (j+1) x y).symm

private lemma matrixInfinite (hr : isFactor H R) : ¬ isFinite (Vectors H) N 1 := by
  let B : Operator (Vectors H) := backShift
  have hb : B ∈ N := by
    apply (he _).2
    intro i j
    have e : entry B i j = if i+1 = j then 1 else 0 := by
      apply ContinuousLinearMap.ext
      intro x
      change inc j x (i+1) = _
      by_cases h : i+1 = j
      · subst j
        simp [inc]
      · simp [inc,lp.single_apply,h]
    rw [e]
    split
    · exact R.one_mem
    · exact R.zero_mem
  have e : B * star B = 1 := by
    apply lp.ext_continuousLinearMap (by norm_num)
    intro j
    apply ContinuousLinearMap.ext
    intro x
    change B (star backShift (inc j x)) = inc j x
    rw [shift_inc]
    apply lp.ext
    funext i
    change inc (j+1) x (i+1) = inc j x i
    simp [inc,lp.single_apply,Pi.single_apply]
  intro fin
  have hs : star B ∈ N := star_mem hb
  have proj : isProjection _ N (star B * B) := by
    refine ⟨N.mul_mem hs hb,by simp,?_⟩
    rw [mul_assoc,← mul_assoc B,e,one_mul]
  have eq := fin.2 _ (mkUnder fin.1 proj (one_mul _))
    ⟨fin.1,proj,star B,star_mem hb,by rw [star_star,e],by rw [star_star]⟩
  have z : B * block 0 1 = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    change inc 0 (x 0) (i+1) = 0
    simp [inc,lp.single_apply]
  apply hr.2.1
  apply block_inj
  rw [block_zero,← one_mul (block _ _),← eq,mul_assoc,z,mul_zero]

omit he in
theorem amplifyFactor (hr : isTypeII₁Factor H R) (Ω : H) (t : R →L[ℂ] ℂ)
    (hv : ∀ x : R, t x = ⟪Ω,x.val Ω⟫_ℂ) (ht : Spec.tracial t)
    (hf : ∀ x : R, t (star x * x) = 0 → x = 0) : Spec.amplified.{v} R t := by
  obtain ⟨_,N,T,_,_,hn,he',formula,tr,faith,norm,semi⟩ :=
    amplifiedTrace.{v} H R hr.1.1 Ω t hv ht hf
  have fac := matrixFactor he' hr.1 hn
  exact ⟨N,T,he',⟨fac,matrixII he' hr fac t T formula tr faith,matrixInfinite he' hr.1⟩,
    formula,tr,faith,norm,semi⟩

omit he in
theorem amplification : Spec.amplification.{v} := by
  intro A _ i τ h
  obtain ⟨H,n,l,c,π,Ω,R,t,d,u,vect,e,_,_,_,hr,hv,ht,hf,_⟩ := dyadicFactor A i τ h
  exact ⟨H,n,l,c,π,Ω,R,t,d,u,vect,e,hr,hv,ht,amplifyFactor hr Ω t hv ht hf⟩

end IndexGeometry.AN10.C06
