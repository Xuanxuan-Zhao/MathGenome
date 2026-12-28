import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SobolevMultiply
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.SobolevNorm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open MeasureTheory Complex Filter
open scoped ContDiff
namespace FourVolumeAnalysis.AN04.SobolevMultiply

private structure Test where
  f : ℂ → ℂ
  reg : ContDiff ℝ ∞ f
  cp : HasCompactSupport f

private def Test.d (a : Test) (v : ℂ) : Test where
  f := planePartial v a.f
  reg := (a.reg.fderiv_right (by simp)).clm_apply contDiff_const
  cp := (a.cp.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L v) rfl

private lemma test_ext {a b : Test} (h : a.f = b.f) : a = b := by cases a; cases b; congr
private lemma Test.symm (a : Test) (v w : ℂ) : (a.d v).d w = (a.d w).d v := by
  suffices ∀ z, planePartial w (planePartial v a.f) z =
      planePartial v (planePartial w a.f) z by
    exact test_ext (funext this)
  intro z
  have h := (a.reg.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiable (by simp) z
  unfold planePartial
  rw [fderiv_clm_apply h (differentiableAt_const v), fderiv_clm_apply h (differentiableAt_const w)]
  simpa using a.reg.contDiffAt.isSymmSndFDerivAt (by simp) w v


private def Test.prod (a b : Test) : Test :=
  ⟨a.f * b.f, a.reg.mul b.reg, a.cp.mul_right⟩

private lemma Test.mem (a : Test) : MemLp a.f 2 volume :=
  a.reg.continuous.memLp_of_hasCompactSupport a.cp

private def Test.vec (a : Test) : PlaneL2 := a.mem.toLp _

private lemma Test.mp (a : Test) (u : PlaneL2) :
    MemLp (fun z => a.f z * u z) 2 volume := by
  obtain ⟨C,h⟩ := a.cp.exists_bound_of_continuous a.reg.continuous
  apply MemLp.of_le_mul (c := C) (Lp.memLp u)
    (a.mem.aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable)
  exact .of_forall fun z => by
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (h z) (norm_nonneg _)

private def Test.act (a : Test) (u : PlaneL2) : PlaneL2 := (a.mp u).toLp _

private lemma Test.est (a : Test) {M : ℝ} (h : ∀ z, ‖a.f z‖ ≤ M) (u : PlaneL2) :
    ‖a.act u‖ ≤ M * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(a.mp u).coeFn_toLp] with z e
  unfold act
  rw [e, norm_mul]
  exact mul_le_mul_of_nonneg_right (h z) (norm_nonneg _)

private def P (u : PlaneL2) (b : Test) := ∫ z, u z * b.f z
private def D (v : ℂ) (u p : PlaneL2) : Prop := ∀ b : Test, P p b = -P u (b.d v)

private lemma weak (u p q : PlaneL2) :
    HasWeakPartialsL2 Set.univ u p q ↔ D 1 u p ∧ D I u q := by
  have loc (t : PlaneL2) : LocallyL2On Set.univ t := fun _ _ _ => (Lp.memLp t).restrict _
  simp only [HasWeakPartialsL2, planePairing, Measure.restrict_univ]
  constructor
  · intro h
    have e (b : Test) := h.2.2.2.2 b.f ⟨b.reg,b.cp,Set.subset_univ _⟩
    exact ⟨fun b => (e b).1, fun b => (e b).2⟩
  · rintro ⟨i,j⟩
    exact ⟨isOpen_univ,loc u,loc p,loc q,fun f h =>
      ⟨i ⟨f,h.1,h.2.1⟩,j ⟨f,h.1,h.2.1⟩⟩⟩

private lemma padd (u t : PlaneL2) (b : Test) : P (u+t) b = P u b + P t b := by
  unfold P
  erw [← integral_add ((Lp.memLp u).integrable_mul b.mem) ((Lp.memLp t).integrable_mul b.mem)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add u t] with z e
  simp only [e,Pi.add_apply,Pi.mul_apply,add_mul]

private lemma pact (u : PlaneL2) (a b : Test) : P (a.act u) b = P u (a.prod b) := by
  apply integral_congr_ae
  filter_upwards [(a.mp u).coeFn_toLp] with z e
  simp only [Test.act,e,Test.prod,Pi.mul_apply]
  ring

private lemma D.add {v u p t q} (h : D v u p) (k : D v t q) : D v (u+t) (p+q) := by
  intro b
  rw [padd,padd,h b,k b,neg_add]

private lemma D.mul {v u p} (h : D v u p) (a : Test) :
    D v (a.act u) ((a.d v).act u + a.act p) := by
  intro b
  have e : P u ((a.prod b).d v) =
      P u (a.prod (b.d v)) + P u ((a.d v).prod b) := by
    unfold P
    erw [← integral_add ((Lp.memLp u).integrable_mul (a.prod (b.d v)).mem)
      ((Lp.memLp u).integrable_mul ((a.d v).prod b).mem)]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    simp only [Test.d,Test.prod,planePartial,
      fderiv_mul (a.reg.differentiable (by simp) z) (b.reg.differentiable (by simp) z),
      add_apply, smul_apply, smul_eq_mul, Pi.mul_apply]
    ring
  rw [padd,pact,pact,pact,h _,e]
  ring

private lemma pvec (a b : Test) : P a.vec b = ∫ z, a.f z * b.f z := by
  apply integral_congr_ae
  filter_upwards [a.mem.coeFn_toLp] with z e
  rw [Test.vec,e]

private lemma classicalD (a : Test) (v : ℂ) : D v a.vec (a.d v).vec := by
  intro b
  rw [pvec,pvec,← neg_inj, neg_neg]
  symm
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := a.f) (g := b.f) (v := v)
    ((a.d v).mem.integrable_mul b.mem) (a.mem.integrable_mul (b.d v).mem)
    (a.mem.integrable_mul b.mem) (fun z _ => a.reg.differentiable (by simp) z)
    (fun z _ => b.reg.differentiable (by simp) z)


private def disk (R : ℝ) : PlaneL2 :=
  indicatorConstLp (s := Metric.closedBall (0 : ℂ) R) 2 measurableSet_closedBall
    measure_closedBall_lt_top.ne (1 : ℂ)

private lemma disk_est (a : Test) {M R : ℝ} (h : ∀ z, ‖a.f z‖ ≤ M)
    (s : tsupport a.f ⊆ Metric.closedBall 0 R) : ‖a.vec‖ ≤ M * ‖disk R‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hd : ⇑(disk R) =ᵐ[volume] (Metric.closedBall (0 : ℂ) R).indicator (fun _ => (1 : ℂ)) :=
    by unfold disk; exact indicatorConstLp_coeFn
  filter_upwards [a.mem.coeFn_toLp,hd] with z e g
  rw [Test.vec,e,g]
  by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R
  · simpa [hz] using h z
  · have t : a.f z = 0 := image_eq_zero_of_notMem_tsupport (fun i => hz (s i))
    simp [hz,t]

private lemma Test.sub (a : Test) (v : ℂ) : tsupport (a.d v).f ⊆ tsupport a.f :=
  tsupport_fderiv_apply_subset ℝ v

private lemma smoothJet (a : Test) :
    PlaneJet2 a.vec (a.d 1).vec (a.d I).vec ((a.d 1).d 1).vec
      ((a.d 1).d I).vec ((a.d I).d I).vec := by
  simp only [PlaneJet2, weak]
  exact ⟨⟨classicalD a 1,classicalD a I⟩,
    ⟨classicalD _ _,classicalD _ _⟩,
    by rw [a.symm 1 I]; exact classicalD _ _,classicalD _ _⟩

theorem h2Support : Expected.h2Support := by
  intro R
  obtain ⟨C,hC,b⟩ := SobolevNorm.h2Bounds
  refine ⟨6*C*(‖disk R‖+1), by positivity, ?_⟩
  intro μ M r s h
  let a : Test := ⟨μ,r,(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) s⟩
  obtain ⟨h0,hx,hy,hxx,hxy,hyy⟩ := h
  have hm := (norm_nonneg _).trans (h0 0)
  have ax := (a.sub 1).trans s
  have ay := (a.sub I).trans s
  have j := smoothJet a
  refine ⟨a.vec,a.mem.coeFn_toLp,(SobolevNorm.h2Iff _).mpr ⟨_,_,_,_,_,j⟩,?_⟩
  apply (b _ _ _ _ _ _ j).1.trans
  have e := add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (disk_est a h0 s) (disk_est (a.d 1) hx ax)) (disk_est (a.d I) hy ay))
    (disk_est ((a.d 1).d 1) hxx (((a.d 1).sub 1).trans ax)))
    (disk_est ((a.d 1).d I) hxy (((a.d 1).sub I).trans ax)))
    (disk_est ((a.d I).d I) hyy (((a.d I).sub I).trans ay))
  apply (mul_le_mul_of_nonneg_left e hC.le).trans
  linarith only [mul_nonneg hC.le hm]


private def first (a : Test) (v : ℂ) (u p : PlaneL2) :=
  (a.d v).act u + a.act p

private def second (a : Test) (v w : ℂ) (u p q t : PlaneL2) :=
  first (a.d v) w u q + first a w p t

private lemma secondD (a : Test) (v : ℂ) {w u p q t}
    (hu : D w u q) (hp : D w p t) :
    D w (first a v u p) (second a v w u p q t) :=
  (hu.mul (a.d v)).add (hp.mul a)

private lemma prodJet (a : Test) {u x y xx xy yy} (j : PlaneJet2 u x y xx xy yy) :
    PlaneJet2 (a.act u) (first a 1 u x) (first a I u y)
      (second a 1 1 u x x xx) (second a 1 I u x y xy) (second a I I u y y yy) := by
  simp only [PlaneJet2, weak] at j ⊢
  obtain ⟨⟨i,k⟩,⟨l,m⟩,n,r⟩ := j
  refine ⟨⟨i.mul a,k.mul a⟩,⟨secondD a 1 i l,secondD a 1 k m⟩,?_,secondD a I k r⟩
  have e : second a 1 I u x y xy = second a I 1 u y x xy := by
    unfold second first
    rw [a.symm 1 I]
    ac_rfl
  rw [e]
  exact secondD a I i n

private lemma est1 (a : Test) (v : ℂ) {M : ℝ} (ha : ∀ z, ‖a.f z‖ ≤ M)
    (hv : ∀ z, ‖(a.d v).f z‖ ≤ M) (u p : PlaneL2) :
    ‖first a v u p‖ ≤ M * ‖u‖ + M * ‖p‖ :=
  (norm_add_le _ _).trans (add_le_add ((a.d v).est hv u) (a.est ha p))

private lemma est2 (a : Test) (v w : ℂ) {M : ℝ} (ha : ∀ z, ‖a.f z‖ ≤ M)
    (hv : ∀ z, ‖(a.d v).f z‖ ≤ M) (hw : ∀ z, ‖(a.d w).f z‖ ≤ M)
    (hvw : ∀ z, ‖((a.d v).d w).f z‖ ≤ M) (u p q t : PlaneL2) :
    ‖second a v w u p q t‖ ≤ (M * ‖u‖ + M * ‖q‖) + (M * ‖p‖ + M * ‖t‖) :=
  (norm_add_le _ _).trans (add_le_add (est1 (a.d v) w hv hvw u q) (est1 a w ha hw p t))

theorem h2Multiply : Expected.h2Multiply := by
  obtain ⟨C,hC,b⟩ := SobolevNorm.h2Bounds
  refine ⟨6*C*C, by positivity, ?_⟩
  intro μ M r s h u hu
  let a : Test := ⟨μ,r,s⟩
  obtain ⟨h0,hx,hy,hxx,hxy,hyy⟩ := h
  have hm := (norm_nonneg _).trans (h0 0)
  obtain ⟨x,y,xx,xy,yy,j⟩ := (SobolevNorm.h2Iff u).mp hu
  have k := prodJet a j
  refine ⟨a.act u,(a.mp u).coeFn_toLp,(SobolevNorm.h2Iff _).mpr ⟨_,_,_,_,_,k⟩,?_⟩
  apply (b _ _ _ _ _ _ k).1.trans
  have e := add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (a.est h0 u) (est1 a 1 h0 hx u x)) (est1 a I h0 hy u y))
    (est2 a 1 1 h0 hx hx hxx u x x xx))
    (est2 a 1 I h0 hx hy hxy u x y xy))
    (est2 a I I h0 hy hy hyy u y y yy)
  apply (mul_le_mul_of_nonneg_left e hC.le).trans
  have t := mul_le_mul_of_nonneg_left (b _ _ _ _ _ _ j).2 (show 0 ≤ 6*C*M by positivity)
  have pos (p : PlaneL2) : 0 ≤ C*M*‖p‖ := by positivity
  linarith only [t,pos x,pos y,pos xx,pos xy,pos yy]


/-- Specialization to the source's maximum of the six supremum norms. -/
theorem planeC2Bound_iff_max (μ : ℂ → ℂ) (r : ContDiff ℝ ∞ μ) (s : HasCompactSupport μ)
    (M : ℝ) :
    let N := fun f : ℂ → ℂ => ⨆ z, ‖f z‖
    let x := planePartial 1 μ
    let y := planePartial I μ
    PlaneC2Bound μ M ↔ max (N μ) (max (N x) (max (N y)
      (max (N (planePartial 1 x)) (max (N (planePartial I x)) (N (planePartial I y)))))) ≤ M := by
  let a : Test := ⟨μ,r,s⟩
  have e (b : Test) : (∀ z, ‖b.f z‖ ≤ M) ↔ (⨆ z, ‖b.f z‖) ≤ M := by
    obtain ⟨C,h⟩ := b.cp.exists_bound_of_continuous b.reg.continuous
    exact (ciSup_le_iff (f := fun z => ‖b.f z‖) (show BddAbove _ from
      ⟨C,by rintro _ ⟨z,rfl⟩; exact h z⟩)).symm
  simp only [max_le_iff]
  exact and_congr (e a) (and_congr (e (a.d 1)) (and_congr (e (a.d I))
    (and_congr (e ((a.d 1).d 1)) (and_congr (e ((a.d 1).d I)) (e ((a.d I).d I))))))

end FourVolumeAnalysis.AN04.SobolevMultiply
