import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SobolevNorm
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.FourierWeak
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open MeasureTheory Complex Filter
namespace FourVolumeAnalysis.AN04.SobolevNorm

private def W (z : ℂ) : ℂ := ↑(1 + ‖z‖ ^ 2 : ℝ)
private lemma wn (z : ℂ) : ‖W z‖ = 1 + ‖z‖ ^ 2 :=
  Complex.norm_real _ |>.trans (Real.norm_of_nonneg (by positivity))
private lemma w0 (z : ℂ) : W z ≠ 0 := by apply norm_ne_zero_iff.mp; rw [wn]; positivity

def weightedMap (h : PlaneH2) : PlaneL2 := h.property.toLp _
lemma weightedAE (h : PlaneH2) :
    ⇑(weightedMap h) =ᵐ[volume] weightedFourier h.val :=
  h.property.coeFn_toLp

private lemma divide (g : PlaneL2) :
    MemLp (fun z => g z / W z) 2 volume := by
  have hw : Continuous W := by unfold W; fun_prop
  apply (Lp.memLp g).of_le ((Lp.memLp g).aestronglyMeasurable.aemeasurable.div hw.measurable.aemeasurable).aestronglyMeasurable
  exact .of_forall fun z => by
    rw [Pi.div_apply, norm_div, wn]
    exact div_le_self (norm_nonneg _) (by nlinarith [sq_nonneg ‖z‖])

private lemma undo (h : PlaneH2) :
    ∀ᵐ z ∂volume, planeFourier h.val z = weightedMap h z / W z := by
  filter_upwards [weightedAE h] with z hz
  rw [hz]
  exact (mul_div_cancel_left₀ _ (w0 z)).symm

lemma weightedBij : Function.Bijective weightedMap := by
  constructor
  · intro h k e
    apply (show h.val = k.val → h = k by cases h; cases k; simp)
    apply planeFourier.injective
    apply Lp.ext
    filter_upwards [undo h, undo k] with z a b
    rw [a, b, e]
  · intro g
    let h := planeFourier.symm ((divide g).toLp _)
    have he : weightedFourier h =ᵐ[volume] ⇑g := by
      filter_upwards [(divide g).coeFn_toLp] with z hz
      unfold weightedFourier h
      rw [LinearIsometryEquiv.apply_symm_apply, hz]
      exact mul_div_cancel₀ _ (w0 z)
    let k : PlaneH2 := ⟨h, (memLp_congr_ae he).mpr (Lp.memLp g)⟩
    exact ⟨k, Lp.ext ((weightedAE k).trans he)⟩

private def inducedIso {A : Type} (f : A → PlaneL2) (hf : Function.Bijective f) :
    letI := MetricSpace.induced f hf.1 inferInstance
    A ≃ᵢ PlaneL2 :=
  letI := MetricSpace.induced f hf.1 inferInstance
  ⟨Equiv.ofBijective f hf, Isometry.of_dist_eq fun _ _ => rfl⟩

theorem h2Complete : Expected.h2Complete := by
  let m : MetricSpace PlaneH2 := MetricSpace.induced weightedMap weightedBij.1 inferInstance
  let e : PlaneH2 ≃ᵢ PlaneL2 :=
    inducedIso weightedMap weightedBij
  refine ⟨m, e.completeSpace, ?_, e, weightedAE, ?_⟩
  · intro h k
    change dist (weightedMap h) (weightedMap k) = _
    rw [dist_eq_norm, Lp.norm_def, planeH2Norm]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub (weightedMap h) (weightedMap k), weightedAE h,
      weightedAE k, Lp.coeFn_sub (planeFourier h.val) (planeFourier k.val)] with z a b c d
    simp only [a, Pi.sub_apply, b, c, weightedFourier, map_sub, d, mul_sub]
  · intro g
    have a := undo (e.symm g)
    have b : weightedMap (e.symm g) = g := e.apply_symm_apply g
    rwa [b] at a

private def X (z : ℂ) := 2 * (Real.pi : ℂ) * I * z.re
private def Y (z : ℂ) := 2 * (Real.pi : ℂ) * I * z.im

private lemma zeroPair (φ : ℂ → ℂ) : planePairing Set.univ (0 : PlaneL2) φ = 0 := by
  unfold planePairing
  rw [Measure.restrict_univ]
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with z hz
  simp

private lemma localSq (h : PlaneL2) : LocallyL2On Set.univ h :=
  fun _ _ _ => (Lp.memLp h).restrict _

private lemma partials (h x y : PlaneL2) :
    HasWeakPartialsL2 Set.univ h x y ↔
    (∀ᵐ z ∂volume, X z * planeFourier h z = planeFourier x z) ∧
    (∀ᵐ z ∂volume, Y z * planeFourier h z = planeFourier y z) := by
  have a := FourierWeak.fourierWeak h 0 0 0 x
  have b := FourierWeak.fourierWeak 0 h 0 0 y
  have hz : ∀ᵐ z ∂volume, planeFourier 0 z = 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero ℂ 2 volume
  simp only [zeroPair, sub_zero, neg_zero, zero_sub] at a b
  constructor
  · intro H
    have t := H.2.2.2.2
    constructor
    · filter_upwards [a.mp (fun φ hφ => (t φ hφ).1.symm), hz] with z u v
      simpa [v, X] using u
    · filter_upwards [b.mp (fun φ hφ => (t φ hφ).2.symm), hz] with z u v
      simpa [v, Y] using u
  · rintro ⟨u,v⟩
    have ax := a.mpr (by
      filter_upwards [u,hz] with z i j
      simpa [j, X] using i)
    have ay := b.mpr (by
      filter_upwards [v,hz] with z i j
      simpa [j, Y] using i)
    exact ⟨isOpen_univ, localSq h, localSq x, localSq y,
      fun φ ht => ⟨(ax φ ht).symm, (ay φ ht).symm⟩⟩

private def Represents (h : PlaneL2) (m : ℂ → ℂ) (u : PlaneL2) : Prop :=
  ∀ᵐ z ∂volume, m z * planeFourier h z = planeFourier u z

private lemma jet (h x y xx xy yy : PlaneL2) :
    PlaneJet2 h x y xx xy yy ↔
      Represents h X x ∧ Represents h Y y ∧ Represents h (X * X) xx ∧
      Represents h (X * Y) xy ∧ Represents h (Y * Y) yy := by
  simp only [PlaneJet2, partials, Represents, Pi.mul_apply]
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,_⟩,d,e⟩
    exact ⟨a,b, by filter_upwards [a,c] with z i j; rw [mul_assoc,i,j],
      by filter_upwards [b,d] with z i j; rw [mul_assoc,i,j],
      by filter_upwards [b,e] with z i j; rw [mul_assoc,i,j]⟩
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨⟨a,b⟩, ⟨by filter_upwards [a,c] with z i j; rw [← i, ← mul_assoc,j],
      by filter_upwards [a,d] with z i j; rw [← i, ← mul_assoc, mul_comm (Y z),j]⟩,
      by filter_upwards [b,d] with z i j; rw [← i, ← mul_assoc,j],
      by filter_upwards [b,e] with z i j; rw [← i, ← mul_assoc,j]⟩

private def Small (m : ℂ → ℂ) := ∀ z, ‖m z‖ ≤ 8 * ‖z‖
private def Bound (m : ℂ → ℂ) := ∀ z, ‖m z‖ ≤ 64 * ‖W z‖

private lemma sx : Small X := by
  intro z
  simp only [X, norm_mul, Complex.norm_two, norm_I, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_one]
  exact mul_le_mul (by linarith [Real.pi_lt_four]) (abs_re_le_norm z) (abs_nonneg _) (by norm_num)
private lemma sy : Small Y := by
  intro z
  simp only [Y, norm_mul, Complex.norm_two, norm_I, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_one]
  exact mul_le_mul (by linarith [Real.pi_lt_four]) (abs_im_le_norm z) (abs_nonneg _) (by norm_num)

private lemma first {m} (hm : Small m) : Bound m := by
  intro z
  rw [wn]
  nlinarith [hm z, sq_nonneg (‖z‖ - 1), sq_nonneg ‖z‖]

private lemma second {m n} (hm : Small m) (hn : Small n) : Bound (m * n) := by
  intro z
  rw [Pi.mul_apply, norm_mul, wn]
  exact (mul_le_mul (hm z) (hn z) (norm_nonneg _) (by positivity)).trans (by nlinarith)

private lemma pointwise {m} (b : Bound m) (h : PlaneL2) (z : ℂ) :
    ‖m z * planeFourier h z‖ ≤ 64 * ‖weightedFourier h z‖ := by
  change _ ≤ 64 * ‖W z * planeFourier h z‖
  rw [norm_mul, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (b z) (norm_nonneg _)

private lemma realize {h : PlaneL2} (a : MemPlaneH2 h) {m} (b : Bound m)
    (c : Continuous m) : ∃ u, Represents h m u := by
  have t : MemLp (fun z => m z * planeFourier h z) 2 volume :=
    MemLp.of_le_mul a (c.measurable.aestronglyMeasurable.mul
      (Lp.memLp (planeFourier h)).aestronglyMeasurable) (Eventually.of_forall (pointwise b h))
  refine ⟨planeFourier.symm (t.toLp _), ?_⟩
  unfold Represents
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact t.coeFn_toLp.symm

private lemma estimate {h : PlaneL2} (a : MemPlaneH2 h) {m} (b : Bound m)
    {u} (e : Represents h m u) : ‖u‖ ≤ 64 * planeH2Norm h := by
  rw [← planeFourier.norm_map u, planeH2Norm, ← Lp.norm_toLp _ a]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [e, a.coeFn_toLp] with z i j
  rw [← i, j]
  exact pointwise b h z

private def c : ℂ := ((2 * (Real.pi : ℂ) * I)^2)⁻¹

private lemma cn : ‖c‖ ≤ 1 := by
  simp only [c, norm_inv, norm_pow, norm_mul, Complex.norm_two, norm_I, norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
  apply inv_le_one_of_one_le₀
  nlinarith [Real.pi_gt_three]

private lemma recover (z t : ℂ) :
    t + c * ((X * X) z * t + (Y * Y) z * t) = W z * t := by
  let d := 2 * (Real.pi : ℂ) * I
  have hd : d ≠ 0 := by
    unfold d
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have he : (X * X) z * t + (Y * Y) z * t =
      d ^ 2 * (((z.re : ℂ)^2 + (z.im : ℂ)^2) * t) := by
    simp only [Pi.mul_apply, X, Y, d]
    ring
  rw [he, show c = (d^2)⁻¹ from rfl, inv_mul_cancel_left₀ (pow_ne_zero 2 hd)]
  simp only [W, Complex.sq_norm, normSq_apply, ofReal_add, ofReal_one, ofReal_mul]
  ring

private lemma reverseBound {h x y xx xy yy} (a : PlaneJet2 h x y xx xy yy) :
    MemPlaneH2 h ∧ planeH2Norm h ≤ ‖h‖ + (‖xx‖ + ‖yy‖) := by
  obtain ⟨_,_,u,_,v⟩ := (jet _ _ _ _ _ _).mp a
  let g := planeFourier h + c • (planeFourier xx + planeFourier yy)
  have e : ⇑g =ᵐ[volume] weightedFourier h := by
    filter_upwards [u,v,Lp.coeFn_add (planeFourier h) (c • (planeFourier xx + planeFourier yy)),
      Lp.coeFn_smul c (planeFourier xx + planeFourier yy),
      Lp.coeFn_add (planeFourier xx) (planeFourier yy)] with z i j l m n
    simp only [g, l, Pi.add_apply, m, Pi.smul_apply, smul_eq_mul, n, ← i, ← j]
    exact recover z _
  refine ⟨(memLp_congr_ae e).mp (Lp.memLp g), ?_⟩
  rw [planeH2Norm, ← eLpNorm_congr_ae e, ← Lp.norm_def]
  apply (norm_add_le _ _).trans
  rw [norm_smul, planeFourier.norm_map]
  apply add_le_add_right
  apply (mul_le_of_le_one_left (norm_nonneg _) cn).trans
  simpa using norm_add_le (planeFourier xx) (planeFourier yy)

theorem h2Iff : Expected.h2Iff := by
  intro h
  constructor
  · intro a
    have cx : Continuous X := by unfold X; fun_prop
    have cy : Continuous Y := by unfold Y; fun_prop
    obtain ⟨x,hx⟩ := realize a (first sx) cx
    obtain ⟨y,hy⟩ := realize a (first sy) cy
    obtain ⟨xx,hxx⟩ := realize a (second sx sx) (cx.mul cx)
    obtain ⟨xy,hxy⟩ := realize a (second sx sy) (cx.mul cy)
    obtain ⟨yy,hyy⟩ := realize a (second sy sy) (cy.mul cy)
    exact ⟨x,y,xx,xy,yy,(jet _ _ _ _ _ _).mpr ⟨hx,hy,hxx,hxy,hyy⟩⟩
  · rintro ⟨x,y,xx,xy,yy,a⟩
    exact (reverseBound a).1

theorem h2Bounds : Expected.h2Bounds := by
  refine ⟨384, by norm_num, ?_⟩
  intro h x y xx xy yy a
  obtain ⟨b,r⟩ := reverseBound a
  obtain ⟨i,j,k,l,m⟩ := (jet _ _ _ _ _ _).mp a
  constructor
  · linarith [norm_nonneg h, norm_nonneg x, norm_nonneg y, norm_nonneg xx,
      norm_nonneg xy, norm_nonneg yy]
  · have b1 : Bound 1 := by
      intro z
      rw [Pi.one_apply, norm_one, wn]
      nlinarith [sq_nonneg ‖z‖]
    have h1 : Represents h 1 h := .of_forall fun z => one_mul _
    linarith [estimate b b1 h1, estimate b (first sx) i, estimate b (first sy) j,
      estimate b (second sx sx) k, estimate b (second sx sy) l, estimate b (second sy sy) m]

end FourVolumeAnalysis.AN04.SobolevNorm
