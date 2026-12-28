import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.BlaschkeDivision
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C03_02
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace FourVolumeAnalysis.AN04.Riesz
open HardySpec BlaschkeZerosSpec
open MeasureTheory hiding extend
open private mpBound inside integrable holo_restrict restrictDisk from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.BlaschkeDivision

variable {p r : ℝ} {f g u v : Disk → ℂ}

private lemma extVal (f : Disk → ℂ) (z : ℂ) (hz : z ∈ disk) :
    extend f z = f ⟨z,hz⟩ := by
  simp [extend, ExpandedFA.PartIV.HardyDiskSpec.zeroExtend, hz]

private lemma extMul (u v : Disk → ℂ) (z : ℂ) (hz : z ∈ disk) :
    extend (u * v) z = extend u z * extend v z := by
  rw [extVal _ z hz, extVal u z hz, extVal v z hz]
  rfl

private lemma holoMul (hu : holomorphic u) (hv : holomorphic v) : holomorphic (u * v) :=
  (DifferentiableOn.mul hu hv).congr (extMul u v)

private lemma meanNN (p : ℝ) (f : Disk → ℂ) (r : ℝ) : 0 ≤ powerMean p f r :=
  integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _

private lemma mpNN (p : ℝ) (f : Disk → ℂ) (r : ℝ) : 0 ≤ Mp p f r :=
  Real.rpow_nonneg (meanNN p f r) _

private lemma normNN (hf : f ∈ Hp p) : 0 ≤ hpNorm p f :=
  (mpNN p f (1/2)).trans (mpBound hf (by constructor <;> norm_num))

private lemma ofBound (hp : 0 < p) (hf : holomorphic f) {C : ℝ}
    (h : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Mp p f r ≤ C) :
    f ∈ Hp p ∧ hpNorm p f ≤ C := by
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1/2, by constructor <;> norm_num⟩⟩
  exact ⟨⟨hp,hf,C,h⟩,ciSup_le fun r => h r r.property⟩

private lemma mpPow (hp : 0 < p) (f : Disk → ℂ) (r : ℝ) :
    Mp p f r ^ p = powerMean p f r := Hardy.Mp_rpow hp f r

private lemma twice (a : ℝ) (ha : 0 ≤ a) (p : ℝ) :
    (a ^ p) ^ (2 : ℝ) = a ^ (2 * p) := by
  rw [← Real.rpow_mul ha, mul_comm p]

private lemma halfMean (hp : 0 < p) (f : Disk → ℂ) (r : ℝ) :
    Mp (2*p) f r ^ p = powerMean (2*p) f r ^ (1 / (2 : ℝ)) := by
  unfold Mp
  rw [← Real.rpow_mul (meanNN _ _ _), show 1 / (2*p) * p = 1 / 2 by field_simp]

private lemma circular (hp : 0 < p) (hu : holomorphic u) (hv : holomorphic v)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Mp p (u * v) r ≤ Mp (2*p) u r * Mp (2*p) v r := by
  let A (w : Disk → ℂ) := fun t => ‖radial w r t‖ ^ p
  have pos (w) : 0 ≤ᵐ[dm] A w :=
    Filter.Eventually.of_forall fun t => Real.rpow_nonneg (norm_nonneg _) _
  have mem (w) (hw : holomorphic w) : MemLp (A w) (ENNReal.ofReal 2) dm := by
    rw [ENNReal.ofReal_ofNat]
    apply (memLp_two_iff_integrable_sq (integrable hw hp hr).aestronglyMeasurable).mpr
    simpa only [A, ← Real.rpow_two, twice _ (norm_nonneg _)] using
      integrable hw (show 0 < 2*p by positivity) hr
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (pos u) (pos v) (mem u hu) (mem v hv)
  apply (Real.rpow_le_rpow_iff (mpNN _ _ _) (mul_nonneg (mpNN _ _ _) (mpNN _ _ _)) hp).mp
  rw [mpPow hp, Real.mul_rpow (mpNN _ _ _) (mpNN _ _ _), halfMean hp, halfMean hp]
  have mul (t) : radial (u*v) r t = radial u r t * radial v r t :=
    extMul u v _ (inside hr t)
  simpa only [A, powerMean, mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    twice _ (norm_nonneg _)] using h

theorem product_bound (hp : 0 < p) {u v : Disk → ℂ} (hu : u ∈ Hp (2*p)) (hv : v ∈ Hp (2*p)) :
    u * v ∈ Hp p ∧ hpNorm p (u*v) ≤ hpNorm (2*p) u * hpNorm (2*p) v := by
  refine ofBound hp (holoMul hu.2.1 hv.2.1) fun r hr => ?_
  exact (circular hp hu.2.1 hv.2.1 hr).trans
    (mul_le_mul (mpBound hu hr) (mpBound hv hr) (mpNN _ _ _) (normNN hu))

private lemma squareBound (hg : g ∈ Hp p) (hu : holomorphic u)
    (h : ∀ z, ‖u z‖ ^ 2 ≤ ‖g z‖) :
    u ∈ Hp (2*p) ∧ hpNorm (2*p) u ≤ Real.sqrt (hpNorm p g) := by
  have hp := hg.1
  have hp' : 0 < 2*p := by positivity
  refine ofBound hp' hu fun r hr => ?_
  apply (Real.rpow_le_rpow_iff (mpNN _ _ _) (Real.sqrt_nonneg _) hp').mp
  rw [mpPow hp', Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two,
    Real.sq_sqrt (normNN hg)]
  refine le_trans ?_ (Real.rpow_le_rpow (mpNN _ _ _) (mpBound hg hr) hp.le)
  rw [mpPow hp]
  apply integral_mono (integrable hu hp' hr) (integrable hg.2.1 hp hr)
  intro t
  simp only [radial, extVal _ _ (inside hr t), Real.rpow_mul (norm_nonneg _), Real.rpow_two]
  exact Real.rpow_le_rpow (sq_nonneg _) (h _) hp.le

private lemma root (hg : g ∈ Hp p) (hn : ∀ z, g z ≠ 0) :
    ∃ v : Disk → ℂ, holomorphic v ∧ ∀ z, v z ^ 2 = g z := by
  have ne : disk.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have dom : D12Complex.IsDomain disk :=
    ⟨ne, Metric.isOpen_ball, (convex_ball (0 : ℂ) 1).isPreconnected⟩
  let : ContractibleSpace disk := (convex_ball (0 : ℂ) 1).contractibleSpace ne
  have sc : IsSimplyConnected disk := by
    change SimplyConnectedSpace disk
    infer_instance
  have hol : D12Complex.HolomorphicOn disk (extend g) :=
    ⟨dom.2.1, fun z hz => DifferentiableOn.differentiableAt hg.2.1 (dom.2.1.mem_nhds hz)⟩
  have nz (z) (hz : z ∈ disk) : extend g z ≠ 0 := by
    rw [extVal g z hz]
    exact hn _
  obtain ⟨V,hV,e⟩ := C03_02.exists_root disk (extend g) dom sc hol nz 2 (by decide)
  refine ⟨restrictDisk V, holo_restrict (fun z hz => (hV.2 z hz).differentiableWithinAt), ?_⟩
  exact fun z => (e z z.property).trans (extVal g z z.property)

private lemma pair (hf : f ∈ Hp p) :
    ∃ g u v : Disk → ℂ, g ∈ Hp p ∧ hpNorm p g = hpNorm p f ∧
      holomorphic u ∧ holomorphic v ∧ f = u * v ∧
      (∀ z, ‖u z‖ ^ 2 ≤ ‖g z‖) ∧ (∀ z, ‖v z‖ ^ 2 ≤ ‖g z‖) := by
  by_cases hn : f = 0
  · subst f
    exact ⟨0,0,0,hf,rfl,hf.2.1,hf.2.1,by simp,by simp,by simp⟩
  obtain ⟨g,hg,hz,he,_,hnorm⟩ := BlaschkeDivision.division hf hn
  obtain ⟨v,hv,hv2⟩ := root hg hz
  have eq (z) : ‖v z‖ ^ 2 = ‖g z‖ := by rw [← norm_pow, hv2]
  refine ⟨g,restrictDisk (B f) * v,v,hg,hnorm,
    holoMul (holo_restrict (BlaschkeProduct.holomorphic hf hn)) hv,hv,?_,?_,
    fun z => (eq z).le⟩
  · funext z
    have e := he z z.property
    rw [extVal f _ z.property, extVal g _ z.property, ← hv2, pow_two, ← mul_assoc] at e
    exact e
  · intro z
    change ‖B f z * v z‖ ^ 2 ≤ _
    rw [norm_mul, ← eq]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (BlaschkeProduct.bound hf hn z z.property)) 2

theorem factorization (hp : 0 < p) {f : Disk → ℂ} (hf : f ∈ Hp p) :
    ∃ u v : Disk → ℂ, u ∈ Hp (2*p) ∧ v ∈ Hp (2*p) ∧ f = u * v ∧
      hpNorm (2*p) u * hpNorm (2*p) v = hpNorm p f := by
  obtain ⟨g,u,v,hg,hn,hu,hv,e,ub,vb⟩ := pair hf
  obtain ⟨hu',au⟩ := squareBound hg hu ub
  obtain ⟨hv',av⟩ := squareBound hg hv vb
  refine ⟨u,v,hu',hv',e,le_antisymm ?_ ?_⟩
  · refine (mul_le_mul au av (normNN hv') (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.mul_self_sqrt (normNN hg), hn]
  · rw [e]
    exact (product_bound hp hu' hv').2

end FourVolumeAnalysis.AN04.Riesz
