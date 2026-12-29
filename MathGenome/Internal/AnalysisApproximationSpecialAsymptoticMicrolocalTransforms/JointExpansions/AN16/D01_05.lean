import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D01_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.D01_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.WallisBounds
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.SpectralCompletion

noncomputable section
open MeasureTheory JointExpansions.AN19 Specs.JointExpansions.AN13
open scoped ContDiff
namespace JointExpansions.AN16.Funk
set_option maxHeartbeats 800000

private def w (l : ℕ) := Real.sqrt (1 + (l : ℝ) * (l+1))

private lemma odd_zero {l : ℕ} (h : Odd l) : mult l = 0 := by
  obtain ⟨j,rfl⟩ := h
  simp [mult, legendreOddZero]

private lemma bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ l,
    (Even l → c ≤ w l * ‖mult l‖^2) ∧ w l * ‖mult l‖^2 ≤ C := by
  obtain ⟨c,C,hc,hC,h⟩ := evenMultiplierBounds
  refine ⟨c,C,hc,hC,fun l => ?_⟩
  rcases Nat.even_or_odd l with he|ho
  · obtain ⟨j,rfl⟩ := he.two_dvd
    have e : c ≤ w (2*j) * ‖mult (2*j)‖^2 ∧ w (2*j) * ‖mult (2*j)‖^2 ≤ C := by
      simpa [w,mult, Complex.norm_real,Real.norm_eq_abs] using h j
    exact ⟨fun _ => e.1,e.2⟩
  · simp [odd_zero ho, Nat.not_even_iff_odd.mpr ho, hC.le]

private lemma even_ne {l : ℕ} (he : Even l) : mult l ≠ 0 := by
  obtain ⟨c,C,hc,_,h⟩ := bounds
  intro hz
  have h' := (h l).1 he
  simp [hz] at h'
  exact hc.not_ge h'

private lemma shift (s : ℝ) (l : ℕ) :
    spectralWeight (s+1/2) l = spectralWeight s l * w l := by
  unfold spectralWeight w
  rw [Real.rpow_add (by positivity), Real.sqrt_eq_rpow]

private lemma inv_bound {c : ℝ} (hc : 0 < c) (l : ℕ)
    (h : Even l → c ≤ w l * ‖mult l‖^2) :
    ‖(mult l)⁻¹‖^2 ≤ c⁻¹ * w l := by
  rcases Nat.even_or_odd l with he|ho
  · rw [norm_inv, inv_pow, ← div_eq_inv_mul, inv_eq_one_div,
      div_le_div_iff₀ (by have := norm_pos_iff.mpr (even_ne he); positivity) hc, one_mul]
    exact h he
  · simp only [odd_zero ho, inv_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    unfold w
    positivity

private lemma liftDiag (s t K : ℝ) (hk : 0 < K) (a : ℕ → ℂ)
    (h : ∀ l, spectralWeight t l * ‖a l‖^2 ≤ K * spectralWeight s l) :
    ∃ F : SpectralSpace s →L[ℂ] SpectralSpace t,
      (∀ u l, spectralCoeff t l (F u) = a l • spectralCoeff s l u) ∧
      ∀ u, ‖F u‖ ≤ Real.sqrt K * ‖u‖ := by
  have bound (u : SpectralSpace s) (l : ℕ) :
      spectralWeight t l * ‖a l • spectralCoeff s l u‖^2 ≤
        K * (spectralWeight s l * ‖spectralCoeff s l u‖^2) := by
    rw [norm_smul, mul_pow, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h l) (sq_nonneg _)
  have ex (u : SpectralSpace s) : ∃ v : SpectralSpace t,
      ∀ l, spectralCoeff t l v = a l • spectralCoeff s l u := by
    refine (((spectralCompletion t).2.2.1 (fun l => a l • spectralCoeff s l u)).mp ?_).exists
    · exact Summable.of_nonneg_of_le (fun l => mul_nonneg (spectralWeight_pos t l).le
        (sq_nonneg _)) (bound u) ((spectral_norm s u).summable.mul_left K)
  choose f hf using ex
  let L : SpectralSpace s →ₗ[ℂ] SpectralSpace t :=
    { toFun := f
      map_add' := by
        intro u v
        apply spectral_ext t
        intro l
        rw [hf,map_add,map_add,hf,hf,smul_add]
      map_smul' := by
        intro c u
        apply spectral_ext t
        intro l
        simp only [RingHom.id_apply,hf,map_smul]
        exact smul_comm _ _ _ }
  have hn (u) : ‖L u‖ ≤ Real.sqrt K * ‖u‖ := by
    change ‖f u‖ ≤ _
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hk.le]
    apply hasSum_le _ (spectral_norm t (f u)) ((spectral_norm s u).mul_left K)
    intro l
    rw [hf]
    exact bound u l
  exact ⟨L.mkContinuous _ hn,hf,hn⟩

set_option maxHeartbeats 3200000 in
theorem inverse : Expected.inverse := by
  intro s
  obtain ⟨c,C,hc,hC,h⟩ := bounds
  obtain ⟨F,hF,nF⟩ := liftDiag s (s+1/2) C hC mult (by
    intro l
    rw [shift,mul_assoc,mul_comm C]
    exact mul_le_mul_of_nonneg_left (h l).2 (spectralWeight_pos s l).le)
  obtain ⟨D,hD,nD⟩ := liftDiag (s+1/2) s c⁻¹ (by positivity) (fun l => (mult l)⁻¹) (by
    intro l
    rw [shift,mul_left_comm c⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_bound hc l (h l).1) (spectralWeight_pos s l).le)
  have right (g) (hg : evenSector (s+1/2) g) : F (D g) = g := by
    apply spectral_ext (s+1/2)
    intro l
    rw [hF,hD]
    rcases Nat.even_or_odd l with he|ho
    · exact smul_inv_smul₀ (even_ne he) _
    · rw [hg l ho,smul_zero,smul_zero]
  have left (u) (hu : evenSector s u) : D (F u) = u := by
    apply spectral_ext s
    intro l
    rw [hD,hF]
    rcases Nat.even_or_odd l with he|ho
    · exact inv_smul_smul₀ (even_ne he) _
    · rw [hu l ho,smul_zero,smul_zero]
  refine ⟨F,D,hF,?_,?_,?_,hD,?_,left,?_⟩
  · intro G hG
    apply ContinuousLinearMap.ext
    intro u
    refine closure_minimal (s := {v | Set.Finite {l | spectralCoeff s l v ≠ 0}}) ?_ (isClosed_eq G.continuous F.continuous)
      ((spectralCompletion s).2.2.2 u)
    intro v hv
    exact spectral_ext (s+1/2) fun l => (hG v hv l).trans (hF v l).symm
  · intro u
    constructor
    · intro e l he
      have eq := hF u l
      rw [e,map_zero] at eq
      exact (smul_eq_zero.mp eq.symm).resolve_left (even_ne he)
    · intro e
      apply spectral_ext (s+1/2)
      intro l
      rw [map_zero,hF]
      rcases Nat.even_or_odd l with he|ho
      · rw [e l he,smul_zero]
      · rw [odd_zero ho,zero_smul]
  · intro g
    constructor
    · rintro ⟨u,rfl⟩ l ho
      rw [hF,odd_zero ho,zero_smul]
    · exact fun hg => ⟨D g,right g hg⟩
  · intro g
    refine ⟨?_,right g,?_⟩
    · intro l ho
      rw [hD,odd_zero ho,inv_zero,zero_smul]
    · simp_rw [← hD, spectral_recover]
      exact lp.hasSum_single (by simp) (D g)
  · refine ⟨(Real.sqrt c⁻¹)⁻¹,Real.sqrt C,by positivity,by positivity,fun u hu => ⟨?_,nF u⟩⟩
    rw [inv_mul_le_iff₀ (by positivity)]
    exact (congrArg norm (left u hu)).symm.le.trans (nD _)

private lemma rapid_mul {v : Blocks} (hv : rapid v) (a : ℕ → ℂ)
    (K : ℝ) (hk : 0 < K) (h : ∀ l : ℕ, ‖a l‖^2 ≤ K * ((l : ℝ)+1)^2) :
    rapid (fun l => a l • v l) := by
  intro N
  obtain ⟨B,hB⟩ := hv (N+1)
  refine ⟨Real.sqrt K * B, fun l => ?_⟩
  have e : ‖a l‖ ≤ Real.sqrt K * ((l : ℝ)+1) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hk.le]
    exact h l
  rw [norm_smul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right e (norm_nonneg (v l))) (by positivity)) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (hB l) (Real.sqrt_nonneg K))
  rw [pow_succ]
  exact le_of_eq (by ring)

private lemma preserves (v : Blocks) (hv : rapid v) :
    rapid (fun l => mult l • v l) ∧ rapid (fun l => (mult l)⁻¹ • v l) := by
  obtain ⟨c,C,hc,hC,h⟩ := bounds
  constructor
  · apply rapid_mul hv mult C hC
    intro l
    have hw : 1 ≤ w l := by
      unfold w
      exact Real.one_le_sqrt.mpr (by simp <;> positivity)
    exact (le_mul_of_one_le_left (sq_nonneg _) hw).trans
      ((h l).2.trans (le_mul_of_one_le_right hC.le (one_le_pow₀ (by simp))))
  · apply rapid_mul hv _ c⁻¹ (by positivity)
    intro l
    apply (inv_bound hc l (h l).1).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hl : 0 ≤ (l : ℝ) := by positivity
    have hw : w l ≤ (l : ℝ)+1 := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    exact hw.trans (by nlinarith)

attribute [local instance] HarmonicBasis.pos HarmonicBasis.prob
open SphereCalculus

private def rep (v : Blocks) (l : ℕ) := ((HarmonicBasis.equiv l).symm (v l)).val

private def good (v : Blocks) (g : S → ℂ) : Prop :=
  rapid v ∧ smooth g ∧ ∃ u : SphereL2, HasSum (fun l => (v l).val) u ∧
    ⇑u =ᵐ[sphereAreaProb] g

private lemma synth {v : Blocks} (hv : rapid v) :
    ∃ g, good v g ∧ expansion v g ∧ ∀ x, HasSum (fun l => rep v l x) (g x) := by
  have hm (l) : rep v l ∈ sphericalHarmonics l :=
    ((HarmonicBasis.equiv l).symm (v l)).property
  obtain ⟨g,u,hs,he,hg,hr,hd⟩ := harmonicConvergence (rep v) (fun l => (v l).val)
    hm (fun l => HarmonicBasis.representative _) hv
  exact ⟨g,⟨hv,hg,u,hs,he⟩,⟨rep v,hm,fun l => HarmonicBasis.representative _,
    (hr []).2,hd⟩,(hr []).2⟩

private lemma unique {v : Blocks} {f g} (hf : good v f) (hg : good v g) : f = g := by
  obtain ⟨_,cf,u,hu,he⟩ := hf
  obtain ⟨_,cg,t,ht,ha⟩ := hg
  obtain rfl := hu.unique ht
  exact ((continuous_sphere _ cf).ae_eq_iff_eq (μ := sphereAreaProb)
    (continuous_sphere _ cg)).mp (he.symm.trans ha)

private lemma analyse {g} (hg : smooth g) : ∃ v, good v g := by
  let G : C(S,ℂ) := ⟨g,continuous_sphere g hg⟩
  let u : SphereL2 := ContinuousMap.toLp 2 sphereAreaProb ℂ G
  have he : ⇑u =ᵐ[sphereAreaProb] g :=
    ContinuousMap.coeFn_toLp (μ := sphereAreaProb) (p := 2) (𝕜 := ℂ) G
  obtain ⟨_,_,_,h,hs⟩ := sphericalHarmonicExpansion
  exact ⟨h.linearIsometryEquiv u,(hs u).2.1.mp ⟨g,he,hg⟩,hg,u,(hs u).1,he⟩

private lemma series {v g} (h : good v g) :
    expansion v g ∧ ∀ x, HasSum (fun l => rep v l x) (g x) := by
  obtain ⟨f,hf,hs⟩ := synth h.1
  rwa [unique h hf]

private lemma forward {v g} (h : good v g) :
    good (fun l => mult l • v l) (average g) := by
  obtain ⟨f,hf,_⟩ := synth (preserves v h.1).1
  obtain ⟨_,hg,u,hu,he⟩ := h
  obtain ⟨_,_,_,_,F,_,_,ha,hd,_⟩ := funkMultipliers
  have hm := MemLp.ae_eq he (Lp.memLp u)
  have eu : hm.toLp g = u := Lp.ext (hm.coeFn_toLp.trans he.symm)
  have ea := (ha g hm).2
  rw [eu] at ea
  have hs : HasSum (fun l => (mult l • v l : harmonicL2 l).val) (F u) := by
    have eq : (fun l => (mult l • v l : harmonicL2 l).val) = F ∘ (fun l => (v l).val) :=
      funext fun l => (hd l _ (v l).property).symm
    rw [eq]
    exact hu.mapL F
  have ca := operator.choose_spec.2.2.2 g (continuous_sphere g hg)
  have eq : f = average g := by
    obtain ⟨_,cf,t,ht,et⟩ := hf
    obtain rfl := ht.unique hs
    exact ((continuous_sphere _ cf).ae_eq_iff_eq (μ := sphereAreaProb) ca).mp (et.symm.trans ea)
  rwa [← eq]

private lemma detects_zero {v g} (h : good v g) : g = 0 ↔ ∀ l, v l = 0 := by
  constructor
  · rintro rfl l
    obtain ⟨_,_,u,hu,he⟩ := h
    have ez : u = 0 := Lp.ext (he.trans (Lp.coeFn_zero ..).symm)
    subst u
    have hs := hu.mapL (innerSL ℂ (v l).val)
    have ort : OrthogonalFamily ℂ (fun i => harmonicL2 i)
        (fun i => (harmonicL2 i).subtypeₗᵢ) := HarmonicBasis.total.OrthogonalFamily
    have eq := hs.unique (hasSum_single l fun j hj => ort (Ne.symm hj) (v l) (v j))
    apply Subtype.ext
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    exact eq.symm.trans (map_zero _)
  · intro hz
    funext x
    have hs := (series h).2 x
    simp [rep,hz] at hs
    exact hs.unique hasSum_zero

private lemma antipodal (v : Blocks) (l : ℕ) (x : S) :
    rep v l (sphereAntipode x) = (-1 : ℂ)^l * rep v l x :=
  harmonic_antipode l _ ((HarmonicBasis.equiv l).symm (v l)).property x

private lemma is_even {v g} (h : good v g) (hz : ∀ l, Odd l → v l = 0) :
    ∀ x, g (sphereAntipode x) = g x := by
  intro x
  have hs := (series h).2
  apply (hs _).unique
  convert hs x using 1
  funext l
  rw [antipodal]
  rcases Nat.even_or_odd l with he|ho
  · rw [he.neg_one_pow,one_mul]
  · simp [rep,hz l ho]

private def project (v : Blocks) : Blocks := fun l => mult l • ((mult l)⁻¹ • v l)

private lemma project_even (v : Blocks) {l} (he : Even l) : project v l = v l :=
  smul_inv_smul₀ (even_ne he) _

private lemma project_odd (v : Blocks) {l} (ho : Odd l) : project v l = 0 := by
  simp [project,odd_zero ho]

private lemma project_sum {v g f} (h : good v g) (hf : good (project v) f) :
    ∀ x, f x = (g x + g (sphereAntipode x)) / 2 := by
  intro x
  have hs := (series h).2
  apply ((series hf).2 x).unique
  convert ((hs x).add (hs (sphereAntipode x))).div_const (2 : ℂ) using 1
  funext l
  rw [antipodal]
  rcases Nat.even_or_odd l with he|ho
  · rw [he.neg_one_pow]
    unfold rep
    rw [project_even v he]
    ring
  · rw [ho.neg_one_pow]
    simp [rep,project_odd v ho]

private lemma kernel {v g f} (h : good v g) (hf : good (project v) f) :
    average g = 0 ↔ ∀ x, g (sphereAntipode x) = -g x := by
  have e : average g = 0 ↔ f = 0 := by
    rw [detects_zero (forward h), detects_zero hf]
    constructor
    · intro hz l
      rcases Nat.even_or_odd l with he|ho
      · rw [project_even v he]
        exact (smul_eq_zero.mp (hz l)).resolve_left (even_ne he)
      · exact project_odd v ho
    · intro hz l
      rcases Nat.even_or_odd l with he|ho
      · rw [← project_even v he,hz,smul_zero]
      · rw [odd_zero ho,zero_smul]
  rw [e]
  constructor
  · intro hz x
    have eq := project_sum h hf x
    rw [hz,Pi.zero_apply,eq_comm,div_eq_zero_iff] at eq
    exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans (eq.resolve_right (by norm_num)))
  · intro ho
    funext x
    rw [project_sum h hf,ho]
    simp

private lemma average_even {g} (hg : smooth g) :
    ∀ x, average g (sphereAntipode x) = average g x := by
  obtain ⟨v,h⟩ := analyse hg
  apply is_even (forward h)
  intro l ho
  rw [odd_zero ho,zero_smul]

theorem smoothInverse : Expected.smoothInverse := by
  refine ⟨preserves,?_⟩
  intro g hg
  obtain ⟨v,h⟩ := analyse hg
  obtain ⟨f,hf,ef,_⟩ := synth (preserves v h.1).2
  have hp : good (project v) (average f) := forward hf
  have he := project_sum h hp
  refine ⟨(forward h).2.1,average_even hg,kernel h hp,?_,v,f,h.1,(series h).1,
    hf.2.1,?_,ef,he⟩
  · constructor
    · rintro ⟨u,hu,rfl⟩
      exact average_even hu
    · intro hge
      refine ⟨f,hf.2.1,?_⟩
      funext x
      rw [he,hge]
      ring
  · apply is_even hf
    intro l ho
    rw [odd_zero ho,inv_zero,zero_smul]

attribute [local instance] arcProb

theorem spectralAction : Expected.spectralAction := by
  constructor
  · intro t f hf z
    have hi : Continuous (includePoint z) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hm (l) (hl : l ∈ t) : Integrable (fun x => f l (includePoint z x)) (arc z) :=
      ((HarmonicBasis.cont (hf l hl)).comp hi).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold average
    rw [integral_finsetSum t hm]
    exact Finset.sum_congr rfl fun l hl => average_harmonic l _ (hf l hl) z
  · intro s F h u
    unfold diagonal at h
    simp_rw [← h, spectral_recover]
    exact lp.hasSum_single (by simp) (F u)

end JointExpansions.AN16.Funk
