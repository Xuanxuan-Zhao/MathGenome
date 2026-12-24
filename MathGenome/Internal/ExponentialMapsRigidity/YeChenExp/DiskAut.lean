import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.DiskAut
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.SchwarzPick
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.HalfplaneAutomorphisms
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Field

noncomputable section

namespace YeChenExp

open Set Filter D12Complex Metric
open D12Complex.HalfplaneAutomorphisms (pair_comp pair_symm biholomorphism_congr)

local notation "ℍ" => D12Complex.upperHalfPlane
local notation "ℍᵣ" => Set.ofPred (fun z : ℂ => 0 < Complex.re z)
local notation "Sπ" => Set.ofPred (fun z : ℂ => 0 < Complex.re z ∧ Complex.re z < Real.pi)

def diskDistance : Specs.YeChenExp.DiskAut.diskDistance_type :=
  Specs.YeChenExp.DiskAut.diskDistance

def riemannDistance : Specs.YeChenExp.DiskAut.riemannDistance_type :=
  Specs.YeChenExp.DiskAut.riemannDistance

private lemma distance_scale_strict :
    StrictMonoOn (fun r : ℝ => Real.log ((1 + r) / (1 - r))) (Ico 0 1) := by
  intro r hr s hs hrs
  have hr' : 0 < 1 - r := sub_pos.mpr hr.2
  have hs' : 0 < 1 - s := sub_pos.mpr hs.2
  apply Real.strictMonoOn_log (show 0 < (1 + r) / (1 - r) by
    exact div_pos (by linarith [hr.1]) hr') (show 0 < (1 + s) / (1 - s) by
    exact div_pos (by linarith [hs.1]) hs')
  apply (div_lt_div_iff₀ hr' hs').mpr
  nlinarith

private lemma diskPhi_norm_mem {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) :
    ‖DiskPhi a z‖ ∈ Ico (0 : ℝ) 1 :=
  ⟨norm_nonneg _, mem_ball_zero_iff.mp
    ((DiskAutomorphisms.phi_biholomorphicPair a ha).2.2.1 hz)⟩

theorem schwarzPick_disk_distance : Specs.YeChenExp.DiskAut.schwarzPick_disk_distance_type := by
  intro f a z hf hm ha hz
  exact distance_scale_strict.monotoneOn (diskPhi_norm_mem (hm ha) (hm hz))
    (diskPhi_norm_mem ha hz) (SchwarzPick.value_le f hf hm a ha z hz)

theorem schwarzPick_disk_distance_eq : Specs.YeChenExp.DiskAut.schwarzPick_disk_distance_eq_type := by
  intro f a z hf hm ha hz hza
  exact (distance_scale_strict.injOn.eq_iff (diskPhi_norm_mem (hm ha) (hm hz))
    (diskPhi_norm_mem ha hz)).trans (SchwarzPick.value_eq_iff f hf hm a ha z hz hza)

theorem schwarzPick_disk_deriv : Specs.YeChenExp.DiskAut.schwarzPick_disk_deriv_type :=
  SchwarzPick.derivative_le

theorem schwarzPick_disk_deriv_eq : Specs.YeChenExp.DiskAut.schwarzPick_disk_deriv_eq_type :=
  SchwarzPick.derivative_eq_iff

theorem schwarzPick_riemann_deriv : Specs.YeChenExp.DiskAut.schwarzPick_riemann_deriv_type :=
  conformalRadius_comp_le

theorem schwarzPick_riemann_deriv_eq : Specs.YeChenExp.DiskAut.schwarzPick_riemann_deriv_eq_type :=
  conformalRadius_comp_eq_iff

private lemma pair_conjugacy {U V W Z : Set ℂ} {p q r s f : ℂ → ℂ}
    (hp : BiholomorphicPair U W p q) (hr : BiholomorphicPair V Z r s)
    (hm : MapsTo f U V) :
    IsBiholomorphism W Z (r ∘ f ∘ q) ↔ IsBiholomorphism U V f := by
  constructor
  · rintro ⟨g, hg⟩
    apply biholomorphism_congr ⟨_, pair_comp (pair_comp hp hg) (pair_symm hr)⟩
    intro z hz
    simp only [Function.comp_apply, hp.2.2.2.2.1 hz, hr.2.2.2.2.1 (hm hz)]
  · rintro ⟨g, hg⟩
    exact ⟨_, pair_comp (pair_comp (pair_symm hp) hg) hr⟩

private lemma disk_chart_maps {U : Set ℂ} {a : ℂ}
    (ha : IsRiemannComponent U a) :
    BiholomorphicPair 𝔻 (connectedComponentIn U a)
      (normalizedRiemannPair U a).1 (normalizedRiemannPair U a).2 ∧
      (normalizedRiemannPair U a).2 a = 0 := by
  have h := normalized_riemann_pair ha
  refine ⟨h.2.1, ?_⟩
  simpa only [h.2.2.1] using
    h.2.1.2.2.2.2.1 (Metric.mem_ball_self (show (0 : ℝ) < 1 by norm_num))

theorem riemannDistance_chart : Specs.YeChenExp.DiskAut.riemannDistance_chart_type := by
  intro U a z p q ha hz hp
  obtain ⟨hn, hn0⟩ := disk_chart_maps ha
  have h := (SchwarzPick.automorphism_equalities _
    ⟨_, pair_comp hn (pair_symm hp)⟩ 0
    (Metric.mem_ball_self (show (0 : ℝ) < 1 by norm_num))).1 _
    (hn.2.2.2.1 hz)
  change diskDistance 0 ((normalizedRiemannPair U a).2 z) = diskDistance (q a) (q z)
  change ‖DiskPhi ((q ∘ (normalizedRiemannPair U a).1) 0)
    ((q ∘ (normalizedRiemannPair U a).1) ((normalizedRiemannPair U a).2 z))‖ = _ at h
  simp only [Function.comp_apply, (normalized_riemann_pair ha).2.2.1,
    hn.2.2.2.2.2 hz] at h
  unfold diskDistance Specs.YeChenExp.DiskAut.diskDistance
  exact congrArg (fun r : ℝ => Real.log ((1 + r) / (1 - r))) h.symm

theorem schwarzPick_riemann_distance : Specs.YeChenExp.DiskAut.schwarzPick_riemann_distance_type := by
  intro U V f a z ha hb hf hm hz
  obtain ⟨hp, hp0⟩ := disk_chart_maps ha
  obtain ⟨hr, hr0⟩ := disk_chart_maps hb
  let F := (normalizedRiemannPair V (f a)).2 ∘ f ∘ (normalizedRiemannPair U a).1
  have hF : HolomorphicOn 𝔻 F := ⟨hp.1.1, fun w hw =>
    (hr.2.1.2 _ (hm (hp.2.2.1 hw))).comp w
      ((hf.2 _ (hp.2.2.1 hw)).comp w (hp.1.2 w hw))⟩
  have hFm : MapsTo F 𝔻 𝔻 := hr.2.2.2.1.comp (hm.comp hp.2.2.1)
  have h := schwarzPick_disk_distance (f := F) hF hFm
    (Metric.mem_ball_self (show (0 : ℝ) < 1 by norm_num)) (hp.2.2.2.1 hz)
  simpa only [Specs.YeChenExp.DiskAut.riemannDistance, F, Function.comp_apply, (normalized_riemann_pair ha).2.2.1, hr0,
    hp.2.2.2.2.2 hz] using h

theorem schwarzPick_riemann_distance_eq : Specs.YeChenExp.DiskAut.schwarzPick_riemann_distance_eq_type := by
  intro U V f a z ha hb hf hm hz hza
  obtain ⟨hp, hp0⟩ := disk_chart_maps ha
  obtain ⟨hr, hr0⟩ := disk_chart_maps hb
  let F := (normalizedRiemannPair V (f a)).2 ∘ f ∘ (normalizedRiemannPair U a).1
  have hF : HolomorphicOn 𝔻 F := ⟨hp.1.1, fun w hw =>
    (hr.2.1.2 _ (hm (hp.2.2.1 hw))).comp w
      ((hf.2 _ (hp.2.2.1 hw)).comp w (hp.1.2 w hw))⟩
  have hFm : MapsTo F 𝔻 𝔻 := hr.2.2.2.1.comp (hm.comp hp.2.2.1)
  have hw : (normalizedRiemannPair U a).2 z ≠ 0 := by
    intro he
    have hi := hp.2.2.2.2.2 hz
    rw [he, (normalized_riemann_pair ha).2.2.1] at hi
    exact hza hi.symm
  have h := (schwarzPick_disk_distance_eq (f := F) hF hFm
    (Metric.mem_ball_self (show (0 : ℝ) < 1 by norm_num)) (hp.2.2.2.1 hz) hw).trans
      (pair_conjugacy (pair_symm hp) (pair_symm hr) hm)
  simpa only [Specs.YeChenExp.DiskAut.riemannDistance, F, Function.comp_apply, (normalized_riemann_pair ha).2.2.1, hr0,
    hp.2.2.2.2.2 hz] using h


private lemma isOpen_upper : IsOpen ℍ := isOpen_lt continuous_const Complex.continuous_im

private lemma isOpen_right : IsOpen ℍᵣ := isOpen_lt continuous_const Complex.continuous_re

private lemma isOpen_strip : IsOpen Sπ :=
  isOpen_right.inter (isOpen_lt Complex.continuous_re continuous_const)

private lemma upper_ne_zero {z : ℂ} (hz : z ∈ ℍ) : z ≠ 0 := by
  intro h
  simp [h, upperHalfPlane] at hz

private lemma translate_upper (t : ℝ) :
    BiholomorphicPair ℍ ℍ (fun z => z + (t : ℂ)) (fun z => z - (t : ℂ)) := by
  refine ⟨⟨isOpen_upper, fun z _ => differentiableAt_id.add_const _⟩,
    ⟨isOpen_upper, fun z _ => differentiableAt_id.sub_const _⟩, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simpa [upperHalfPlane] using hz
  · intro z hz
    simpa [upperHalfPlane] using hz
  · intro z _
    exact add_sub_cancel_right z _
  · intro z _
    exact sub_add_cancel z _

private lemma upper_to_right :
    BiholomorphicPair ℍ ℍᵣ (fun z => -Complex.I * z) (fun z => Complex.I * z) := by
  refine ⟨⟨isOpen_upper, fun z _ => differentiableAt_id.const_mul _⟩,
    ⟨isOpen_right, fun z _ => differentiableAt_id.const_mul _⟩, ?_, ?_, ?_, ?_⟩
  · intro z hz
    change 0 < (-Complex.I * z).re
    simpa [upperHalfPlane, Complex.mul_re, Complex.neg_re, Complex.neg_im] using hz
  · intro z hz
    change 0 < z.re at hz
    simpa [upperHalfPlane, Complex.mul_im] using hz
  · intro z _
    simp [← mul_assoc]
  · intro z _
    simp [← mul_assoc]

private lemma upper_to_strip :
    BiholomorphicPair ℍ Sπ (fun z => -Complex.I * Complex.log z)
      (fun z => Complex.exp (Complex.I * z)) := by
  refine ⟨⟨isOpen_upper, fun z hz => ?_⟩,
    ⟨isOpen_strip, fun z _ => Complex.differentiableAt_exp.comp z
      (differentiableAt_id.const_mul _)⟩, ?_, ?_, ?_, ?_⟩
  · exact (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr
      (Or.inr (ne_of_gt hz)))).const_mul _
  · intro z hz
    change 0 < z.im at hz
    have hn : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hz.le
    have h0 : 0 < z.arg := hn.lt_of_ne (fun he =>
      hz.ne' (Complex.arg_eq_zero_iff.mp he.symm).2)
    have hp := Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')
    change 0 < (-Complex.I * Complex.log z).re ∧ (-Complex.I * Complex.log z).re < Real.pi
    simpa [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.log_im] using And.intro h0 hp
  · intro z hz
    change 0 < z.re ∧ z.re < Real.pi at hz
    change 0 < (Complex.exp (Complex.I * z)).im
    rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (by
      simpa [Complex.mul_im] using Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)
  · intro z hz
    simp [← mul_assoc, Complex.exp_log (upper_ne_zero hz)]
  · intro z hz
    change 0 < z.re ∧ z.re < Real.pi at hz
    change -Complex.I * Complex.log (Complex.exp (Complex.I * z)) = z
    rw [Complex.log_exp (by simp [Complex.mul_im]; linarith [Real.pi_pos, hz.1])
      (by simpa [Complex.mul_im] using hz.2.le)]
    simp [← mul_assoc]

private lemma inversion_upper (r : ℝ) :
    BiholomorphicPair ℍ ℍ (fun z => -1 / (z - (r : ℂ)))
      (fun z => (-(r : ℂ) * z + 1) / (-z)) := by
  let M : HalfplaneAutomorphisms.RealCoefficients := !![0, -1; 1, -r]
  have hp := HalfplaneAutomorphisms.positive_biholomorphicPair M
    (by norm_num [M, Matrix.det_fin_two])
  have hf : HalfplaneAutomorphisms.realFraction M = fun z => -1 / (z - (r : ℂ)) := by
    funext z
    simp [HalfplaneAutomorphisms.realFraction, M, sub_eq_add_neg]
  have hg : HalfplaneAutomorphisms.realFraction !![M 1 1, -M 0 1; -M 1 0, M 0 0] =
      fun z => (-(r : ℂ) * z + 1) / (-z) := by
    funext z
    simp [HalfplaneAutomorphisms.realFraction, M]
  rwa [hf, hg] at hp


/-- A half-plane automorphism without an interior fixed point can be made real affine
by sending a boundary fixed point to infinity. -/
private lemma halfplane_affine {f : ℂ → ℂ} (hf : IsBiholomorphism ℍ ℍ f)
    (hn : ¬ ∃ z ∈ ℍ, f z = z) :
    ∃ (p q : ℂ → ℂ) (l b : ℝ), BiholomorphicPair ℍ ℍ p q ∧ 0 < l ∧
      EqOn (p ∘ f) (fun z => (l : ℂ) * p z + (b : ℂ)) ℍ := by
  obtain ⟨M, hM, hfrac⟩ := (HalfplaneAutomorphisms.classification f).mp hf
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  have hdet : 0 < a*d-b*c := by simpa only [Matrix.det_fin_two] using hM
  have hF (z : ℂ) (hz : z ∈ ℍ) :
      f z = ((a : ℂ)*z+b)/((c : ℂ)*z+d) := hfrac hz
  have hd0 (z : ℂ) (hz : z ∈ ℍ) : (c : ℂ)*z+d ≠ 0 :=
    HalfplaneAutomorphisms.denominator_ne_zero M hM.ne' z hz
  by_cases hc : c = 0
  · have hd : d ≠ 0 := by intro he; simp [hc, he] at hdet
    refine ⟨id, id, a/d, b/d, ?_, ?_, ?_⟩
    · change BiholomorphicPair ℍ ℍ (fun z => z) (fun z => z)
      simpa only [Complex.ofReal_zero, add_zero, sub_zero] using translate_upper 0
    · have he : (a / d) * d^2 = a*d := by field_simp
      rw [← mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hd), he]
      simpa [hc] using hdet
    · intro z hz
      simp only [Function.comp_apply, id_eq, hF z hz, hc, Complex.ofReal_zero,
        zero_mul, zero_add, Complex.ofReal_div]
      rw [add_div, div_mul_eq_mul_div]
  · let u := (a-d)/(2*c)
    let t := b/c + u^2
    have hu : 2*c*u = a-d := by dsimp [u]; field_simp
    have ht : c*t = b + c*u^2 := by dsimp [t]; field_simp
    have hpoly (z : ℂ) :
        (c : ℂ)*z^2 + ((d : ℂ)-a)*z-b = (c : ℂ)*((z-(u : ℂ))^2-(t : ℂ)) := by
      have huc : 2*(c : ℂ)*(u : ℂ) = (a : ℂ)-d := by exact_mod_cast hu
      have htc : (c : ℂ)*(t : ℂ) = (b : ℂ)+(c : ℂ)*(u : ℂ)^2 := by exact_mod_cast ht
      linear_combination z*huc + htc
    have ht0 : 0 ≤ t := by
      by_contra! htneg
      let v := Real.sqrt (-t)
      have hv : 0 < v := Real.sqrt_pos_of_pos (neg_pos.mpr htneg)
      have hv2 : v^2 = -t := Real.sq_sqrt (neg_nonneg.mpr htneg.le)
      let z : ℂ := (u : ℂ) + (v : ℂ)*Complex.I
      have hz : z ∈ ℍ := by simpa [upperHalfPlane, z, Complex.mul_im] using hv
      apply hn ⟨z, hz, ?_⟩
      rw [hF z hz, div_eq_iff (hd0 z hz)]
      have hs : (z-(u : ℂ))^2 = (t : ℂ) := by
        have hvc : (v : ℂ)^2 = -(t : ℂ) := by exact_mod_cast hv2
        dsimp [z]
        rw [add_sub_cancel_left, mul_pow, Complex.I_sq, hvc, mul_neg_one, neg_neg]
      have h := hpoly z
      rw [hs, sub_self, mul_zero] at h
      linear_combination -h
    let r := u + Real.sqrt t
    have hroot : c*r^2 + (d-a)*r-b = 0 := by
      have hs : (r-u)^2 = t := by
        dsimp [r]
        rw [add_sub_cancel_left, Real.sq_sqrt ht0]
      have h := hpoly (r : ℂ)
      have hsc : ((r : ℂ)-(u : ℂ))^2 = (t : ℂ) := by exact_mod_cast hs
      rw [hsc, sub_self, mul_zero] at h
      exact_mod_cast h
    let A := a-r*c
    have hfactors : A*(c*r+d) = a*d-b*c := by
      dsimp [A]
      linear_combination -c*hroot
    have hA : A ≠ 0 := by intro h; rw [h, zero_mul] at hfactors; linarith
    have hl : 0 < (c*r+d)/A := by
      rw [div_eq_mul_inv, ← mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hA)]
      have he : ((c*r+d)*A⁻¹)*A^2 = A*(c*r+d) := by field_simp
      rw [he, hfactors]
      exact hdet
    refine ⟨_, _, (c*r+d)/A, -c/A, inversion_upper r, hl, ?_⟩
    intro z hz
    have hz0 : z - (r : ℂ) ≠ 0 := by
      intro he
      have hi := congrArg Complex.im (sub_eq_zero.mp he)
      have hz' : 0 < z.im := hz
      simp only [Complex.ofReal_im] at hi
      exact hz'.ne' hi
    have hAr : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
    have hr : (b : ℂ)-(r : ℂ)*d = -(A : ℂ)*r := by
      have hr' : (c : ℂ)*(r : ℂ)^2 + ((d : ℂ)-a)*r-b = 0 := by exact_mod_cast hroot
      push_cast [A]
      linear_combination -hr'
    have hdiff : f z - (r : ℂ) = (A : ℂ)*(z-r)/((c : ℂ)*z+d) := by
      apply (eq_div_iff (hd0 z hz)).mpr
      rw [hF z hz, sub_mul, div_mul_cancel₀ _ (hd0 z hz)]
      have hAc : (A : ℂ) = (a : ℂ)-(r : ℂ)*c := by simp [A]
      rw [hAc] at hr ⊢
      linear_combination hr
    change -1 / (f z - (r : ℂ)) =
      (((c*r+d)/A : ℝ) : ℂ)*(-1/(z-(r : ℂ))) + ((-c/A : ℝ) : ℂ)
    rw [hdiff]
    push_cast
    field_simp [hd0 z hz]
    ring


theorem automorphism_normal_forms : Specs.YeChenExp.DiskAut.automorphism_normal_forms_type := by
  intro U f hU hsc hproper hf hnonid
  obtain ⟨g, hg⟩ := hf
  by_cases hfix : ∃ x ∈ U, f x = x
  · obtain ⟨x, hx, hfx⟩ := hfix
    have hc := isRiemannComponent_of_domain hU hsc hproper hx
    have hcomp : connectedComponentIn U x = U := hsc.isPathConnected.isConnected.isPreconnected.connectedComponentIn hx
    have hn := normalized_riemann_pair hc
    let p := (normalizedRiemannPair U x).2
    let q := (normalizedRiemannPair U x).1
    have hp : BiholomorphicPair U 𝔻 p q := by
      have h := pair_symm hn.2.1
      rwa [hcomp] at h
    have hq0 : q 0 = x := hn.2.2.1
    have hp0 : p x = 0 := by
      simpa only [hq0] using hp.2.2.2.2.2 (mem_ball_self zero_lt_one)
    obtain ⟨c, hc, he⟩ := DiskAutomorphisms.rotation_of_pair_fix_zero
      (pair_comp (pair_comp (pair_symm hp) hg) hp) (by
        simp only [Function.comp_apply, hq0, hfx, hp0])
    have hrel (z : ℂ) (hz : z ∈ U) : p (f z) = c * p z := by
      simpa only [Function.comp_apply, hp.2.2.2.2.1 hz] using he (hp.2.2.1 hz)
    refine Or.inl ⟨⟨x, hx, hfx⟩, p, q, c, hp, hc, ?_, hrel⟩
    intro hc1
    apply hnonid
    intro z hz
    have heq := hrel z hz
    rw [hc1, one_mul] at heq
    simpa only [hp.2.2.2.2.1 hz, hp.2.2.2.2.1 (hg.2.2.1 hz), id_eq] using congrArg q heq
  · obtain ⟨x, hx⟩ := hsc.nonempty
    have hc := isRiemannComponent_of_domain hU hsc hproper hx
    have hcomp : connectedComponentIn U x = U := hsc.isPathConnected.isConnected.isPreconnected.connectedComponentIn hx
    have hC : BiholomorphicPair 𝔻 ℍ cayleyInverse cayley := by
      have h : BiholomorphicPair ℍ D12Complex.unitDisk cayley cayleyInverse :=
        ElementaryMaps.cayley_biholomorphicPair
      rw [HalfplaneAutomorphisms.unitDisk_eq_ball] at h
      exact pair_symm h
    let p := cayleyInverse ∘ (normalizedRiemannPair U x).2
    let q := (normalizedRiemannPair U x).1 ∘ cayley
    have hp : BiholomorphicPair U ℍ p q := by
      have h := pair_comp (pair_symm (normalized_riemann_pair hc).2.1) hC
      rwa [hcomp] at h
    let F := p ∘ f ∘ q
    have hF : IsBiholomorphism ℍ ℍ F :=
      ⟨_, pair_comp (pair_comp (pair_symm hp) hg) hp⟩
    have hFfix : ¬ ∃ z ∈ ℍ, F z = z := by
      rintro ⟨z, hz, he⟩
      apply hfix ⟨q z, hp.2.2.2.1 hz, ?_⟩
      simpa only [F, Function.comp_apply, hp.2.2.2.2.1 (hg.2.2.1 (hp.2.2.2.1 hz))]
        using congrArg q he
    obtain ⟨P, Q, l, b, hP, hl, he⟩ := halfplane_affine hF hFfix
    let A := P ∘ p
    let B := q ∘ Q
    have hAB : BiholomorphicPair U ℍ A B := pair_comp hp hP
    have hA (z : ℂ) (hz : z ∈ U) : A (f z) = (l : ℂ)*A z+(b : ℂ) := by
      have h := he (hp.2.2.1 hz)
      simpa only [A, F, Function.comp_apply, hp.2.2.2.2.1 hz] using h
    refine Or.inr ⟨hfix, ?_⟩
    by_cases hl1 : l = 1
    · have hb : b ≠ 0 := by
        intro hb0
        have heq := hA x hx
        rw [hl1, hb0, Complex.ofReal_one, Complex.ofReal_zero, one_mul, add_zero] at heq
        apply hfix ⟨x, hx, ?_⟩
        simpa only [hAB.2.2.2.2.1 hx, hAB.2.2.2.2.1 (hg.2.2.1 hx)]
          using congrArg B heq
      refine Or.inl ⟨_, _, -b, pair_comp hAB upper_to_right, neg_ne_zero.mpr hb, ?_⟩
      intro z hz
      change -Complex.I * A (f z) = -Complex.I * A z + ((-b : ℝ) : ℂ)*Complex.I
      rw [hA z hz, hl1]
      push_cast
      ring
    · let t := b/(l-1)
      have ht : b+t = l*t := by
        dsimp [t]
        field_simp
        ring
      let R := fun z => A z + (t : ℂ)
      have hR : BiholomorphicPair U ℍ R (B ∘ fun z => z - (t : ℂ)) :=
        pair_comp hAB (translate_upper t)
      have hR_eq (z : ℂ) (hz : z ∈ U) : R (f z) = (l : ℂ)*R z := by
        have htc : (b : ℂ)+(t : ℂ) = (l : ℂ)*(t : ℂ) := by exact_mod_cast ht
        dsimp [R]
        rw [hA z hz]
        linear_combination htc
      refine Or.inr ⟨_, _, -Real.log l, pair_comp hR upper_to_strip, ?_, ?_⟩
      · exact neg_ne_zero.mpr (fun h => hl1 ((Real.log_eq_zero.mp h).resolve_left hl.ne' |>.resolve_right
          (by linarith)))
      · intro z hz
        change -Complex.I * Complex.log (R (f z)) =
          -Complex.I * Complex.log (R z) + ((-Real.log l : ℝ) : ℂ)*Complex.I
        rw [hR_eq z hz, Complex.log_ofReal_mul hl (upper_ne_zero (hR.2.2.1 hz))]
        push_cast
        ring

private lemma translated_orbit_no_cluster {U V : Set ℂ} {f p q : ℂ → ℂ} {b : ℝ}
    (hp : BiholomorphicPair U V p q) (hm : MapsTo f U U) (hb : b ≠ 0)
    (h : EqOn (p ∘ f) (fun z => p z + (b : ℂ)*Complex.I) U)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) :
    ¬ MapClusterPt y atTop (fun n : ℕ => f^[n] x) := by
  intro hc
  have hf : ∀ n : ℕ, (p (f^[n] x)).im = (p x).im + (n : ℝ)*b := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have he := h (hm.iterate n hx)
      dsimp only [Function.comp_apply] at he
      rw [Function.iterate_succ_apply', he]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, ih, Nat.cast_succ]
      ring
  have hcc := hc.continuousAt_comp
    (Complex.continuous_im.continuousAt.comp (hp.1.2 y hy).continuousAt)
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  by_cases hpos : 0 < b
  · have ht := tendsto_atTop_add_const_left atTop (p x).im (hn.atTop_mul_const hpos)
    have hev := ht.eventually (eventually_ge_atTop ((p y).im + 1))
    have hfv := hcc.frequently (gt_mem_nhds (show (p y).im < (p y).im + 1 by linarith))
    exact hfv (hev.mono fun n hn => by
      change ¬ (p (f^[n] x)).im < (p y).im + 1
      rw [hf n]
      exact not_lt_of_ge hn)
  · have ht := tendsto_atBot_add_const_left atTop (p x).im
      (hn.atTop_mul_const_of_neg (lt_of_le_of_ne (le_of_not_gt hpos) hb))
    have hev := ht.eventually (eventually_le_atBot ((p y).im - 1))
    have hfv := hcc.frequently (lt_mem_nhds (show (p y).im - 1 < (p y).im by linarith))
    exact hfv (hev.mono fun n hn => by
      change ¬ (p y).im - 1 < (p (f^[n] x)).im
      rw [hf n]
      exact not_lt_of_ge hn)

theorem automorphism_orbit_no_interior_accumulation :
    Specs.YeChenExp.DiskAut.automorphism_orbit_no_interior_accumulation_type := by
  intro U f hU hsc hproper hf hfix x hx y hy
  have hnonid : ¬ EqOn f id U := fun h => hfix ⟨x, hx, h hx⟩
  rcases automorphism_normal_forms hU hsc hproper hf hnonid with H | ⟨_, H | H⟩
  · exact (hfix H.1).elim
  · obtain ⟨p, q, b, hp, hb, h⟩ := H
    exact translated_orbit_no_cluster hp hf.choose_spec.2.2.1 hb h hx hy
  · obtain ⟨p, q, b, hp, hb, h⟩ := H
    exact translated_orbit_no_cluster hp hf.choose_spec.2.2.1 hb h hx hy

end YeChenExp
