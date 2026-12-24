import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRoot
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiManyLifts
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiFactoring
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Batteries.Tactic.OpenPrivate

open Set Filter Function
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)
open YeChenII.GermSpec (Model Holomorphic)

noncomputable section

namespace YeChenII
namespace HistoryMerger

open private holomorphic_restrict identity_of_germ chart_open chart_continuous
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private inverse_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private iterate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private physicalChart_holomorphic puncture_regular
  deckPower_holomorphic deckPower_maps physicalChart_injective from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiManyLifts
open private lag_geometry moving_point_limit from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiFactoring
open private julia_mapsTo_iterate from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceCompact

local notation "orbit" => RatdefsSpec.ratIterate
local notation "free" => LimitSpec.freeFilter

/-- A common regular final germ cancels the remaining iterate at a merger. -/
private theorem cancel_suffix {d : ℕ} (f : RatdefsSpec.Rat d) (k : ℕ)
    {V W : Set ℂ} {x : ℂ} {P Q : ℂ → DiskSpec.S}
    (hP : Holomorphic (M := .plane) (N := .sphere) V P)
    (hQ : Holomorphic (M := .plane) (N := .sphere) V Q)
    (hV : IsPreconnected V) (hW : IsOpen W) (hx : x ∈ W) (hWV : W ⊆ V)
    (hpq : P x = Q x)
    (he : EqOn (orbit f k ∘ P) (orbit f k ∘ Q) V)
    (hinj : InjOn (orbit f k ∘ P) W) :
    EqOn P Q V := by
  have hPW := holomorphic_restrict hP hW hWV
  have hPi : InjOn P W := fun y hy z hz eq => hinj hy hz (congrArg (orbit f k) eq)
  have hOp := ((Germs.holomorphic_iff _ _).mp (inverse_holomorphic hPW hPi)).1
  have hQc := ((Germs.holomorphic_iff _ _).mp hQ).2 x (hWV hx) |>.1
  apply identity_of_germ hP hQ hV Subset.rfl (hWV hx)
  filter_upwards [hW.mem_nhds hx, hQc (hOp.mem_nhds (hpq ▸ mem_image_of_mem P hx))]
    with z hz hqz
  obtain ⟨w, hw, hew⟩ := hqz
  have hzw : z = w := hinj hz hw ((he (hWV hz)).trans (congrArg (orbit f k) hew.symm))
  exact hzw ▸ hew

/-- Divided differences of a strictly differentiable function, extended on the diagonal. -/
private theorem divided_difference_limit {ι : Type*} {l : Filter ι}
    {φ : ℂ → ℂ} {x derivative : ℂ} (hφ : HasStrictDerivAt φ derivative x)
    {X Y : ι → ℂ} (hX : Tendsto X l (𝓝 x)) (hY : Tendsto Y l (𝓝 x)) :
    ∃ q : ι → ℂ, Tendsto q l (𝓝 derivative) ∧
      ∀ n, φ (X n) - φ (Y n) = q n * (X n - Y n) := by
  let err (n : ι) := φ (X n) - φ (Y n) - (X n - Y n) * derivative
  have hs : Asymptotics.IsLittleO l err (fun n => X n - Y n) := by
    have h := hasDerivAtFilter_iff_isLittleO.mp hφ
    simpa only [Function.comp_def, smul_eq_mul, err] using
      h.comp_tendsto (hX.prodMk_nhds hY)
  refine ⟨fun n => derivative + err n / (X n - Y n), ?_, ?_⟩
  · simpa using tendsto_const_nhds.add hs.tendsto_div_nhds_zero
  · intro n
    by_cases h : X n = Y n
    · simp [h]
    · have hn : X n - Y n ≠ 0 := sub_ne_zero.mpr h
      rw [add_mul, div_mul_cancel₀ _ hn]
      dsimp [err]
      ring

/-- Moving compact sets can be tested in the convergence of the prefix. -/
private theorem bounded_composition {ι : Type*} {l : Filter ι}
    {K V B : Set ℂ} {D : ι → Set ℂ} {p G : ι → ℂ → ℂ} {T g : ℂ → ℂ}
    (hK : IsCompact K) (hKV : K ⊆ V) (hB : IsOpen B)
    (hT : ContinuousOn T K) (hTB : MapsTo T K B) (hg : ContinuousOn g B)
    (hp : LimitSpec.TendstoLocallyUniformlyOn l dist (fun _ => V) p V T)
    (hG : LimitSpec.TendstoLocallyUniformlyOn l dist D G B g) :
    ∃ R : ℝ, ∀ᶠ n in l, ∀ z ∈ K, p n z ∈ D n ∧ ‖G n (p n z)‖ ≤ R := by
  have hTK := hK.image_of_continuousOn hT
  obtain ⟨δ, hδ, hδB⟩ := hTK.exists_cthickening_subset_open hB hTB.image_subset
  let L := Metric.cthickening δ (T '' K)
  have hL : IsCompact L := hTK.cthickening
  obtain ⟨R, hR⟩ := (hL.image_of_continuousOn (hg.mono hδB)).isBounded.exists_norm_le
  refine ⟨R + 1, ?_⟩
  filter_upwards [hp.2 K hK hKV δ hδ, hG.1 L hL hδB, hG.2 L hL hδB 1 zero_lt_one]
    with n hpn hDn hGn z hz
  have hzL : p n z ∈ L := Metric.thickening_subset_cthickening _ _
    (Metric.mem_thickening_iff.mpr ⟨T z, mem_image_of_mem _ hz, hpn z hz⟩)
  refine ⟨hDn hzL, ?_⟩
  have hdist := dist_triangle (G n (p n z)) (g (p n z)) 0
  rw [dist_zero_right, dist_zero_right] at hdist
  linarith [hR _ (mem_image_of_mem g hzL), hGn _ hzL]

private theorem tendsto_fraction {ι : Type*} {l : Filter ι} {k w : ι → ℂ} {z : ℂ}
    (hk : Tendsto k l (𝓝 0)) (hw : Tendsto w l (𝓝 z)) :
    Tendsto (fun n => w n / (1 + k n * w n)) l (𝓝 z) := by
  simpa [Pi.div_def] using hw.div (tendsto_const_nhds.add (hk.mul hw)) (by simp : (1 : ℂ) + 0 * z ≠ 0)

private theorem nontrivial_root {e : ℕ} (he : 0 < e) {s t : ℂ}
    (hst : s ≠ t) (hpow : t ^ e = s ^ e) :
    ∃ ξ ∈ {ξ : ℂ | ξ ^ e = 1 ∧ ξ ≠ 1}, t = ξ * s := by
  have hs : s ≠ 0 := by
    intro hs
    have ht : t = 0 := eq_zero_of_pow_eq_zero (by simpa [hs, zero_pow he.ne'] using hpow)
    exact hst (hs.trans ht.symm)
  refine ⟨t / s, ⟨?_, ?_⟩, (div_mul_cancel₀ _ hs).symm⟩
  · rw [div_pow, hpow, div_self (pow_ne_zero _ hs)]
  · intro h
    exact hst ((div_eq_iff hs).mp h |>.trans (one_mul s) |>.symm)

private theorem finite_roots {e : ℕ} (he : 0 < e) :
    {ξ : ℂ | ξ ^ e = 1 ∧ ξ ≠ 1}.Finite := by
  let P : Polynomial ℂ := Polynomial.X ^ e - 1
  have hP : P ≠ 0 := by
    intro h
    have hc := congrArg (fun q : Polynomial ℂ => q.coeff e) h
    simp [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
      he.ne'] at hc
  apply (Polynomial.finite_setOfPred_isRoot hP).subset
  intro ξ hξ
  change ξ ^ e = 1 ∧ ξ ≠ 1 at hξ
  simp [Polynomial.IsRoot, P, hξ.1]

open HiRescaledSpec

private theorem merged_germs {d : ℕ} {f : RatdefsSpec.Rat d}
    {u : LimitSpec.FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}
    {n j : ℕ} {x : ℂ} {V W : Set ℂ} {pa pb : ℂ → ℂ}
    (hh : IsPositiveRescaledHistory h) (hr : 0 < h.r n)
    (hj : 0 < j) (hjn : j ≤ (h.levels.history n).length)
    (hV : IsPreconnected V) (hW : IsOpen W) (hx : x ∈ W) (hWV : W ⊆ V)
    (hF : InjOn h.F W)
    (ha : DiskSpec.UnivalentOn V pa) (hb : DiskSpec.UnivalentOn V pb)
    (hda : MapsTo pa V (h.prefixDomain 0 n)) (hdb : MapsTo pb V (h.prefixDomain 0 n))
    (hea : EqOn (h.prefix 0 n ∘ pa) h.F V) (heb : EqOn (h.prefix 0 n ∘ pb) h.F V)
    (he : orbit f ((h.levels.history n).length - j + 1) (h.sourceChart n (pa x)) =
      orbit f ((h.levels.history n).length - j + 1) (h.sourceChart n (pb x))) :
    EqOn (f.val ∘ h.physicalPrefix j n ∘ pa) (f.val ∘ h.physicalPrefix j n ∘ pb) V := by
  let N := (h.levels.history n).length
  let P (p : ℂ → ℂ) := orbit f (N - j + 1) ∘ h.sourceChart n ∘ p
  have hP (p : ℂ → ℂ) (hp : DiskSpec.UnivalentOn V p) :
      Holomorphic (M := .plane) (N := .sphere) V (P p) :=
    Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      (Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
        hp.1 (physicalChart_holomorphic _ _ _ _) (mapsTo_univ _ _))
      (iterate_holomorphic f (N - j + 1)) (mapsTo_univ _ _)
  have hprefix (p : ℂ → ℂ) :
      (f.val ∘ h.physicalPrefix j n ∘ p) = P p := by
    funext z
    change f.val (orbit f (N - j) (h.sourceChart n (p z))) = _
    exact (Function.iterate_succ_apply' _ _ _).symm
  have hrest (p : ℂ → ℂ) (hd : MapsTo p V (h.prefixDomain 0 n))
      (hep : EqOn (h.prefix 0 n ∘ p) h.F V) :
      EqOn (orbit f (j - 1) ∘ P p) (h.terminalChart n ∘ h.F) V := by
    intro z hz
    have hs : j - 1 + (N - j + 1) = N := by omega
    have hiter : orbit f (j - 1) (orbit f (N - j + 1) (h.sourceChart n (p z))) =
        h.physicalPrefix 0 n (p z) := by
      change _ = orbit f (N - 0) _
      rw [Nat.sub_zero]
      calc
        _ = orbit f (j - 1 + (N - j + 1)) (h.sourceChart n (p z)) :=
          (Function.iterate_add_apply f.val _ _ _).symm
        _ = _ := congrArg (fun k => orbit f k (h.sourceChart n (p z))) hs
    change _ = h.terminalChart n (h.F z)
    rw [← hep hz]
    exact hiter.trans (Function.invFunOn_eq (by
      rcases hd hz with ⟨w, hw⟩
      exact ⟨w, mem_univ _, hw⟩)).symm
  have ht : Injective (h.terminalChart n) := by
    rw [show h.terminalChart n = h.referenceChart n by
      simp [HiRescaledSpec.RescaledHistory.terminalChart, hh.2.1]]
    exact physicalChart_injective _ _ _ hr.ne'
  have hEa := hrest pa hda hea
  have hEb := hrest pb hdb heb
  rw [hprefix pa, hprefix pb]
  apply cancel_suffix f (j - 1) (hP pa ha) (hP pb hb) hV hW hx hWV he
    (fun z hz => (hEa hz).trans (hEb hz).symm)
  intro z hz w hw heq
  exact hF hz hw (ht ((hEa (hWV hz)).symm.trans (heq.trans (hEa (hWV hw)))))

private theorem merger_scale_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {o derivative ξ : ℂ} {φ : ℂ → ℂ} {a d k : ι → ℂ} {W : Set ℂ} {z₀ : ℂ}
    {X Y : ι → ℂ → ℂ} {X₀ Y₀ : ℂ → ℂ}
    (hz₀ : z₀ ∈ W) (hφ : HasStrictDerivAt φ derivative o) (hφo : φ o = 0)
    (hderivative : derivative ≠ 0) (hξ : ξ ≠ 1)
    (ha : Tendsto a l (𝓝 o)) (hd : Tendsto d l (𝓝 0)) (hk : Tendsto k l (𝓝 0))
    (hdn : ∀ᶠ n in l, d n ≠ 0)
    (hX : ∀ z ∈ W, Tendsto (fun n => X n z) l (𝓝 (X₀ z)))
    (hY : ∀ z ∈ W, Tendsto (fun n => Y n z) l (𝓝 (Y₀ z)))
    (he : ∀ᶠ n in l, ∀ z ∈ W,
      φ (a n + d n * (Y n z / (1 + k n * Y n z))) =
        ξ * φ (a n + d n * (X n z / (1 + k n * X n z)))) :
    ∃ ζ : ℂ, Tendsto (fun n => (o - a n) / d n) l (𝓝 ζ) ∧
      ∀ z ∈ W, Y₀ z = ζ + ξ * (X₀ z - ζ) := by
  have hstep (v : ι → ℂ) {w : ℂ} (hv : Tendsto v l (𝓝 w)) :
      Tendsto (fun n => (φ (a n + d n * (v n / (1 + k n * v n))) - φ (a n)) / d n)
        l (𝓝 (derivative * w)) := by
    have hv' := tendsto_fraction hk hv
    have hA : Tendsto (fun n => a n + d n * (v n / (1 + k n * v n))) l (𝓝 o) := by
      simpa using ha.add (hd.mul hv')
    obtain ⟨q, hq, heq⟩ := divided_difference_limit hφ hA ha
    refine (hq.mul hv').congr' ?_
    filter_upwards [hdn] with n hn
    rw [heq n]
    field_simp [hn]
    ring
  let s := (derivative * Y₀ z₀ - ξ * (derivative * X₀ z₀)) / (ξ - 1)
  have hξ' : ξ - 1 ≠ 0 := sub_ne_zero.mpr hξ
  have hs : Tendsto (fun n => φ (a n) / d n) l (𝓝 s) := by
    refine (((hstep _ (hY z₀ hz₀)).sub
      (tendsto_const_nhds.mul (hstep _ (hX z₀ hz₀)))).div_const (ξ - 1)).congr' ?_
    filter_upwards [he, hdn] with n hEn hn
    generalize hXv : φ (a n + d n * (X n z₀ / (1 + k n * X n z₀))) = v
    rw [hEn z₀ hz₀, hXv]
    field_simp [hn, hξ']
    ring
  obtain ⟨q, hq, heq⟩ := divided_difference_limit hφ ha
    (tendsto_const_nhds (x := o) (f := l))
  let ζ := -s / derivative
  have hζ : Tendsto (fun n => (o - a n) / d n) l (𝓝 ζ) := by
    refine (hs.neg.div hq hderivative).congr' ?_
    filter_upwards [hdn, hq.eventually_ne hderivative] with n hn hqn
    have h := heq n
    rw [hφo, sub_zero] at h
    change -(φ (a n) / d n) / q n = _
    rw [h]
    field_simp [hn, hqn]
    ring
  refine ⟨ζ, hζ, fun z hz => ?_⟩
  have hlim (Z : ι → ℂ) {w : ℂ} (hZ : Tendsto Z l (𝓝 w)) :
      Tendsto (fun n => φ (a n + d n * (Z n / (1 + k n * Z n))) / d n)
        l (𝓝 (derivative * w + s)) := by
    refine ((hstep Z hZ).add hs).congr' (Eventually.of_forall fun n => ?_)
    rw [← add_div]
    congr 1
    ring
  have heq' : derivative * Y₀ z + s = ξ * (derivative * X₀ z + s) := by
    apply tendsto_nhds_unique (hlim _ (hY z hz))
    refine (tendsto_const_nhds.mul (hlim _ (hX z hz))).congr' ?_
    filter_upwards [he] with n hn
    rw [hn z hz, mul_div_assoc]
  apply (mul_right_inj' hderivative).mp
  dsimp [ζ]
  field_simp [hderivative]
  linear_combination heq'

open D12Complex.Mobius

private theorem physical_coordinate_formula (c : SphereCoordinate) (phase : DiskSpec.UnitPhase)
    (x : DiskSpec.S) (r : ℝ) (w : ℂ)
    (hn : 1 + (-star (sphereCoordinate c x) * ((phase : ℂ) * (r : ℂ))) * w ≠ 0) :
    let a := sphereCoordinate c x
    let b := (phase : ℂ) * (r : ℂ)
    DiskSpec.A c phase x r w =
      (sphereCoordinate c).symm (a + ((1 + a * star a) * b) * (w / (1 + (-star a * b) * w))) := by
  intro a b
  have hf : D12Complex.Chordal.chartRotation (-a) (DiskSpec.sphereFinite (b * w)) =
      DiskSpec.sphereFinite (a + ((1 + a * star a) * b) * (w / (1 + (-star a * b) * w))) := by
    unfold D12Complex.Chordal.chartRotation
    rw [mobiusMap_finite]
    · congr 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
        star_neg, neg_neg, one_mul]
      have hd : -star a * (b * w) + 1 = 1 + (-star a * b) * w := by ring
      rw [hd]
      change 1 + (-star a * b) * w ≠ 0 at hn
      generalize hden : 1 + (-star a * b) * w = den at hn ⊢
      field_simp [hn]
      rw [← hden]
      ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
        star_neg]
      convert hn using 1
      ring
  have hp : DiskSpec.phaseRotation phase (DiskSpec.sphereFinite ((r : ℂ) * w)) =
      DiskSpec.sphereFinite (b * w) := by
    change DiskSpec.sphereFinite ((phase : ℂ) * ((r : ℂ) * w)) = _
    rw [mul_assoc]
  cases c
  · simp only [DiskSpec.A, DiskSpec.rotationAt, Function.comp_apply, hp]
    exact hf
  · simp only [DiskSpec.A, DiskSpec.rotationAt, Function.comp_apply, hp]
    rw [show D12Complex.infinityCoordinate x = a from rfl, hf,
      D12Complex.SphericalDerivative.reciprocal_finite]
    rfl

private theorem inverse_fraction_limit {ι : Type*} {l : Filter ι}
    {P : ι → ℂ → DiskSpec.S} {c : SphereCoordinate} {x : DiskSpec.S}
    {a d k : ι → ℂ} {ζ : ℂ}
    (hx : x ∈ (sphereCoordinate c).source)
    (hk : Tendsto k l (𝓝 0))
    (hζ : Tendsto (fun n => (sphereCoordinate c x - a n) / d n) l (𝓝 ζ))
    (he : ∀ᶠ n in l, Injective (P n) ∧ d n ≠ 0 ∧
      ∀ w : ℂ, 1 + k n * w ≠ 0 →
        P n w = (sphereCoordinate c).symm (a n + d n * (w / (1 + k n * w)))) :
    (∀ᶠ n in l, x ∈ range (P n)) ∧
      Tendsto (fun n => LimitSpec.chartInverse univ (P n) x) l (𝓝 ζ) := by
  let v (n : ι) := (sphereCoordinate c x - a n) / d n
  let w (n : ι) := v n / (1 - k n * v n)
  have hd : Tendsto (fun n => 1 - k n * v n) l (𝓝 (1 : ℂ)) := by
    simpa using tendsto_const_nhds.sub (hk.mul hζ)
  have hw : Tendsto w l (𝓝 ζ) := by simpa [w, v, Pi.div_def] using hζ.div hd one_ne_zero
  have hw' : ∀ᶠ n in l, P n (w n) = x ∧ Injective (P n) := by
    filter_upwards [he, hd.eventually_ne one_ne_zero] with n hn hd'
    have hden : 1 + k n * w n = (1 - k n * v n)⁻¹ := by
      dsimp [w]
      field_simp [hd']
      ring
    rw [hn.2.2 _ (hden ▸ inv_ne_zero hd')]
    have hcore : w n / (1 + k n * w n) = v n := by
      rw [hden, div_inv_eq_mul]
      exact div_mul_cancel₀ _ hd'
    rw [hcore]
    have hv : a n + d n * v n = sphereCoordinate c x := by
      dsimp [v]
      field_simp [hn.2.1]
      ring
    rw [hv, (sphereCoordinate c).left_inv hx]
    exact ⟨rfl, hn.1⟩
  refine ⟨hw'.mono fun n hn => ⟨w n, hn.1⟩, hw.congr' ?_⟩
  filter_upwards [hw'] with n hn
  change w n = Function.invFunOn (P n) univ x
  rw [← hn.1]
  exact (hn.2.injOn.leftInvOn_invFunOn (mem_univ _)).symm

private theorem fixed_root_on_disk {V : Set ℂ} {x : ℂ} {A B : ℂ → ℂ}
    (hA : DiskSpec.HolomorphicOn V A) (hB : DiskSpec.HolomorphicOn V B)
    (hV : IsPreconnected V) (hx : x ∈ V) {e : ℕ} (he : 0 < e)
    (hp : ∀ z ∈ V, B z ^ e = A z ^ e) (hne : A x ≠ B x) :
    ∃ ξ ∈ {ξ : ℂ | ξ ^ e = 1 ∧ ξ ≠ 1}, ∀ z ∈ V, B z = ξ * A z := by
  obtain ⟨ξ, hξ, heq⟩ := nontrivial_root he hne (hp x hx)
  have hax : A x ≠ 0 := by
    intro h
    exact hne (by simp [heq, h])
  let R : Set ℂ := {ξ : ℂ | ξ ^ e = 1}
  have hR : R.Finite := by
    apply ((finite_roots he).insert 1).subset
    intro w hw
    by_cases h : w = 1
    · exact Or.inl h
    · exact Or.inr ⟨hw, h⟩
  have hc : ContinuousAt (fun z => B z / A z) x :=
    (hB.2 x hx).continuousAt.div (hA.2 x hx).continuousAt hax
  have hval : B x / A x = ξ := by rw [heq, mul_div_cancel_right₀ _ hax]
  have hloc : B =ᶠ[𝓝 x] (fun z => ξ * A z) := by
    have hopen := ((hR.sdiff : (R \ {ξ}).Finite).isClosed).isOpen_compl
    have hmem : B x / A x ∈ (R \ {ξ})ᶜ := by simp [hval]
    filter_upwards [hc (hopen.mem_nhds hmem), hA.1.mem_nhds hx,
      (hA.2 x hx).continuousAt.eventually_ne hax] with z hz hzV hAz
    have hzR : B z / A z ∈ R := by
      change (B z / A z) ^ e = 1
      rw [div_pow, hp z hzV, div_self (pow_ne_zero _ hAz)]
    have hzξ : B z / A z = ξ := by
      by_contra hnz
      exact hz ⟨hzR, hnz⟩
    exact (div_eq_iff hAz).mp hzξ
  refine ⟨ξ, hξ, identity_of_germ (M := .plane) (N := .plane) hB ?_ hV Subset.rfl hx hloc⟩
  exact ⟨hA.1, fun z hz => (hA.2 z hz).const_mul ξ⟩

open HiRootSpec HiManyLiftsSpec HiFactoringSpec

set_option maxHeartbeats 1200000 in
private theorem historyMergerRoot_aux : historyMergerRoot_type := by
  classical
  intro d f u h α Φ Ψ M MInv a₀ z₀ V p a b i c phase x g
    hh _ _ hM hΦ he hL _ hx hxt hm hg
  have : NeBot (free u) := Ultrafilter.neBot u.val
  let C := h.positiveComponent α
  have hCB : C ⊆ h.kernel := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hmaps : MapsTo h.F C (DiskSpec.disk 0 α) :=
    fun z hz => (connectedComponentIn_subset _ _ hz).2
  have hF := hh.1.2.2.2.2.2.2.1.1
  have hFC := holomorphic_restrict (M := .plane) (N := .plane) hF hΦ.1.1 hCB
  obtain ⟨⟨r, hr, rfl⟩, hVC, hLift, hLp⟩ := hL
  let V := DiskSpec.disk z₀ r
  have hzV : z₀ ∈ V := Metric.mem_ball_self hr
  have hzC : z₀ ∈ C := hVC hzV
  have hreg := puncture_regular hM hΦ hFC hmaps he hzC
  obtain ⟨W₀, _, FInv, hzW₀, _, _, hFW₀, _, _, _, hFInv, _⟩ :=
    Germs.local_inverse hFC hzC hreg
  have hW₀ := ((Germs.holomorphic_iff _ _).mp hFW₀).1
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp
    ((hW₀.inter Metric.isOpen_ball).mem_nhds (show z₀ ∈ W₀ ∩ V from ⟨hzW₀, hzV⟩))
  let W := Metric.ball z₀ (R / 2)
  let K := Metric.closedBall z₀ (R / 2)
  have hWK : W ⊆ K := Metric.ball_subset_closedBall
  have hKV : K ⊆ V := (Metric.closedBall_subset_ball (half_lt_self hR)).trans
    (hRsub.trans inter_subset_right)
  have hWV := hWK.trans hKV
  have hzW : z₀ ∈ W := Metric.mem_ball_self (half_pos hR)
  have hFi : InjOn h.F W := hFInv.injOn.mono
    (hWK.trans ((Metric.closedBall_subset_ball (half_lt_self hR)).trans
      (hRsub.trans inter_subset_left)))
  obtain ⟨lo, hi, ht⟩ := hh.1.2.2.2.2.2.1
  have hmerge : ∀ᶠ n in free u,
      EqOn (f.val ∘ h.physicalPrefix (i.val n) n ∘ p a n)
        (f.val ∘ h.physicalPrefix (i.val n) n ∘ p b n) V := by
    filter_upwards [hm, i.property, ht, hLift] with n hn hin htn hLn
    have ha := hLn.2 a
    have hb := hLn.2 b
    exact merged_germs hh htn.2.2.2.1 hn.1 hin (convex_ball _ _).isPreconnected
      Metric.isOpen_ball hzW hWV hFi ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2 hn.2.2
  have hxc := hxt.eventually ((chart_open (M := .sphere) c).mem_nhds hx)
  obtain ⟨hρpos, hρ, _, _⟩ := lag_geometry i (hm.mono fun _ hn => hn.1) c phase hxc
  let P := lagChart i c phase
  let D (n : ℕ) := h.sourceChart n ⁻¹' (h.levels.history n).level (h.levels.history n).length ∩
    (h.physicalPrefix (i.val n) n) ⁻¹' range (P n)
  let G (n : ℕ) := LimitSpec.chartInverse univ (P n) ∘ h.physicalPrefix (i.val n) n
  have hG : LimitSpec.TendstoLocallyUniformlyOn (free u) dist D G h.kernel g := hg.2
  let T (m : Fin (d ^ criticalCount f + 1)) := deckPower Φ Ψ (m.val : ℤ)
  have hTmap (m) : MapsTo (T m) C C := deckPower_maps hΦ (m.val : ℤ)
  have hTh (m) : DiskSpec.HolomorphicOn C (T m) := deckPower_holomorphic hΦ (m.val : ℤ)
  have hTc (m) : ContinuousOn (T m) C :=
    fun z hz => ((hTh m).2 z hz).continuousAt.continuousWithinAt
  have hgcont : ContinuousOn g h.kernel :=
    fun z hz => (hg.1.2 z hz).continuousAt.continuousWithinAt
  let X (n : ℕ) (z : ℂ) := G n (p a n z)
  let Y (n : ℕ) (z : ℂ) := G n (p b n z)
  have hmove (m) {z : ℂ} (hz : z ∈ V) :
      Tendsto (fun n => G n (p m n z)) (free u) (𝓝 (g (T m z))) := by
    have hp : Tendsto (fun n => p m n z) (free u) (𝓝 (T m z)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      exact ((hLp m).2 {z} isCompact_singleton (singleton_subset_iff.mpr hz) ε hε).mono
        fun _ hn => hn z (mem_singleton z)
    exact (moving_point_limit hG hg.1.1 hgcont (hCB (hTmap m (hVC hz))) hp).2
  have hbound (m) : ∃ L : ℝ, ∀ᶠ n in free u, ∀ z ∈ K,
      p m n z ∈ D n ∧ ‖G n (p m n z)‖ ≤ L :=
    bounded_composition (isCompact_closedBall _ _) hKV hg.1.1
      ((hTc m).mono (hKV.trans hVC)) ((hTmap m).mono_left (hKV.trans hVC) |>.mono_right hCB)
      hgcont (hLp m) hG
  obtain ⟨La, hLa⟩ := hbound a
  obtain ⟨Lb, hLb⟩ := hbound b
  let A (n : ℕ) := sphereCoordinate c (lagCenter i n)
  let o := sphereCoordinate c x
  let β (n : ℕ) := (phase : ℂ) * (lagRadius i n : ℂ)
  let s (n : ℕ) := (1 + A n * star (A n)) * β n
  let k (n : ℕ) := -star (A n) * β n
  have hA : Tendsto A (free u) (𝓝 o) :=
    (chart_continuous (M := .sphere) c hx).tendsto.comp hxt
  have hβ : Tendsto β (free u) (𝓝 0) := by
    simpa [β] using tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hρ)
  have hAs : Tendsto (fun n => star (A n)) (free u) (𝓝 (star o)) :=
    continuous_star.continuousAt.tendsto.comp hA
  have hs : Tendsto s (free u) (𝓝 0) := by
    simpa [s] using (tendsto_const_nhds.add (hA.mul hAs)).mul hβ
  have hk : Tendsto k (free u) (𝓝 0) := by
    simpa [k] using hAs.neg.mul hβ
  have hphys : ∀ᶠ n in free u, Injective (P n) ∧ s n ≠ 0 ∧
      ∀ w : ℂ, 1 + k n * w ≠ 0 →
        P n w = (sphereCoordinate c).symm (A n + s n * (w / (1 + k n * w))) := by
    filter_upwards [hρpos] with n hn
    refine ⟨physicalChart_injective _ _ _ hn.ne', ?_, fun w hw =>
      physical_coordinate_formula c phase _ _ w hw⟩
    refine mul_ne_zero ?_ (mul_ne_zero ?_ (by exact_mod_cast hn.ne'))
    · change 1 + A n * (starRingEnd ℂ) (A n) ≠ 0
      rw [Complex.mul_conj']
      exact_mod_cast (show (1 : ℝ) + ‖A n‖ ^ 2 ≠ 0 by positivity)
    · intro hp
      simpa [hp] using phase.property
  let tgt := DegreeDefsSpec.degreeCoordinate (f.val x)
  have hcn : GermSpec.ComponentwiseNonconstant univ f.val := by
    intro z _ hconst
    apply rat_nonconstant f
    refine ⟨f.val z, funext fun w => hconst ?_⟩
    rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  obtain ⟨rφ, U, φ, ψ, hrφ, hdeg, hoU, hUsub, hφψ, hφo, hpower, _, _, _⟩ :=
    Germs.power_normal_form (M := .sphere) (N := .sphere) c tgt
      (rat_holomorphic f) hcn (mem_univ _) hx (Germs.chart_valid .sphere (f.val x))
  change 0 < DegreeDefsSpec.localDegree f.val x at hdeg
  have han : AnalyticAt ℂ φ o :=
    (show DifferentiableOn ℂ φ U from fun z hz => (hφψ.1.2 z hz).differentiableWithinAt)
      |>.analyticOnNhd hφψ.1.1 o hoU
  have hφ' : HasStrictDerivAt φ (deriv φ o) o :=
    (han.contDiffAt (n := 1)).hasStrictDerivAt one_ne_zero
  have hφn : deriv φ o ≠ 0 := by
    intro h0
    have hψ := (hφψ.2.1.2 _ (hφψ.2.2.1 hoU)).hasDerivAt
    have hUo : ∀ᶠ w in 𝓝 o, w ∈ U := hφψ.1.1.mem_nhds hoU
    have hid : (ψ ∘ φ) =ᶠ[𝓝 o] id :=
      hUo.mono fun w hw => hφψ.2.2.2.2.1 hw
    have hder := (hψ.comp o hφ'.hasDerivAt).congr_of_eventuallyEq hid.symm
    rw [h0, mul_zero] at hder
    simpa using hder.deriv
  have hbox : ∀ᶠ n in free u, ∀ z ∈ K,
      ∀ m ∈ ({a, b} : Set (Fin (d ^ criticalCount f + 1))),
        let w := G n (p m n z)
        1 + k n * w ≠ 0 ∧ A n + s n * (w / (1 + k n * w)) ∈ U ∧ p m n z ∈ D n := by
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hφψ.1.1.mem_nhds hoU)
    let L := max (max La Lb) 1
    have hLpos : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
    have hkL : Tendsto (fun n => ‖k n‖ * L) (free u) (𝓝 0) := by
      simpa using hk.norm.mul_const L
    have hsL : Tendsto (fun n => ‖s n‖ * (2 * L)) (free u) (𝓝 0) := by
      simpa using hs.norm.mul_const (2 * L)
    filter_upwards [hLa, hLb, hA.eventually (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (half_pos hε))), hkL.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      hsL.eventually (Iio_mem_nhds (half_pos hε))] with n hna hnb hAn hkn hsn z hz m hm
    have hbnd : p m n z ∈ D n ∧ ‖G n (p m n z)‖ ≤ L := by
      rcases hm with hm | hm
      · have e : m = a := hm
        subst m
        exact ⟨(hna z hz).1, (hna z hz).2.trans ((le_max_left _ _).trans (le_max_left _ _))⟩
      · have e : m = b := hm
        subst m
        exact ⟨(hnb z hz).1, (hnb z hz).2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
    dsimp only
    let w := G n (p m n z)
    have hk' : ‖k n * w‖ < 1 / 2 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hbnd.2 (norm_nonneg _)).trans_lt hkn
    have hden : 1 / 2 < ‖1 + k n * w‖ := by
      have hh := norm_sub_le (1 + k n * w) (k n * w)
      rw [add_sub_cancel_right, norm_one] at hh
      linarith
    have hnz : 1 + k n * w ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hden
      linarith
    refine ⟨hnz, hεU ?_, hbnd.1⟩
    have hw : ‖w / (1 + k n * w)‖ ≤ 2 * L := by
      rw [norm_div, div_le_iff₀ (by positivity : 0 < ‖1 + k n * w‖)]
      exact hbnd.2.trans (by nlinarith)
    change dist (A n + s n * (w / (1 + k n * w))) o < ε
    rw [dist_eq_norm]
    have hA' : ‖A n - o‖ < ε / 2 := by
      rw [← dist_eq_norm]
      exact hAn
    rw [show A n + s n * (w / (1 + k n * w)) - o =
      A n - o + s n * (w / (1 + k n * w)) by ring]
    apply (norm_add_le _ _).trans_lt
    rw [norm_mul]
    linarith [mul_le_mul_of_nonneg_left hw (norm_nonneg (s n))]
  have hroots : ∀ᶠ n in free u, ∃ ξ ∈ {ξ : ℂ | ξ ^ DegreeDefsSpec.localDegree f.val x = 1 ∧ ξ ≠ 1},
      ∀ z ∈ W, φ (A n + s n * (Y n z / (1 + k n * Y n z))) =
        ξ * φ (A n + s n * (X n z / (1 + k n * X n z))) := by
    filter_upwards [hbox, hphys, hLift, hm, hmerge] with n hboxn hPn hLn hmn hmn'
    let J (m : Fin (d ^ criticalCount f + 1)) := h.physicalPrefix (i.val n) n ∘ p m n
    have hJh (m) : Holomorphic (M := .plane) (N := .sphere) V (J m) :=
      Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
        (Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
          (hLn.2 m).1.1 (physicalChart_holomorphic _ _ _ _) (mapsTo_univ _ _))
        (iterate_holomorphic f _) (mapsTo_univ _ _)
    let coord (m : Fin (d ^ criticalCount f + 1)) (z : ℂ) :=
      let w := G n (p m n z)
      A n + s n * (w / (1 + k n * w))
    have htar (w : ℂ) : w ∈ (sphereCoordinate c).target := by cases c <;> trivial
    have hJ (m) (hm : m ∈ ({a, b} : Set _)) {z : ℂ} (hz : z ∈ W) :
        J m z = (sphereCoordinate c).symm (coord m z) ∧ coord m z ∈ U := by
      have hbo := hboxn z (hWK hz) m hm
      have hmem : J m z ∈ range (P n) := hbo.2.2.2
      have heq : P n (G n (p m n z)) = J m z := by
        exact Function.invFunOn_eq (by
          obtain ⟨w, hw⟩ := hmem
          exact ⟨w, mem_univ _, hw⟩)
      exact ⟨heq.symm.trans (hPn.2.2 _ hbo.1), hbo.2.1⟩
    have hhol (m) (hm : m ∈ ({a, b} : Set _)) :
        DiskSpec.HolomorphicOn W (φ ∘ sphereCoordinate c ∘ J m) := by
      refine ⟨Metric.isOpen_ball, fun z hz => ?_⟩
      have hj := hJ m hm hz
      have hJc : J m z ∈ (sphereCoordinate c).source :=
        hj.1 ▸ (sphereCoordinate c).map_target (htar (coord m z))
      have hco : sphereCoordinate c (J m z) = coord m z := by
        rw [hj.1, (sphereCoordinate c).right_inv (htar (coord m z))]
      have hdiff := (((Germs.holomorphic_iff _ _).mp (hJh m)).2 z (hWV hz)).2 () c
        (mem_univ _) hJc
      have hmem : (sphereCoordinate c ∘ J m) z ∈ U := by
        change sphereCoordinate c (J m z) ∈ U
        rw [hco]
        exact hj.2
      exact (hφψ.1.2 _ hmem).comp z hdiff.differentiableAt
    have hma : a ∈ ({a, b} : Set _) := Or.inl rfl
    have hmb : b ∈ ({a, b} : Set _) := Or.inr rfl
    have hpow {z : ℂ} (hz : z ∈ W) :
        (φ (sphereCoordinate c (J b z))) ^ DegreeDefsSpec.localDegree f.val x =
        (φ (sphereCoordinate c (J a z))) ^ DegreeDefsSpec.localDegree f.val x := by
      have hA := hJ a hma hz
      have hB := hJ b hmb hz
      change φ (sphereCoordinate c (J b z)) ^ GermSpec.degree (M := .sphere) (N := .sphere) f.val x =
        φ (sphereCoordinate c (J a z)) ^ GermSpec.degree (M := .sphere) (N := .sphere) f.val x
      rw [hA.1, hB.1, (sphereCoordinate c).right_inv (htar (coord a z)),
        (sphereCoordinate c).right_inv (htar (coord b z)), ← hpower _ hA.2, ← hpower _ hB.2]
      have hh : f.val (J a z) = f.val (J b z) := hmn' (hWV hz)
      dsimp [GermSpec.coordinateMap, GermSpec.chart]
      rw [← hA.1, ← hB.1, hh]
    have hne : (φ ∘ sphereCoordinate c ∘ J a) z₀ ≠ (φ ∘ sphereCoordinate c ∘ J b) z₀ := by
      intro hE
      have hA := hJ a hma hzW
      have hB := hJ b hmb hzW
      simp only [Function.comp_apply, hA.1, hB.1,
        (sphereCoordinate c).right_inv (htar (coord a z₀)),
        (sphereCoordinate c).right_inv (htar (coord b z₀))] at hE
      have hec := hφψ.2.2.2.2.1.injOn hA.2 hB.2 hE
      apply hmn.2.1
      change J a z₀ = J b z₀
      rw [hA.1, hB.1, hec]
    obtain ⟨ξ, hξ, heq⟩ := fixed_root_on_disk (hhol a hma) (hhol b hmb)
      (convex_ball _ _).isPreconnected hzW hdeg (fun z hz => hpow hz) hne
    refine ⟨ξ, hξ, fun z hz => ?_⟩
    have hz' := heq z hz
    simpa only [Function.comp_apply, (hJ a hma hz).1, (hJ b hmb hz).1,
      (sphereCoordinate c).right_inv (htar (coord a z)),
      (sphereCoordinate c).right_inv (htar (coord b z))] using hz'
  obtain ⟨ξ, hξ, hroot⟩ := (Ultrafilter.eventually_exists_mem_iff (f := u.val)
    (finite_roots hdeg)).mp hroots
  obtain ⟨ζ, hζ, heq⟩ := merger_scale_limit hzW hφ' hφo hφn hξ.2 hA hs hk
    (hphys.mono fun _ hn => hn.2.1) (fun _ hz => hmove a (hWV hz))
    (fun _ hz => hmove b (hWV hz)) hroot
  have hinv := inverse_fraction_limit hx hk hζ hphys
  have hxJ : x ∈ DynSpec.juliaSet f := (juliaSet_closed f).mem_of_tendsto hxt
    (Eventually.of_forall fun n => julia_mapsTo_iterate f _ (h.levels.history n).source_mem_julia)
  have hcrit : x ∈ DegreeDefsSpec.criticalSet univ f.val := by
    refine ⟨mem_univ _, ?_⟩
    by_contra! hn
    have h1 : DegreeDefsSpec.localDegree f.val x = 1 := by omega
    exact hξ.2 (by simpa [h1] using hξ.1)
  refine ⟨⟨hcrit, hxJ⟩, hinv.1, ζ, ξ, hinv.2, hξ.1, hξ.2, ?_⟩
  have hcomp (m) : DiskSpec.HolomorphicOn C (g ∘ T m) :=
    Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .plane)
      (hTh m) hg.1 ((hTmap m).mono_right hCB)
  have heqC : EqOn (g ∘ T b) (fun z => ζ + ξ * (g (T a z) - ζ)) C := by
    have hright : DiskSpec.HolomorphicOn C (fun z => ζ + ξ * (g (T a z) - ζ)) :=
      ⟨hΦ.1.1, fun z hz => (((hcomp a).2 z hz).sub_const ζ |>.const_mul ξ).const_add ζ⟩
    have hWz : ∀ᶠ z in 𝓝 z₀, z ∈ W := Metric.isOpen_ball.mem_nhds hzW
    exact identity_of_germ (M := .plane) (N := .plane) (hcomp b) hright
      isPreconnected_connectedComponentIn Subset.rfl hzC (hWz.mono fun z hz => heq z hz)
  intro Z hZ
  obtain ⟨hzero, hdeck, hadd⟩ := punctureDeckTransformations hΦ
  have hZ' := (hdeck (-(a.val : ℤ))).1.2.2.1 hZ
  have hcancel := hadd (a.val : ℤ) (-(a.val : ℤ)) hZ
  rw [add_neg_cancel] at hcancel
  have hsum := hadd (b.val : ℤ) (-(a.val : ℤ)) hZ
  specialize heqC hZ'
  change g ((deckPower Φ Ψ (b.val : ℤ) ∘ deckPower Φ Ψ (-(a.val : ℤ))) Z) =
    ζ + ξ * (g ((deckPower Φ Ψ (a.val : ℤ) ∘ deckPower Φ Ψ (-(a.val : ℤ))) Z) - ζ) at heqC
  rwa [hsum, hcancel, hzero hZ] at heqC

end HistoryMerger

theorem historyMergerRoot : HiRootSpec.historyMergerRoot_type :=
  HistoryMerger.historyMergerRoot_aux
end YeChenII
