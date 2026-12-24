import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRelative
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtExtendShort
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtConstantGenerator
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtGoodZoom
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtStrip
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Metric Function MeasureTheory
open scoped Topology

namespace YeChenII

open DiskSpec (S disk UnitPhase)
open RatdefsSpec (Rat)
local notation "ratIterate" => RatdefsSpec.ratIterate
open CoefficientSpec FieldsSpec LimitSpec GermSpec DegreeDefsSpec LagSpec RtLagChangeSpec
open RtOppDataSpec RtExtendShortSpec RtRelativeSpec
open private rect_antitone rect_move rect_open opposite_chart_univalent rat_prefix_holomorphic
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtEarliest
open private return_displacement_data from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtExtendShort

namespace RelativeReturnProof

private theorem mem_strip {lo hi : ℝ} {z : ℂ} :
    z ∈ RtStripSpec.strip lo hi ↔ lo < z.im ∧ z.im < hi := by
  simp [RtStripSpec.strip, RtEndChartSpec.strip, RtEndChartSpec.height]

private theorem period_segment {a : ℝ} (ha : 0 < a) {F : ℂ → ℂ}
    {lo hi M : ℝ} {u : ℂ}
    (hu : u ∈ RtStripSpec.strip lo hi)
    (hperiod : RtStripSpec.PeriodicOn a (RtStripSpec.strip lo hi) F)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖F (u + ((t * a : ℝ) : ℂ))‖ ≤ M) :
    ∀ z : ℂ, z.im = u.im → ‖F z‖ ≤ M := by
  intro z hz
  let j : ℤ := ⌊(z.re - u.re) / a⌋
  let w := z - (j : ℂ) * (a : ℂ)
  have hwim : w.im = u.im := by simp [w, Complex.mul_im, hz]
  have hw : w ∈ RtStripSpec.strip lo hi := by
    rw [mem_strip, hwim]
    exact mem_strip.mp hu
  have hfloor := Int.floor_le ((z.re - u.re) / a)
  have hceil := Int.lt_floor_add_one ((z.re - u.re) / a)
  change (j : ℝ) ≤ (z.re - u.re) / a at hfloor
  change (z.re - u.re) / a < (j : ℝ) + 1 at hceil
  have hwr : w.re = z.re - (j : ℝ) * a := by simp [w, Complex.mul_re]
  let t := (w.re - u.re) / a
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg ?_ ha.le, (div_le_iff₀ ha).2 ?_⟩
    · rw [hwr]; linarith [(le_div_iff₀ ha).1 hfloor]
    · rw [hwr]; linarith [(div_lt_iff₀ ha).1 hceil]
  have hwt : w = u + ((t * a : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [t, div_mul_cancel₀ _ ha.ne']
    · simpa using hwim
  have per (k : ℤ) : F (w + (k : ℂ) * (a : ℂ)) = F w := by
    have hs (k : ℤ) : w + (k : ℂ) * (a : ℂ) ∈ RtStripSpec.strip lo hi := by
      simpa [mem_strip, Complex.mul_im] using mem_strip.mp hw
    have hstep (k : ℤ) : F (w + ((k + 1 : ℤ) : ℂ) * (a : ℂ)) =
        F (w + (k : ℂ) * (a : ℂ)) := by
      have he : w + ((k + 1 : ℤ) : ℂ) * (a : ℂ) =
          (w + (k : ℂ) * (a : ℂ)) + (a : ℂ) := by push_cast; ring
      exact he ▸ hperiod _ (hs k) (he ▸ hs (k + 1))
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => exact (hstep k).trans ih
    | pred k ih =>
      have h := hstep (-(k : ℤ) - 1)
      rw [sub_add_cancel] at h
      exact h.symm.trans ih
  rw [← show w + (j : ℂ) * (a : ℂ) = z by dsimp [w]; abel, per, hwt]
  exact hbound t ht

private theorem strip_estimate {A : OppositeChoice} {D : ℂ → ℂ} {m u v : ℂ}
    (ha : 0 < A.a) (hr₁ : Real.sqrt A.a ≤ 1)
    (hhol : DifferentiableOn ℂ D (oppositeRectangle A (4 * Real.sqrt A.a)))
    (hper : RtStripSpec.PeriodicOn A.a (oppositeRectangle A (4 * Real.sqrt A.a)) D)
    (hmean : ∀ z ∈ oppositeRectangle A (4 * Real.sqrt A.a),
      z + (A.a : ℂ) ∈ oppositeRectangle A (4 * Real.sqrt A.a) →
      m = RtStripSpec.mean A.a D z)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1,
      u + ((t * A.a : ℝ) : ℂ) ∈ oppositeRectangle A (4 * Real.sqrt A.a) ∧
        ‖D (u + ((t * A.a : ℝ) : ℂ)) - m‖ ≤ ‖m‖)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1,
      v + ((t * A.a : ℝ) : ℂ) ∈ oppositeRectangle A (4 * Real.sqrt A.a) ∧
        ‖D (v + ((t * A.a : ℝ) : ℂ)) - m‖ ≤ ‖m‖)
    (hy : u.im < v.im)
    (htrim : ∀ z ∈ oppositeRectangle A (10 * Real.sqrt A.a),
      u.im + Real.sqrt A.a ≤ z.im ∧ z.im + Real.sqrt A.a ≤ v.im) :
    ∀ z ∈ oppositeRectangle A (10 * Real.sqrt A.a),
      ‖D z - m‖ ≤ 4 * ‖m‖ * Real.exp (-(2 * Real.pi) / Real.sqrt A.a) := by
  let a := A.a
  let r := Real.sqrt a
  let X := 3 / 2 + 20 * r
  let lo := A.zMinus.im - 16 * r
  let hi := A.zPlus.im + 16 * r
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  have hsq : r ^ 2 = a := Real.sq_sqrt ha.le
  have har : a ≤ r := by nlinarith [mul_le_mul_of_nonneg_left hr₁ hr.le]
  have hrect : RtStripSpec.rectangle (-X) X lo hi = oppositeRectangle A (4 * r) := by
    ext z
    change (z ∈ RtStripSpec.strip lo hi ∧ -X < z.re ∧ z.re < X) ↔
      |z.re| < 3 / 2 + 24 * r - 4 * r ∧
        A.zMinus.im - 20 * r + 4 * r < z.im ∧ z.im < A.zPlus.im + 20 * r - 4 * r
    rw [mem_strip, abs_lt]
    dsimp [X, lo, hi]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  let G : ℂ → ℂ := fun z => D z - m
  obtain ⟨F, hF, hFp, hEq, _⟩ :=
    periodicRectangleExtension a (-X) X lo hi G ha (by dsimp [X]; linarith)
      (by rw [hrect]; exact hhol.sub (differentiableOn_const m))
      (by rw [hrect]; exact fun z hz hw => congrArg (fun x : ℂ => x - m) (hper z hz hw))
  have hu₀ : u ∈ RtStripSpec.rectangle (-X) X lo hi := by
    rw [hrect]; simpa using (hu 0 (by norm_num)).1
  have hv₀ : v ∈ RtStripSpec.rectangle (-X) X lo hi := by
    rw [hrect]; simpa using (hv 0 (by norm_num)).1
  have hseg (w : ℂ) (hw : ∀ t ∈ Icc (0 : ℝ) 1,
      w + ((t * a : ℝ) : ℂ) ∈ oppositeRectangle A (4 * r) ∧
      ‖D (w + ((t * a : ℝ) : ℂ)) - m‖ ≤ ‖m‖) :
      ∀ t ∈ Icc (0 : ℝ) 1, ‖F (w + ((t * a : ℝ) : ℂ))‖ ≤ ‖m‖ := by
    intro t ht
    rw [hEq (hrect ▸ (hw t ht).1)]
    exact (hw t ht).2
  have hmax := periodicStripMaximum a lo hi u.im v.im ‖m‖ F ha
    (mem_strip.mp hu₀.1).1 hy (mem_strip.mp hv₀.1).2 hF hFp
    (fun z hz => hz.elim
      (period_segment ha hu₀.1 hFp (hseg u hu) z)
      (period_segment ha hv₀.1 hFp (hseg v hv) z))
  have hmeanF : RtStripSpec.mean a F u = 0 := by
    have hmap : MapsTo (fun t : ℝ => u + (t : ℂ)) (uIcc 0 a)
        (RtStripSpec.rectangle (-X) X lo hi) := by
      intro t ht
      rw [uIcc_of_le ha.le] at ht
      rw [hrect]
      have hta : t / a ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 ha.le, (div_le_iff₀ ha).mpr (by simpa using ht.2)⟩
      have hs := (hu (t / a) hta).1
      change u + (((t / a) * a : ℝ) : ℂ) ∈ oppositeRectangle A (4 * r) at hs
      rwa [div_mul_cancel₀ _ ha.ne'] at hs
    have hDint : IntervalIntegrable (fun t : ℝ => D (u + (t : ℂ))) volume 0 a :=
      (hhol.continuousOn.comp (by fun_prop) (by simpa [hrect] using hmap)).intervalIntegrable
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hm := hmean u (hrect ▸ hu₀) (by simpa using (hu 1 (by norm_num)).1)
    unfold RtStripSpec.mean at hm ⊢
    rw [intervalIntegral.integral_congr (fun t ht => hEq (hmap ht)),
      intervalIntegral.integral_sub hDint intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_sub, ← hm,
      ← mul_assoc, inv_mul_cancel₀ haC, one_mul, sub_self]
  have hFs : DifferentiableOn ℂ F (RtStripSpec.strip u.im v.im) :=
    hF.mono fun z hz => mem_strip.mpr
      ⟨(mem_strip.mp hu₀.1).1.trans (mem_strip.mp hz).1,
        (mem_strip.mp hz).2.trans (mem_strip.mp hv₀.1).2⟩
  have hsub : RtStripSpec.strip u.im v.im ⊆ RtStripSpec.strip lo hi :=
    fun z hz => mem_strip.mpr
      ⟨(mem_strip.mp hu₀.1).1.trans (mem_strip.mp hz).1,
        (mem_strip.mp hz).2.trans (mem_strip.mp hv₀.1).2⟩
  intro z hz
  obtain ⟨hz₁, hz₂⟩ := htrim z hz
  have hzF : z ∈ RtStripSpec.strip u.im v.im :=
    mem_strip.mpr ⟨by linarith, by linarith⟩
  have hmz := periodicStripMean a lo hi F ha hF hFp z (hsub hzF) u hu₀.1
  have hdec := periodicStripDecay a u.im v.im ‖m‖ F ha hFs
    (fun w hw hw' => hFp w (hsub hw) (hsub hw'))
    (fun w hw => hmax w (mem_strip.mp hw).1.le (mem_strip.mp hw).2.le)
    r z har hz₁ hz₂
  have hratio : r / a = 1 / r := by
    apply (div_eq_div_iff ha.ne' hr.ne').2
    simpa [pow_two] using hsq
  rw [hmz, hmeanF, sub_zero, hEq (hrect ▸ rect_antitone A (by linarith : 4 * r ≤ 10 * r) hz),
    hratio, mul_one_div] at hdec
  exact hdec

open private rat_componentwiseNonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
open private degree_one_of_injOn componentwiseNonconstant_of_injOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private normalized_return from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.GenCompact
open private constant_of_normalized_limit displacement_agreement return_identity_of_displacement
  norm_one_of_normalization normalize_maximum from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtConstantGenerator

private theorem rat_change_index {d e : ℕ} (h : d = e) (f : Rat d) :
    ∃ g : Rat e, g.val = f.val := by
  subst e
  exact ⟨f, rfl⟩

/-- Choose physical infinity at a critical point. Only the dynamical compactness
argument uses this conjugacy; the field and its flow argument use the original charts. -/
private theorem critical_conjugate {d : ℕ} (f : Rat d) {c : S}
    (hc : c ∈ DegreeDefsSpec.criticalSet univ f.val) :
    ∃ (g : Rat d) (H : S → S), DiskSpec.SphereUnivalentOn univ H ∧
      H c = DiskSpec.sphereInfty ∧ DiskSpec.sphereInfty ∈ DegreeDefsSpec.criticalSet univ g.val ∧
      ∀ j z, ratIterate g j (H z) = H (ratIterate f j z) := by
  open D12Complex.Mobius in
  obtain ⟨M, hM, hpole⟩ := exists_mobius_pole c
  let H := mobiusMap M
  let J := mobiusMap (inverseCoefficients M)
  have hJ := regular_inverseCoefficients M hM
  have hjh : LeftInverse J H := (mobiusMap_inverse M hM).1
  have hh : DiskSpec.SphereUnivalentOn univ H :=
    ⟨mobiusMap_holomorphic M hM, (mobiusMap_bijective M hM).1.injOn⟩
  obtain ⟨h, he⟩ := (degree_one_iff_mobius H).2 ⟨M, hM, rfl⟩
  obtain ⟨j, je⟩ := (degree_one_iff_mobius J).2 ⟨_, hJ, rfl⟩
  obtain ⟨b, be⟩ := rat_comp h f
  obtain ⟨hb, hhb⟩ := rat_change_index (Nat.one_mul d) b
  have hbe : hb.val = H ∘ f.val := by
    simpa only [he, hhb] using be
  obtain ⟨g₀, ge₀⟩ := rat_comp hb j
  obtain ⟨g, hg⟩ := rat_change_index (Nat.mul_one d) g₀
  have ge : g.val = (H ∘ f.val) ∘ J := by
    simpa only [hg, hbe, je] using ge₀
  have hstep (z : S) : g.val (H z) = H (f.val z) := by simp [ge, hjh z]
  have hcomp : g.val ∘ H = H ∘ f.val := funext hstep
  have hHh : Holomorphic (M := .sphere) (N := .sphere) univ H := hh.1
  have hHi : InjOn H (univ : Set (Model.Point .sphere)) := hh.2
  have hdegree {x : S} (k : Rat d) :
      localDegree (H ∘ k.val) x = localDegree k.val x := by
    change degree (M := .sphere) (N := .sphere) (H ∘ k.val) x = degree (M := .sphere) (N := .sphere) k.val x
    rw [Germs.degree_comp (M := .sphere) (N := .sphere) (P := .sphere)
      (rat_holomorphic k) hHh (mapsTo_univ _ _) (rat_componentwiseNonconstant k)
      (componentwiseNonconstant_of_injOn (M := .sphere) (N := .sphere) hHh.1 hHi) (mem_univ x),
      degree_one_of_injOn (M := .sphere) (N := .sphere) hHh hHi (mem_univ _), mul_one]
  have hrel : localDegree g.val (H c) = localDegree f.val c := by
    have h := Germs.degree_comp (M := .sphere) (N := .sphere) (P := .sphere)
      hHh (rat_holomorphic g) (mapsTo_univ _ _)
      (componentwiseNonconstant_of_injOn (M := .sphere) (N := .sphere) hHh.1 hHi) (rat_componentwiseNonconstant g)
      (mem_univ c)
    rw [degree_one_of_injOn (M := .sphere) (N := .sphere) hHh hHi (mem_univ _), one_mul, hcomp] at h
    exact h.symm.trans (hdegree f)
  refine ⟨g, H, hh, hpole, ?_, ?_⟩
  · rw [← hpole]
    refine ⟨mem_univ _, ?_⟩
    change 1 < localDegree g.val (H c)
    exact hrel.symm ▸ hc.2
  · intro n z
    induction n with
    | zero => rfl
    | succ n ih =>
      simpa only [RatdefsSpec.ratIterate, iterate_succ_apply'] using
        (congrArg g.val ih).trans (hstep (ratIterate f n z))

private theorem compact_omitting_critical {d : ℕ} {f : Rat d} {c : S}
    (hd : 2 ≤ d) (hc : c ∈ DegreeDefsSpec.criticalSet univ f.val) {p : ℕ → ℕ}
    (hp : ∀ n, 1 ≤ p n) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {Y : ℕ → ℂ → S}
    (hY : ∀ᶠ n in atTop, DiskSpec.PlaneSphereUnivalentOn (ball 0 (R n)) (Y n) ∧
      c ∉ Y n '' ball 0 (R n))
    (hsep : NearDiagonalSeparation atTop f (fun n => ball 0 (R n)) Y p)
    (hid : LagReturnIdentity atTop f (fun n => ball 0 (R n)) Y p univ) :
    GenCompactSpec.normalizedDisplacementLimit f (fun n => ball 0 (R n)) Y p := by
  obtain ⟨g, H, hH, hpole, hinf, hiter⟩ := critical_conjugate f hc
  let U := fun n => ball (0 : ℂ) (R n)
  let Z := fun n z => D12Complex.finiteCoordinate (H (Y n z))
  let Y' := fun n z => DiskSpec.sphereFinite (Z n z)
  have hfinite : ∀ᶠ n in atTop, ∀ z ∈ U n, H (Y n z) ≠ DiskSpec.sphereInfty := by
    filter_upwards [hY] with n hn z hz
    exact fun e => hn.2 ⟨z, hz, hH.2 (mem_univ _) (mem_univ _) (e.trans hpole.symm)⟩
  have heq : ∀ᶠ n in atTop, EqOn (Y' n) (H ∘ Y n) (U n) := by
    filter_upwards [hfinite] with n hn z hz
    exact (D12Complex.sphere_eq_finiteCoordinate_of_ne_infty (hn z hz)).symm
  have hZ : ∀ᶠ n in atTop, DiskSpec.UnivalentOn (U n) (Z n) := by
    filter_upwards [hY, hfinite, heq] with n hn hfin he
    refine ⟨⟨hn.1.1.1, fun z hz => ?_⟩, ?_⟩
    · exact (D12Complex.planeSphereHolomorphicAt_finite
        (D12Complex.Reflection.planeSphereHolomorphicAt_comp (hH.1.2 _ (mem_univ _))
          (hn.1.1.2 z hz)) (hfin z hz)).differentiableAt
    · intro z hz w hw e
      exact hn.1.2 hz hw (hH.2 (mem_univ _) (mem_univ _)
        ((he hz).symm.trans ((congrArg DiskSpec.sphereFinite e).trans (he hw))))
  have graph (n i : ℕ) (he : EqOn (Y' n) (H ∘ Y n) (U n))
      {z w : ℂ} (hz : z ∈ U n) (hw : w ∈ U n) :
      ratIterate g i (Y' n z) = Y' n w ↔ ratIterate f i (Y n z) = Y n w := by
    rw [he hz, he hw]
    change ratIterate g i (H (Y n z)) = H (Y n w) ↔ _
    rw [hiter]
    exact ⟨hH.2 (mem_univ _) (mem_univ _), congrArg H⟩
  have hs' : NearDiagonalSeparation atTop g U Y' p := by
    intro K hK
    obtain ⟨δ, hδ, hs⟩ := hsep K hK
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hs, heq] with n hs he i z w hz hj
    exact hs i z w hz ⟨hj.1, hj.2.1, hj.2.2.1,
      (graph n i he hj.2.1 hj.2.2.1).1 hj.2.2.2⟩
  have hi' : LagReturnIdentity atTop g U Y' p univ := by
    intro K hK hKu ε hε
    filter_upwards [hid K hK hKu ε hε, heq] with n hi he z hz
    obtain ⟨hzu, w, hwu, hh, hb⟩ := hi z hz
    exact ⟨hzu, w, hwu, (graph n (p n) he hzu hwu).2 hh, hb⟩
  have hbound := (genCompactUnivalent g p hd hinf hp R Z hR hZ hs' hi').1
  apply normalized_return hd hp (hY.mono fun _ hn => hn.1) hid
  intro θ hθ hθ0 hsmall
  have transfer (K : Set ℂ) (B : ℕ → ℝ) :
      LagReturnWithin atTop f U Y p K B ↔ LagReturnWithin atTop g U Y' p K B := by
    constructor
    · intro h
      filter_upwards [h, heq] with n hn he z hz
      obtain ⟨hzu, w, hwu, hh, hb⟩ := hn z hz
      exact ⟨hzu, w, hwu, (graph n (p n) he hzu hwu).2 hh, hb⟩
    · intro h
      filter_upwards [h, heq] with n hn he z hz
      obtain ⟨hzu, w, hwu, hh, hb⟩ := hn z hz
      exact ⟨hzu, w, hwu, (graph n (p n) he hzu hwu).1 hh, hb⟩
  obtain ⟨z, r, hr, hs⟩ := hsmall
  have hh := hbound θ hθ hθ0 ⟨z, r, hr, fun K hK hsub => by
    obtain ⟨B, hB, hb⟩ := hs K hK hsub
    exact ⟨B, hB, (transfer K _).1 hb⟩⟩
  intro K hK hsub
  obtain ⟨B, hB, hb⟩ := hh K hK hsub
  exact ⟨B, hB, (transfer K _).2 hb⟩

private theorem constant_limit_in_omitting_charts {d : ℕ} {hd : 2 ≤ d} {f : Rat d}
    {μ : SphereCoefficient univ} (hμ : NormalizedJuliaField hd f μ)
    {c : S} (hc : c ∈ DegreeDefsSpec.criticalSet univ f.val) {p : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {Y : ℕ → ℂ → S} {W : ℕ → ℂ → ℂ}
    {ν : ℂ} (hν : ν ≠ 0) :
    let U := fun n => ball (0 : ℂ) (R n)
    (∀ᶠ n in atTop, DiskSpec.PlaneSphereUnivalentOn (U n) (Y n) ∧ c ∉ Y n '' U n) →
    CoefficientTendstoLocallyL1 atTop U (fun n => planeSphereBeltramiPull (Y n) μ)
      univ (fun _ => ν) →
    NearDiagonalSeparation atTop f U Y p →
    (∀ K : Set ℂ, IsCompact K → ∀ᶠ n in atTop, ∀ z ∈ K,
      z ∈ U n ∧ z + W n z ∈ U n ∧ ratIterate f (p n) (Y n z) = Y n (z + W n z)) →
    TendstoLocallyUniformlyOn atTop dist U W univ (fun _ => 0) →
    (∀ K : Set ℂ, IsCompact K → ∀ᶠ n in atTop, ∀ z ∈ K, W n (z + 1) = W n z) →
    ∃ (θ : ℕ → ℝ) (φ : ℕ → ℕ) (v : ℂ),
      (∀ n, 0 < θ n) ∧ StrictMono φ ∧ ‖v‖ = 1 ∧
      TendstoLocallyUniformlyOn atTop dist (U ∘ φ)
        (fun n z => W (φ n) z / (θ (φ n) : ℂ)) univ (fun _ => v) := by
  intro U hY hL hsep hgraph hzero hperiod
  have hid := return_identity_of_displacement hgraph hzero
  obtain ⟨M, θ, φ, V, hM, hθ, hθ₀, hmax, hφ, hV, _, hlim⟩ :=
    compact_omitting_critical hd hc hp hR hY hsep hid 0 1 one_pos
  have hφt := hφ.tendsto_atTop
  obtain ⟨heq, hmaxW⟩ := displacement_agreement (hY.mono fun _ hn => hn.1.2) hgraph hM hmax
  have hW : TendstoLocallyUniformlyOn atTop dist (U ∘ φ)
      (fun n z => W (φ n) z / (θ (φ n) : ℂ)) univ V := by
    refine ⟨hlim.1, ?_⟩
    intro K hK hKu ε hε
    filter_upwards [hlim.2 K hK hKu ε hε, hφt.eventually (heq K hK)] with n hn he z hz
    simpa only [he z hz] using hn z hz
  have hLφ : BaseTransportSpec.ModelCoefficientTendstoLocallyL1 (M := .plane) atTop (U ∘ φ)
      (fun n => planeSphereBeltramiPull (Y (φ n)) μ) univ (fun _ => ν) := by
    refine ⟨fun K hK hKu => hφt.eventually (hL.1 K hK hKu), ?_⟩
    intro K hK hKu
    obtain ⟨hi, he, ht⟩ := hL.2 K hK hKu
    exact ⟨hi, hφt.eventually he, ht.comp hφt⟩
  have hconst := constant_of_normalized_limit hμ hν
    (hφt.eventually (hY.mono fun _ hn => hn.1)) hLφ
    (fun K hK => hφt.eventually (hgraph K hK))
    (fun K hK => hφt.eventually (hperiod K hK))
    (fun n => hθ (φ n)) (hθ₀.comp hφt) hV hW
  have hVeq : V = fun _ => V 0 := funext hconst
  have hN := norm_one_of_normalization hW
    ((hφt.eventually hmaxW).mono fun n hn => normalize_maximum (hθ (φ n)) hn) hconst
  exact ⟨θ, φ, V 0, hθ, hφ, hN, hVeq ▸ hW⟩

private theorem scaled_mean {a : ℝ} (ha : 0 < a) (D : ℂ → ℂ) (u : ℂ) :
    (∫ t in (0 : ℝ)..1, D (u + ((t * a : ℝ) : ℂ)) / (a : ℂ)) =
      RtStripSpec.mean a D u / (a : ℂ) := by
  simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const]
  have he := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1)
    (f := fun t : ℝ => D (u + (t : ℂ))) ha.ne'
  rw [zero_mul, one_mul] at he
  rw [he, RtStripSpec.mean, Complex.real_smul, Complex.ofReal_inv]

private theorem mean_limit {F : ℕ → ℂ → ℂ} {V : ℕ → Set ℂ} {v : ℂ}
    (h : TendstoLocallyUniformlyOn atTop dist V F univ (fun _ => v))
    (hi : ∀ᶠ n in atTop, IntervalIntegrable (fun t : ℝ => F n (t : ℂ)) volume 0 1) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..1, F n (t : ℂ)) atTop (𝓝 v) := by
  let K := (fun t : ℝ => (t : ℂ)) '' Icc 0 1
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.2 K hK (subset_univ _) (ε / 2) (by positivity), hi] with n hn hin
  rw [dist_eq_norm, ← show (∫ _ in (0 : ℝ)..1, v) = v by simp,
    ← intervalIntegral.integral_sub hin intervalIntegrable_const]
  apply lt_of_le_of_lt _ (show ε / 2 < ε by linarith)
  simpa using (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := ε / 2) (f := fun t : ℝ => F n (t : ℂ) - v) (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      exact le_of_lt (by simpa only [dist_eq_norm] using hn _ ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩)))

private theorem center_in_trim {A : OppositeChoice} {u : ℂ} {r : ℝ} (hr : 0 < r)
    (h : disk u (7 * r) ⊆ oppositeRectangle A 0) :
    u ∈ oppositeRectangle A (6 * r) := by
  have hb (w : ℂ) (hw : ‖w‖ = 6 * r) : u + w ∈ oppositeRectangle A 0 := by
    apply h
    change dist (u + w) u < 7 * r
    rw [dist_eq_norm, add_sub_cancel_left, hw]
    linarith
  have hx := hb (6 * r : ℝ) (by simp [Complex.norm_real, abs_of_nonneg hr.le])
  have hx' := hb (-(6 * r : ℝ) : ℂ) (by simp [Complex.norm_real, abs_of_nonneg hr.le])
  have hy := hb ((6 * r : ℝ) * Complex.I) (by simp [Complex.norm_real, abs_of_nonneg hr.le])
  have hy' := hb (-((6 * r : ℝ) * Complex.I)) (by simp [Complex.norm_real, abs_of_nonneg hr.le])
  have hx₁ : |(u + (6 * r : ℝ)).re| < 3 / 2 + 24 * Real.sqrt A.a := by
    simpa using hx.1
  have hx₂ : |(u + (-(6 * r : ℝ) : ℂ)).re| < 3 / 2 + 24 * Real.sqrt A.a := by
    simpa using hx'.1
  have hy₁ : (u + (6 * r : ℝ) * Complex.I).im < A.zPlus.im + 20 * Real.sqrt A.a := by
    simpa using hy.2.2
  have hy₂ : A.zMinus.im - 20 * Real.sqrt A.a < (u + (-((6 * r : ℝ) * Complex.I))).im := by
    simpa using hy'.2.1
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.neg_re, Complex.neg_im,
    Complex.mul_im, Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero]
    at hx₁ hx₂ hy₁ hy₂
  exact ⟨abs_lt.mpr ⟨by linarith [(abs_lt.mp hx₂).1], by linarith [(abs_lt.mp hx₁).2]⟩,
    by linarith, by linarith⟩

private theorem height_geometry {I : OppositeInitialData} {A : OppositeChoice} {u v : ℂ}
    (ha : 0 < A.a) (hm : A.zMinus.im < A.zPlus.im)
    (hu : IsRelativeHeight I A false u) (hv : IsRelativeHeight I A true v) :
    u.im < v.im ∧ ∀ z ∈ oppositeRectangle A (10 * Real.sqrt A.a),
      u.im + Real.sqrt A.a ≤ z.im ∧ z.im + Real.sqrt A.a ≤ v.im := by
  have hr := Real.sqrt_pos.mpr ha
  have hu' := Complex.abs_im_le_norm (u - (A.zMinus - (12 * Real.sqrt A.a : ℝ) * Complex.I))
  have hv' := Complex.abs_im_le_norm (v - (A.zPlus + (12 * Real.sqrt A.a : ℝ) * Complex.I))
  have hu₁ := hu.1
  have hv₁ := hv.1
  simp only [Bool.false_eq_true, ite_false, ite_true, DiskSpec.disk, mem_ball, dist_eq_norm] at hu₁ hv₁
  have hU := abs_lt.mp (hu'.trans_lt hu₁)
  have hV := abs_lt.mp (hv'.trans_lt hv₁)
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero] at hU hV
  refine ⟨by linarith [hU.2, hV.1], fun z hz => ?_⟩
  simp only [oppositeRectangle] at hz
  exact ⟨by linarith [hz.2.1, hU.2], by linarith [hz.2.2, hV.1]⟩

private theorem sqrt_scale {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    (hzero : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => Real.sqrt (a n)) atTop (𝓝 0) ∧
    Tendsto (fun n => Real.sqrt (a n) / a n) atTop atTop := by
  have hr : Tendsto (fun n => Real.sqrt (a n)) atTop (𝓝 0) :=
    by simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hzero
  have hpos := ha.mono fun _ hn => Real.sqrt_pos.2 hn
  refine ⟨hr, (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hr, hpos⟩)).congr' ?_⟩
  filter_upwards [ha] with n hn
  change (Real.sqrt (a n))⁻¹ = Real.sqrt (a n) / a n
  apply (eq_div_iff hn.ne').2
  have hrn := (Real.sqrt_pos.2 hn).ne'
  calc
    (Real.sqrt (a n))⁻¹ * a n =
        (Real.sqrt (a n))⁻¹ * (Real.sqrt (a n) * Real.sqrt (a n)) :=
      congrArg _ (by simpa only [pow_two] using (Real.sq_sqrt hn.le).symm)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hrn, one_mul]

private theorem zoom_return_relative {d : ℕ} {hd : 2 ≤ d} {f : Rat d}
    {μ : SphereCoefficient univ} {ν : UnitPhase} {I : ℕ → OppositeInitialData}
    {A : ℕ → OppositeChoice} {p : ℕ → ℕ} {m u : ℕ → ℂ} {C : ℝ}
    (hI : OppositeInitialSequence hd f μ atTop ν I)
    (hA : ∀ᶠ n in atTop, IsOppositeChoice f (I n) (A n))
    (hp : ∀ n, 1 ≤ p n) :
    let a := fun n => (A n).a
    let r := fun n => Real.sqrt (a n)
    let U := fun n => oppositeChartDomain (I n) (A n)
    let P := fun n => oppositeChart (I n) (A n)
    let V := fun n => oppositeRectangle (A n) (4 * r n)
    let D := fun n z => chartInverse (U n) (P n) (ratIterate f (p n) (P n z)) - z
    (∀ᶠ n in atTop, PropagatedReturn f (U n) (P n) (V n) (a n) C (p n) (m n)) →
    (∀ᶠ n in atTop, ∀ l, 0 < l → l < p n →
      ∀ z : chartReturnDomain f l (U n) (P n), z.val ∈ V n →
        oppositeReturnGamma * a n / 2 < ‖chartReturnDisplacement f l (U n) (P n) z‖) →
    (∀ᶠ n in atTop, Disjoint (P n '' oppositeRectangle (A n) (2 * r n))
      (DegreeDefsSpec.criticalSet univ f.val)) →
    (∀ᶠ n in atTop, disk (u n) (7 * r n) ⊆ oppositeRectangle (A n) 0 ∧
      (A n).change (u n) ∈ RtRectangleDefSpec.trimmedRectangle 5 5 0 \ (I n).exceptional) →
    Tendsto (fun n => ‖m n‖ / a n) atTop (𝓝 0) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, m (φ n) ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        ‖D (φ n) (u (φ n) + ((t * a (φ n) : ℝ) : ℂ)) / m (φ n) - 1‖ < ε := by
  intro a r U P V D hprop hsep homit hu hm
  have ha : ∀ᶠ n in atTop, 0 < a n := hA.mono fun _ hn => hn.1
  have ha₀ : Tendsto a atTop (𝓝 0) := by
    apply squeeze_zero' (ha.mono fun _ hn => hn.le) ?_ hI.2.2.2.1
    filter_upwards [hI.2.2.1, hA] with n hi hc
    change (A n).a ≤ (I n).b₀
    linarith [hc.1, hc.2.1, hi.2.2.1]
  obtain ⟨hr₀, hR⟩ := sqrt_scale ha ha₀
  let B := fun n => ball (0 : ℂ) (r n / a n)
  let L := fun n z => u n + (a n : ℂ) * z
  let Y := fun n z => P n (L n z)
  let W := fun n z => D n (L n z) / (a n : ℂ)
  have hL : ∀ᶠ n in atTop, MapsTo (L n) (B n) (V n) := by
    filter_upwards [ha, hu] with n han hn w hw
    have hrn : 0 < r n := Real.sqrt_pos.2 han
    have hw' : ‖w‖ < r n / a n := by simpa [B, mem_ball, dist_zero_right] using hw
    have hdist : ‖L n w - u n‖ ≤ r n := by
      simpa [L, norm_mul, Complex.norm_real, Real.norm_of_nonneg han.le, mul_comm (a n)] using ((lt_div_iff₀ han).mp hw').le
    exact rect_antitone (A n) (by linarith : 4 * r n ≤ 6 * r n - r n)
      (rect_move (center_in_trim hrn hn.1) hdist)
  have hP : ∀ᶠ n in atTop, DiskSpec.PlaneSphereUnivalentOn (U n) (P n) := by
    filter_upwards [hI.2.2.1, hA] with n hi hn
    exact opposite_chart_univalent (I n) (A n) hi.1 hn.2.2.2.2.2.2.2.1
  obtain ⟨c, _, _, hc, _⟩ := rat_exists_two_critical hd f
  have hY : ∀ᶠ n in atTop, DiskSpec.PlaneSphereUnivalentOn (B n) (Y n) ∧ c ∉ Y n '' B n := by
    filter_upwards [hP, hprop, hL, ha, homit] with n hpn hpr hln han hm
    have hLU : MapsTo (L n) (B n) (U n) := fun z hz => (hpr.1 (hln hz)).1
    have hlhol : Holomorphic (M := .plane) (N := .plane) (B n) (L n) :=
      ⟨isOpen_ball, fun z hz => by dsimp [L]; fun_prop⟩
    refine ⟨⟨Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
      (f := L n) (g := P n) hlhol hpn.1 hLU, hpn.2.comp ?_ hLU⟩, ?_⟩
    · have hne : (a n : ℂ) ≠ 0 := by exact_mod_cast han.ne'
      intro z hz w hw eq
      exact mul_left_cancel₀ hne (add_left_cancel eq)
    · rintro ⟨z, hz, hzc⟩
      have hv := rect_antitone (A n) (by linarith [Real.sqrt_nonneg (a n)] : 2 * r n ≤ 4 * r n) (hln hz)
      exact Set.disjoint_left.1 hm ⟨L n z, hv, hzc⟩ hc
  have hcomp (K : Set ℂ) (hK : IsCompact K) : ∀ᶠ n in atTop, K ⊆ B n := by
    obtain ⟨N, hN⟩ := hK.isBounded.subset_ball (0 : ℂ)
    exact (hR.eventually (eventually_ge_atTop N)).mono fun _ hn => hN.trans (ball_subset_ball hn)
  have hL1 : CoefficientTendstoLocallyL1 atTop B (fun n => planeSphereBeltramiPull (Y n) μ)
      univ (fun _ => (ν : ℂ)) := by
    have h := goodCenterStepZoom hI hA hu
    exact ⟨fun K hK _ => hcomp K hK, h.2⟩
  have hSep : NearDiagonalSeparation atTop f B Y p := by
    intro K _
    refine ⟨oppositeReturnGamma / 2, by norm_num [RtOppDataSpec.oppositeReturnGamma], ?_⟩
    filter_upwards [hsep, hL, hP, hprop, ha] with n hsn hln hpn hpr han l z w hz hj
    obtain ⟨⟨hl, hlp⟩, hzb, hwb, he⟩ := hj
    have hwu : L n w ∈ U n := (hpr.1 (hln hwb)).1
    have hret : L n z ∈ chartReturnDomain f l (U n) (P n) :=
      ⟨(hpr.1 (hln hzb)).1, ⟨L n w, hwu, he.symm⟩⟩
    have hh := hsn l hl hlp ⟨_, hret⟩ (hln hzb)
    change oppositeReturnGamma * a n / 2 <
      ‖chartInverse (U n) (P n) (ratIterate f l (Y n z)) - L n z‖ at hh
    rw [he, show chartInverse (U n) (P n) (Y n w) = L n w from hpn.2.leftInvOn_invFunOn hwu,
      show L n w - L n z = (a n : ℂ) * (w - z) by dsimp [L]; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg han.le] at hh
    exact (lt_of_mul_lt_mul_left (by linarith : a n * (oppositeReturnGamma / 2) <
      a n * ‖w - z‖) han.le).le
  have hW : TendstoLocallyUniformlyOn atTop dist B W univ (fun _ => 0) := by
    refine ⟨fun K hK _ => hcomp K hK, ?_⟩
    intro K hK _ ε hε
    have hsmall := (hm.add (tendsto_const_nhds.mul hr₀)).eventually
      (gt_mem_nhds (show (0 : ℝ) + C * 0 < ε by simpa))
    filter_upwards [hsmall, hcomp K hK, ha, hL, hprop] with n hn hk han hln hpr z hz
    have hrn : 0 < r n := Real.sqrt_pos.2 han
    have hsq : r n ^ 2 = a n := Real.sq_sqrt han.le
    have hnorm : ‖D n (L n z)‖ ≤ ‖D n (L n z) - m n‖ + ‖m n‖ := by
      simpa only [sub_add_cancel] using norm_add_le (D n (L n z) - m n) (m n)
    have hbound := hpr.2.2.1 (L n z) (hln (hk hz))
    change ‖D n (L n z) - m n‖ ≤ C * a n ^ 2 / r n at hbound
    have hb : C * a n ^ 2 / r n = a n * (C * r n) := by
      apply (div_eq_iff hrn.ne').2
      rw [← hsq]
      ring
    rw [hb] at hbound
    rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg han.le]
    apply (div_lt_iff₀ han).2
    change ‖m n‖ / a n + C * r n < ε at hn
    have hcalc := (div_lt_iff₀ han).1 (show ‖m n‖ / a n < ε - C * r n by linarith)
    nlinarith
  have hgraph (K : Set ℂ) (hK : IsCompact K) : ∀ᶠ n in atTop, ∀ z ∈ K,
      z ∈ B n ∧ z + W n z ∈ B n ∧ ratIterate f (p n) (Y n z) = Y n (z + W n z) := by
    obtain ⟨N, hN⟩ := hK.isBounded.subset_ball (0 : ℂ)
    filter_upwards [hcomp K hK, hW.2 K hK (subset_univ _) 1 one_pos, hL, hprop, ha,
      hR.eventually (eventually_ge_atTop (N + 1))] with n hk hw hln hpr han hrad z hz
    refine ⟨hk hz, ?_, ?_⟩
    · have hzn := hN hz
      rw [mem_ball, dist_zero_right] at hzn ⊢
      exact (norm_add_le _ _).trans_lt (by simp only [dist_zero_right] at hw; linarith [hw z hz])
    · have hret := (hpr.1 (hln (hk hz))).2
      have he := (surjOn_image (P n) (U n)).rightInvOn_invFunOn hret
      have hne : (a n : ℂ) ≠ 0 := by exact_mod_cast han.ne'
      have he' : L n (z + W n z) = chartInverse (U n) (P n)
          (ratIterate f (p n) (Y n z)) := by
        dsimp only [L, W, D, Y]
        field_simp
        ring
      change ratIterate f (p n) (Y n z) = P n (L n (z + W n z))
      rw [he']
      exact he.symm
  have hperiod (K : Set ℂ) (hK : IsCompact K) : ∀ᶠ n in atTop, ∀ z ∈ K,
      W n (z + 1) = W n z := by
    filter_upwards [hcomp K hK, hcomp ((fun z : ℂ => z + 1) '' K) (hK.image (by fun_prop)),
      hL, hprop] with n h₁ h₂ hl hpr z hz
    have he : L n (z + 1) = L n z + (a n : ℂ) := by dsimp [L]; ring
    have hh := hpr.2.1 (L n z) (hl (h₁ hz)) (he ▸ hl (h₂ ⟨z, hz, rfl⟩))
    simpa only [W, he] using congrArg (fun x : ℂ => x / (a n : ℂ)) hh
  have hν : (ν : ℂ) ≠ 0 := by
    intro h
    have hn := ν.property
    simp [h] at hn
  obtain ⟨θ, φ, v, hθ, hφ, hv, hlim⟩ :=
    constant_limit_in_omitting_charts hI.2.1 hc hp hR hν hY hL1 hSep hgraph hW hperiod
  refine ⟨φ, hφ, ?_⟩
  let K : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Icc 0 1
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hφt := hφ.tendsto_atTop
  have hmean : ∀ᶠ n in atTop, (∫ t in (0 : ℝ)..1,
      W (φ n) (t : ℂ) / (θ (φ n) : ℂ)) =
        m (φ n) / (a (φ n) : ℂ) / (θ (φ n) : ℂ) := by
    filter_upwards [hφt.eventually ha, hφt.eventually (hcomp K hK), hφt.eventually hL,
      hφt.eventually hprop] with n han hk hn hpr
    have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hn (hk ⟨t, ht, rfl⟩)
    have hme : m (φ n) = RtStripSpec.mean (a (φ n)) (D (φ n)) (u (φ n)) := by
      apply hpr.2.2.2
      · simpa [L] using hb 0 (by norm_num)
      · simpa [L] using hb 1 (by norm_num)
    simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const]
    have h := scaled_mean han (D (φ n)) (u (φ n))
    simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const] at h
    have hL' (t : ℝ) : L (φ n) (t : ℂ) = u (φ n) + ((t * a (φ n) : ℝ) : ℂ) := by
      push_cast
      dsimp [L]
      ring
    simp only [W, div_eq_mul_inv, hL', intervalIntegral.integral_mul_const]
    rw [h, ← hme]
  have hint : ∀ᶠ n in atTop, IntervalIntegrable
      (fun t : ℝ => W (φ n) (t : ℂ) / (θ (φ n) : ℂ)) volume 0 1 := by
    filter_upwards [hφt.eventually hP, hφt.eventually hprop,
      hφt.eventually (hcomp K hK), hφt.eventually hL] with n hpn hpr hk hl
    have hsub : V (φ n) ⊆ U (φ n) := fun z hz => (hpr.1 hz).1
    have hh := rat_prefix_holomorphic f (p (φ n)) hpn.1
    have hd := return_displacement_data hpn hh (rect_open _ _) hsub (fun z hz => (hpr.1 hz).2)
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div_const
    apply ContinuousOn.div_const
    apply hd.continuousOn.comp (by dsimp [L]; fun_prop)
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact hl (hk ⟨t, ht, rfl⟩)
  have hml := (mean_limit hlim hint).congr' hmean
  -- The norm of the normalized mean is the ratio of the mean's norm to the
  -- closed-unit-disk maximum in the rescaled coordinate.
  let M n := m (φ n) / (a (φ n) : ℂ) / (θ (φ n) : ℂ)
  have hMnorm : Tendsto (fun n => ‖M n‖) atTop (𝓝 1) := hv ▸ hml.norm
  intro ε hε
  let δ := ε / 8
  have hδ : 0 < δ := by positivity
  rw [Metric.tendsto_nhds] at hml
  filter_upwards [hml δ hδ, hlim.2 K hK (subset_univ _) δ hδ, hφt.eventually ha,
    hMnorm.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))]
    with n hn hw han hnM
  change dist (M n) v < δ at hn
  change 1 / 2 < ‖M n‖ at hnM
  have hmne : m (φ n) ≠ 0 := by
    intro e
    norm_num [M, e] at hnM
  refine ⟨hmne, fun t ht => ?_⟩
  have hwt := hw (t : ℂ) ⟨t, ht, rfl⟩
  have hne : (a (φ n) : ℂ) ≠ 0 := by exact_mod_cast han.ne'
  have htne : (θ (φ n) : ℂ) ≠ 0 := by exact_mod_cast (hθ (φ n)).ne'
  have hratio : D (φ n) (u (φ n) + ((t * a (φ n) : ℝ) : ℂ)) / m (φ n) - 1 =
      (W (φ n) (t : ℂ) / (θ (φ n) : ℂ) - M n) / M n := by
    push_cast
    dsimp [W, L, M]
    field_simp
  rw [hratio, norm_div]
  apply (div_lt_iff₀ (by linarith : 0 < ‖M n‖)).2
  rw [← dist_eq_norm]
  have htriangle := dist_triangle (W (φ n) (t : ℂ) / (θ (φ n) : ℂ)) v (M n)
  rw [dist_comm v (M n)] at htriangle
  dsimp [δ] at hn hwt
  nlinarith [mul_lt_mul_of_pos_left hnM hε]

end RelativeReturnProof

open RelativeReturnProof

open private mark_bounds a₀_small from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtGoodZoom

set_option maxHeartbeats 1000000 in
theorem relative_opposite_returns : relative_opposite_returns_type := by
  classical
  intro d hd f μ ν I A s b₁ hI hA a r U P R hS
  obtain ⟨C, δ, hC, hδ, hext⟩ := extend_short_opposite_returns
  have ha : ∀ᶠ n in atTop, 0 < a n := hA.mono fun _ hn => hn.1
  have hsmall : Tendsto (fun n => (I n).a₀) atTop (𝓝 0) := by
    apply squeeze_zero' (hI.2.2.1.mono fun _ hn => hn.2.1.le) ?_ hI.2.2.2.1
    exact hI.2.2.1.mono fun _ hn => by linarith [hn.2.1, hn.2.2.1]
  have ha₀ : Tendsto a atTop (𝓝 0) :=
    squeeze_zero' (ha.mono fun _ hn => hn.le) (hA.mono fun _ hn => hn.2.1) hsmall
  obtain ⟨hr₀, _⟩ := sqrt_scale ha ha₀
  have hlim : ∀ᶠ n in atTop, (I n).a₀ ≤ δ :=
    hsmall.eventually (ge_mem_nhds hδ)
  let Outcome (n : ℕ) (q p : ℕ) (m : ℂ) : Prop :=
    IsEarliestSmallReturn f (U n) (P n) (a n) q p ∧
    PropagatedReturn f (U n) (P n) (R n (4 * r n)) (a n) C p m ∧
    ‖m‖ ≤ 2 * oppositeReturnGamma * a n ∧
    (∀ l, 0 < l → l < p → ∀ z : chartReturnDomain f l (U n) (P n),
      z.val ∈ R n (4 * r n) →
      oppositeReturnGamma * a n / 2 < ‖chartReturnDisplacement f l (U n) (P n) z‖) ∧
    Disjoint (P n '' R n (2 * r n)) (DegreeDefsSpec.criticalSet univ f.val)
  have hex : ∀ᶠ n in atTop, ∃ q p m, Outcome n q p m := by
    filter_upwards [hI.2.2.1, hA, hS, hlim] with n hi hj hs hn
    obtain ⟨q, p, hq, _, _, ho, hp, _, ⟨m, hm, hmag⟩, hsep⟩ :=
      hext hd f μ ν (I n) (A n) (s n) (b₁ n) hi hj hn hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
    refine ⟨q, p, m, hp, hm, hmag, hsep, ?_⟩
    simpa only [P, R, r, a, Function.comp_def, RatdefsSpec.ratIterate, iterate_zero, id_eq] using ho 0 hq
  let result (n : ℕ) : ℕ × ℕ × ℂ :=
    if h : ∃ x : ℕ × ℕ × ℂ, Outcome n x.1 x.2.1 x.2.2 then h.choose else (1, 1, 0)
  let q n := (result n).1
  let p n := (result n).2.1
  let m n := (result n).2.2
  have hout : ∀ᶠ n in atTop, Outcome n (q n) (p n) (m n) := by
    filter_upwards [hex] with n hn
    have hh : ∃ x : ℕ × ℕ × ℂ, Outcome n x.1 x.2.1 x.2.2 := by
      obtain ⟨j, k, v, he⟩ := hn
      exact ⟨⟨j, k, v⟩, he⟩
    simpa only [q, p, m, result, dite_eq_left hh] using hh.choose_spec
  have hp (n : ℕ) : 1 ≤ p n := by
    by_cases h : ∃ x : ℕ × ℕ × ℂ, Outcome n x.1 x.2.1 x.2.2
    · simpa only [p, result, dite_eq_left h] using (Nat.succ_le_of_lt h.choose_spec.1.1.1)
    · simp only [p, result, dite_eq_right h, le_refl]
  let D := fun n z => chartInverse (U n) (P n) (ratIterate f (p n) (P n z)) - z
  have hcenters (upper : Bool) : ∃ u : ℕ → ℂ,
      ∀ᶠ n in atTop, IsRelativeHeight (I n) (A n) upper (u n) := by
    let u n := if h : ∃ z, IsRelativeHeight (I n) (A n) upper z then h.choose else 0
    refine ⟨u, ?_⟩
    filter_upwards [goodCentersAtHeights hI hA] with n hn
    have h : ∃ z, IsRelativeHeight (I n) (A n) upper z := (hn upper).2.2
    simpa only [u, dite_eq_left h] using h.choose_spec
  have hsegments {upper : Bool} {u : ℕ → ℂ}
      (hu : ∀ᶠ n in atTop, IsRelativeHeight (I n) (A n) upper (u n)) :
      ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, u n + ((t * a n : ℝ) : ℂ) ∈ R n (4 * r n) := by
    filter_upwards [ha, hu, hr₀.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with n han hn hrn t ht
    have hrp : 0 < r n := Real.sqrt_pos.mpr han
    have har : a n ≤ r n := by
      have hsq : r n ^ 2 = a n := Real.sq_sqrt han.le
      nlinarith [mul_le_mul_of_nonneg_left hrn hrp.le]
    have hnorm : ‖u n + ((t * a n : ℝ) : ℂ) - u n‖ ≤ r n := by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg ht.1 han.le)]
      exact (mul_le_of_le_one_left han.le ht.2).trans har
    exact rect_antitone (A n) (by linarith : 4 * r n ≤ 6 * r n - r n)
      (rect_move (center_in_trim hrp hn.2.2) hnorm)
  have hrel (upper : Bool) (u : ℕ → ℂ)
      (hu : ∀ᶠ n in atTop, IsRelativeHeight (I n) (A n) upper (u n))
      (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, m n ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        ‖D n (u n + ((t * a n : ℝ) : ℂ)) / m n - 1‖ < ε := by
    by_contra! hbad
    obtain ⟨ψ, hψ, hb⟩ := extraction_of_frequently_atTop hbad
    have hψt := hψ.tendsto_atTop
    have hmean₀ : Tendsto (fun n => ‖m (ψ n)‖ / a (ψ n)) atTop (𝓝 0) := by
      have hupper : Tendsto (fun n => C * r (ψ n) / ε) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_div, Function.comp_def] using
          ((tendsto_const_nhds (x := C)).mul (hr₀.comp hψt)).div_const ε
      apply squeeze_zero' (hψt.eventually (ha.mono fun _ hn => div_nonneg (norm_nonneg _) hn.le))
        ?_ hupper
      filter_upwards [hψt.eventually ha, hψt.eventually hout, hψt.eventually (hsegments hu)]
        with n hn ho hseg
      have hrn : 0 < r (ψ n) := Real.sqrt_pos.2 hn
      have hsq : r (ψ n) ^ 2 = a (ψ n) := Real.sq_sqrt hn.le
      by_cases he : m (ψ n) = 0
      · simpa [he] using (show 0 ≤ C * r (ψ n) / ε by positivity)
      · obtain ⟨t, ht, hbl⟩ := hb n he
        let z := u (ψ n) + ((t * a (ψ n) : ℝ) : ℂ)
        have heq : D (ψ n) z / m (ψ n) - 1 = (D (ψ n) z - m (ψ n)) / m (ψ n) := by
          field_simp
        change ε ≤ ‖D (ψ n) z / m (ψ n) - 1‖ at hbl
        rw [heq, norm_div] at hbl
        have htop := ((le_div_iff₀ (norm_pos_iff.2 he)).1 hbl).trans (ho.2.1.2.2.1 z (hseg t ht))
        have hcalc : C * a (ψ n) ^ 2 / r (ψ n) = a (ψ n) * (C * r (ψ n)) := by
          apply (div_eq_iff hrn.ne').2
          rw [← hsq]
          ring
        rw [hcalc] at htop
        apply (div_le_iff₀ hn).2
        have hh := (le_div_iff₀ hε).2
          (show ‖m (ψ n)‖ * ε ≤ a (ψ n) * (C * r (ψ n)) by linarith)
        exact hh.trans_eq (by ring)
    have hI' : OppositeInitialSequence hd f μ atTop ν (I ∘ ψ) :=
      ⟨inferInstance, hI.2.1, hψt.eventually hI.2.2.1, hI.2.2.2.1.comp hψt,
        hI.2.2.2.2.1.comp hψt, hI.2.2.2.2.2.1.comp hψt, hI.2.2.2.2.2.2.1.comp hψt,
        (fun K hK hsub => hψt.eventually (hI.2.2.2.2.2.2.2.1 K hK hsub)),
        fun K hK hsub => by
          obtain ⟨hi, he, ht⟩ := hI.2.2.2.2.2.2.2.2 K hK hsub
          exact ⟨hi, hψt.eventually he, ht.comp hψt⟩⟩
    have hug : ∀ᶠ n in atTop, disk (u n) (7 * r n) ⊆ R n 0 ∧
        (A n).change (u n) ∈ RtRectangleDefSpec.trimmedRectangle 5 5 0 \ (I n).exceptional :=
      hu.mono fun _ hn => ⟨hn.2.2, hn.2.1⟩
    obtain ⟨φ, hφ, hφok⟩ :=
      zoom_return_relative (u := u ∘ ψ) (p := p ∘ ψ) (m := m ∘ ψ) hI' (hψt.eventually hA) (fun n => hp (ψ n))
        (hψt.eventually (hout.mono fun _ hn => hn.2.1))
        (hψt.eventually (hout.mono fun _ hn => hn.2.2.2.1))
        (hψt.eventually (hout.mono fun _ hn => hn.2.2.2.2))
        (hψt.eventually hug) hmean₀
    obtain ⟨n, hn⟩ := (hφok ε hε).exists
    obtain ⟨t, ht, hbad⟩ := hb (φ n) hn.1
    exact (not_lt_of_ge hbad) (hn.2 t ht)
  refine ⟨q, p, m, C, 4, 2 * Real.pi, hC, by norm_num, by positivity,
    hout.mono (fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1⟩),
    hcenters, fun upper u hu ε hε => (hrel upper u hu ε hε).mono fun _ hn => hn.2, ?_⟩
  obtain ⟨u, hu⟩ := hcenters false
  obtain ⟨v, hv⟩ := hcenters true
  filter_upwards [ha, hu, hv, hsegments hu, hsegments hv, hout, hI.2.2.1, hA,
    a₀_small hI, hrel false u hu 1 one_pos, hrel true v hv 1 one_pos,
    hr₀.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with n han hun hvn hsu hsv ho hi hAn hsmall hru hrv hrn
  have hP := opposite_chart_univalent (I n) (A n) hi.1 hAn.2.2.2.2.2.2.2.1
  have hhol := return_displacement_data hP (rat_prefix_holomorphic f (p n) hP.1)
    (rect_open _ _) (fun _ hz => (ho.2.1.1 hz).1) (fun z hz => (ho.2.1.1 hz).2)
  obtain ⟨_, _, hmin, hmax⟩ := mark_bounds hi hAn hsmall
  have hheight := height_geometry han (by linarith [(abs_lt.mp hmin).2, (abs_lt.mp hmax).1]) hun hvn
  have herror (w : ℂ) (hw : ‖D n w / m n - 1‖ < 1) : ‖D n w - m n‖ ≤ ‖m n‖ := by
    have h : D n w - m n = (D n w / m n - 1) * m n := by field_simp [hru.1]
    rw [h, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw.le)
  exact ⟨hru.1, strip_estimate han hrn hhol ho.2.1.2.1 ho.2.1.2.2.2
    (fun t ht => ⟨hsu t ht, herror _ (hru.2 t ht)⟩)
    (fun t ht => ⟨hsv t ht, herror _ (hrv.2 t ht)⟩) hheight.1 hheight.2⟩

end YeChenII
