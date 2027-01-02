import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalSchauder
import Mathlib.Topology.MetricSpace.Thickening
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_A09
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeBootstrap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeIdentities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

noncomputable section
open Set
namespace IndexGeometry.GEO12.Yamabe
open Geometry

variable {M : Manifold} {P : ChartPartition M} {I : Set ℝ}
  {g₀ : RiemannianMetric M} {g : ℝ → RiemannianMetric M} {u : ℝ → M → ℝ}

open TensorCalculus Transport.Native

lemma laplacian_scale {f : M → ℝ} (hf : ScalarOn M univ f)
    (G : RiemannianMetric M) (k : ℝ) (x : M) :
    laplacian G (fun y => k * f y) x = k * laplacian G f x := by
  have e : gradient G (fun y => k * f y) = (fun _ : M => k) • gradient G f := by
    funext y
    apply metric_ext G y
    intro i
    rw [Conformal.grad_pair, Pi.smul_apply', map_smul, smul_eq_mul, Conformal.grad_pair]
    simpa only [Function.comp_def, mul_one] using Conformal.chain
      ((hasDerivAt_id' (f y)).const_mul k)
      (diff_scalar_on isOpen_univ (mem_univ y) hf) (basis y i)
  unfold laplacian
  rw [e, Conformal.div_mul G (show DiffScalar x (fun _ => k) from mdifferentiableAt_const)
    (diff_of_smooth isOpen_univ (mem_univ x) (Conformal.grad_smooth G hf))]
  simp [d, mfderiv_const]
  exact zero_add _

lemma primitive (f : ℝ → ℝ) (hf : Continuous f) (a : ℝ) :
    ∃ b : ℝ → ℝ, b a = 0 ∧ ∀ t, HasDerivAt b (f t) t := by
  refine ⟨fun t => ∫ s in a..t, f s, by simp, fun t => ?_⟩
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

lemma normalization (hg : flow P I g₀ g) {A Z B T : ℝ}
    (haz : A ≤ Z) (hi : Icc A Z ⊆ I) (ht : Z - A ≤ T)
    (hr : ∀ t ∈ Icc A Z, |r P (g t)| ≤ B) :
    ∃ b : ℝ → ℝ, b A = 0 ∧ Differentiable ℝ b ∧
      (∀ t ∈ Icc A Z, HasDerivAt b (c M.dim * r P (g t)) t) ∧
      ∀ t ∈ Icc A Z, |b t| ≤ |c M.dim| * B * T := by
  have hc : ContinuousOn (fun t => r P (g t)) (Icc A Z) := by
    intro t h
    exact ((evolution M P I g₀ g hg t (hi h)).2.continuousWithinAt.mono hi)
  obtain ⟨b,hb,hd⟩ := primitive _ (continuous_const.mul
    ((continuousOn_iff_continuous_domRestrict.mp hc).comp (continuous_projIcc (h := haz)))
    : Continuous (fun t => c M.dim * r P (g (projIcc A Z haz t)))) A
  have he (t) (h : t ∈ Icc A Z) : HasDerivAt b (c M.dim * r P (g t)) t := by
    simpa only [Pi.mul_apply, projIcc_of_mem haz h] using hd t
  refine ⟨b,hb,fun t => (hd t).differentiableAt,he,?_⟩
  intro t h
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun t => c M.dim * r P (g t)) (C := |c M.dim| * B)
    (fun t h => (he t h).hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hr s hs) (abs_nonneg _))
    (convex_Icc A Z) (left_mem_Icc.mpr haz) h
  rw [hb, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h.1)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ((sub_le_sub h.2 (le_refl A)).trans ht)
    (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hr t h))))

def rescale (b : ℝ → ℝ) (u : ℝ → M → ℝ) (t : ℝ) (x : M) :=
  Real.exp (-b t) * u t x

def speed (n : ℕ) (b : ℝ → ℝ) (t : ℝ) :=
  Real.exp (-(p n - 1) * b t)

lemma normalizedPower (hu : factor I g₀ g u) (hp : powerPDE P I g₀ g u)
    {t : ℝ} (ht : t ∈ I) {b : ℝ → ℝ} (hb : HasDerivAt b (c M.dim * r P (g t)) t)
    (x : M) :
    HasDerivWithinAt (fun s => rescale b u s x ^ p M.dim)
      (speed M.dim b t * (p M.dim * c M.dim *
        (a M.dim * laplacian g₀ (rescale b u t) x -
          scalar g₀ x * rescale b u t x))) I t := by
  have hd := ((hb.neg.mul_const (p M.dim)).exp.hasDerivWithinAt (s := I)).mul (hp t ht x)
  have he (s) (hs : s ∈ I) : rescale b u s x ^ p M.dim =
      Real.exp (-b s * p M.dim) * u s x ^ p M.dim := by
    rw [rescale, Real.mul_rpow (Real.exp_pos _).le (hu.2.2 _ hs x).1.le, Real.exp_mul]
  convert hd.congr he (he t ht) using 1
  unfold rescale speed
  rw [laplacian_scale (slice hu ht)]
  have e : Real.exp (-b t * p M.dim) =
      Real.exp (-(p M.dim - 1) * b t) * Real.exp (-b t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  dsimp only [Pi.neg_apply, Pi.mul_apply]
  rw [e]
  ring

lemma clock (n : ℕ) {b : ℝ → ℝ} (hb : Continuous b) (A : ℝ) :
    ∃ s τ : ℝ → ℝ, s A = 0 ∧ StrictMono s ∧ Function.LeftInverse τ s ∧
      (∀ t, HasDerivAt s (speed n b t) t) ∧
      ∀ t, HasDerivAt τ (speed n b t)⁻¹ (s t) := by
  have hc : Continuous (speed n b) := (continuous_const.mul hb).rexp
  obtain ⟨s,h0,hd⟩ := primitive _ hc A
  have hm : StrictMono s := strictMono_of_deriv_pos (fun t => by
    rw [(hd t).deriv]
    exact Real.exp_pos _)
  have hi := Function.leftInverse_invFun hm.injective
  refine ⟨s, Function.invFun s, h0, hm, hi, hd, fun t => ?_⟩
  have h := hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    (Filter.Eventually.of_forall hd) (hc.continuousAt (x := t))
  exact (h.to_local_left_inverse (Real.exp_pos _).ne' (Filter.Eventually.of_forall hi)).hasDerivAt

lemma clockPower (hu : factor I g₀ g u) (hp : powerPDE P I g₀ g u)
    {A Z : ℝ} (hi : Icc A Z ⊆ I) {b s τ : ℝ → ℝ}
    (hb : ∀ t ∈ Icc A Z, HasDerivAt b (c M.dim * r P (g t)) t)
    (hs : Continuous s) (hm : StrictMono s) (hiτ : Function.LeftInverse τ s)
    (hd : ∀ t, HasDerivAt τ (speed M.dim b t)⁻¹ (s t)) :
    let v := rescale b u ∘ τ
    ∀ y ∈ Icc (s A) (s Z), ∀ x : M,
      HasDerivWithinAt (fun z => v z x ^ p M.dim)
        (p M.dim * c M.dim * (a M.dim * laplacian g₀ (v y) x -
          scalar g₀ x * v y x)) (Icc (s A) (s Z)) y := by
  intro v y hy x
  have hmτ : MapsTo τ (Icc (s A) (s Z)) (Icc A Z) := by
    rw [← hs.image_Icc_of_strictMono hm]
    rintro _ ⟨t,ht,rfl⟩
    rwa [hiτ t]
  have ht := hmτ hy
  have hd' : HasDerivAt τ (speed M.dim b (τ y))⁻¹ y := by
    rw [← hs.image_Icc_of_strictMono hm] at hy
    obtain ⟨t,_,rfl⟩ := hy
    rw [hiτ t]
    exact hd t
  have h := (normalizedPower hu hp (hi ht) (hb _ ht) x).comp y hd'.hasDerivWithinAt
    (hmτ.mono_right hi)
  rw [mul_comm (speed _ _ _), mul_assoc, mul_inv_cancel₀ (show speed M.dim b (τ y) ≠ 0 from
    (Real.exp_pos _).ne'), mul_one] at h
  exact h

lemma clockBounds {n : ℕ} {A Z D : ℝ} {b s : ℝ → ℝ}
    (hb : ∀ t ∈ Icc A Z, |b t| ≤ D)
    (hd : ∀ t, HasDerivAt s (speed n b t) t)
    {x y : ℝ} (hx : x ∈ Icc A Z) (hy : y ∈ Icc A Z) (hxy : x ≤ y) :
    Real.exp (-(|p n - 1| * D)) * (y-x) ≤ s y - s x ∧
    s y - s x ≤ Real.exp (|p n - 1| * D) * (y-x) := by
  have hs : Differentiable ℝ s := fun t => (hd t).differentiableAt
  have h (t) (ht : t ∈ interior (Icc A Z)) :
      -( |p n - 1| * D) ≤ -(p n - 1) * b t ∧ -(p n - 1) * b t ≤ |p n - 1| * D := by
    apply abs_le.mp
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (hb t (interior_subset ht)) (abs_nonneg _)
  constructor
  · apply (convex_Icc A Z).mul_sub_le_image_sub_of_le_deriv hs.continuous.continuousOn
      hs.differentiableOn _ x hx y hy hxy
    intro t ht
    rw [(hd t).deriv]
    exact Real.exp_le_exp.mpr (h t ht).1
  · apply (convex_Icc A Z).image_sub_le_mul_sub_of_deriv_le hs.continuous.continuousOn
      hs.differentiableOn _ x hx y hy hxy
    intro t ht
    rw [(hd t).deriv]
    exact Real.exp_le_exp.mpr (h t ht).2

lemma rescaleBounds {lo hi D t : ℝ} {b : ℝ → ℝ} (hb : |b t| ≤ D)
    (hl : 0 < lo) (x : M) (h : u t x ∈ Icc lo hi) :
    rescale b u t x ∈ Icc (Real.exp (-D) * lo) (Real.exp D * hi) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb
  exact ⟨mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg h₂)) h.1 hl.le (Real.exp_pos _).le,
    mul_le_mul (Real.exp_le_exp.mpr (neg_le.mp h₁)) h.2 (hl.le.trans h.1) (Real.exp_pos _).le⟩

lemma nondivergence {v : ℝ → M → ℝ} (hn : 3 ≤ M.dim)
    {t : ℝ} (ht : t ∈ I) (x : M) (hv : ∀ s ∈ I, 0 < v s x)
    (hp : HasDerivWithinAt (fun s => v s x ^ p M.dim)
        (p M.dim * c M.dim * (a M.dim * laplacian g₀ (v t) x -
          scalar g₀ x * v t x)) I t) :
    HasDerivWithinAt (fun s => v s x)
      (((M.dim : ℝ) - 1) * v t x ^ (1 - p M.dim) * laplacian g₀ (v t) x -
        c M.dim * scalar g₀ x * v t x ^ (2 - p M.dim)) I t := by
  have h := hv t ht
  have hne : p M.dim ≠ 0 := (div_pos (by positivity) (dimPos hn) : 0 < p M.dim).ne'
  have hc : c M.dim * a M.dim = (M.dim : ℝ) - 1 := by
    have H := (dimPos hn).ne'
    unfold c a
    field_simp
  have hpow := (Real.rpow_pos_of_pos h (p M.dim)).ne'
  let d := c M.dim * (a M.dim * laplacian g₀ (v t) x - scalar g₀ x * v t x) /
    v t x ^ p M.dim
  have hd : HasDerivWithinAt (fun s => v s x ^ p M.dim)
      (p M.dim * d * v t x ^ p M.dim) I t := by
    convert hp using 1
    unfold d
    field_simp
  convert inversePowerRate (f := fun s => v s x) hne ht hv hd using 1
  unfold d
  rw [Real.rpow_sub h, Real.rpow_sub h, Real.rpow_one, Real.rpow_two, ← hc]
  ring

lemma factorPower (hg : flow P I g₀ g) (hu : factor I g₀ g u) :
    powerPDE P I g₀ g u := by
  obtain ⟨w,hw,hw'⟩ := makeFactor hg
  have eq (t) (ht : t ∈ I) (x : M) : u t x = w t x := by
    let i : Fin M.dim := ⟨0,lt_of_lt_of_le (by decide : 0 < 3) hg.2.1⟩
    let v := basis x i
    have h := (hu.2.2 t ht x).2 v v
    rw [(hw.2.2 t ht x).2 v v] at h
    have hn := (dimPos hg.2.1).ne'
    exact (Real.rpow_left_inj (hu.2.2 t ht x).1.le (hw.2.2 t ht x).1.le
      (div_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hn)).mp
        (mul_right_cancel₀ (g₀.positive _ _ ((basis x).ne_zero i)).ne' h.symm)
  apply (factorEquations hg.2.1 hu).mp
  intro t ht x
  rw [eq t ht x]
  exact (hw' t ht x).congr (fun s hs => eq s hs x) (eq t ht x)

/-- A slab in the new time variable, starting at zero, with the two
equivalent evolution equations and explicit distortion estimates. -/
lemma normalizedSlab (hg : flow P I g₀ g) (hu : factor I g₀ g u)
    {A Z B T lo hi : ℝ} (haz : A ≤ Z) (hiI : Icc A Z ⊆ I) (ht : Z - A ≤ T)
    (hl : 0 < lo)
    (hr : ∀ t ∈ Icc A Z, |r P (g t)| ≤ B ∧ ∀ x, u t x ∈ Icc lo hi) :
    let D := |c M.dim| * B * T
    let E := |p M.dim - 1| * D
    ∃ b s τ : ℝ → ℝ, b A = 0 ∧ s A = 0 ∧ StrictMono s ∧ Function.LeftInverse τ s ∧
      (∀ t ∈ Icc A Z, HasDerivAt b (c M.dim * r P (g t)) t ∧ |b t| ≤ D) ∧
      (∀ t, HasDerivAt s (speed M.dim b t) t) ∧
      (∀ t, HasDerivAt τ (speed M.dim b t)⁻¹ (s t)) ∧
      (∀ x ∈ Icc A Z, ∀ y ∈ Icc A Z, x ≤ y →
        Real.exp (-E) * (y-x) ≤ s y - s x ∧ s y - s x ≤ Real.exp E * (y-x)) ∧
      let v := rescale b u ∘ τ
      let J := Icc 0 (s Z)
      ∀ y ∈ J, ∀ x : M,
        v y x ∈ Icc (Real.exp (-D) * lo) (Real.exp D * hi) ∧
        HasDerivWithinAt (fun z => v z x ^ p M.dim)
          (p M.dim * c M.dim * (a M.dim * laplacian g₀ (v y) x -
            scalar g₀ x * v y x)) J y ∧
        HasDerivWithinAt (fun z => v z x)
          (((M.dim : ℝ) - 1) * v y x ^ (1 - p M.dim) * laplacian g₀ (v y) x -
            c M.dim * scalar g₀ x * v y x ^ (2 - p M.dim)) J y := by
  intro D E
  obtain ⟨b,hb0,hb,hb',hbD⟩ := normalization hg haz hiI ht (fun t h => (hr t h).1)
  obtain ⟨s,τ,hs0,hm,hinv,hs,hτ⟩ := clock M.dim hb.continuous A
  have hsc : Continuous s := continuous_iff_continuousAt.mpr fun t => (hs t).continuousAt
  refine ⟨b,s,τ,hb0,hs0,hm,hinv,fun t h => ⟨hb' t h,hbD t h⟩,hs,hτ,
    fun _ hx _ hy h => clockBounds hbD hs hx hy h,?_⟩
  have hp := clockPower hu (factorPower hg hu) hiI hb' hsc hm hinv hτ
  rw [hs0] at hp
  intro v J
  have hv (y) (hy : y ∈ J) (x : M) :
      v y x ∈ Icc (Real.exp (-D) * lo) (Real.exp D * hi) := by
    have hτy : τ y ∈ Icc A Z := by
      unfold J at hy
      rw [← hs0, ← hsc.image_Icc_of_strictMono hm] at hy
      obtain ⟨t,h,rfl⟩ := hy
      rwa [hinv t]
    exact rescaleBounds (hbD _ hτy) hl x ((hr _ hτy).2 x)
  intro y hy x
  exact ⟨hv y hy x,hp y hy x,nondivergence (v := v) hg.2.1 hy x
    (fun t h => (mul_pos (Real.exp_pos _) hl).trans_le (hv t h x).1) (hp y hy x)⟩

lemma powerFlux (G : RiemannianMetric M) (hn : 3 ≤ M.dim)
    {v : M → ℝ} (hv : ScalarOn M univ v) (hpos : ∀ x, 0 < v x) :
    let w := fun x => v x ^ p M.dim
    (fun y => c M.dim * a M.dim * w y ^ ((p M.dim)⁻¹ - 1)) • Geometry.gradient G w =
      (fun _ : M => p M.dim * c M.dim * a M.dim) • Geometry.gradient G v := by
  intro w
  have hp : p M.dim ≠ 0 := (div_pos (by positivity) (dimPos hn) : 0 < p M.dim).ne'
  have he : (fun t : ℝ => t ^ (p M.dim)⁻¹) ∘ w = v :=
    funext fun x => Real.rpow_rpow_inv (hpos x).le hp
  have hw : ScalarOn M univ w := Conformal.pow_smooth hv hpos _
  funext x
  apply metric_ext G x
  intro i
  have h := Conformal.chain
    (Real.hasDerivAt_rpow_const (x := w x) (p := (p M.dim)⁻¹)
      (.inl (Real.rpow_pos_of_pos (hpos x) _).ne'))
    (diff_scalar_on isOpen_univ (mem_univ x) hw) (basis x i)
  rw [he] at h
  simp only [Pi.smul_apply', map_smul, smul_eq_mul, Conformal.grad_pair, h]
  field_simp

lemma divergenceForm (G : RiemannianMetric M) (hn : 3 ≤ M.dim)
    {v : ℝ → M → ℝ} {t : ℝ} (hv : ScalarOn M univ (v t))
    (hpos : ∀ x, 0 < v t x) (x : M)
    (hd : HasDerivWithinAt (fun s => v s x ^ p M.dim)
      (p M.dim * c M.dim * (a M.dim * laplacian G (v t) x -
        scalar G x * v t x)) I t) :
    let w := fun s y => v s y ^ p M.dim
    HasDerivWithinAt (fun s => w s x)
      (divergence G ((fun y => c M.dim * a M.dim * w t y ^ ((p M.dim)⁻¹ - 1)) •
        Geometry.gradient G (w t)) x -
        p M.dim * c M.dim * scalar G x * w t x ^ (p M.dim)⁻¹) I t := by
  dsimp only
  rw [powerFlux G hn hv hpos, Real.rpow_rpow_inv (y := p M.dim) (hpos x).le
    (div_pos (by positivity) (dimPos hn) : 0 < p M.dim).ne']
  rw [Conformal.div_mul G (show DiffScalar x (fun _ => p M.dim * c M.dim * a M.dim)
    from mdifferentiableAt_const)
    (diff_of_smooth isOpen_univ (mem_univ x) (Conformal.grad_smooth G hv))]
  convert hd using 1
  have hz : d (fun _ : M => p M.dim * c M.dim * a M.dim) x (Geometry.gradient G (v t) x) = (0 : ℝ) := by
    simp only [d, mfderiv_const]
    rfl
  rw [hz, zero_add, laplacian]
  ring


open Sobolev WeakEmbedding

/-- The density term in one coordinate direction. Summing with flux
components fᵢ = ∑ j, Aᵢⱼ ∂ⱼ w produces the drift in D04.09. -/
lemma coordinateDrift {D : PositiveDensity M} (hD : D.value = volumeDensity g₀)
    {z x : M} (hx : x ∈ (chart z).source) (i : Fin M.dim)
    {f : M → ℝ} (hf : DiffScalar x f) :
    divergence g₀ (f • coordField z i) x =
      d f x (coordField z i x) +
      f x * d (Real.log ∘ rho D z) x (coordField z i x) := by
  have hr := diff_scalar_on (isOpen_extChartAt_source z) hx (rho_smooth D z)
  have hy : DiffField x (coordField z i) :=
    diff_of_smooth (isOpen_extChartAt_source z) hx (extend_smooth z (basis z i))
  rw [Conformal.div_mul g₀ hf hy, Conformal.div_coord hD hx,
    Conformal.chain (Real.hasDerivAt_log (rho_positive D z x hx).ne') hr]


lemma divergenceSum {ι : Type} (G : RiemannianMetric M) (x : M)
    (X : ι → TangentField M) (h : ∀ i, DiffField x (X i)) (S : Finset ι) :
    DiffField x (∑ i ∈ S, X i) ∧
      divergence G (∑ i ∈ S, X i) x = ∑ i ∈ S, divergence G (X i) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨diff_of_smooth isOpen_univ (mem_univ x)
      (show VectorFieldOn M univ (0 : TangentField M) from
        (Bundle.contMDiff_zeroSection ℝ (Tangent M)).contMDiffOn),
      Conformal.div_zero G Filter.EventuallyEq.rfl⟩
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih.2]
    refine ⟨mdifferentiableAt_add_section (h i) ih.1,?_⟩
    have e (v : Tangent M x) :
        leviCivita G (X i + ∑ j ∈ S, X j) x v =
          leviCivita G (X i) x v + leviCivita G (∑ j ∈ S, X j) x v := by
      simpa only [nabla, extend_self] using nabla_add_right G (diff_extend v) (h i) ih.1
    simp only [divergence, e, map_add, LinearMap.add_apply, Conformal.tr_add]

lemma chartFlux {D : PositiveDensity M} (hD : D.value = volumeDensity g₀)
    {z x : M} (hx : x ∈ (chart z).source) (f : Fin M.dim → M → ℝ)
    (hf : ∀ i, DiffScalar x (f i)) :
    divergence g₀ (∑ i, f i • coordField z i) x =
      (∑ i, d (f i) x (coordField z i x)) +
      ∑ i, f i x * d (Real.log ∘ rho D z) x (coordField z i x) := by
  have h (i : Fin M.dim) : DiffField x (f i • coordField z i) :=
    (hf i).smul_section (diff_of_smooth (isOpen_extChartAt_source z) hx
      (extend_smooth z (basis z i)))
  rw [(divergenceSum g₀ x _ h Finset.univ).2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => coordinateDrift hD hx i (hf i)

end IndexGeometry.GEO12.Yamabe

namespace IndexGeometry.GEO12.Yamabe.Chart
open MeasureTheory Set Filter WeakCylinders
open scoped ENNReal InnerProductSpace ContDiff
open TruncationEnergy (axis flux spatial_sum)

variable {n : ℕ} {U : Set (Point n)} {φ w f : Scalar n} {g B : Field n} {A : Diffusion n}
  {l L d F : ℝ}

lemma testIntegrable (hp : Test U φ) {u : Scalar n} (hu : ContinuousOn u U)
    (hz : ∀ z ∉ tsupport φ, u z = 0) :
    Integrable u (MeasureTheory.volume : Measure (Point n)) := by
  apply (integrableOn_iff_integrable_of_support_subset
    (show Function.support u ⊆ tsupport φ from fun z h => by
      by_contra ht
      exact h (hz z ht))).mp
  exact (hu.mono hp.2.2).integrableOn_compact hp.2.1

lemma pairDeriv (hp : Test U φ) {u : Scalar n} (hu : ContinuousOn u U) (v : Point n) :
    Integrable (fun z => u z * fderiv ℝ φ z v) (MeasureTheory.volume : Measure (Point n)) :=
  testIntegrable hp (hu.mul
    (((hp.1.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn))
    (fun z hz => by simp [fderiv_of_notMem_tsupport ℝ hz])

lemma pairTest (hp : Test U φ) {u : Scalar n} (hu : ContinuousOn u U) :
    Integrable (fun z => u z * φ z) (MeasureTheory.volume : Measure (Point n)) :=
  testIntegrable hp (hu.mul hp.1.continuous.continuousOn)
    (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])

lemma chartIBP (hp : Test U φ) (v : Point n) {u : Scalar n}
    (hu : ∀ z ∈ U, DifferentiableAt ℝ u z)
    (hd : ContinuousOn (fun z => fderiv ℝ u z v) U) :
    (∫ z, u z * fderiv ℝ φ z v ∂measureOn U) =
      -(∫ z, fderiv ℝ u z v * φ z ∂measureOn U) := by
  have hc : ContinuousOn u U := fun z hz => (hu z hz).continuousAt.continuousWithinAt
  unfold measureOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun z => u z * fderiv ℝ φ z v)
      (fun z hz => by simp [fderiv_of_notMem_tsupport ℝ (mt (@hp.2.2 z) hz)]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun z => fderiv ℝ u z v * φ z)
      (fun z hz => by simp [image_eq_zero_of_notMem_tsupport (mt (@hp.2.2 z) hz)])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (pairTest hp hd) (pairDeriv hp hc v) (pairTest hp hc)
    (fun z h => hu z (hp.2.2 h)) (fun z _ => hp.1.differentiable (by simp) z)

lemma compactL2 {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    {u : Point n → E} {K : Set (Point n)} (hk : IsCompact K) (hu : ContinuousOn u K) :
    MemLp u 2 (measureOn K) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hu
  haveI : IsFiniteMeasure (MeasureTheory.volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  change MemLp u 2 (MeasureTheory.volume.restrict K)
  exact MemLp.of_bound (hu.aestronglyMeasurable hk.measurableSet) C
    ((ae_restrict_mem hk.measurableSet).mono hC)

lemma chartEnergy (ho : IsOpen U) (hw : ∀ z ∈ U, DifferentiableAt ℝ w z)
    (hg : ContinuousOn g U)
    (hgrad : ∀ z ∈ U, ∀ v, fderiv ℝ w z (0,v) = ⟪g z, v⟫_ℝ) :
    LocalEnergy U w g := by
  have hc : ContinuousOn w U := fun z hz => (hw z hz).continuousAt.continuousWithinAt
  refine ⟨hc.aestronglyMeasurable ho.measurableSet,hg.aestronglyMeasurable ho.measurableSet,?_,?_⟩
  · intro K hs hk
    have h1 := (compactL2 hk (hc.mono hs)).eLpNorm_lt_top
    have h2 := (compactL2 hk (hg.mono hs)).eLpNorm_lt_top
    rw [energyNorm, ENNReal.rpow_lt_top_iff_of_pos (by norm_num), ENNReal.add_lt_top]
    exact ⟨ENNReal.pow_lt_top h1, ENNReal.pow_lt_top h2⟩
  · intro φ hp v
    have hd : ContinuousOn (fun z => fderiv ℝ w z (0,v)) U :=
      (hg.inner continuousOn_const).congr (fun z hz => hgrad z hz v)
    rw [chartIBP hp (0,v) hw hd, neg_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    rw [hgrad z hz]

def productDerivative (u φ : Scalar n) (v : Point n) : Scalar n := fun z =>
  u z * fderiv ℝ φ z v + fderiv ℝ u z v * φ z

lemma productIntegral (hp : Test U φ) (v : Point n) {u : Scalar n}
    (hu : ∀ z ∈ U, DifferentiableAt ℝ u z)
    (hd : ContinuousOn (fun z => fderiv ℝ u z v) U) :
    Integrable (productDerivative u φ v) (measureOn U) ∧
    (∫ z, productDerivative u φ v z ∂measureOn U) = 0 := by
  have hc : ContinuousOn u U := fun z hz => (hu z hz).continuousAt.continuousWithinAt
  have i₁ : Integrable (fun z => u z * fderiv ℝ φ z v) (measureOn U) := (pairDeriv hp hc v).restrict (s := U)
  have i₂ : Integrable (fun z => fderiv ℝ u z v * φ z) (measureOn U) := (pairTest hp hd).restrict (s := U)
  refine ⟨i₁.add i₂,?_⟩
  unfold productDerivative
  rw [integral_add i₁ i₂, chartIBP hp v hu hd, neg_add_cancel]

lemma classicalWeak (ho : IsOpen U)
    (hc : Coefficients U l L d A B) (hf : Forcing U F f)
    {M : ℝ} (hb : ∀ z ∈ U, |w z| ≤ M)
    (hw : ∀ z ∈ U, DifferentiableAt ℝ w z)
    (ht : ContinuousOn (fun z => fderiv ℝ w z (1,0)) U)
    (hg : ContinuousOn g U)
    (hgrad : ∀ z ∈ U, ∀ v, fderiv ℝ w z (0,v) = ⟪g z, v⟫_ℝ)
    (hflux : ∀ i, ∀ z ∈ U, DifferentiableAt ℝ (flux A g i) z)
    (hd : ∀ i, ContinuousOn (fun z => fderiv ℝ (flux A g i) z (0, axis i)) U)
    (he : ∀ z ∈ U, fderiv ℝ w z (1,0) =
      (∑ i, fderiv ℝ (flux A g i) z (0,axis i)) + ⟪B z, g z⟫_ℝ + f z) :
    WeakSolution U l L d F A B f w := by
  have hE := chartEnergy ho hw hg hgrad
  refine ⟨hc,hf,memLp_top_of_bound hE.1 M ?_,g,hE,?_⟩
  · filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    exact (Real.norm_eq_abs _).trans_le (hb z hz)
  intro φ hp
  have h₀ := productIntegral hp (1,0) hw ht
  have h₁ (i) := productIntegral hp (0,axis i) (hflux i) (hd i)
  let P := fun i => productDerivative (flux A g i) φ (0,axis i)
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (P i) (measureOn U) := (h₁ i).1
  unfold WeakCylinders.residual
  calc
    _ = ∫ z, (∑ i, P i z) - productDerivative w φ (1,0) z ∂measureOn U := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
      dsimp only [P,productDerivative]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, he z hz, spatial_sum _ (A z (g z))]
      unfold flux
      ring
    _ = 0 := by
      rw [integral_sub (integrable_finsetSum _ hi) h₀.1, integral_finsetSum _ hi, h₀.2,
        Finset.sum_eq_zero (fun i _ => (h₁ i).2),sub_zero]

open Specs.IndexGeometry.GEO12 (upToTop parabolicDist)
open private osc_le from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Oscillation

lemma topAgreement {x : Point n} {r R : ℝ} {v : Scalar n} (hr : 0 < r) (hrR : r ≤ R)
    (hv : ContinuousOn v (upToTop r x)) (hw : ContinuousOn w (upToTop r x))
    (he : v =ᵐ[measureOn (Q R x)] w) : EqOn v w (upToTop r x) := by
  have hs : Q r x ⊆ upToTop r x := Set.prod_mono Ioo_subset_Ioc_self (Subset.refl _)
  have hq : Q r x ⊆ Q R x := Set.prod_mono
    (Ioo_subset_Ioo (sub_le_sub_left (pow_le_pow_left₀ hr.le hrR 2) _) le_rfl)
    (Metric.ball_subset_ball hrR)
  have he' : v =ᵐ[MeasureTheory.volume.restrict (Q r x)] w :=
    ae_restrict_of_ae_restrict_of_subset hq he
  apply (Measure.eqOn_open_of_ae_eq he' (isOpen_Ioo.prod Metric.isOpen_ball)
    (hv.mono hs) (hw.mono hs)).of_subset_closure hv hw hs
  unfold Q
  rw [closure_prod_eq, closure_Ioo (sub_lt_self _ (sq_pos_of_pos hr)).ne]
  exact Set.prod_mono Ioc_subset_Icc_self subset_closure

lemma topHolder (n : ℕ) {l L d F R H : ℝ}
    (hl : 0 < l) (hL : l ≤ L) (hd : 0 ≤ d) (hR : 0 < R) :
    ∃ α ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∀ {x : Point n} {A : Diffusion n} {B : Field n} {f w : Scalar n},
      WeakSolution (Q R x) l L d F A B f w →
      (∀ z ∈ Q R x, |w z| ≤ H) → ContinuousOn w (upToTop (R/2) x) →
      ∀ z ∈ upToTop (R/2) x, ∀ y ∈ upToTop (R/2) x,
        |w z - w y| ≤ C * (parabolicDist z y / (R/2)) ^ α * (2*H + R^2*F) := by
  obtain ⟨α,ha,C,hC,h⟩ := backwardHolder n l L (R*d) hl hL (mul_nonneg hR.le hd)
  refine ⟨α,ha,C,hC,?_⟩
  intro x A B f w hw hb hc z hz y hy
  obtain ⟨v,he,hv⟩ := (h hR le_rfl hw).2
  have hr := half_pos hR
  have hrR := half_lt_self hR
  obtain ⟨hc',hest⟩ := hv (R/2) hr hrR
  have eq := topAgreement hr hrR.le hc' hc he
  have ho : oscillation (Q R x) w ≤ 2*H := by
    rw [show 2*H = H - -H by ring]
    apply osc_le hR
    filter_upwards [ae_restrict_mem (show MeasurableSet (Q R x) from
      (isOpen_Ioo.prod Metric.isOpen_ball).measurableSet)] with q hq
    exact abs_le.mp (hb q hq)
  have hh := hest z hz y hy
  rw [eq hz,eq hy,show R - R/2 = R/2 by ring] at hh
  have hn : 0 ≤ parabolicDist z y := le_trans dist_nonneg (le_max_right _ _)
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left ho _) (by positivity))

/-- Each point of S is the top centre of an admissible cylinder. The
coefficients need only be supplied locally. No future margin is needed. -/
lemma familyHolder (n : ℕ) {l L d F R H : ℝ}
    (hl : 0 < l) (hL : l ≤ L) (hd : 0 ≤ d) (hF : 0 ≤ F) (hR : 0 < R) (hH : 0 < H) :
    ∃ α ∈ Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
    ∀ (S : Set (Point n)) (w : Scalar n), (∀ x ∈ S, |w x| ≤ H) →
      (∀ x ∈ S, (∀ z ∈ Q R x, |w z| ≤ H) ∧ ContinuousOn w (upToTop (R/2) x) ∧
        ∃ A B f, WeakSolution (Q R x) l L d F A B f w) →
      ∀ x ∈ S, ∀ y ∈ S, |w x - w y| ≤ K * parabolicDist x y ^ α := by
  obtain ⟨α,ha,C,hC,hh⟩ := topHolder n (F := F) (H := H) hl hL hd hR
  let D := C * (2*H + R^2*F) + 2*H
  have hD : 0 < D := by unfold D; positivity
  have hr := half_pos hR
  refine ⟨α,ha,D / (R/2)^α,by positivity,?_⟩
  intro S w hb hs
  have aux (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hle : y.1 ≤ x.1) :
      |w x - w y| ≤ D / (R/2)^α * parabolicDist x y ^ α := by
    have hn : 0 ≤ parabolicDist x y := le_trans dist_nonneg (le_max_right _ _)
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.div_rpow hn hr.le]
    rcases lt_or_ge (parabolicDist x y) (R/2) with h|h
    · obtain ⟨hq,hc,A,B,f,hw⟩ := hs x hx
      have hx' : x ∈ upToTop (R/2) x :=
        ⟨⟨sub_lt_self _ (sq_pos_of_pos hr),le_rfl⟩,Metric.mem_ball_self hr⟩
      have ht := (Real.sqrt_lt' hr).mp (lt_of_le_of_lt (le_max_left _ _) h)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at ht
      have hy' : y ∈ upToTop (R/2) x := by
        refine ⟨⟨by linarith,hle⟩,?_⟩
        rw [Metric.mem_ball,dist_comm]
        exact lt_of_le_of_lt (le_max_right _ _) h
      refine (hh hw hq hc x hx' y hy').trans ?_
      rw [mul_right_comm C]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
    · have h1 := Real.one_le_rpow ((one_le_div hr).mpr h) ha.1.le
      refine (abs_sub _ _).trans ((add_le_add (hb _ hx) (hb _ hy)).trans ?_)
      rw [← two_mul]
      exact (le_add_of_nonneg_left (show 0 ≤ C * (2*H + R^2*F) by positivity)).trans
        (le_mul_of_one_le_right hD.le h1)
  intro x hx y hy
  rcases le_total y.1 x.1 with h|h
  · exact aux x hx y hy h
  · rw [abs_sub_comm, show parabolicDist x y = parabolicDist y x by
      unfold parabolicDist; rw [dist_comm x.1,dist_comm x.2]]
    exact aux y hy x hx h

lemma powerLip {lo hi : ℝ} (hl : 0 < lo) (q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi,
      |x ^ q - y ^ q| ≤ C * |x - y| := by
  have hp (x) (hx : x ∈ Icc lo hi) := (hl.trans_le hx.1).ne'
  have hc : ContinuousOn (fun x => q * x ^ (q - 1)) (Icc lo hi) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun x hx => .inl (hp x hx)))
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max 1 K,lt_max_of_lt_left zero_lt_one,?_⟩
  intro x hx y hy
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => x ^ q) (f' := fun x => q * x ^ (q - 1)) (C := max 1 K)
    (fun z hz => (Real.hasDerivAt_rpow_const (.inl (hp z hz))).hasDerivWithinAt)
    (fun z hz => (hK z hz).trans (le_max_right _ _)) (convex_Icc lo hi) hy hx
  simpa only [Real.norm_eq_abs] using h

variable {X : Type} [TopologicalSpace X] {K : Set X}
  {a : X → Space n →L[ℝ] Space n} {b : X → Space n} {q : X → ℝ}

lemma compactEllipticity (hk : IsCompact K) (ha : ContinuousOn a K)
    (hp : ∀ x ∈ K, ∀ v ≠ 0, 0 < ⟪a x v, v⟫_ℝ) :
    ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧ ∀ x ∈ K, ∀ v,
      l * ‖v‖ ^ 2 ≤ ⟪a x v, v⟫_ℝ ∧ ⟪a x v, v⟫_ℝ ≤ L * ‖v‖ ^ 2 := by
  let S := K ×ˢ Metric.sphere (0 : Space n) 1
  have hc : IsCompact S := hk.prod (isCompact_sphere _ _)
  let Q := fun z : X × Space n => ⟪a z.1 z.2, z.2⟫_ℝ
  have hq : ContinuousOn Q S :=
    ((ha.comp continuousOn_fst (fun _ h => h.1)).clm_apply continuousOn_snd).inner continuousOn_snd
  have he (x : X) (hx : x ∈ K) (v : Space n) (hv : v ≠ 0) :
      (x, ‖v‖⁻¹ • v) ∈ S := by
    refine ⟨hx,?_⟩
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  by_cases hs : S.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn hs hq
    obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn hs hq
    refine ⟨Q z,Q y,hp _ hz.1 _ (by
      have hh := hz.2
      intro h
      simp [h] at hh),hmin hy,?_⟩
    intro x hx v
    by_cases hv : v = 0
    · simp [hv]
    have e : Q (x, ‖v‖⁻¹ • v) * ‖v‖ ^ 2 = ⟪a x v, v⟫_ℝ := by
      dsimp only [Q]
      rw [map_smul,real_inner_smul_left,real_inner_smul_right]
      have hn := norm_ne_zero_iff.mpr hv
      field_simp
    exact ⟨(mul_le_mul_of_nonneg_right (hmin (he x hx v hv)) (sq_nonneg ‖v‖)).trans_eq e,
      e.symm.trans_le (mul_le_mul_of_nonneg_right (hmax (he x hx v hv)) (sq_nonneg ‖v‖))⟩
  · refine ⟨1,1,zero_lt_one,le_rfl,?_⟩
    intro x hx v
    have hv : v = 0 := by_contra fun h => hs ⟨_,he x hx v h⟩
    simp [hv]

/-- The parameters can include both the spatial coordinate and the
solution value. The costs are chosen before the parameter map. -/
lemma compactCoefficients (hk : IsCompact K) (ha : ContinuousOn a K)
    (hb : ContinuousOn b K) (hq : ContinuousOn q K)
    (hs : ∀ x ∈ K, ∀ v u, ⟪a x v, u⟫_ℝ = ⟪v, a x u⟫_ℝ)
    (hp : ∀ x ∈ K, ∀ v ≠ 0, 0 < ⟪a x v, v⟫_ℝ) :
    ∃ l L d F : ℝ, 0 < l ∧ l ≤ L ∧ 0 ≤ d ∧ 0 ≤ F ∧
    ∀ (U : Set (Point n)) (j : Point n → X), IsOpen U → ContinuousOn j U → MapsTo j U K →
      Coefficients U l L d (a ∘ j) (b ∘ j) ∧ Forcing U F (q ∘ j) := by
  obtain ⟨l,L,hl,hL,hA⟩ := compactEllipticity hk ha hp
  obtain ⟨d,hd⟩ := hk.exists_bound_of_continuousOn hb
  obtain ⟨F,hF⟩ := hk.exists_bound_of_continuousOn hq
  refine ⟨l,L,max 0 d,max 0 F,hl,hL,le_max_left _ _,le_max_left _ _,?_⟩
  intro U j ho hj hjK
  refine ⟨⟨hl,hL,le_max_left _ _,(ha.comp hj hjK).aestronglyMeasurable ho.measurableSet,
    (hb.comp hj hjK).aestronglyMeasurable ho.measurableSet,?_⟩,
    ⟨le_max_left _ _,(hq.comp hj hjK).aestronglyMeasurable ho.measurableSet,?_⟩⟩
  · filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    exact ⟨(hd _ (hjK hz)).trans (le_max_right _ _), hs _ (hjK hz), hA _ (hjK hz)⟩
  · filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    exact (Real.norm_eq_abs _).symm.trans_le ((hF _ (hjK hz)).trans (le_max_right _ _))

/-- Pointwise divergence equation before testing. -/
structure ClassicalEquation (U : Set (Point n)) (A : Diffusion n) (B : Field n)
    (f w : Scalar n) (g : Field n) : Prop where
  diff : ∀ z ∈ U, DifferentiableAt ℝ w z
  time : ContinuousOn (fun z => fderiv ℝ w z (1,0)) U
  grad : ContinuousOn g U
  represents : ∀ z ∈ U, ∀ v, fderiv ℝ w z (0,v) = ⟪g z, v⟫_ℝ
  fluxDiff : ∀ i, ∀ z ∈ U, DifferentiableAt ℝ (flux A g i) z
  fluxCont : ∀ i, ContinuousOn (fun z => fderiv ℝ (flux A g i) z (0,axis i)) U
  equation : ∀ z ∈ U, fderiv ℝ w z (1,0) =
      (∑ i, fderiv ℝ (flux A g i) z (0,axis i)) + ⟪B z, g z⟫_ℝ + f z

lemma compactHolder (hk : IsCompact K) (ha : ContinuousOn a K)
    (hb : ContinuousOn b K) (hq : ContinuousOn q K)
    (hs : ∀ x ∈ K, ∀ v u, ⟪a x v, u⟫_ℝ = ⟪v, a x u⟫_ℝ)
    (hp : ∀ x ∈ K, ∀ v ≠ 0, 0 < ⟪a x v, v⟫_ℝ)
    {R H : ℝ} (hR : 0 < R) (hH : 0 < H) :
    ∃ α ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∀ (S : Set (Point n)) (w : Scalar n), (∀ x ∈ S, |w x| ≤ H) →
      (∀ x ∈ S, (∀ z ∈ Q R x, |w z| ≤ H) ∧ ContinuousOn w (upToTop (R/2) x) ∧
        ∃ (j : Point n → X) (g : Field n), ContinuousOn j (Q R x) ∧ MapsTo j (Q R x) K ∧
          ClassicalEquation (Q R x) (a ∘ j) (b ∘ j) (q ∘ j) w g) →
      ∀ x ∈ S, ∀ y ∈ S, |w x - w y| ≤ C * parabolicDist x y ^ α := by
  obtain ⟨l,L,d,F,hl,hL,hd,hF,hcoeff⟩ := compactCoefficients hk ha hb hq hs hp
  obtain ⟨α,hα,C,hC,h⟩ := familyHolder n hl hL hd hF hR hH
  refine ⟨α,hα,C,hC,?_⟩
  intro S w hbound hsol
  apply h S w hbound
  intro x hx
  obtain ⟨hw,ht,j,g,hj,hjk,e⟩ := hsol x hx
  have ho : IsOpen (Q R x) := isOpen_Ioo.prod Metric.isOpen_ball
  obtain ⟨hc,hf⟩ := hcoeff _ _ ho hj hjk
  exact ⟨hw,ht,_,_,_,classicalWeak ho hc hf hw e.diff e.time e.grad e.represents
    e.fluxDiff e.fluxCont e.equation⟩

abbrev InverseMetric (n : ℕ) := Space n → Space n →L[ℝ] Space n

def principal (G : InverseMetric n) (z : Space n × ℝ) : Space n →L[ℝ] Space n :=
  (c n * Yamabe.a n * (z.2 ^ p n) ^ ((p n)⁻¹ - 1)) • G z.1

def drift (G : InverseMetric n) (D : Space n → Space n) (z : Space n × ℝ) :=
  principal G z (D z.1)

def source (R₀ : Space n → ℝ) (z : Space n × ℝ) :=
  -p n * c n * R₀ z.1 * z.2

def graphValue (v : Scalar n) (z : Point n) : Space n × ℝ := (z.2, v z)

def power (v : Scalar n) : Scalar n := fun z => v z ^ p n

def ChartEquation (G : InverseMetric n) (D : Space n → Space n) (R₀ : Space n → ℝ)
    (v : Scalar n) (U : Set (Point n)) : Prop :=
  ∃ g, ClassicalEquation U (principal G ∘ graphValue v) (drift G D ∘ graphValue v)
    (source R₀ ∘ graphValue v) (power v) g

lemma yamabeHolder {G : InverseMetric n} {D : Space n → Space n} {R₀ : Space n → ℝ}
    {W : Set (Space n)} (hn : 3 ≤ n)
    (hk : IsCompact W) (hG : ContinuousOn G W) (hD : ContinuousOn D W)
    (hR₀ : ContinuousOn R₀ W)
    (hs : ∀ x ∈ W, ∀ v u, ⟪G x v, u⟫_ℝ = ⟪v, G x u⟫_ℝ)
    (hp : ∀ x ∈ W, ∀ v ≠ 0, 0 < ⟪G x v, v⟫_ℝ)
    {lo hi R : ℝ} (hl : 0 < lo) (hh : lo ≤ hi) (hR : 0 < R) :
    ∃ α ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∀ (S : Set (Point n)) (v : Scalar n), (∀ x ∈ S, v x ∈ Icc lo hi) →
      (∀ x ∈ S, (∀ z ∈ Q R x, z.2 ∈ W ∧ v z ∈ Icc lo hi) ∧
        ContinuousOn v (Q R x) ∧ ContinuousOn v (upToTop (R/2) x) ∧
        ChartEquation G D R₀ v (Q R x)) →
      ∀ x ∈ S, ∀ y ∈ S, |v x - v y| ≤ C * parabolicDist x y ^ α := by
  let K := W ×ˢ Icc lo hi
  have hpn : 0 < p n := div_pos (by positivity) (dimPos hn)
  have hc : 0 < c n := div_pos (dimPos hn) (by norm_num)
  have ha : 0 < Yamabe.a n := by
    have ht := dimPos hn
    exact div_pos (mul_pos (by norm_num) (by linarith)) ht
  have hfst : MapsTo Prod.fst K W := fun _ h => h.1
  have hw (z) (hz : z ∈ K) := Real.rpow_pos_of_pos (hl.trans_le hz.2.1) (p n)
  have hA : ContinuousOn (principal G) K := by
    unfold principal
    exact (continuousOn_const.mul
      ((continuousOn_snd.rpow_const (fun _ _ => .inr hpn.le)).rpow_const
        (fun z hz => .inl (hw z hz).ne'))).smul (hG.comp continuousOn_fst hfst)
  have hB : ContinuousOn (drift G D) K :=
    hA.clm_apply (hD.comp continuousOn_fst hfst)
  have hq : ContinuousOn (source R₀) K :=
    (continuousOn_const.mul (hR₀.comp continuousOn_fst hfst)).mul continuousOn_snd
  have hsym (z) (hz : z ∈ K) (v u : Space n) :
      ⟪principal G z v, u⟫_ℝ = ⟪v, principal G z u⟫_ℝ := by
    simp only [principal, ContinuousLinearMap.smul_apply, real_inner_smul_left,
      real_inner_smul_right, hs _ hz.1]
  have hpos (z) (hz : z ∈ K) (v : Space n) (hv : v ≠ 0) :
      0 < ⟪principal G z v,v⟫_ℝ := by
    rw [principal, ContinuousLinearMap.smul_apply, real_inner_smul_left]
    exact mul_pos (mul_pos (mul_pos hc ha) (Real.rpow_pos_of_pos (hw z hz) _)) (hp _ hz.1 v hv)
  obtain ⟨α,hα,C,hC,h⟩ := compactHolder (hk.prod isCompact_Icc) hA hB hq hsym hpos
    hR (Real.rpow_pos_of_pos (hl.trans_le hh) (p n))
  obtain ⟨L,hL,hLip⟩ := powerLip (hi := hi ^ p n) (Real.rpow_pos_of_pos hl (p n)) (p n)⁻¹
  refine ⟨α,hα,L*C,mul_pos hL hC,?_⟩
  intro S v hv he
  have hval (z) (hz : v z ∈ Icc lo hi) : power v z ∈ Icc (lo ^ p n) (hi ^ p n) :=
    ⟨Real.rpow_le_rpow hl.le hz.1 hpn.le,Real.rpow_le_rpow (hl.le.trans hz.1) hz.2 hpn.le⟩
  have hbound (z) (hz : v z ∈ Icc lo hi) : |power v z| ≤ hi ^ p n := by
    rw [abs_of_pos (show 0 < power v z from Real.rpow_pos_of_pos (hl.trans_le hz.1) _)]
    exact (hval z hz).2
  have hest := h S (power v) (fun z hz => hbound z (hv z hz)) (by
    intro x hx
    obtain ⟨hsub,hd,ht,g,hg⟩ := he x hx
    exact ⟨fun z hz => hbound z (hsub z hz).2, ht.rpow_const (fun _ _ => .inr hpn.le),
      graphValue v,g,continuousOn_snd.prodMk hd,fun z hz => hsub z hz,hg⟩)
  intro x hx y hy
  have hxy := hLip _ (hval _ (hv _ hx)) _ (hval _ (hv _ hy))
  simp only [power, Real.rpow_rpow_inv (hl.le.trans (hv x hx).1) hpn.ne',
    Real.rpow_rpow_inv (hl.le.trans (hv y hy).1) hpn.ne'] at hxy
  rw [mul_assoc]
  exact hxy.trans (mul_le_mul_of_nonneg_left (hest x hx y hy) hL.le)

lemma ChartEquation.mono {G : InverseMetric n} {D : Space n → Space n}
    {R₀ : Space n → ℝ} {v : Scalar n} {V : Set (Point n)}
    (h : ChartEquation G D R₀ v U) (hs : V ⊆ U) : ChartEquation G D R₀ v V := by
  obtain ⟨g,hg⟩ := h
  exact ⟨g,fun z hz => hg.diff z (hs hz),hg.time.mono hs,hg.grad.mono hs,
    fun z hz => hg.represents z (hs hz),fun i z hz => hg.fluxDiff i z (hs hz),
    fun i => (hg.fluxCont i).mono hs,fun z hz => hg.equation z (hs hz)⟩

/-- Uniform delayed estimates on a compact part of an open chart, with
no dependence on the length of the interval or its terminal time. -/
lemma slabHolder {G : InverseMetric n} {D : Space n → Space n} {R₀ : Space n → ℝ}
    {W J : Set (Space n)} (hn : 3 ≤ n)
    (ho : IsOpen W) (hk : IsCompact J) (hj : J ⊆ W)
    (hG : ContinuousOn G W) (hD : ContinuousOn D W)
    (hR₀ : ContinuousOn R₀ W)
    (hs : ∀ x ∈ W, ∀ v u, ⟪G x v, u⟫_ℝ = ⟪v, G x u⟫_ℝ)
    (hp : ∀ x ∈ W, ∀ v ≠ 0, 0 < ⟪G x v, v⟫_ℝ)
    {lo hi δ : ℝ} (hl : 0 < lo) (hh : lo ≤ hi) (hδ : 0 < δ) :
    ∃ α ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∀ (T : ℝ) (v : Scalar n), ContinuousOn v (Icc 0 T ×ˢ W) →
      (∀ z ∈ Icc 0 T ×ˢ W, v z ∈ Icc lo hi) →
      ChartEquation G D R₀ v (Ioo 0 T ×ˢ W) →
      ∀ x ∈ Icc δ T ×ˢ J, ∀ y ∈ Icc δ T ×ˢ J,
        |v x - v y| ≤ C * parabolicDist x y ^ α := by
  obtain ⟨K,hK,hJK,hKW⟩ := exists_compact_between hk ho hj
  obtain ⟨r,hr,hrK⟩ := hk.exists_cthickening_subset_open isOpen_interior hJK
  let R := min r (Real.sqrt δ)
  have hR : 0 < R := lt_min hr (Real.sqrt_pos.mpr hδ)
  have hr' : R ≤ r := min_le_left _ _
  have hd : R^2 ≤ δ := (pow_le_pow_left₀ hR.le
    (show R ≤ Real.sqrt δ from min_le_right _ _) 2).trans_eq (Real.sq_sqrt hδ.le)
  obtain ⟨α,hα,C,hC,h⟩ := yamabeHolder hn hK (hG.mono hKW) (hD.mono hKW)
    (hR₀.mono hKW) (fun x hx => hs x (hKW hx)) (fun x hx => hp x (hKW hx)) hl hh hR
  refine ⟨α,hα,C,hC,?_⟩
  intro T v hv hb he
  apply h _ v (fun z hz => hb z ⟨⟨hδ.le.trans hz.1.1,hz.1.2⟩,hj hz.2⟩)
  intro x hx
  have hx0 : R^2 ≤ x.1 := hd.trans hx.1.1
  have hball : Metric.ball x.2 R ⊆ K := by
    intro y hy
    exact interior_subset (hrK (Metric.mem_cthickening_of_dist_le y x.2 r J hx.2
      ((Metric.mem_ball.mp hy).le.trans hr')))
  have hQ : Q R x ⊆ Ioo 0 T ×ˢ W :=
    Set.prod_mono (Ioo_subset_Ioo (sub_nonneg.mpr hx0) hx.1.2) (hball.trans hKW)
  have hQ' := hQ.trans (Set.prod_mono Ioo_subset_Icc_self (Subset.refl W))
  refine ⟨fun z hz => ⟨hball hz.2,hb z (hQ' hz)⟩,hv.mono hQ',hv.mono ?_,he.mono hQ⟩
  have h2 := half_lt_self hR
  have h0 := (pow_le_pow_left₀ (half_pos hR).le h2.le 2).trans hx0
  intro y hy
  exact ⟨⟨(sub_nonneg.mpr h0).trans hy.1.1.le,hy.1.2.trans hx.1.2⟩,
    hKW (hball (Metric.ball_subset_ball h2.le hy.2))⟩

end IndexGeometry.GEO12.Yamabe.Chart

namespace IndexGeometry.GEO12.Yamabe.Coordinates
open Geometry Sobolev WeakEmbedding TensorCalculus Transport.Native
open WeakCylinders (Space)
open TruncationEnergy (axis)
open scoped _root_.Manifold ContDiff InnerProductSpace Topology
variable {M : Manifold} (G : RiemannianMetric M) (z : M)

def coordinate (i : Fin M.dim) : M → ℝ := fun y => chart z y i

lemma coordinate_smooth (i : Fin M.dim) :
    ScalarOn M (chart z).source (coordinate z i) := by
  have h : ContDiff ℝ ∞ (fun p : X M => p i) := (ContinuousLinearMap.proj i : X M →L[ℝ] ℝ).contDiff
  unfold coordinate
  rw [chart,extChartAt_source]
  exact h.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt

lemma duality {x : M} (hx : x ∈ (chart z).source) (i j : Fin M.dim) :
    d (coordinate z i) x (coordField z j x) = if i = j then 1 else 0 := by
  let L : X M →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he := Conformal.d_pull hx j L.contDiff
  rw [L.hasFDerivAt.fderiv] at he
  change d (coordinate z i) x (coordField z j x) = (Pi.single j 1 : X M) i at he
  simpa [Pi.single_apply,eq_comm] using he

lemma expand {x : M} (hx : x ∈ (chart z).source) (v : Tangent M x) :
    (∑ i, d (coordinate z i) x v • coordField z i x) = v := by
  have e (i) : (mvfderiv M.model (coordinate z i) x).toLinearMap = (coordinateFrame z x).coord i := by
    apply (coordinateFrame z x).ext
    intro j
    change d (coordinate z i) x (coordinateFrame z x j) = _
    rw [Module.Basis.coord_apply,Module.Basis.repr_self,Conformal.frame_coord hx,duality z hx]
    simp [Finsupp.single_apply,eq_comm]
  change (∑ i, (mvfderiv M.model (coordinate z i) x).toLinearMap v • coordField z i x) = v
  simp_rw [e,Module.Basis.coord_apply,← Conformal.frame_coord hx]
  exact (coordinateFrame z x).sum_repr v

def dual (i : Fin M.dim) := Geometry.gradient G (coordinate z i)

lemma dual_smooth (i : Fin M.dim) : VectorFieldOn M (chart z).source (dual G z i) := by
  apply smooth_of_metric G (isOpen_extChartAt_source z)
  intro V ho hV Z hZ
  simp only [dual,Conformal.grad_pair]
  exact directional_smooth ho ((coordinate_smooth z i).mono hV) hZ

def raise (x : M) (u : Space M.dim) : Tangent M x := ∑ i, u i • dual G z i x

lemma raise_pair (x : M) (u : Space M.dim) (v : Tangent M x) :
    G.g x v (raise G z x u) = ∑ i, u i * d (coordinate z i) x v := by
  simp only [raise,dual,map_sum,map_smul,smul_eq_mul,Conformal.grad_pair]

lemma raise_ne {x : M} (hx : x ∈ (chart z).source) {u : Space M.dim} (hu : u ≠ 0) :
    raise G z x u ≠ 0 := by
  intro h
  apply hu
  ext i
  have h' := raise_pair G z x u (coordField z i x)
  simpa [h,duality z hx] using h'.symm

def entry (i j : Fin M.dim) (x : M) := G.g x (dual G z i x) (dual G z j x)

lemma entry_smooth (i j : Fin M.dim) : ScalarOn M (chart z).source (entry G z i j) :=
  G.smooth _ (isOpen_extChartAt_source z) _ _ (dual_smooth G z i) (dual_smooth G z j)

def inverseAt (x : M) : Space M.dim →L[ℝ] Space M.dim :=
  ∑ i, ∑ j, entry G z i j x • (innerSL ℝ (axis j)).smulRight (axis i)

lemma inverse_pair (x : M) (u v : Space M.dim) :
    ⟪inverseAt G z x u,v⟫_ℝ = G.g x (raise G z x v) (raise G z x u) := by
  simp only [inverseAt,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,sum_inner,real_inner_smul_left,
    axis,EuclideanSpace.basisFun_inner,raise,map_sum,LinearMap.sum_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul,entry,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma inverse_symm (x : M) (u v : Space M.dim) :
    ⟪inverseAt G z x u,v⟫_ℝ = ⟪u,inverseAt G z x v⟫_ℝ := by
  rw [real_inner_comm (inverseAt G z x v) u,inverse_pair,inverse_pair,G.symm]

lemma inverse_positive {x : M} (hx : x ∈ (chart z).source) (u : Space M.dim) (hu : u ≠ 0) :
    0 < ⟪inverseAt G z x u,u⟫_ℝ := by
  rw [inverse_pair]
  exact G.positive _ _ (raise_ne G z hx hu)

lemma inverse_continuous : ContinuousOn (inverseAt G z) (chart z).source := by
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  exact (entry_smooth G z i j).continuousOn.smul continuousOn_const

lemma raise_gradient {x : M} (hx : x ∈ (chart z).source) {f : M → ℝ}
    (u : Space M.dim) (hu : ∀ i, u i = d f x (coordField z i x)) :
    raise G z x u = Geometry.gradient G f x := by
  apply metric_ext G x
  intro i
  rw [raise_pair,Conformal.grad_pair]
  have h := congrArg (mvfderiv M.model f x) (expand z hx (basis x i))
  rw [map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  simp_rw [hu]
  exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h

lemma inverse_flux {x : M} (hx : x ∈ (chart z).source) {f : M → ℝ}
    (u : Space M.dim) (hu : ∀ i, u i = d f x (coordField z i x)) (i : Fin M.dim) :
    ⟪inverseAt G z x u,axis i⟫_ℝ = d (coordinate z i) x (Geometry.gradient G f x) := by
  rw [inverse_pair,raise_gradient G z hx u hu,G.symm,raise_pair]
  simp [axis,EuclideanSpace.basisFun_apply,PiLp.single_apply]

lemma expand_flux {x : M} (hx : x ∈ (chart z).source) {f : M → ℝ}
    (u : Space M.dim) (hu : ∀ i, u i = d f x (coordField z i x)) (k : ℝ) :
    (∑ i, ⟪(k • inverseAt G z x) u,axis i⟫_ℝ • coordField z i x) =
      k • Geometry.gradient G f x := by
  simp_rw [ContinuousLinearMap.smul_apply,real_inner_smul_left,inverse_flux G z hx u hu,
    mul_smul,← Finset.smul_sum,expand z hx]

/-- Divergence of the coordinate fields. By Conformal.div_coord this is the
coordinate differential of log density. This formulation only uses the metric. -/
def densityDerivative (x : M) : Space M.dim :=
  WithLp.toLp 2 (fun i => divergence G (coordField z i) x)

lemma divSmooth {Y : TangentField M} (hX : VectorFieldOn M (chart z).source Y) :
    ScalarOn M (chart z).source (divergence G Y) := by
  classical
  let U := (chart z).source
  have ho : IsOpen U := isOpen_extChartAt_source z
  let B : BilinearField M := fun x =>
    if h : x ∈ U then (G.g x).comp (leviLinear G (diff_of_smooth ho h hX)) else 0
  have hB : bilinearOn U B := by
    intro V hv hs Y Z hy hz
    apply (G.smooth V hv _ _ (nabla_smooth G hv hy (hX.mono hs)) hz).congr
    intro x hx
    dsimp only [B]
    rw [dif_pos (hs hx)]
    rfl
  apply (contraction_smooth G B ho hB).congr
  intro x hx
  unfold contraction
  dsimp only [B]
  rw [dif_pos (show x ∈ U from hx)]
  rfl

lemma densityDerivative_smooth (i : Fin M.dim) :
    ScalarOn M (chart z).source (fun x => densityDerivative G z x i) :=
  divSmooth G z (extend_smooth z (basis z i))

lemma densityDerivative_continuous :
    ContinuousOn (densityDerivative G z) (chart z).source := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M.dim => ℝ)).symm.continuous.comp_continuousOn
  exact continuousOn_pi.mpr fun i => (densityDerivative_smooth G z i).continuousOn

lemma divergence_coordinates {x : M} (hx : x ∈ (chart z).source)
    (F : M → Space M.dim)
    (hf : ∀ i, DiffScalar x (fun y => ⟪F y, axis i⟫_ℝ)) :
    divergence G (∑ i, (fun y => ⟪F y, axis i⟫_ℝ) • coordField z i) x =
      (∑ i, d (fun y => ⟪F y, axis i⟫_ℝ) x (coordField z i x)) +
        ⟪F x, densityDerivative G z x⟫_ℝ := by
  have hX (i : Fin M.dim) : DiffField x (coordField z i) :=
    diff_of_smooth (isOpen_extChartAt_source z) hx (extend_smooth z (basis z i))
  have h (i) : DiffField x ((fun y => ⟪F y, axis i⟫_ℝ) • coordField z i) :=
    (hf i).smul_section (hX i)
  rw [(divergenceSum G x _ h Finset.univ).2,
    ← (EuclideanSpace.basisFun (Fin M.dim) ℝ).sum_inner_mul_inner, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Conformal.div_mul G (hf i) (hX i),EuclideanSpace.basisFun_inner]
  rfl

open WeakCylinders (Point Scalar)
open Set

def euclid (M : Manifold) : X M ≃L[ℝ] Space M.dim :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M.dim => ℝ)).symm

def region : Set (Space M.dim) := (euclid M).symm ⁻¹' (chart z).target

def back (y : Space M.dim) := (chart z).symm ((euclid M).symm y)

lemma back_maps : MapsTo (back z) (region z) (chart z).source :=
  fun _ hy => (chart z).map_target hy

lemma back_continuous : ContinuousOn (back z) (region z) :=
  (continuousOn_extChartAt_symm z).comp (euclid M).symm.continuous.continuousOn
    (fun _ hy => hy)

lemma targetOpen (hc : Closed M) : IsOpen (chart z).target := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  let x := (chart z).symm y
  have hx : x ∈ (chart z).source := (chart z).map_target hy
  have hi : M.model.IsInteriorPoint x := by
    rcases M.model.isInteriorPoint_or_isBoundaryPoint x with hi|hi
    · exact hi
    · have hb : x ∈ M.model.boundary M := hi
      rw [hc.2] at hb
      contradiction
  have ht : chart z x ∈ interior (chart z).target :=
    (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := M.model) (n := ∞)
      (by simp) (chart_mem_atlas _ z) (by simpa only [chart,extChartAt_source] using hx)).mp hi
  rw [show chart z x = y from (chart z).right_inv hy] at ht
  exact mem_interior_iff_mem_nhds.mp ht

def pull (v : ℝ → M → ℝ) : Scalar M.dim := fun p => v p.1 (back z p.2)

def localEquation (v : ℝ → M → ℝ) (T : ℝ) : Prop :=
  Chart.ChartEquation (inverseAt G z ∘ back z) (densityDerivative G z ∘ back z)
    (scalar G ∘ back z) (pull z v) (Ioo 0 T ×ˢ region z)

lemma coordinateHolder (hc : Closed M) (hn : 3 ≤ M.dim)
    {J : Set (X M)} (hk : IsCompact J) (hj : J ⊆ (chart z).target)
    {lo hi δ : ℝ} (hl : 0 < lo) (hh : lo ≤ hi) (hδ : 0 < δ) :
    ∃ α ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∀ (T : ℝ) (v : ℝ → M → ℝ),
      ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Icc 0 T ×ˢ univ) →
      (∀ t ∈ Icc 0 T, ∀ x, v t x ∈ Icc lo hi) → localEquation G z v T →
      ∀ t ∈ Icc δ T, ∀ s ∈ Icc δ T, ∀ x ∈ J, ∀ y ∈ J,
        |v t ((chart z).symm x) - v s ((chart z).symm y)| ≤
          C * (dist x y + Real.sqrt |t-s|) ^ α := by
  have ho : IsOpen (region z) := (targetOpen z hc).preimage (euclid M).symm.continuous
  have hs : euclid M '' J ⊆ region z := by
    rintro _ ⟨x,hx,rfl⟩
    change (euclid M).symm (euclid M x) ∈ (chart z).target
    simpa using hj hx
  obtain ⟨α,hα,C,hC,h⟩ := Chart.slabHolder hn ho (hk.image (euclid M).continuous) hs
    ((inverse_continuous G z).comp (back_continuous z) (back_maps z))
    ((densityDerivative_continuous G z).comp (back_continuous z) (back_maps z))
    ((Conformal.scalar_smooth G).continuousOn.comp (back_continuous z) (fun _ _ => mem_univ _))
    (fun y _ => inverse_symm G z (back z y))
    (fun _ hy => inverse_positive G z (back_maps z hy)) hl hh hδ
  let L := max 1 ‖(euclid M).toContinuousLinearMap‖
  have hL : 1 ≤ L := le_max_left _ _
  have hLp := zero_lt_one.trans_le hL
  refine ⟨α,hα,C*L^α,by positivity,?_⟩
  intro T v hv hb he t ht s htt x hx y hy
  have hpull : ContinuousOn (pull z v) (Icc 0 T ×ˢ region z) :=
    hv.comp (continuousOn_fst.prodMk ((back_continuous z).comp continuousOn_snd (fun _ h => h.2)))
      (fun _ h => ⟨h.1,mem_univ _⟩)
  have e := h T (pull z v) hpull (fun _ h => hb _ h.1 _) he
    (t,euclid M x) ⟨ht,mem_image_of_mem _ hx⟩ (s,euclid M y) ⟨htt,mem_image_of_mem _ hy⟩
  simp only [pull,back,ContinuousLinearEquiv.symm_apply_apply,
    Specs.IndexGeometry.GEO12.parabolicDist,Real.dist_eq] at e
  refine e.trans ?_
  rw [mul_assoc,← Real.mul_rpow hLp.le (by positivity)]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.rpow_le_rpow (le_trans dist_nonneg (le_max_right _ _)) _ hα.1.le
  apply max_le
  · exact (le_add_of_nonneg_left dist_nonneg).trans
      (le_mul_of_one_le_left (by positivity) hL)
  · have hd : dist (euclid M x) (euclid M y) ≤ L * dist x y := by
      rw [dist_eq_norm,dist_eq_norm,← map_sub]
      exact ((euclid M).toContinuousLinearMap.le_opNorm (x-y)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    exact hd.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hLp.le)

open TruncationEnergy (spatialGrad flux)
open private spaceEq from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpatialTimeDerivative

lemma back_smooth :
    ContMDiffOn 𝓘(ℝ, Space M.dim) M.model ∞ (back z) (region z) :=
  (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) z).comp
    (euclid M).symm.contDiff.contMDiff.contMDiffOn (fun _ h => h)

lemma pull_smooth {v : ℝ → M → ℝ} {I : Set ℝ} (h : Joint I v) :
    ContDiffOn ℝ ∞ (pull z v) (I ×ˢ region z) := by
  have hf : ContMDiffOn 𝓘(ℝ,Point M.dim) 𝓘(ℝ,ℝ) ∞ Prod.fst (I ×ˢ region z) :=
    contDiffOn_fst.contMDiffOn
  have hs : ContMDiffOn 𝓘(ℝ,Point M.dim) 𝓘(ℝ,Space M.dim) ∞ Prod.snd (I ×ˢ region z) :=
    contDiffOn_snd.contMDiffOn
  apply contMDiffOn_iff_contDiffOn.mp
  exact h.comp (hf.prodMk ((back_smooth z).comp hs (fun _ hz => hz.2)))
    (fun _ hz => ⟨hz.1,mem_univ _⟩)

lemma inverse_smooth : ContDiffOn ℝ ∞ (inverseAt G z ∘ back z) (region z) := by
  unfold Function.comp inverseAt
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  exact (contMDiffOn_iff_contDiffOn.mp
    ((entry_smooth G z i j).comp (back_smooth z) (back_maps z))).smul contDiffOn_const

lemma grad_apply {n : ℕ} (w : Scalar n) (y : Point n) (v : Space n) :
    fderiv ℝ w y (0,v) = ⟪spatialGrad w y,v⟫_ℝ := by
  rw [spatialGrad,InnerProductSpace.toDual_symm_apply]
  rfl

lemma grad_smooth {n : ℕ} {U : Set (Point n)} {w : Scalar n} (ho : IsOpen U)
    (hw : ContDiffOn ℝ ∞ w U) : ContDiffOn ℝ ∞ (spatialGrad w) U := by
  apply (InnerProductSpace.toDual ℝ (Space n)).symm.contDiff.comp_contDiffOn
  exact (hw.fderiv_of_isOpen ho (by simp)).clm_comp contDiffOn_const

def diffusion (v : Scalar M.dim) :=
  Chart.principal (inverseAt G z ∘ back z) ∘ Chart.graphValue v

lemma diffusion_smooth {v : Scalar M.dim} {I : Set ℝ}
    (hv : ContDiffOn ℝ ∞ v (I ×ˢ region z)) (hp : ∀ y ∈ I ×ˢ region z, 0 < v y) :
    ContDiffOn ℝ ∞ (diffusion G z v) (I ×ˢ region z) := by
  have hw : ContDiffOn ℝ ∞ (Chart.power v) (I ×ˢ region z) :=
    hv.rpow_const_of_ne (fun y hy => (hp y hy).ne')
  exact (contDiffOn_const.mul (hw.rpow_const_of_ne
      (fun y hy => (Real.rpow_pos_of_pos (hp y hy) (p M.dim)).ne'))).smul
    ((inverse_smooth G z).comp contDiffOn_snd (fun _ h => h.2))

lemma spaceDerivative {F : Scalar M.dim} {t : ℝ} {x : M} (hx : x ∈ (chart z).source)
    (hd : DifferentiableAt ℝ F (t,euclid M (chart z x))) (i : Fin M.dim) :
    d (fun y => F (t,euclid M (chart z y))) x (coordField z i x) =
      fderiv ℝ F (t,euclid M (chart z x)) (0,axis i) := by
  let L := (ContinuousLinearMap.fst ℝ ℝ (X M)).prod
    ((euclid M).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (X M)))
  have h := hd.hasFDerivAt.comp (t,chart z x) L.hasFDerivAt
  have he := spaceEq (I := univ) (mem_univ t) hx h.hasFDerivWithinAt
    (R := fun y => F (t,euclid M (chart z y))) Filter.EventuallyEq.rfl (coordField z i x)
  have e : components z x (coordField z i x) = components z z (basis z i) :=
    ((isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mp rfl).symm
  rw [e,coord_basis,Pi.basisFun_apply] at he
  have heq : euclid M (Pi.single i 1) = axis i := by
    ext j
    simp [euclid,axis,EuclideanSpace.basisFun_apply,PiLp.single_apply,Pi.single_apply]
  rw [he,← heq]
  rfl

def point (t : ℝ) (x : M) : Point M.dim := (t,euclid M (chart z x))

lemma point_mem {x : M} (hx : x ∈ (chart z).source) :
    euclid M (chart z x) ∈ region z := by
  change (euclid M).symm (euclid M (chart z x)) ∈ (chart z).target
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (chart z).map_source hx

lemma point_back {x : M} (hx : x ∈ (chart z).source) :
    back z (euclid M (chart z x)) = x := by
  rw [back,ContinuousLinearEquiv.symm_apply_apply,(chart z).left_inv hx]

lemma back_point {y : Space M.dim} (hy : y ∈ region z) (t : ℝ) :
    point z t (back z y) = (t,y) := by
  change (euclid M).symm y ∈ (chart z).target at hy
  rw [point,back,(chart z).right_inv hy,ContinuousLinearEquiv.apply_symm_apply]

lemma point_diff {x : M} (hx : x ∈ (chart z).source) (t : ℝ) :
    MDifferentiableAt M.model 𝓘(ℝ, Point M.dim) (point z t) x := by
  have hm : MDifferentiableAt M.model 𝓘(ℝ, X M) (chart z) x :=
    mdifferentiableAt_extChartAt (by simpa [chart] using hx)
  exact mdifferentiableAt_const.prodMk_space
    ((euclid M).differentiable.comp_mdifferentiableAt hm)

lemma grad_coord {t : ℝ} {x : M} (hx : x ∈ (chart z).source) (v : ℝ → M → ℝ)
    (hd : DifferentiableAt ℝ (pull z v) (point z t x)) (i : Fin M.dim) :
    spatialGrad (pull z v) (point z t x) i = d (v t) x (coordField z i x) := by
  have he : v t =ᶠ[𝓝 x] fun y => pull z v (point z t y) := by
    filter_upwards [(isOpen_extChartAt_source z).mem_nhds hx] with y hy
    simp only [pull,point,point_back z hy]
  rw [d_congr he]
  unfold point
  rw [spaceDerivative z hx hd i,grad_apply]
  exact (EuclideanSpace.inner_basisFun_real _ _ i).symm

lemma divergence_transfer {t : ℝ} {x : M} (hx : x ∈ (chart z).source)
    {w : ℝ → M → ℝ} {A : WeakCylinders.Diffusion M.dim} {k : M → ℝ}
    (hA : ∀ y ∈ (chart z).source, A (point z t y) = k y • inverseAt G z y)
    (hw : ∀ y ∈ (chart z).source, DifferentiableAt ℝ (pull z w) (point z t y))
    (hd : ∀ i, DifferentiableAt ℝ (flux A (spatialGrad (pull z w)) i) (point z t x)) :
    let g := spatialGrad (pull z w)
    let y := point z t x
    divergence G (k • Geometry.gradient G (w t)) x =
      (∑ i, fderiv ℝ (flux A g i) y (0,axis i)) +
        ⟪A y (densityDerivative G z x),g y⟫_ℝ := by
  intro g y
  let F := fun u => A (point z t u) (g (point z t u))
  have hf (i) : DiffScalar x (fun u => ⟪F u,axis i⟫_ℝ) :=
    (hd i).comp_mdifferentiableAt (point_diff z hx t)
  have he : k • Geometry.gradient G (w t) =ᶠ[𝓝 x]
      ∑ i, (fun u => ⟪F u,axis i⟫_ℝ) • coordField z i := by
    filter_upwards [(isOpen_extChartAt_source z).mem_nhds hx] with u hu
    let L : TangentField M →ₗ[ℝ] Tangent M u := LinearMap.proj u
    change _ = L (∑ i, (fun u => ⟪F u,axis i⟫_ℝ) • coordField z i)
    rw [map_sum]
    simp only [L,LinearMap.proj_apply,Pi.smul_apply',F,hA u hu]
    exact (expand_flux G z hu _ (grad_coord z hu w (hw u hu)) (k u)).symm
  refine (Conformal.div_congr G he).trans ((divergence_coordinates G z hx F hf).trans ?_)
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => spaceDerivative z hx (hd i) i)
  · change ⟪A (point z t x) (g y),densityDerivative G z x⟫_ℝ =
      ⟪A (point z t x) (densityDerivative G z x),g y⟫_ℝ
    rw [hA x hx,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      real_inner_smul_left,real_inner_smul_left,inverse_symm G z x,real_inner_comm]

lemma localEquation_of_power (hc : Closed M) (hn : 3 ≤ M.dim)
    {T : ℝ} {v : ℝ → M → ℝ} (hv : Joint (Ioo 0 T) v)
    (hp : ∀ t ∈ Ioo 0 T, ∀ x, 0 < v t x)
    (hd : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => v r x ^ p M.dim)
      (p M.dim * c M.dim * (a M.dim * laplacian G (v t) x -
        scalar G x * v t x)) t) : localEquation G z v T := by
  let U := Ioo 0 T ×ˢ region z
  have ho : IsOpen U := isOpen_Ioo.prod ((targetOpen z hc).preimage (euclid M).symm.continuous)
  let w := fun t x => v t x ^ p M.dim
  let W := pull z w
  let A := diffusion G z (pull z v)
  let g := spatialGrad W
  have hV := pull_smooth z hv
  have hvp (y) (hy : y ∈ U) : 0 < pull z v y := hp _ hy.1 _
  have hW : ContDiffOn ℝ ∞ W U := hV.rpow_const_of_ne (fun y hy => (hvp y hy).ne')
  have hA : ContDiffOn ℝ ∞ A U := diffusion_smooth G z hV hvp
  have hg : ContDiffOn ℝ ∞ g U := grad_smooth ho hW
  have hfl (i) : ContDiffOn ℝ ∞ (flux A g i) U := (hA.clm_apply hg).inner ℝ contDiffOn_const
  have hwd (y) (hy : y ∈ U) := (hW.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
  have hfd (i) (y) (hy : y ∈ U) := ((hfl i).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
  refine ⟨g,hwd,(hW.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply continuousOn_const,
    hg.continuousOn,fun y _ => grad_apply W y, hfd,
    fun i => ((hfl i).continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply continuousOn_const,?_⟩
  rintro ⟨t,y⟩ hy
  have ht := hy.1
  let x := back z y
  have hx : x ∈ (chart z).source := back_maps z hy.2
  let k := fun u => c M.dim * a M.dim * w t u ^ ((p M.dim)⁻¹ - 1)
  have ha (u) (hu : u ∈ (chart z).source) : A (point z t u) = k u • inverseAt G z u := by
    simp only [A,diffusion,Function.comp_apply,Chart.principal,Chart.graphValue,pull,
      point,point_back z hu,k,w]
  have hpt : point z t x = (t,y) := back_point z hy.2 t
  have e := divergence_transfer G z (w := w) hx ha
    (fun u hu => hwd _ ⟨ht,point_mem z hu⟩) (fun i => hfd i _ ⟨ht,point_mem z hx⟩)
  dsimp only at e
  rw [hpt] at e
  have hs : ScalarOn M univ (v t) :=
    hv.comp (f := fun u : M => (t,u)) (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun u hu => ⟨ht,hu⟩)
  have htime := (hwd _ hy).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
  have hr := (divergenceForm G hn hs (hp t ht) x
    (hd t ht x).hasDerivWithinAt).hasDerivAt (Filter.univ_mem : (univ : Set ℝ) ∈ 𝓝 t)
  have hpp : p M.dim ≠ 0 := (div_pos (by positivity) (dimPos hn) : 0 < p M.dim).ne'
  dsimp only at hr
  rw [Real.rpow_rpow_inv (hp t ht x).le hpp] at hr
  change fderiv ℝ W (t,y) (1,0) = (∑ i, fderiv ℝ (flux A g i) (t,y) (0,axis i)) +
    ⟪A (t,y) (densityDerivative G z x),g (t,y)⟫_ℝ + -p M.dim * c M.dim * scalar G x * v t x
  refine (htime.unique hr).trans ?_
  change divergence G (k • Geometry.gradient G (w t)) x - _ = _
  rw [e]
  ring

end IndexGeometry.GEO12.Yamabe.Coordinates

namespace IndexGeometry.GEO12.Yamabe
open Geometry Set
open scoped _root_.Manifold ContDiff Topology
variable {M : Manifold} {P : ChartPartition M} {I : Set ℝ}
  {g₀ : RiemannianMetric M} {g : ℝ → RiemannianMetric M} {u : ℝ → M → ℝ}

lemma jointAt {v : ℝ → M → ℝ} (h : Joint I v) (x : M) :
    ContDiffOn ℝ ∞ (fun t => v t x) I := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact h.comp (f := fun t : ℝ => (t,x)) (contMDiffOn_id.prodMk contMDiffOn_const)
    (fun t ht => ⟨ht,mem_univ _⟩)

lemma meanSmooth (hg : flow P I g₀ g) (hu : factor I g₀ g u) (x : M) :
    ContDiffOn ℝ ∞ (fun t => c M.dim * r P (g t)) I := by
  have hi := convex_iff_ordConnected.mpr hg.2.2.2.1
  obtain ⟨t,ht,ht'⟩ := hg.2.2.2.2.2.1
  have hI : I.Nontrivial := ⟨0,hg.2.2.1,t,ht,ht'.ne⟩
  have hd := (factorEquations hg.2.1 hu).mpr (factorPower hg hu)
  have h₁ := jointAt (jointRate (F := u)
    (D := fun t y => -c M.dim * (scalar (g t) y - r P (g t)) * u t y)
    hi hI hu.1 hd) x
  have h₂ := jointAt (jointScalar hi hg.2.1 hu) x
  have h₃ := jointAt (v := u) hu.1 x
  apply ((h₁.div h₃ (fun t h => (hu.2.2 t h x).1.ne')).add
    ((contDiffOn_const (c := c M.dim)).mul h₂)).congr
  intro y hy
  rw [Pi.div_apply,mul_div_cancel_right₀ _ (hu.2.2 y hy x).1.ne']
  ring

lemma inverseClockSmooth {A Z : ℝ} {s τ b : ℝ → ℝ} (n : ℕ)
    (haz : A < Z) (hs : Continuous s) (hm : StrictMono s)
    (hi : Function.LeftInverse τ s) (hd : ∀ t, HasDerivAt τ (speed n b t)⁻¹ (s t))
    (hb : ContDiffOn ℝ ∞ b (Icc A Z)) :
    MapsTo τ (Icc (s A) (s Z)) (Icc A Z) ∧ ContDiffOn ℝ ∞ τ (Icc (s A) (s Z)) := by
  have hmap : MapsTo τ (Icc (s A) (s Z)) (Icc A Z) := by
    rw [← hs.image_Icc_of_strictMono hm]
    rintro _ ⟨t,ht,rfl⟩
    rwa [hi t]
  have hτ (y) (hy : y ∈ Icc (s A) (s Z)) : HasDerivAt τ (speed n b (τ y))⁻¹ y := by
    rw [← hs.image_Icc_of_strictMono hm] at hy
    obtain ⟨t,_,rfl⟩ := hy
    rw [hi t]
    exact hd t
  have hdiff : DifferentiableOn ℝ τ (Icc (s A) (s Z)) :=
    fun y hy => (hτ _ hy).differentiableAt.differentiableWithinAt
  have hsp : ContDiffOn ℝ ∞ (fun t => (speed n b t)⁻¹) (Icc A Z) := by
    unfold speed
    exact (contDiffOn_const.mul hb).exp.inv (fun _ _ => (Real.exp_pos _).ne')
  have hu := uniqueDiffOn_Icc (hm haz)
  refine ⟨hmap,contDiffOn_infty.mpr ?_⟩
  intro k
  induction k with
  | zero => simpa using hdiff.continuousOn
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hu]
    refine ⟨hdiff,by simp,?_⟩
    apply ((contDiffOn_infty.mp hsp k).comp ih hmap).congr
    exact fun y hy => (hτ y hy).hasDerivWithinAt.derivWithin (hu _ hy)

lemma rescaledJoint (hg : flow P I g₀ g) (hu : factor I g₀ g u) (x : M)
    {A Z : ℝ} (haz : A < Z) (hiI : Icc A Z ⊆ I) {s τ b : ℝ → ℝ}
    (hs0 : s A = 0) (hm : StrictMono s) (hi : Function.LeftInverse τ s)
    (hb : ∀ t ∈ Icc A Z, HasDerivAt b (c M.dim * r P (g t)) t)
    (hs : ∀ t, HasDerivAt s (speed M.dim b t) t)
    (hd : ∀ t, HasDerivAt τ (speed M.dim b t)⁻¹ (s t)) :
    Joint (Icc 0 (s Z)) (rescale b u ∘ τ) := by
  have hb' : ContDiffOn ℝ ∞ b (Icc A Z) := by
    apply (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc haz)).mpr
    refine ⟨fun y hy => (hb y hy).differentiableAt.differentiableWithinAt,?_⟩
    apply ((meanSmooth hg hu x).mono hiI).congr
    exact fun y hy => (hb y hy).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc haz y hy)
  have hsc : Continuous s := continuous_iff_continuousAt.mpr fun t => (hs t).continuousAt
  obtain ⟨hmap,hτ⟩ := inverseClockSmooth M.dim haz hsc hm hi hd hb'
  rw [← hs0]
  let J := Icc (s A) (s Z)
  have ht : ContMDiffOn (𝓘(ℝ,ℝ).prod M.model) 𝓘(ℝ,ℝ) ∞
      (fun p : ℝ × M => τ p.1) (J ×ˢ univ) :=
    hτ.contMDiffOn.comp contMDiffOn_fst (fun _ h => h.1)
  have he : ContDiffOn ℝ ∞ (fun t => Real.exp (-b t)) (Icc A Z) := hb'.neg.exp
  exact (he.contMDiffOn.comp ht (fun _ h => hmap h.1)).mul
    (hu.1.comp (ht.prodMk contMDiffOn_snd) (fun _ h => ⟨hiI (hmap h.1),h.2⟩))

open Sobolev

lemma normalizedHolder (G : RiemannianMetric M) (z : M)
    (hc : Closed M) (hn : 3 ≤ M.dim)
    {J : Set (X M)} (hk : IsCompact J) (hj : J ⊆ (chart z).target)
    {lo hi δ : ℝ} (hl : 0 < lo) (hh : lo ≤ hi) (hδ : 0 < δ) :
    ∃ α ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∀ (T : ℝ) (v : ℝ → M → ℝ), Joint (Icc 0 T) v →
      (∀ t ∈ Icc 0 T, ∀ x, v t x ∈ Icc lo hi) →
      (∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => v r x ^ p M.dim)
        (p M.dim * c M.dim * (a M.dim * laplacian G (v t) x -
          scalar G x * v t x)) (Icc 0 T) t) →
      ∀ t ∈ Icc δ T, ∀ s ∈ Icc δ T, ∀ x ∈ J, ∀ y ∈ J,
        |v t ((chart z).symm x) - v s ((chart z).symm y)| ≤
          C * (dist x y + Real.sqrt |t-s|) ^ α := by
  obtain ⟨α,hα,C,hC,h⟩ := Coordinates.coordinateHolder G z hc hn hk hj hl hh hδ
  refine ⟨α,hα,C,hC,?_⟩
  intro T v hv hb hd
  apply h T v hv.continuousOn hb
  apply Coordinates.localEquation_of_power G z hc hn
    (hv.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _)))
    (fun t ht x => hl.trans_le (hb t (Ioo_subset_Icc_self ht) x).1)
  exact fun t ht x => (hd t (Ioo_subset_Icc_self ht) x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

lemma timeHolder {t s D T α : ℝ} (ha : α ∈ Ioo (0 : ℝ) 1)
    (hd : Real.sqrt |t-s| ≤ D) (ht : |t-s| ≤ T) :
    |t-s| ≤ max 1 T * D ^ α := by
  have hd0 := (Real.sqrt_nonneg _).trans hd
  rcases le_total D 1 with h|h
  · have h1 := (Real.sqrt_le_iff.mp hd).2
    exact h1.trans ((show D^2 ≤ D by nlinarith).trans ((Real.self_le_rpow_of_le_one hd0 h ha.2.le).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left _ _))))
  · exact ht.trans ((le_max_right _ _).trans (le_mul_of_one_le_right
      (zero_le_one.trans (le_max_left _ _)) (Real.one_le_rpow h ha.1.le)))

lemma transferHolder {A Z T B D E α C V : ℝ} {b s : ℝ → ℝ}
    (hT : Z - A ≤ T) (hB : 0 ≤ B) (hC : 0 < C) (hV : 0 < V)
    (ha : α ∈ Ioo (0 : ℝ) 1)
    {r₀ : ℝ → ℝ} (hb : ∀ t ∈ Icc A Z, HasDerivAt b (r₀ t) t ∧ |b t| ≤ D)
    (hr : ∀ t ∈ Icc A Z, |r₀ t| ≤ B)
    (hm : StrictMono s)
    (hs : ∀ t ∈ Icc A Z, ∀ t' ∈ Icc A Z, t ≤ t' → s t' - s t ≤ Real.exp E * (t'-t))
    {t t' u v ρ : ℝ} (ht : t ∈ Icc A Z) (ht' : t' ∈ Icc A Z) (hρ : 0 ≤ ρ)
    (hv : |v| ≤ V) (he : |u-v| ≤ C * (ρ + Real.sqrt |s t - s t'|) ^ α) :
    |Real.exp (b t) * u - Real.exp (b t') * v| ≤
      (Real.exp D * C * (max 1 (Real.sqrt (Real.exp E))) ^ α +
        Real.exp D * B * max 1 T * V) * (ρ + Real.sqrt |t-t'|) ^ α := by
  let L := max 1 (Real.sqrt (Real.exp E))
  have hL : 1 ≤ L := le_max_left _ _
  have h1 : |s t - s t'| ≤ Real.exp E * |t-t'| := by
    rcases le_total t' t with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr (hm.monotone h)),abs_of_nonneg (sub_nonneg.mpr h)]
      exact hs t' ht' t ht h
    · rw [abs_sub_comm,abs_sub_comm t t',abs_of_nonneg (sub_nonneg.mpr (hm.monotone h)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact hs t ht t' ht' h
  let d := ρ + Real.sqrt |t-t'|
  have hd : 0 ≤ d := by unfold d; positivity
  have h2 : ρ + Real.sqrt |s t - s t'| ≤ L * d := by
    have h := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (Real.exp_pos _).le] at h
    unfold d
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left hρ hL)
      (h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
  have h3 := he.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) h2 ha.1.le) hC.le)
  rw [Real.mul_rpow (zero_le_one.trans hL) hd] at h3
  have h4 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => Real.exp (b t)) (f' := fun t => Real.exp (b t) * r₀ t)
    (C := Real.exp D * B) (fun t h => (hb t h).1.exp.hasDerivWithinAt)
    (fun y hy => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp (hb y hy).2).2)
        (hr y hy) (abs_nonneg _) (Real.exp_pos _).le) (convex_Icc A Z) ht' ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h4
  have h5 : |t-t'| ≤ max 1 T * d ^ α := timeHolder ha (le_add_of_nonneg_left hρ)
    ((abs_le.mpr ⟨by linarith [ht.1,ht'.2],by linarith [ht.2,ht'.1]⟩ : |t-t'| ≤ Z-A).trans hT)
  have h6 := h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
  rw [show Real.exp (b t)*u - Real.exp (b t')*v =
      Real.exp (b t)*(u-v) + (Real.exp (b t)-Real.exp (b t'))*v by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (add_le_add (mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp (hb t ht).2).2) h3
    (abs_nonneg _) (Real.exp_pos _).le) (mul_le_mul h6 hv (abs_nonneg _) (by positivity))).trans ?_
  unfold L d
  exact le_of_eq (by ring)

/-- The full positive-delay parabolic Hölder part of the bootstrap, in
the original time and for the original conformal factor. -/
theorem holderEstimate (G : RiemannianMetric M) (z : M)
    (K : Set (X M)) (hk : IsCompact K) (hj : K ⊆ (chart z).target)
    (lo hi B T δ : ℝ) (hl : 0 < lo) (hh : lo ≤ hi) (hB : 0 ≤ B) (hδ : 0 < δ) (hT : δ ≤ T) :
    ∃ α ∈ Ioo (0 : ℝ) 1, ∃ H : ℝ, 0 < H ∧
    ∀ (P : ChartPartition M) (I : Set ℝ) (g : ℝ → RiemannianMetric M)
      (u : ℝ → M → ℝ) (a b : ℝ),
      flow P I G g → factor I G g u →
      Icc a b ⊆ I → δ ≤ b - a → b - a ≤ T →
      (∀ t ∈ Icc a b, |r P (g t)| ≤ B ∧ ∀ x, u t x ∈ Icc lo hi) →
      let U := fun t x => u t ((chart z).symm x)
      ∀ t ∈ Icc (a + δ) b, ∀ s ∈ Icc (a + δ) b, ∀ x ∈ K, ∀ y ∈ K,
        |U t x - U s y| ≤ H * (dist x y + Real.sqrt |t-s|) ^ α := by
  by_cases hM : Closed M ∧ 3 ≤ M.dim
  case neg =>
    refine ⟨1/2,by constructor <;> norm_num,1,zero_lt_one,?_⟩
    intro P I g u a b hg
    exact (hM ⟨hg.1,hg.2.1⟩).elim
  let D := |c M.dim| * B * T
  let E := |p M.dim - 1| * D
  let V := Real.exp D * hi
  have hT' := hδ.trans_le hT
  have hhi := hl.trans_le hh
  have hD : 0 ≤ D := by unfold D; positivity
  have hV : 0 < V := mul_pos (Real.exp_pos _) hhi
  have hbounds : Real.exp (-D) * lo ≤ V :=
    mul_le_mul (Real.exp_le_exp.mpr (neg_le_self hD)) hh hl.le (Real.exp_pos _).le
  obtain ⟨α,hα,C,hC,h⟩ := normalizedHolder G z hM.1 hM.2 hk hj
    (mul_pos (Real.exp_pos (-D)) hl) hbounds (mul_pos (Real.exp_pos (-E)) hδ)
  refine ⟨α,hα,Real.exp D * C * (max 1 (Real.sqrt (Real.exp E))) ^ α +
    Real.exp D * (|c M.dim| * B) * max 1 T * V,by positivity,?_⟩
  intro P I g u A Z hg hu hiI hdel htop hr U t ht t' ht' x hx y hy
  have haz : A < Z := sub_pos.mp (hδ.trans_le hdel)
  obtain ⟨b,s,τ,_,hs0,hm,hinv,hb,hs,hτ,hclock,hv⟩ :=
    normalizedSlab hg hu haz.le hiI htop hl hr
  let v := rescale b u ∘ τ
  have hvj : Joint (Icc 0 (s Z)) v :=
    rescaledJoint hg hu z haz hiI hs0 hm hinv (fun t ht => (hb t ht).1) hs hτ
  have hsub := Icc_subset_Icc_left (b := Z) (show A ≤ A + δ from le_add_of_nonneg_right hδ.le)
  have hmap (y) (hy : y ∈ Icc (A+δ) Z) : s y ∈ Icc (Real.exp (-E)*δ) (s Z) := by
    have e := (hclock A (left_mem_Icc.mpr haz.le) y (hsub hy) (hsub hy).1).1
    rw [hs0,sub_zero] at e
    exact ⟨(mul_le_mul_of_nonneg_left (by linarith [hy.1]) (Real.exp_pos (-E)).le).trans e,
      hm.monotone hy.2⟩
  have he := h (s Z) v hvj (fun t ht x => (hv t ht x).1)
    (fun t ht x => (hv t ht x).2.1) _ (hmap t ht) _ (hmap t' ht') x hx y hy
  have hg' : s t' ∈ Icc 0 (s Z) :=
    ⟨(mul_pos (Real.exp_pos _) hδ).le.trans (hmap t' ht').1,(hmap t' ht').2⟩
  have hb' := (hv (s t') hg' ((chart z).symm y)).1
  have hval : |v (s t') ((chart z).symm y)| ≤ V :=
    (abs_of_pos ((mul_pos (Real.exp_pos _) hl).trans_le hb'.1)).trans_le hb'.2
  have eq (t : ℝ) (x : X M) : U t x = Real.exp (b t) * v (s t) ((chart z).symm x) := by
    simp only [U,v,Function.comp_apply,hinv t,rescale,← mul_assoc,← Real.exp_add,
      add_neg_cancel,Real.exp_zero,one_mul]
  rw [eq t x,eq t' y]
  exact transferHolder (E := E) htop (mul_nonneg (abs_nonneg _) hB) hC hV hα hb
    (fun y hy => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hr y hy).1 (abs_nonneg _))
    hm (fun t ht u hu htu => (hclock t ht u hu htu).2) (hsub ht) (hsub ht') dist_nonneg hval he

end IndexGeometry.GEO12.Yamabe

namespace IndexGeometry.GEO12.Yamabe.Estimates
open Sobolev Parabolic.Systems Flat Localization Localization.Higher Set
open scoped ContDiff ENNReal
variable {M : Manifold} {D : Set (X M)} {I : Set ℝ} {α B lo hi : ℝ}

lemma powerZero (hl : 0 < lo) (q B : ℝ) :
    ∃ H : ℝ, 0 < H ∧ ∀ (D : Set (X M)) (I : Set ℝ) (α : ℝ) (v : Fn M ℝ),
      (∀ p ∈ D ×ˢ I, v p ∈ Icc lo hi) → BoundOn M (D ×ˢ I) α B v →
      BoundOn M (D ×ˢ I) α H (fun p => v p ^ q) ∧
      (TimeBound M D I α B v → TimeBound M D I α H (fun p => v p ^ q)) := by
  have hc : ContinuousOn (fun x => x ^ q) (Icc lo hi) :=
    continuousOn_id.rpow_const (fun x hx => .inl (hl.trans_le hx.1).ne')
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨L,hL,hLip⟩ := Chart.powerLip (hi := hi) hl q
  let H := max 1 (max C (L*B))
  have hH : 0 < H := lt_max_of_lt_left zero_lt_one
  refine ⟨H,hH,?_⟩
  intro D I α v hv hb
  have h (p) (hp : p ∈ D ×ˢ I) (y) (hy : y ∈ D ×ˢ I) (d : ℝ) (hd : 0 ≤ d)
      (he : ‖v p - v y‖ ≤ B * d) : ‖v p ^ q - v y ^ q‖ ≤ H * d := by
    rw [Real.norm_eq_abs] at he ⊢
    refine (hLip _ (hv p hp) _ (hv y hy)).trans ((mul_le_mul_of_nonneg_left he hL.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hd
  refine ⟨⟨hH.le,fun p hp => (hC _ (hv p hp)).trans
    ((le_max_left _ _).trans (le_max_right _ _)),?_⟩,?_⟩
  · intro p hp y hy
    exact h _ hp _ hy _ (Real.rpow_nonneg (add_nonneg dist_nonneg (Real.sqrt_nonneg _)) _)
      (hb.diff _ hp _ hy)
  · intro ht x hx t ht' u hu
    exact h (x,t) ⟨hx,ht'⟩ (x,u) ⟨hx,hu⟩ _ (by positivity) (ht x hx t ht' u hu)

lemma powerJets (hl : 0 < lo) (k : ℕ) (q B : ℝ) :
    ∃ H : ℝ, 0 < H ∧ ∀ (D : Set (X M)) (I : Set ℝ) (α : ℝ) (v : Fn M ℝ),
      IsOpen D → UniqueDiffOn ℝ I → (∀ p ∈ D ×ˢ I, v p ∈ Icc lo hi) →
      Jets M D I k α B v → Jets M D I k α H (fun p => v p ^ q) := by
  induction k generalizing q with
  | zero =>
    obtain ⟨H,hH,h⟩ := powerZero (M := M) (hi := hi) hl q B
    refine ⟨H,hH,?_⟩
    intro D I α v _ _ hv hj
    rw [Jets]
    exact ⟨(h D I α v hv hj.val).1,by omega,by omega⟩
  | succ k ih =>
    obtain ⟨L,hL,h⟩ := powerZero (M := M) (hi := hi) hl q B
    obtain ⟨P,hP,hp⟩ := ih (q-1)
    let H := max L (2^(k+1)*(‖q‖*P)*B)
    have hLH : L ≤ H := le_max_left _ _
    refine ⟨H,hL.trans_le hLH,?_⟩
    intro D I α v ho hu hv hj
    obtain ⟨hb,ht⟩ := h D I α v hv hj.val
    have hj' := (hp D I α v ho hu hv (hj.lower (by omega) le_rfl)).smul q ho hu
    have hn (p) (h : p ∈ D ×ˢ I) := (hl.trans_le (hv p h).1).ne'
    rw [Jets]
    refine ⟨hb.mono Subset.rfl hLH,fun h1 => ?_,fun h2 => ?_⟩
    · obtain ⟨htv,hs,hg⟩ := hj.space h1
      refine ⟨fun x hx t ht' u hu' => (ht htv x hx t ht' u hu').trans
        (mul_le_mul_of_nonneg_right hLH (by positivity)),
        fun p h => (hs p h).rpow_const (.inl (hn p h)),?_⟩
      intro e he
      have he' := hj'.mul (hg e he) ho hu
      apply (he'.lower le_rfl (le_max_right _ _)).restrict ho hu Subset.rfl Subset.rfl
      intro p h
      exact congrArg (fun L : X M →L[ℝ] ℝ => L e)
        ((hs p h).hasFDerivAt.rpow_const (p := q) (.inl (hn p h))).fderiv
    · obtain ⟨htv,hg⟩ := hj.time h2
      refine ⟨fun p h => (htv p h).rpow_const (.inl (hn p h)),?_⟩
      have h' := (hj'.lower (show k+1-2 ≤ k by omega) le_rfl).mul hg ho hu
      have hB := hj.val.pos
      have he : (2:ℝ)^(k+1-2+1)*(‖q‖*P)*B ≤ H := by
        apply le_trans _ (le_max_right _ _)
        gcongr <;> first | omega | norm_num
      apply (h'.lower le_rfl he).restrict ho hu Subset.rfl Subset.rfl
      intro p h
      unfold dt
      rw [derivWithin_rpow_const (htv p h) (.inl (hn p h)) (hu _ h.2)]
      simp only [smul_eq_mul]
      ring

variable {x : X M} {R a b : ℝ}

lemma baseSmooth {v : Fn M ℝ} (ha : 0 < α) (ha' : α < 1)
    (hv : ContDiffOn ℝ ∞ v (Metric.closedBall x R ×ˢ Icc a b)) :
    ∃ H : ℝ, 0 < H ∧ BoundOn M (Metric.ball x R ×ˢ Icc a b) α H v ∧
      TimeBound M (Metric.ball x R) (Icc a b) α H v := by
  have hk := (isCompact_closedBall x R).prod (isCompact_Icc (a := a) (b := b))
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨L,hL⟩ := hv.exists_lipschitzOnWith (by simp)
    ((convex_closedBall _ _).prod (convex_Icc _ _)) hk
  let H := 1 + |C| + |C| + L
  have hH : 0 < H := by unfold H; positivity
  have hsub := Set.prod_mono (Metric.ball_subset_closedBall (x := x) (ε := R))
    (Subset.refl (Icc a b))
  have bound (p) (hp : p ∈ Metric.ball x R ×ˢ Icc a b) := (hC p (hsub hp)).trans (le_abs_self C)
  have aux (p) (hp : p ∈ Metric.ball x R ×ˢ Icc a b)
      (q) (hq : q ∈ Metric.ball x R ×ˢ Icc a b) (d e : ℝ) (hd : 0 ≤ d)
      (he : 0 < e) (he' : e ≤ 1) (hs : d ≤ 1 → dist p q ≤ d) :
      ‖v p - v q‖ ≤ H * d ^ e := by
    rcases le_total d 1 with h|h
    · rw [← dist_eq_norm]
      exact (hL.dist_le_mul _ (hsub hp) _ (hsub hq)).trans
        (mul_le_mul (le_add_of_nonneg_left (by positivity))
          ((hs h).trans (Real.self_le_rpow_of_le_one hd h he')) dist_nonneg hH.le)
    · refine (norm_sub_le _ _).trans ((add_le_add (bound p hp) (bound q hq)).trans ?_)
      exact le_trans (by unfold H; linarith [L.coe_nonneg] : |C| + |C| ≤ H)
        (le_mul_of_one_le_right hH.le (Real.one_le_rpow h he.le))
  have hCH : |C| ≤ H := by unfold H; linarith [L.coe_nonneg,abs_nonneg C]
  refine ⟨H,hH,⟨hH.le,fun p hp => (bound p hp).trans hCH,?_⟩,?_⟩
  · intro p hp q hq
    unfold distance
    apply aux p hp q hq _ _ (by positivity) ha ha'.le
    intro h
    rw [Prod.dist_eq,Real.dist_eq]
    apply max_le (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    have h1 : Real.sqrt |p.2-q.2| ≤ 1 := (le_add_of_nonneg_left dist_nonneg).trans h
    refine le_trans ?_ (le_add_of_nonneg_left dist_nonneg)
    nlinarith [Real.sq_sqrt (abs_nonneg (p.2-q.2)), Real.sqrt_nonneg |p.2-q.2|]
  · intro y hy t ht s hs
    apply aux (y,t) ⟨hy,ht⟩ (y,s) ⟨hy,hs⟩ _ _ (abs_nonneg _) (by positivity) (by linarith)
    intro _
    simp [Prod.dist_eq,Real.dist_eq]

lemma smoothJets (hr : 0 < R) (hab : a < b) (ha : 0 < α) (ha' : α < 1)
    (k : ℕ) {v : Fn M ℝ} (hv : ContDiffOn ℝ ∞ v (Metric.closedBall x R ×ˢ Icc a b)) :
    ∃ H : ℝ, 0 < H ∧ Jets M (Metric.ball x R) (Icc a b) k α H v := by
  let D := Metric.ball x R
  let I := Icc a b
  let S := Metric.closedBall x R ×ˢ I
  have ho : IsOpen D := Metric.isOpen_ball
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_convex (convex_closedBall x R)
    ⟨x,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds x hr)⟩).prod hu
  have hsub : D ×ˢ I ⊆ S := Set.prod_mono Metric.ball_subset_closedBall Subset.rfl
  induction k generalizing v with
  | zero =>
    obtain ⟨H,hH,h,_⟩ := baseSmooth ha ha' hv
    refine ⟨H,hH,?_⟩
    rw [Jets]
    exact ⟨h,by omega,by omega⟩
  | succ k ih =>
    obtain ⟨H,hH,h0,ht⟩ := baseSmooth ha ha' hv
    let L := fderivWithin ℝ v S
    have hL : ContDiffOn ℝ ∞ L S := hv.fderivWithin hs (by simp)
    have hF (p) (hp : p ∈ D ×ˢ I) : HasFDerivWithinAt v (L p) S p :=
      (hv.differentiableOn (by simp) p (hsub hp)).hasFDerivWithinAt
    have hx (p) (hp : p ∈ D ×ˢ I) :
        HasFDerivAt (fun y => v (y,p.2))
          ((L p).comp (ContinuousLinearMap.inl ℝ (X M) ℝ)) p.1 := by
      have h := (hF _ hp).comp (f := fun y : X M => (y,p.2)) p.1
        (((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1)).hasFDerivWithinAt
          (s := D)) (fun y hy => hsub (show (y,p.2) ∈ D ×ˢ I from ⟨hy,hp.2⟩))
      exact h.hasFDerivAt (ho.mem_nhds hp.1)
    have hy (p) (hp : p ∈ D ×ˢ I) :
        HasDerivWithinAt (fun y => v (p.1,y)) (L p (0,1)) I p.2 :=
      (hF _ hp).comp_hasDerivWithinAt (f := fun y : ℝ => (p.1,y)) p.2
        (((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)).hasDerivWithinAt)
        (fun y ht => hsub (show (p.1,y) ∈ D ×ˢ I from ⟨hp.1,ht⟩))
    obtain ⟨A,hA,hg⟩ := Charts.uniform_finite
      (Q := fun (i : Fin M.dim) c => Jets M D I k α c (fun p => L p (Pi.single i 1,0)))
      (fun i => ih (hL.clm_apply contDiffOn_const))
    obtain ⟨B,hB,hb⟩ := ih (v := fun p => L p (0,1)) (hL.clm_apply contDiffOn_const)
    let C := max H (max (Fintype.card (Fin M.dim) * A) B)
    have hHC : H ≤ C := le_max_left _ _
    refine ⟨C,hH.trans_le hHC,?_⟩
    rw [Jets]
    refine ⟨h0.mono Subset.rfl hHC,fun _ => ⟨fun z hz y hy t ht' =>
      (ht z hz y hy t ht').trans (mul_le_mul_of_nonneg_right hHC (by positivity)),
      fun p hp => (hx p hp).differentiableAt,?_⟩,fun h2 =>
      ⟨fun p hp => (hy p hp).differentiableWithinAt,?_⟩⟩
    · intro e he
      have hjet (i : Fin M.dim) : Jets M D I k α A (fun p => e i • L p (Pi.single i 1,0)) := by
        obtain ⟨c,hc,h⟩ := hg i
        exact (h.smul (e i) ho hu).lower le_rfl ((mul_le_of_le_one_left h.val.pos
          ((norm_le_pi_norm e i).trans he)).trans hc)
      apply ((jetsSum ho hu hjet).lower le_rfl
        ((le_max_left _ _).trans (le_max_right _ _))).restrict ho hu Subset.rfl Subset.rfl
      intro p hp
      unfold Higher.dx
      rw [(hx p hp).fderiv]
      have h := congrArg ((L p).comp (ContinuousLinearMap.inl ℝ (X M) ℝ))
        ((Pi.basisFun ℝ (Fin M.dim)).sum_repr e)
      simp only [map_sum,map_smul,Pi.basisFun_repr,Pi.basisFun_apply,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply] at h
      exact h.symm
    · apply (hb.lower (show k+1-2 ≤ k by omega)
        ((le_max_right _ _).trans (le_max_right _ _))).restrict ho hu Subset.rfl Subset.rfl
      exact fun p hp => (hy p hp).derivWithin (hu _ hp.2)

lemma spatialBound {v : Fn M ℝ} {k : ℕ} (ho : IsOpen D) (ha : 0 < α)
    (hj : Jets M D I k α B v) {t : ℝ} (ht : t ∈ I) (hx : x ∈ D) :
    ‖iteratedFDeriv ℝ k (fun y => v (y,t)) x‖ ≤ B := by
  apply ContinuousMultilinearMap.opNorm_le_bound hj.val.pos
  intro m
  let F := mixed (M := M) D I k 0 v (x,t)
  have hh : ‖F‖ ≤ B := (Comparison.mixed_bound ho ha hj (r := k) (s := 0)
    (by omega)).1.norm _ ⟨hx,ht⟩
  have he := Comparison.mixed_eval (M := M) (I := I) (v := v) (s := 0)
    (p := (x,t)) ho hx m
  rw [Comparison.time_zero] at he
  simp only [Comparison.valD,iteratedFDerivWithin_of_isOpen k ho hx] at he
  rw [← he]
  exact ((F m).unit_le_opNorm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (by simp))).trans
    ((F.le_opNorm m).trans (mul_le_mul_of_nonneg_right hh
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)))

/-- All three coefficient arrays are multiplied by v^(1-p). Thus
the curvature potential is part of the zeroth order term. -/
def scaled (M : Manifold) (A : Coeff M ℝ 1) (v : Fn M ℝ) : Coeff M ℝ 1 where
  A y i j := v y ^ (1 - p M.dim) * A.A y i j
  B y i j k := v y ^ (1 - p M.dim) * A.B y i j k
  C y j k := v y ^ (1 - p M.dim) * A.C y j k

lemma goodScale {A : Coeff M ℝ 1} {k : ℕ} {H : ℝ} {v : Fn M ℝ}
    (ho : IsOpen D) (hu : UniqueDiffOn ℝ I)
    (hg : Good M D I k α H A) (hv : Jets M D I k α B (fun y => v y ^ (1-p M.dim))) :
    Good M D I k α (2^(k+1)*B*H) (scaled M A v) :=
  ⟨fun i j => hv.mul (hg.a i j) ho hu,fun i j l => hv.mul (hg.b i j l) ho hu,
    fun j l => hv.mul (hg.c j l) ho hu⟩

lemma finiteJets {ι : Type} [Fintype ι] {v : ι → Fn M ℝ} (hr : 0 < R) (hab : a < b)
    (ha : 0 < α) (ha' : α < 1) (k : ℕ)
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i) (Metric.closedBall x R ×ˢ Icc a b)) :
    ∃ H : ℝ, 0 < H ∧ ∀ i, Jets M (Metric.ball x R) (Icc a b) k α H (v i) := by
  obtain ⟨H,hH,h⟩ := Charts.uniform_finite
    (Q := fun i C => Jets M (Metric.ball x R) (Icc a b) k α C (v i))
    (fun i => smoothJets hr hab ha ha' k (hv i))
  refine ⟨H,hH,fun i => ?_⟩
  obtain ⟨C,hC,hj⟩ := h i
  exact hj.lower le_rfl hC

structure FixedSmooth (M : Manifold) (S : Set (X M × ℝ)) (A : Coeff M ℝ 1) : Prop where
  a : ∀ i j, ContDiffOn ℝ ∞ (fun y => A.A y i j) S
  b : ∀ i j l, ContDiffOn ℝ ∞ (fun y => A.B y i j l) S
  c : ∀ i j, ContDiffOn ℝ ∞ (fun y => A.C y i j) S

lemma fixedGood {A : Coeff M ℝ 1} (hr : 0 < R) (hab : a < b)
    (ha : 0 < α) (ha' : α < 1) (k : ℕ)
    (hf : FixedSmooth M (Metric.closedBall x R ×ˢ Icc a b) A) :
    ∃ H : ℝ, 0 < H ∧ Good M (Metric.ball x R) (Icc a b) k α H A := by
  obtain ⟨P,hP,hp⟩ := finiteJets (v := fun ij : Ix M × Ix M => fun y => A.A y ij.1 ij.2)
    hr hab ha ha' k (fun ij => hf.a _ _)
  obtain ⟨Q,hQ,hq⟩ := finiteJets (v := fun ij : Ix M × Fin 1 × Fin 1 =>
    fun y => A.B y ij.1 ij.2.1 ij.2.2) hr hab ha ha' k (fun ij => hf.b _ _ _)
  obtain ⟨S,hS,hs⟩ := finiteJets (v := fun ij : Fin 1 × Fin 1 => fun y => A.C y ij.1 ij.2)
    hr hab ha ha' k (fun ij => hf.c _ _)
  exact ⟨P+Q+S,by positivity,fun i j => (hp (i,j)).lower le_rfl (by linarith),
    fun i j l => (hq (i,j,l)).lower le_rfl (by linarith),
    fun i j => (hs (i,j)).lower le_rfl (by linarith)⟩

lemma zeroJets (M : Manifold) (D : Set (X M)) (I : Set ℝ) (k : ℕ) (α : ℝ)
    (ho : IsOpen D) (hu : UniqueDiffOn ℝ I) : Jets M D I k α 0 (fun _ => (0 : ℝ)) := by
  simpa using jetsSum (g := fun _ : Fin 0 => fun _ => (0 : ℝ)) (k := k) (α := α)
    (B := 0) ho hu (fun i => Fin.elim0 i)

variable {T l L : ℝ}

structure Cylinder (M : Manifold) (x : X M) (R a b α B l L lo hi : ℝ)
    (A : Coeff M ℝ 1) (v : Fn M ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ v (Metric.closedBall x R ×ˢ Icc a b)
  value : ∀ y ∈ Metric.ball x R ×ˢ Icc a b, v y ∈ Icc lo hi
  holder : BoundOn M (Metric.ball x R ×ˢ Icc a b) α B v
  elliptic : ∀ y ∈ Metric.ball x R ×ˢ Icc a b, Flat.elliptic (M := M) l L ((scaled M A v).A y)
  equation : solves (M := M) (Metric.ball x R) (Icc a b) (scaled M A v)
    (fun _ => v) (fun _ _ => 0)

set_option maxHeartbeats 1200000 in
lemma cylinderJets {A : Coeff M ℝ 1} (ha : 0 < α) (ha' : α < 1)
    (hB : 0 < B) (hl : 0 < l) (hL : l ≤ L) (hlo : 0 < lo) (hi : ℝ)
    (ha0 : 0 ≤ a) (haT : a < T) (hR : 0 < R)
    (hf : FixedSmooth M (Metric.closedBall x R ×ˢ Icc a T) A)
    (k : ℕ) {r c : ℝ} (hr : 0 < r) (hrR : r < R) (hac : a < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Ioc c T, ∀ v,
      Cylinder M x R a b α B l L lo hi A v →
      Jets M (Metric.ball x r) (Icc c b) k α C v := by
  induction k generalizing r c with
  | zero =>
    refine ⟨B,hB,?_⟩
    intro b hb v hv
    rw [Jets]
    exact ⟨hv.holder.mono (Set.prod_mono (Metric.ball_subset_ball hrR.le)
      (Icc_subset_Icc_left hac.le)) le_rfl,by omega,by omega⟩
  | succ k ih =>
    let r' := (r+R)/2
    let a' := (a+c)/2
    have hr' : r < r' := by unfold r'; linarith
    have hrR' : r' < R := by unfold r'; linarith
    have haa : a < a' := by unfold a'; linarith
    have hac' : a' < c := by unfold a'; linarith
    obtain ⟨J,hJ,hjet⟩ := ih (hr.trans hr') hrR' haa
    obtain ⟨P,hP,hpow⟩ := powerJets (M := M) (hi := hi) hlo k (1-p M.dim) J
    obtain ⟨H,hH,hgood⟩ := fixedGood hR haT ha ha' k hf
    have hT := ha0.trans_lt haT
    obtain ⟨C,n,hC,hstep⟩ := estimate_all (M := M) (K := ℝ) (m := 1) (k := k)
      cylinder_base ha ha' hl hL (show 0 ≤ 2^(k+1)*P*H by positivity) hT
    let δ := min 1 (min (r'-r) (c-a'))
    have hd : 0 < δ := lt_min one_pos (lt_min (sub_pos.mpr hr') (sub_pos.mpr hac'))
    have hd1 : δ ≤ 1 := min_le_left _ _
    have hdR : r + δ ≤ r' := by
      have h : δ ≤ r'-r := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hdt : a' + δ^2 ≤ c := by
      have h : δ ≤ c-a' := (min_le_right _ _).trans (min_le_right _ _)
      nlinarith
    have hC' := zero_lt_one.trans_le hC
    refine ⟨C * (δ⁻¹)^n * B, by positivity,?_⟩
    intro b hb v hv
    have hcb := hb.1
    have ha'b := hac'.trans hcb
    have hab := haa.trans ha'b
    have hu := uniqueDiffOn_Icc ha'b
    have sub : Metric.ball x r' ⊆ Metric.ball x R := Metric.ball_subset_ball hrR'.le
    have subI : Icc a' b ⊆ Icc a b := Icc_subset_Icc_left haa.le
    have hs := Set.prod_mono sub subI
    have hvk := hjet b ⟨ha'b,hb.2⟩ v hv
    have hp := hpow _ _ α v Metric.isOpen_ball hu (fun y hy => hv.value y (hs hy)) hvk
    have hg := goodScale Metric.isOpen_ball hu
      (hgood.sub Metric.isOpen_ball hu sub (Icc_subset_Icc haa.le hb.2) le_rfl) hp
    obtain ⟨F,hF,hv2⟩ := smoothJets hR hab ha ha' 2 hv.smooth
    have eq := solved_sub (k := 0) hv.equation (fun _ => hv2) hu sub subI
    have ht : b - a' ≤ T := by linarith [hb.2]
    have result := hstep x r r' a' b c δ hr ⟨hd,hd1⟩ hdR hac'.le hcb ht (.inr hdt)
      (scaled M A v) (fun y hy => hv.elliptic y (hs hy)) hg
      (fun _ => v) (fun _ _ => 0) eq B hB.le
      (fun _ => (zeroJets M _ _ k α Metric.isOpen_ball hu).lower le_rfl hB.le)
      (fun _ => ⟨⟨F,hv2.restrict Metric.isOpen_ball hu sub subI (fun _ _ => rfl)⟩,
        iSup_le fun y => iSup_le fun hy => ENNReal.ofReal_le_ofReal
          (hv.holder.norm y (hs hy))⟩)
      (fun h => (hac'.ne h.symm).elim) 0
    exact result.lower (by omega) le_rfl

end IndexGeometry.GEO12.Yamabe.Estimates

namespace IndexGeometry.GEO12.Yamabe.Coordinates
open Geometry TensorCalculus Transport.Native Sobolev Parabolic.Systems Flat Localization
open Estimates Set
open scoped _root_.Manifold ContDiff Topology InnerProductSpace
variable {M : Manifold} (G : RiemannianMetric M) (z : M) {x : M}

def partialCoord (f : M → ℝ) (i : Fin M.dim) (x : M) := d f x (coordField z i x)

lemma partial_smooth {f : M → ℝ} (hf : ScalarOn M (chart z).source f) (i : Fin M.dim) :
    ScalarOn M (chart z).source (partialCoord z f i) :=
  directional_smooth (isOpen_extChartAt_source z) hf (extend_smooth z (basis z i))

lemma inChart {f : M → ℝ} (hf : ScalarOn M (chart z).source f) :
    ContDiffOn ℝ ∞ (f ∘ (chart z).symm) (chart z).target :=
  contMDiffOn_iff_contDiffOn.mp (hf.comp
    (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) z) (chart z).mapsTo_symm)

lemma partial_eq (hc : Closed M) {f : M → ℝ} (hf : ScalarOn M (chart z).source f)
    (hx : x ∈ (chart z).source) (i : Fin M.dim) :
    partialCoord z f i x = fderiv ℝ (f ∘ (chart z).symm) (chart z x) (Pi.single i 1) := by
  let F := f ∘ (chart z).symm
  have hF : DifferentiableAt ℝ F (chart z x) :=
    ((inChart z hf).contDiffAt ((targetOpen z hc).mem_nhds ((chart z).map_source hx))).differentiableAt
      (by simp)
  have he : f =ᶠ[𝓝 x] F ∘ (chart z) := by
    filter_upwards [(isOpen_extChartAt_source z).mem_nhds hx] with y hy
    exact congrArg f ((chart z).left_inv hy).symm
  have hm : MDifferentiableAt M.model 𝓘(ℝ, X M) (chart z) x :=
    mdifferentiableAt_extChartAt (by simpa [chart] using hx)
  have hcoord : components z x (coordField z i x) = components z z (basis z i) :=
    ((isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mp rfl).symm
  rw [partialCoord,d_congr he]
  change mvfderiv M.model (F ∘ chart z) x _ = _
  rw [mvfderiv_comp_apply x hF.mdifferentiableAt hm,mvfderiv_eq_fderiv]
  change fderiv ℝ F _ (components z x (coordField z i x)) = _
  rw [hcoord,coord_basis,Pi.basisFun_apply]

lemma partial_two (hc : Closed M) {f : M → ℝ} (hf : ScalarOn M (chart z).source f)
    (hx : x ∈ (chart z).source) (i j : Fin M.dim) :
    d (partialCoord z f j) x (coordField z i x) =
      d2 (M := M) (f ∘ (chart z).symm) (chart z x) i j := by
  rw [← partialCoord,partial_eq z hc (partial_smooth z hf j) hx i]
  unfold d2
  have he : partialCoord z f j ∘ (chart z).symm =ᶠ[𝓝 (chart z x)]
      fun y => fderiv ℝ (f ∘ (chart z).symm) y (Pi.single j 1) := by
    filter_upwards [(targetOpen z hc).mem_nhds ((chart z).map_source hx)] with y hy
    rw [Function.comp_apply,partial_eq z hc hf ((chart z).map_target hy) j,(chart z).right_inv hy]
  rw [he.fderiv_eq]

lemma laplace_chart (hc : Closed M) {f : M → ℝ} (hf : ScalarOn M (chart z).source f)
    (hx : x ∈ (chart z).source) :
    laplacian G f x =
      (∑ i, ∑ j, entry G z i j x * d2 (M := M) (f ∘ (chart z).symm) (chart z x) i j) +
        ∑ i, divergence G (dual G z i) x *
          fderiv ℝ (f ∘ (chart z).symm) (chart z x) (Pi.single i 1) := by
  have he : Geometry.gradient G f =ᶠ[𝓝 x] ∑ j, partialCoord z f j • dual G z j := by
    filter_upwards [(isOpen_extChartAt_source z).mem_nhds hx] with y hy
    let L : TangentField M →ₗ[ℝ] Tangent M y := LinearMap.proj y
    change _ = L (∑ j, partialCoord z f j • dual G z j)
    rw [map_sum]
    exact (raise_gradient G z hy (f := f) (euclid M (fun i => partialCoord z f i y))
      (fun _ => rfl)).symm
  have hd (j) := diff_scalar_on (isOpen_extChartAt_source z) hx (partial_smooth z hf j)
  have hY (j) := diff_of_smooth (isOpen_extChartAt_source z) hx (dual_smooth G z j)
  have hX (j) : DiffField x (partialCoord z f j • dual G z j) := (hd j).smul_section (hY j)
  unfold laplacian
  refine (Conformal.div_congr G he).trans ((divergenceSum G x _ hX Finset.univ).2.trans ?_)
  conv_rhs => lhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Conformal.div_mul G (hd j) (hY j),partial_eq z hc hf hx j,mul_comm _ (divergence _ _ _)]
  congr 1
  have h := congrArg (mvfderiv M.model (partialCoord z f j) x) (expand z hx (dual G z j x))
  rw [map_sum] at h
  refine h.symm.trans (Finset.sum_congr rfl ?_)
  intro i _
  rw [map_smul,smul_eq_mul,← partial_two z hc hf hx]
  have hgi : d (coordinate z i) x (dual G z j x) = entry G z i j x :=
    (Conformal.grad_pair G (dual G z j x)).symm.trans (G.symm _ _ _)
  rw [hgi]
  rfl

def fixed : Coeff M ℝ 1 where
  A y i j := ((M.dim : ℝ)-1) * entry G z i j ((chart z).symm y.1)
  B y i _ _ := ((M.dim : ℝ)-1) * divergence G (dual G z i) ((chart z).symm y.1)
  C y _ _ := -c M.dim * scalar G ((chart z).symm y.1)

def rep (v : ℝ → M → ℝ) : Fn M ℝ := fun y => v y.2 ((chart z).symm y.1)

lemma fixedSmooth {K : Set (X M)} {I : Set ℝ} (hk : K ⊆ (chart z).target) :
    FixedSmooth M (K ×ˢ I) (fixed G z) := by
  have h {f : M → ℝ} (hf : ScalarOn M (chart z).source f) (r : ℝ) :
      ContDiffOn ℝ ∞ (fun y : X M × ℝ => r * f ((chart z).symm y.1)) (K ×ˢ I) :=
    contDiffOn_const.mul ((inChart z hf).comp contDiffOn_fst (fun _ h => hk h.1))
  exact ⟨fun i j => h (entry_smooth G z i j) _,
    fun i _ _ => h (divSmooth G z (dual_smooth G z i)) _,
    fun _ _ => h ((Conformal.scalar_smooth G).mono (subset_univ _)) _⟩

lemma repSmooth {K : Set (X M)} {I : Set ℝ} {v : ℝ → M → ℝ}
    (hk : K ⊆ (chart z).target) (hv : Joint I v) :
    ContDiffOn ℝ ∞ (rep z v) (K ×ˢ I) := by
  have he : ContDiffOn ℝ ∞ (fun y : X M × ℝ => (y.2,euclid M y.1)) (K ×ˢ I) :=
    contDiffOn_snd.prodMk ((euclid M).contDiff.comp_contDiffOn contDiffOn_fst)
  have hm : MapsTo (euclid M) K (region z) := by
    intro y hy
    change (euclid M).symm (euclid M y) ∈ (chart z).target
    rw [ContinuousLinearEquiv.symm_apply_apply]; exact hk hy
  apply ((pull_smooth z hv).comp he (fun y h => ⟨h.2,hm h.1⟩)).congr
  intro y _
  simp only [rep,Function.comp_apply,pull,back,ContinuousLinearEquiv.symm_apply_apply]

lemma fixedElliptic (hn : 3 ≤ M.dim) {K : Set (X M)} (hk : IsCompact K)
    (hj : K ⊆ (chart z).target) {lo hi : ℝ} (hl : 0 < lo) :
    ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧
    ∀ (v : Fn M ℝ) (y : X M × ℝ), y.1 ∈ K → v y ∈ Icc lo hi →
      elliptic (M := M) l L ((Estimates.scaled M (fixed G z) v).A y) := by
  let P := K ×ˢ Icc lo hi
  let k := fun y : X M × ℝ => y.2 ^ (1-p M.dim) * ((M.dim : ℝ)-1)
  let A := fun y : X M × ℝ => k y • inverseAt G z ((chart z).symm y.1)
  have hm : MapsTo (fun y : X M × ℝ => (chart z).symm y.1) P (chart z).source :=
    fun _ h => (chart z).map_target (hj h.1)
  have hc : ContinuousOn A P :=
    ((continuousOn_snd.rpow_const (fun _ h => .inl (hl.trans_le h.2.1).ne')).mul
      continuousOn_const).smul ((inverse_continuous G z).comp
        ((continuousOn_extChartAt_symm z).comp continuousOn_fst (fun _ h => hj h.1)) hm)
  have hp (y) (hy : y ∈ P) (u) (hu : u ≠ 0) : 0 < inner ℝ (A y u) u := by
    unfold A
    rw [ContinuousLinearMap.smul_apply,real_inner_smul_left]
    have hk' : 0 < k y := mul_pos (Real.rpow_pos_of_pos (hl.trans_le hy.2.1) _)
      (by linarith [dimPos hn])
    exact mul_pos hk' (inverse_positive G z (hm hy) u hu)
  obtain ⟨l,L,hl',hL,h⟩ := Chart.compactEllipticity (hk.prod isCompact_Icc) hc hp
  refine ⟨l,L,hl',hL,?_⟩
  intro v y hy hv
  let Y := (y.1,v y)
  have hY : Y ∈ P := ⟨hy,hv⟩
  have eq (u : X M) : quad (M := M) ((Estimates.scaled M (fixed G z) v).A y) u =
      inner ℝ (A Y (euclid M u)) (euclid M u) := by
    unfold A
    rw [ContinuousLinearMap.smul_apply,real_inner_smul_left,inverse_pair]
    simp only [quad,Estimates.scaled,fixed,entry,raise,map_sum,LinearMap.sum_apply,map_smul,
      LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,k,Y]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change _ = _ * (u i * (u j * _))
    ring
  refine ⟨⟨?_,fun u hu => ?_⟩,fun u => ?_⟩
  · intro i j
    simp only [Estimates.scaled,fixed,entry]
    rw [G.symm _ (dual G z i _) (dual G z j _)]
  · rw [eq]
    exact hp Y hY _ ((euclid M).map_ne_zero_iff.mpr hu)
  · rw [eq]
    have h' := h Y hY (euclid M u)
    rw [EuclideanSpace.real_norm_sq_eq] at h'
    exact h'

structure Normalized (T lo hi : ℝ) (v : ℝ → M → ℝ) : Prop where
  joint : Joint (Icc 0 T) v
  values : ∀ t ∈ Icc 0 T, ∀ x, v t x ∈ Icc lo hi
  power : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => v r x ^ p M.dim)
    (p M.dim * c M.dim * (a M.dim * laplacian G (v t) x - scalar G x * v t x)) (Icc 0 T) t
  rate : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => v r x)
    (((M.dim : ℝ)-1) * v t x ^ (1-p M.dim) * laplacian G (v t) x -
      c M.dim * scalar G x * v t x ^ (2-p M.dim)) (Icc 0 T) t

variable {lo hi T s : ℝ} {v : ℝ → M → ℝ}

set_option maxHeartbeats 800000 in
lemma solves_chart (hc : Closed M) (hl : 0 < lo) (hv : Normalized G T lo hi v)
    {D : Set (X M)} (hD : D ⊆ (chart z).target) (hs : 0 ≤ s) (hst : s < T) :
    solves (M := M) D (Icc s T) (Estimates.scaled M (fixed G z) (rep z v))
      (fun _ => rep z v) (fun _ _ => 0) := by
  intro y hy t ht i
  have hI : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs
  have ht' := hI ht
  let x := (chart z).symm y
  have hx : x ∈ (chart z).source := (chart z).map_target (hD hy)
  have hxy : chart z x = y := (chart z).right_inv (hD hy)
  have hsm : ScalarOn M (chart z).source (v t) :=
    hv.joint.comp (f := fun x : M => (t,x)) (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨ht',mem_univ _⟩)
  have hpos := hl.trans_le (hv.values t ht' x).1
  have he := laplace_chart G z hc hsm hx
  rw [hxy] at he
  have hd := ((hv.rate t ht' x).mono hI).derivWithin (uniqueDiffOn_Icc hst _ ht)
  rw [he,show (2:ℝ)-p M.dim = 1-p M.dim + 1 by ring,Real.rpow_add_one hpos.ne'] at hd
  refine hd.trans ?_
  simp only [Fin.sum_univ_one,add_zero,Estimates.scaled,fixed,rep,smul_eq_mul,
    Function.comp_def,mul_add,Finset.mul_sum,x]
  rw [sub_eq_add_neg]
  congr 1
  · congr 1
    · apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      ring
    · apply Finset.sum_congr rfl
      intro j _
      ring
  · ring

set_option maxHeartbeats 800000 in
lemma cylinderEstimate (hc : Closed M) (hn : 3 ≤ M.dim)
    {y : X M} {R r δ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hK : Metric.closedBall y R ⊆ (chart z).target)
    (hl : 0 < lo) (hh : lo ≤ hi) (hd : 0 < δ) (hT : δ ≤ T) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Icc δ T, ∀ v, Normalized G b lo hi v →
      ∀ t ∈ Icc δ b, ∀ x ∈ Metric.ball y r,
        ‖iteratedFDeriv ℝ k (fun x => v t ((chart z).symm x)) x‖ ≤ C := by
  let a := δ/4
  let d := δ/2
  have ha : 0 < a := by unfold a; positivity
  have had : a < d := by unfold a d; linarith
  have hdδ : d < δ := half_lt_self hd
  have hR := hr.trans hrR
  have hk := isCompact_closedBall y R
  obtain ⟨α,hα,C,hC,h⟩ := normalizedHolder G z hc hn hk hK hl hh ha
  obtain ⟨l,L,h1,h2,hell⟩ := fixedElliptic G z (hi := hi) hn hk hK hl
  have hhi := hl.trans_le hh
  obtain ⟨P,hP,hjet⟩ := cylinderJets hα.1 hα.2 (show 0 < max hi C from lt_max_of_lt_left hhi)
    h1 h2 hl hi ha.le (had.trans (hdδ.trans_le hT)) hR (fixedSmooth G z hK)
    k hr hrR had
  refine ⟨P,hP,?_⟩
  intro b hb v hv t ht x hx
  have hdb := hdδ.trans_le hb.1
  have hab := had.trans hdb
  have hsub : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha.le
  have he := h b v hv.joint hv.values hv.power
  have hcyl : Estimates.Cylinder M y R a b α (max hi C) l L lo hi (fixed G z) (rep z v) := by
    have hval (p : X M × ℝ) (hp : p ∈ Metric.ball y R ×ˢ Icc a b) :
        rep z v p ∈ Icc lo hi := hv.values _ (hsub hp.2) _
    refine ⟨(repSmooth z hK hv.joint).mono (Set.prod_mono Subset.rfl hsub),hval,
      ⟨hhi.le.trans (le_max_left _ _),?_,?_⟩,fun p hp => hell _ p
        (Metric.ball_subset_closedBall hp.1) (hval p hp),
      solves_chart G z hc hl hv (Metric.ball_subset_closedBall.trans hK) ha.le hab⟩
    · intro p hp
      rw [Real.norm_eq_abs,abs_of_pos (hl.trans_le (hval p hp).1)]
      exact (hval p hp).2.trans (le_max_left _ _)
    · intro p hp q hq
      rw [Real.norm_eq_abs]
      exact (he _ hp.2 _ hq.2 _ (Metric.ball_subset_closedBall hp.1)
        _ (Metric.ball_subset_closedBall hq.1)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact spatialBound Metric.isOpen_ball hα.1 (hjet b ⟨hdb,hb.2⟩ (rep z v) hcyl)
    ⟨hdδ.le.trans ht.1,ht.2⟩ hx

lemma compactEstimate (hc : Closed M) (hn : 3 ≤ M.dim)
    {K : Set (X M)} (hk : IsCompact K) (hj : K ⊆ (chart z).target)
    {δ : ℝ} (hl : 0 < lo) (hh : lo ≤ hi) (hd : 0 < δ) (hT : δ ≤ T) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Icc δ T, ∀ v, Normalized G b lo hi v →
      ∀ t ∈ Icc δ b, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ k (fun x => v t ((chart z).symm x)) x‖ ≤ C := by
  classical
  have hloc (x : K) : ∃ r : ℝ, 0 < r ∧ Metric.closedBall x.val r ⊆ (chart z).target :=
    Metric.nhds_basis_closedBall.mem_iff.mp ((targetOpen z hc).mem_nhds (hj x.property))
  choose R hR hsub using hloc
  let U := fun x : K => Metric.ball x.val (R x/2)
  have hcover : K ⊆ ⋃ i, U i := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (half_pos (hR ⟨x,hx⟩))⟩
  obtain ⟨S,hS⟩ := hk.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcover
  choose C hC h using fun i : K => cylinderEstimate G z hc hn (half_pos (hR i))
    (half_lt_self (hR i)) (hsub i) hl hh hd hT k
  refine ⟨1 + ∑ i ∈ S, C i,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (hC i).le),?_⟩
  intro b hb v hv t ht x hx
  obtain ⟨i,hi',hxi⟩ := mem_iUnion₂.mp (hS hx)
  exact (h i b hb v hv t ht x hxi).trans ((Finset.single_le_sum (f := C)
    (fun j _ => (hC j).le) hi').trans (le_add_of_nonneg_left zero_le_one))

end IndexGeometry.GEO12.Yamabe.Coordinates

namespace IndexGeometry.GEO12.Yamabe
open Geometry Set Sobolev TensorCalculus Transport.Native
open scoped _root_.Manifold ContDiff Topology
variable {M : Manifold}

set_option maxHeartbeats 800000 in
theorem spatialEstimate (G : RiemannianMetric M) (z : M)
    (K : Set (X M)) (hk : IsCompact K) (hj : K ⊆ (chart z).target)
    (lo hi B T δ : ℝ) (hl : 0 < lo) (hh : lo ≤ hi) (hB : 0 ≤ B) (hδ : 0 < δ) (hT : δ ≤ T) (k : ℕ) :
    ∃ C : ℝ,
    ∀ (P : ChartPartition M) (I : Set ℝ) (g : ℝ → RiemannianMetric M)
      (u : ℝ → M → ℝ) (a b : ℝ),
      flow P I G g → factor I G g u →
      Icc a b ⊆ I → δ ≤ b - a → b - a ≤ T →
      (∀ t ∈ Icc a b, |r P (g t)| ≤ B ∧ ∀ x, u t x ∈ Icc lo hi) →
      ∀ t ∈ Icc (a + δ) b, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ k (fun y => u t ((chart z).symm y)) x‖ ≤ C := by
  by_cases hM : Closed M ∧ 3 ≤ M.dim
  case neg =>
    refine ⟨0,?_⟩
    intro P I g u a b hg
    exact (hM ⟨hg.1,hg.2.1⟩).elim
  let D := |c M.dim| * B * T
  let E := |p M.dim - 1| * D
  let V := Real.exp D * hi
  have hT' := hδ.trans_le hT
  have hhi := hl.trans_le hh
  have hD : 0 ≤ D := by unfold D; positivity
  have hbounds : Real.exp (-D) * lo ≤ V :=
    mul_le_mul (Real.exp_le_exp.mpr (neg_le_self hD)) hh hl.le (Real.exp_pos _).le
  have hE : 0 ≤ E := mul_nonneg (abs_nonneg _) hD
  have hlT : Real.exp (-E)*δ ≤ Real.exp E*T :=
    mul_le_mul (Real.exp_le_exp.mpr (neg_le_self hE)) hT hδ.le (Real.exp_pos _).le
  obtain ⟨C,hC,h⟩ := Coordinates.compactEstimate G z hM.1 hM.2 hk hj
    (mul_pos (Real.exp_pos (-D)) hl) hbounds (mul_pos (Real.exp_pos (-E)) hδ) hlT k
  refine ⟨Real.exp D * C,?_⟩
  intro P I g u A Z hg hu hiI hdel htop hr t ht x hx
  have haz : A < Z := sub_pos.mp (hδ.trans_le hdel)
  obtain ⟨b,s,τ,_,hs0,hm,hinv,hb,hs,hτ,hclock,hv⟩ :=
    normalizedSlab hg hu haz.le hiI htop hl hr
  let v := rescale b u ∘ τ
  have hvj : Joint (Icc 0 (s Z)) v :=
    rescaledJoint hg hu z haz hiI hs0 hm hinv (fun t ht => (hb t ht).1) hs hτ
  have hsub := Icc_subset_Icc_left (b := Z) (show A ≤ A + δ from le_add_of_nonneg_right hδ.le)
  have hmap (y) (hy : y ∈ Icc (A+δ) Z) : s y ∈ Icc (Real.exp (-E)*δ) (s Z) := by
    have e := (hclock A (left_mem_Icc.mpr haz.le) y (hsub hy) (hsub hy).1).1
    rw [hs0,sub_zero] at e
    exact ⟨(mul_le_mul_of_nonneg_left (by linarith [hy.1]) (Real.exp_pos (-E)).le).trans e,
      hm.monotone hy.2⟩
  have hZ : s Z ∈ Icc (Real.exp (-E)*δ) (Real.exp E*T) := by
    have hhZ := (hclock A (left_mem_Icc.mpr haz.le) Z (right_mem_Icc.mpr haz.le) haz.le).2
    rw [hs0,sub_zero] at hhZ
    exact ⟨(hmap Z ⟨by linarith,le_rfl⟩).1,
      hhZ.trans (mul_le_mul_of_nonneg_left htop (Real.exp_pos _).le)⟩
  have hvn : Coordinates.Normalized G (s Z) (Real.exp (-D)*lo) V v :=
    ⟨hvj,fun t ht x => (hv t ht x).1,fun t ht x => (hv t ht x).2.1,
      fun t ht x => (hv t ht x).2.2⟩
  have hbound := h (s Z) hZ v hvn (s t) (hmap t ht) x hx
  have hst : s t ∈ Icc 0 (s Z) :=
    ⟨(mul_pos (Real.exp_pos _) hδ).le.trans (hmap t ht).1,(hmap t ht).2⟩
  have hsm : ScalarOn M (chart z).source (v (s t)) :=
    hvj.comp (f := fun y : M => (s t,y)) (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨hst,mem_univ _⟩)
  have hdiff : ContDiffAt ℝ k (fun y => v (s t) ((chart z).symm y)) x :=
    ((Coordinates.inChart z hsm).contDiffAt
      ((Coordinates.targetOpen z hg.1).mem_nhds (hj hx))).of_le (by simp)
  have eq : (fun y => u t ((chart z).symm y)) =
      (fun y => Real.exp (b t) • v (s t) ((chart z).symm y)) := by
    funext y
    simp only [smul_eq_mul,v,Function.comp_apply,hinv t,rescale,← mul_assoc,← Real.exp_add,
      add_neg_cancel,Real.exp_zero,one_mul]
  rw [eq,iteratedFDeriv_const_smul_apply' hdiff,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp (hb t (hsub ht)).2).2) hbound
    (norm_nonneg _) (Real.exp_pos _).le

theorem bootstrap : Specs.IndexGeometry.GEO12.Yamabe.bootstrap := by
  intro M G z K hk hj lo hi B T δ hl hh hB hδ hT
  obtain ⟨α,hα,H,hH,h⟩ := holderEstimate G z K hk hj lo hi B T δ hl hh hB hδ hT
  choose C hC using spatialEstimate G z K hk hj lo hi B T δ hl hh hB hδ hT
  refine ⟨α,hα,H,hH,C,?_⟩
  intro P I g u A Z hg hu hI hd ht hr
  exact ⟨h P I g u A Z hg hu hI hd ht hr,fun k => hC k P I g u A Z hg hu hI hd ht hr⟩

end IndexGeometry.GEO12.Yamabe
