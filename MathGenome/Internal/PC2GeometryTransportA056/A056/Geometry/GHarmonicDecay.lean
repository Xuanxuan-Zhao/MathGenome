import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHarmonicDecay
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GHarmonicEstimates
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Choose.Bounds
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory
namespace A056.Geometry.GHarmonicDecay
open GHarmonicEstimatesSpec GHarmonicEstimates GRotationDerivatives
open private B subB addB smulB comm scale plus from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GHarmonicEstimates
open private cts prodInt int normal along path path_zero from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GRotationDerivatives
variable {n l : ℕ} {f g : UnitSphere n → ℝ}
local instance : IsFiniteMeasure (σ n) := by unfold σ; infer_instance
local instance : (σ n).IsOpenPosMeasure := by unfold σ; infer_instance

private lemma definite (hf : SphereSmooth f) (h : B f f = 0) : f = 0 := by
  have a := (integral_eq_zero_iff_of_nonneg (fun u => mul_self_nonneg (f u))
    (prodInt hf hf)).mp h
  have b := (Continuous.ae_eq_iff_eq (σ n) ((cts hf).mul (cts hf)) continuous_zero).mp a
  exact funext fun u => mul_self_eq_zero.mp (congrFun b u)

theorem odd_zero : GHarmonicDecaySpec.odd_zero := by
  intro n hn h Y hh he l ho hp
  have hy := harmonicSmooth hp.2.1
  let r : O n := LinearIsometryEquiv.neg ℝ
  have m : Measurable (fun x => rotateSphere x r) :=
    ((r.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  have a := integral_map (μ := σ n) m.aemeasurable
    (f := fun x => h x * Y x) ((cts hh).mul (cts hy)).aestronglyMeasurable
  rw [surface_invariant] at a
  change B h Y = ∫ x, h (-x) * Y (-x) ∂σ n at a
  unfold SphereEven at he
  simp only [he, GHarmonicBasis.parity hn hp.2.1, ho.neg_one_pow, neg_one_mul, mul_neg,
    integral_neg] at a
  change B h Y = -B h Y at a
  have e : B (h - Y) Y = 0 := hp.2.2.2 Y hp.2.1
  rw [subB hh hy hy] at e
  exact definite hy (by linarith)

private lemma diffSum (a : ℕ → UnitSphere n → ℝ) (ha : ∀ k, SphereSmooth (a k))
    (hb : normal a) (i j : Fin n) (u : UnitSphere n) :
    HasSum (fun k => rotationDerivative i j (a k) u)
      (rotationDerivative i j (fun v => ∑' k, a k v) u) := by
  by_cases h : i = j
  · subst j
    simp [rotationDerivative]
  obtain ⟨b,s,bnd⟩ := hb [(i,j)]
  obtain ⟨c,t,cnd⟩ := hb []
  have d := hasDerivAt_tsum (g := fun k y => a k (path h y u))
    (g' := fun k y => rotationDerivative i j (a k) (path h y u))
    (y₀ := 0) s (fun k y => along h (ha k) u y)
    (fun k y => bnd k (path h y u)) (t.of_norm_bounded fun k => cnd k _) 0
  have e := d.unique (along h (summation a ha hb) u 0)
  simp only [path_zero] at e
  exact e ▸ (show Summable (fun k => rotationDerivative i j (a k) u) from
    s.of_norm_bounded fun k => bnd k u).hasSum

private lemma words (a : ℕ → UnitSphere n → ℝ) (ha : ∀ k, SphereSmooth (a k))
    (hb : normal a) (L : List (Fin n × Fin n)) :
    let D := L.foldr (fun ij t => rotationDerivative ij.1 ij.2 t)
    (∀ k, SphereSmooth (D (a k))) ∧ ∀ u,
      HasSum (fun k => D (a k) u) (D (fun v => ∑' k, a k v) u) := by
  induction L with
  | nil =>
    obtain ⟨b,s,e⟩ := hb []
    exact ⟨ha, fun u => (show Summable (fun k => a k u) from
      s.of_norm_bounded fun k => e k u).hasSum⟩
  | cons ij L ih =>
    let D := L.foldr (fun ij t => rotationDerivative ij.1 ij.2 t)
    have eq : D (fun v => ∑' k, a k v) = fun v => ∑' k, D (a k) v :=
      funext fun v => (ih.2 v).tsum_eq.symm
    have nb : normal (fun k => D (a k)) := by
      intro M
      simpa only [D, List.foldr_append] using hb (M ++ L)
    refine ⟨fun k => smooth _ _ (ih.1 k), fun u => ?_⟩
    simp only [List.foldr_cons]
    unfold D at eq
    rw [eq]
    exact diffSum _ ih.1 nb _ _ u

private lemma scaleNorm (c : ℝ) (f : UnitSphere n → ℝ) :
    surfaceNorm (c • f) = |c| * surfaceNorm f := by
  apply (sq_eq_sq₀ (by unfold surfaceNorm; positivity) (by unfold surfaceNorm; positivity)).mp
  rw [mul_pow, sq_abs, norm_sq, norm_sq, smulB, comm f, smulB]
  ring

private lemma base (hn : 2 ≤ n) (l : ℕ) :
    1 + (l : ℝ) ≤ 1 + eigenvalue n l := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold eigenvalue
  by_cases z : l = 0
  · simp [z]
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
  nlinarith

private lemma dimBound (hn : 2 ≤ n) (l : ℕ) :
    Real.sqrt ((Module.finrank ℝ (sphericalHarmonics n l) : ℝ) / (n * (κ n).toReal)) ≤
    ((n : ℝ)^(n-1) / Real.sqrt (n * (κ n).toReal)) * (1 + eigenvalue n l)^(n-1) := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx := base hn l
  have ht : ((l + n - 1 : ℕ) : ℝ) ≤ n * (1 + eigenvalue n l) := by
    have a : ((l + n - 1 : ℕ) : ℝ) ≤ l + (n : ℝ) := by
      exact_mod_cast Nat.sub_le (l+n) 1
    refine a.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n)]
  rw [Real.sqrt_div (by positivity), div_mul_eq_mul_div, ← mul_pow]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hm : (Module.finrank ℝ (sphericalHarmonics n l) : ℝ) ≤
      ((l+n-1 : ℕ) : ℝ)^(n-1) := by
    exact_mod_cast ((GHarmonicBasis.dimension hn l).2.trans (Nat.choose_le_pow _ _))
  refine (Real.sqrt_le_sqrt (hm.trans (pow_le_pow_left₀ (by positivity) ht _))).trans ?_
  have hx1 : 1 ≤ 1 + eigenvalue n l := le_add_of_nonneg_right (eigen_nonneg hn l)
  exact Real.sqrt_le_self_iff.mpr (.inr (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) hx1)))

private lemma cancelBound (K H x y : ℝ) (d r m : ℕ) (hk : 0 ≤ K) (hh : 0 ≤ H)
    (hy : 1 ≤ y) (hx : y ≤ x) :
    K * x^m * x^r * (x^(m+r+d+2))⁻¹ * (y^d * H) ≤ K * H * (1 / y^2) := by
  have yp : 0 < y := by linarith
  have xp : 0 < x := by linarith
  calc
    _ ≤ K * x^m * x^r * (x^(m+r+d+2))⁻¹ * (x^d * H) := by gcongr
    _ = K * H * (1 / x^2) := by rw [pow_add, pow_add, pow_add]; field_simp
    _ ≤ _ := by gcongr

theorem rescaled : GHarmonicDecaySpec.rescaled := by
  intro n hn h hh Y hp a ha
  obtain ⟨C,d,hC⟩ := ha
  let f := fun l => a l • Y l
  have hf (l) : f l ∈ sphericalHarmonics n l :=
    (sphericalHarmonics n l).smul_mem _ (hp l).2.1
  have hs (l) := harmonicSmooth (hf l)
  have hb : normal f := by
    intro L
    let M := n-1 + L.length + d + 2
    let K := (n : ℝ)^(n-1) / Real.sqrt (n * (κ n).toReal)
    let H := surfaceNorm (shifted^[M] h)
    have hH : 0 ≤ H := Real.sqrt_nonneg _
    have hK : 0 ≤ K := by unfold K; positivity
    have s : Summable (fun l : ℕ => 1 / (1 + (l : ℝ))^2) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_comm] using
        (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    refine ⟨_, s.mul_left (K * (|C| * H)), fun l u => ?_⟩
    let x := 1 + eigenvalue n l
    have hx : 1 ≤ x := le_add_of_nonneg_right (eigen_nonneg hn l)
    have hx' : 0 < x := by linarith
    have hc : |a l| ≤ |C| * (1 + (l : ℝ))^d :=
      (hC l).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have hY : 0 ≤ surfaceNorm (Y l) := Real.sqrt_nonneg _
    refine (uniform hn (hf l) L u).trans ?_
    rw [show f l = a l • Y l from rfl, scaleNorm]
    calc
      _ ≤ K * x^(n-1) * x^L.length * (|C| * (1 + (l : ℝ))^d * ((x^M)⁻¹ * H)) := by
        have e := dimBound hn l
        have p : Real.sqrt x ≤ x := Real.sqrt_le_self_iff.mpr (.inr hx)
        have q := decay hn hh (hp l) M
        gcongr
      _ = K * x^(n-1) * x^L.length * (x^M)⁻¹ * ((1 + (l : ℝ))^d * (|C| * H)) := by ring
      _ ≤ _ := cancelBound K (|C| * H) x _ d L.length (n-1) hK (by positivity)
        (by simp) (base hn l)
  exact ⟨summation f hs hb, fun L => ⟨hb L, (words f hs hb L).2⟩⟩

open Filter
open scoped Topology

private lemma denseZero (hn : 2 ≤ n) (hf : SphereSmooth f)
    (h : ∀ l Y, Y ∈ sphericalHarmonics n l → B Y f = 0) : f = 0 := by
  have allY : ∀ Y ∈ ⨆ l, sphericalHarmonics n l, SphereSmooth Y ∧ B Y f = 0 := by
    intro Y hY
    refine Submodule.iSup_induction _ (motive := fun Z => SphereSmooth Z ∧ B Z f = 0) hY
      (fun l Z hz => ⟨harmonicSmooth hz, h l Z hz⟩) ?_ ?_
    · exact ⟨harmonicSmooth ((sphericalHarmonics n 0).zero_mem), by simp [B]⟩
    · rintro X Z ⟨hx,ex⟩ ⟨hz,ez⟩
      exact ⟨plus hx hz, by rw [addB hx hz hf, ex, ez, add_zero]⟩
  apply definite hf
  apply le_antisymm _ (integral_nonneg fun _ => mul_self_nonneg _)
  let A := ∫ u, ‖f u‖ ∂σ n
  have ht : Tendsto (fun t : ℝ => t * A) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h0.mul_const A
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  obtain ⟨Y,hY,ey⟩ := GHarmonicBasis.uniform_density hn f (cts hf) t ht'
  obtain ⟨hy,e⟩ := allY Y hY
  have hs : SphereSmooth (f - Y) := by
    simpa [sub_eq_add_neg] using plus hf (scale (-1) hy)
  change B f f ≤ t * A
  rw [← sub_zero (B f f), ← e, ← subB hf hy hf]
  unfold A B
  rw [← integral_const_mul]
  apply integral_mono (prodInt hs hf) ((int hf).norm.const_mul t)
  intro u
  change (f - Y) u * f u ≤ t * ‖f u‖
  refine (le_abs_self _).trans ?_
  rw [abs_mul, Pi.sub_apply, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (ey u).le (abs_nonneg _)

private lemma pairSum (Y : ℕ → UnitSphere n → ℝ) (hy : ∀ l, SphereSmooth (Y l))
    (b : ℕ → ℝ) (s : Summable b) (bd : ∀ l u, ‖Y l u‖ ≤ b l)
    (hf : SphereSmooth f) :
    B (fun v => ∑' l, Y l v) f = ∑' l, B (Y l) f := by
  have hi (l) := prodInt (hy l) hf
  have hs : Summable (fun l => ∫ u, ‖Y l u * f u‖ ∂σ n) := by
    apply (s.mul_right (∫ u, ‖f u‖ ∂σ n)).of_norm_bounded
    intro l
    rw [Real.norm_of_nonneg (integral_nonneg fun u => norm_nonneg _), ← integral_const_mul]
    apply integral_mono (hi l).norm ((int hf).norm.const_mul _)
    intro u
    change ‖Y l u * f u‖ ≤ b l * ‖f u‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (bd l u) (norm_nonneg _)
  unfold B
  rw [integral_tsum_of_summable_integral_norm hi hs]
  simp only [tsum_mul_right]

theorem expansion : GHarmonicDecaySpec.expansion := by
  intro n hn h hh Y hp u
  have a := rescaled hn hh Y hp (fun _ => 1) ⟨1,0,by simp⟩
  simp only [one_smul] at a
  let g := fun v => ∑' l, Y l v
  have hg : SphereSmooth g := a.1
  obtain ⟨b,s,bd⟩ := (a.2 []).1
  have hy (l) := harmonicSmooth (hp l).2.1
  have hs : SphereSmooth (h - g) := by
    simpa [sub_eq_add_neg] using plus hh (scale (-1) hg)
  have eq : h - g = 0 := by
    apply denseZero hn hs
    intro l Z hz
    have z := harmonicSmooth hz
    have e : B (h - Y l) Z = 0 := (hp l).2.2.2 Z hz
    rw [subB hh (hy l) z] at e
    rw [comm, subB hh hg z, show B g Z = _ from pairSum Y hy b s bd z,
      tsum_eq_single l (fun k hk => show B (Y k) Z = 0 from orthogonality hn hk (hp k).2.1 hz)]
    exact e
  rw [sub_eq_zero.mp eq]
  exact (a.2 []).2 u

end A056.Geometry.GHarmonicDecay
