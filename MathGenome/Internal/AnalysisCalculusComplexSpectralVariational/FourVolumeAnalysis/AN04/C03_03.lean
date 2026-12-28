import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C03_03
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch19.LogarithmRootMonodromy
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch19.PermanenceRelations

open Filter Set
open scoped Topology
namespace FourVolumeAnalysis.AN04.C03_03
open Specs.FourVolumeAnalysis.AN04.C03_03
open D12Complex D12Complex.LogarithmRootMonodromy

theorem log_paths : log_paths_type := logarithm_continues
theorem root_paths : root_paths_type := root_continues

private lemma circle_cont : Continuous circle := by unfold circle; fun_prop
private lemma circle_ne (t : unitInterval) : circle t ≠ 0 := Complex.exp_ne_zero _
private lemma start : circle 0 = 1 := by simp [circle]
private lemma finish : circle 1 = circle 0 := by
  rw [start]
  simp [circle, Complex.exp_two_pi_mul_I]

private lemma log_relation {a b : ℂ} (hab : b = a) (ha : a ≠ 0)
    (φ : HolomorphicGerm a) (ψ : HolomorphicGerm b)
    (hφ : IsLogarithmGerm φ) (hψ : IsLogarithmGerm ψ)
    (c : ℂ) (hc : Complex.exp c = 1) (hv : ψ.value = φ.value + c) :
    ∀ f g : ℂ → ℂ, φ.val = (f : Germ (𝓝 a) ℂ) →
      ψ.val = (g : Germ (𝓝 b) ℂ) → g =ᶠ[𝓝 a] (fun z => f z + c) := by
  subst b
  obtain ⟨U,F,haU,hF,hrep⟩ := φ.property
  have hFc : HolomorphicOn U (fun z => F z + c) :=
    ⟨hF.1, fun z hz => (hF.2 z hz).add (differentiableAt_const _)⟩
  let χ := HolomorphicGerm.ofFunction _ hFc haU
  have hExp : (Complex.exp ∘ F) =ᶠ[𝓝 a] (fun z : ℂ => z) :=
    Germ.coe_eq.mp (by simpa only [IsLogarithmGerm, ← hrep, Germ.map_coe] using hφ)
  have hχ : IsInverseGerm Complex.exp χ := by
    apply Germ.coe_eq.mpr
    filter_upwards [hExp] with z hz
    change Complex.exp (F z + c) = z
    rw [Complex.exp_add, hc, mul_one]
    exact hz
  have he : ψ = χ := by
    apply inverseGerm_eq hψ hχ _ (inverseBranches_inj exp_hasInverseBranches ha
      (inverseGerm_value hψ))
    change ψ.value = F a + c
    rw [hv, HolomorphicGerm.value, ← hrep]
    rfl
  intro f g hf hg
  have eg : g =ᶠ[𝓝 a] (fun z => F z + c) :=
    Germ.coe_eq.mp (by rw [← hg, he]; rfl)
  have ef := Germ.coe_eq.mp (hrep.trans hf)
  filter_upwards [eg, ef] with z hz hez
  rw [hz, hez]

local notation "τ" => (2 * (Real.pi : ℂ) * Complex.I)

theorem log_loop : log_loop_type := by
  intro φ hφ
  let L : unitInterval → ℂ := fun t => φ.value + τ * (t : ℝ)
  have hl : ∀ t, Complex.exp (L t) = circle t := by
    intro t
    unfold L
    rw [Complex.exp_add, inverseGerm_value (p := Complex.exp) hφ, start, one_mul]
    rfl
  obtain ⟨Φ,hΦ,hg,hv⟩ := continuation_of_lift exp_hasInverseBranches circle circle_cont
    circle_ne L (by unfold L; fun_prop) hl φ hφ (by simp [L])
  refine ⟨⟨Φ,hΦ⟩,?_⟩
  intro Ψ hΨ
  rw [ContinuationOperations.continuation_unique _ circle φ Ψ Φ hΨ hΦ 1]
  exact log_relation finish (circle_ne 0) φ (Φ 1) hφ (hg 1) τ
    Complex.exp_two_pi_mul_I (by simp [hv, L])

theorem root_loop : root_loop_type := by
  intro n hn φ hφ
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let L : unitInterval → ℂ := fun t => Complex.exp (τ * (t : ℝ) / n) * φ.value
  have hl : ∀ t, L t ^ n = circle t := by
    intro t
    unfold L
    rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn',
      inverseGerm_value (p := fun w => w ^ n) hφ, start, mul_one]
    rfl
  obtain ⟨Φ,hΦ,hg,hv⟩ := continuation_of_lift (pow_hasInverseBranches n hn)
    circle circle_cont circle_ne L (by unfold L; fun_prop) hl φ hφ (by simp [L])
  refine ⟨⟨Φ,hΦ⟩,?_⟩
  intro Ψ hΨ
  rw [ContinuationOperations.continuation_unique _ circle φ Ψ Φ hΨ hΦ 1]
  refine root_germ_relation_of_values n hn finish.symm (circle_ne 0)
    φ (Φ 1) hφ (hg 1) (Complex.exp (τ / n)) ?_ (by simp [hv, L])
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hn', Complex.exp_two_pi_mul_I]

private lemma entire_family (Ω : Set ℂ) (γ : unitInterval → ℂ)
    (hΩ : IsDomain Ω) (hc : Continuous γ) (hm : ∀ t, γ t ∈ Ω)
    (f : ℂ → ℂ) (hf : HolomorphicOn univ f) :
    ∃ Ψ : GermFamily γ, IsContinuation Ω γ (Ψ 0) Ψ ∧
      ∀ t, (Ψ t).val = (f : Germ (𝓝 (γ t)) ℂ) := by
  refine ⟨fun t => HolomorphicGerm.ofFunction f hf (mem_univ (γ t)),
    ⟨hΩ,hc,hm,rfl,?_⟩,fun _ => rfl⟩
  intro s
  exact ⟨univ,f,univ,isOpen_univ,mem_univ s,hf,fun _ _ => ⟨mem_univ _,rfl⟩⟩

theorem pole : pole_type := by
  intro a b hab γ
  have h0 : γ 0 ≠ b := by simpa [γ] using hab
  have h1 : γ 1 = b := by simp [γ]
  let r : ℂ → ℂ := fun z => 1 / (z - b)
  have hr : HolomorphicOn {z | z ≠ b} r :=
    ⟨isOpen_ne, fun z hz => (differentiableAt_const _).div
      (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hz)⟩
  let φ := HolomorphicGerm.ofFunction r hr h0
  refine ⟨φ,rfl,?_⟩
  rintro Ω ⟨Φ,hΦ⟩
  have ⟨hΩ,hc,hm,hi,_⟩ := hΦ
  obtain ⟨Ψ,hΨ,hsub⟩ := entire_family Ω γ hΩ hc hm (fun z => z - b)
    ⟨isOpen_univ,fun _ _ => differentiableAt_id.sub (differentiableAt_const _)⟩
  obtain ⟨Ξ,hΞ,hone⟩ := entire_family Ω γ hΩ hc hm (fun _ => 1)
    ⟨isOpen_univ,fun _ _ => differentiableAt_const _⟩
  obtain ⟨Θ,hΘ,hprod⟩ := PermanenceRelations.product_continuation Ω γ φ (Ψ 0) Φ Ψ hΦ hΨ
  have hinit : Θ 0 = Ξ 0 := by
    apply Subtype.ext
    rw [hprod 0 r _ (by rw [hi]; rfl) (hsub 0), hone 0]
    apply Germ.coe_eq.mpr
    filter_upwards [isOpen_ne.mem_nhds h0] with z hz
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hz)
  rw [hinit] at hΘ
  have he := ContinuationOperations.continuation_unique Ω γ (Ξ 0) Θ Ξ hΘ hΞ 1
  obtain ⟨U,f,_,_,hf⟩ := (Φ 1).property
  have e := hprod 1 f _ hf.symm (hsub 1)
  rw [he, hone 1] at e
  have ev : (1 : ℂ) = f (γ 1) * (γ 1 - b) := (Germ.coe_eq.mp e).self_of_nhds
  simp [h1] at ev

end FourVolumeAnalysis.AN04.C03_03
