import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.CharacterData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.RealDual
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.RealVectorSpace

/-! The real line is its own compact-open character group under the positive Fourier pairing. -/

open Filter Function Set Topology

namespace AN06.Groups

/-- The character of the real line of frequency `t`. -/
noncomputable def realCharacter : Multiplicative ℝ →* AddCharacterGroup ℝ :=
  Specs.AN06.Groups.realCharacter

@[simp]
theorem realCharacter_apply (t x : Multiplicative ℝ) :
    realCharacter t x = Circle.exp (2 * Real.pi * x.toAdd * t.toAdd) :=
  rfl

theorem continuous_realCharacter : Continuous (realCharacter : Multiplicative ℝ → _) := by
  refine ContinuousMonoidHom.continuous_of_continuous_uncurry
    (fun t : Multiplicative ℝ => (realCharacter t : Multiplicative ℝ →ₜ* Circle)) ?_
  change Continuous (fun p : Multiplicative ℝ × Multiplicative ℝ =>
    Circle.exp (2 * Real.pi * p.2.toAdd * p.1.toAdd))
  exact Circle.exp.continuous.comp
    ((continuous_const.mul (continuous_toAdd.comp continuous_snd)).mul
      (continuous_toAdd.comp continuous_fst))

private theorem realCharacter_surjective :
    Surjective (realCharacter : Multiplicative ℝ → AddCharacterGroup ℝ) := by
  intro χ
  let f : C(ℝ, Circle) :=
    ⟨fun x => χ (Multiplicative.ofAdd x), (map_continuous χ).comp continuous_ofAdd⟩
  have hzero : Circle.exp 0 = f 0 := by
    change Circle.exp 0 = χ 1
    simp
  obtain ⟨g, ⟨hg₀, hg⟩, _⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 0 hzero
  have hg_apply (x : ℝ) : Circle.exp (g x) = χ (Multiplicative.ofAdd x) :=
    congrFun hg x
  -- Translating the input or adding the value of the lift gives the same lift.
  have hg_add (x y : ℝ) : g (x + y) = g x + g y := by
    apply congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
      (g.continuous.comp (continuous_id.add continuous_const))
      (g.continuous.add continuous_const) ?_ (a := 0) ?_) x
    · funext z
      change Circle.exp (g (z + y)) = Circle.exp (g z + g y)
      rw [Circle.exp_add, hg_apply, hg_apply, hg_apply, ← map_mul]
      rfl
    · change g (0 + y) = g 0 + g y
      rw [hg₀, zero_add, zero_add]
  let A : ℝ →+ ℝ := { toFun := g, map_zero' := hg₀, map_add' := hg_add }
  have hlinear (x : ℝ) : g x = x * g 1 := by
    have hA : Continuous A := g.continuous
    change A x = x * A 1
    simpa only [smul_eq_mul, mul_one] using map_real_smul A hA x (1 : ℝ)
  refine ⟨Multiplicative.ofAdd (g 1 / (2 * Real.pi)), PontryaginDual.ext fun x => ?_⟩
  calc
    _ = Circle.exp (g x.toAdd) := by
      rw [realCharacter_apply]
      congr 1
      change 2 * Real.pi * x.toAdd * (g 1 / (2 * Real.pi)) = g x.toAdd
      rw [hlinear x.toAdd]
      field_simp [Real.pi_ne_zero]
    _ = χ x := hg_apply x.toAdd

private theorem isInducing_realCharacter :
    IsInducing (realCharacter : Multiplicative ℝ → AddCharacterGroup ℝ) := by
  refine IsTopologicalGroup.isInducing_iff_nhds_one.mpr ?_
  refine le_antisymm (Filter.map_le_iff_le_comap.mp ?_) ?_
  · change Tendsto realCharacter (𝓝 1) (𝓝 1)
    simpa only [map_one] using (continuous_realCharacter.continuousAt (x := 1)).tendsto
  intro S hS
  have hS₀ : Multiplicative.ofAdd ⁻¹' S ∈ 𝓝 (0 : ℝ) :=
    continuous_ofAdd.continuousAt (x := (0 : ℝ)) hS
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hS₀
  -- Each parameter with absolute value at least ε attains the antipode on this compact set.
  let K : Set (Multiplicative ℝ) :=
    Multiplicative.ofAdd '' Metric.closedBall (0 : ℝ) (2 * ε)⁻¹
  have hK : IsCompact K := (isCompact_closedBall (0 : ℝ) _).image continuous_ofAdd
  let U : Set Circle := {Circle.exp Real.pi}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hone : (1 : Circle) ∈ U := by
    change (1 : Circle) ≠ Circle.exp Real.pi
    intro h
    have h' := congrArg (fun z : Circle => (z : ℂ)) h
    simp [Circle.coe_exp, Complex.exp_pi_mul_I] at h'
    have hre := congrArg Complex.re h'
    norm_num at hre
  let V : Set (AddCharacterGroup ℝ) := {χ | MapsTo χ K U}
  have hV : V ∈ 𝓝 (1 : AddCharacterGroup ℝ) := by
    have hopen : IsOpen V := isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hK hU)
    exact hopen.mem_nhds fun x _ => by simpa only [PontryaginDual.one_apply] using hone
  refine Filter.mem_comap.mpr ⟨V, hV, fun t ht => hball ?_⟩
  change t.toAdd ∈ Metric.ball (0 : ℝ) ε
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  by_contra! hlarge
  have ht₀ : t.toAdd ≠ 0 := by
    intro heq
    rw [heq, abs_zero] at hlarge
    exact (not_le_of_gt hε) hlarge
  let x : ℝ := (2 * t.toAdd)⁻¹
  have hx : Multiplicative.ofAdd x ∈ K := by
    refine mem_image_of_mem _ ?_
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    dsimp [x]
    rw [abs_inv, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    exact inv_anti₀ (by positivity) (by linarith)
  have hphase : 2 * Real.pi * x * t.toAdd = Real.pi := by
    dsimp [x]
    field_simp
  have htest : realCharacter t (Multiplicative.ofAdd x) ∈ U := ht hx
  rw [realCharacter_apply, show (Multiplicative.ofAdd x).toAdd = x from rfl, hphase] at htest
  exact htest rfl

/-- The positive Fourier pairing identifies the real line with its whole compact-open dual. -/
theorem isHomeomorph_realCharacter :
    IsHomeomorph (realCharacter : Multiplicative ℝ → AddCharacterGroup ℝ) :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨⟨isInducing_realCharacter, isInducing_realCharacter.injective⟩, realCharacter_surjective⟩

/-- The real-line duality as a continuous multiplicative equivalence. -/
noncomputable def realDualEquiv : Multiplicative ℝ ≃ₜ* AddCharacterGroup ℝ where
  __ := isHomeomorph_realCharacter.homeomorph realCharacter
  map_mul' := map_mul realCharacter

@[simp]
theorem realDualEquiv_apply (t : Multiplicative ℝ) :
    realDualEquiv t = realCharacter t :=
  rfl

end AN06.Groups
