import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Topology.Homotopy.Lifting
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch04.IndexOperationsHomotopy

noncomputable section

open Set Metric unitInterval
open scoped ComplexConjugate BigOperators

namespace YeChenII.WindingSpec

/-- A continuous parametrized loop with no prescribed basepoint. -/
abbrev Loop (X : Type) [TopologicalSpace X] := {γ : C(I, X) // γ 1 = γ 0}

abbrev Loop_type := (X : Type) → [TopologicalSpace X] → Type

def Avoids (γ : Loop ℂ) (a : ℂ) : Prop := ∀ t : I, γ.val t ≠ a

def period : ℂ := (2 * Real.pi : ℝ) * Complex.I

def puncturedPath (γ : Loop ℂ) (a : ℂ) (h : Avoids γ a) :
    C(I, {z : ℂ // z ≠ 0}) :=
  ⟨fun t => ⟨γ.val t - a, sub_ne_zero.mpr (h t)⟩,
    (γ.val.continuous.sub continuous_const).subtype_mk _⟩

/-- Lift the translated curve by the covering exponential, starting at any fixed
choice of logarithm of its initial point. -/
def logLift (γ : Loop ℂ) (a : ℂ) (h : Avoids γ a) : C(I, ℂ) :=
  Complex.isCoveringMap_exp.liftPath (puncturedPath γ a h) (Complex.log (γ.val 0 - a))
    (Subtype.ext (Complex.exp_log (sub_ne_zero.mpr (h 0))).symm)

abbrev windingNumber_type := (γ : Loop ℂ) → (a : ℂ) → Avoids γ a → ℤ

/-- The integer change of continuous argument, normalized by one positive turn. -/
def windingNumber : windingNumber_type := fun γ a h =>
  ⌊((logLift γ a h 1).im - (logLift γ a h 0).im) / (2 * Real.pi)⌋

def windingNumber_lift_type : Prop :=
  ∀ (γ : Loop ℂ) (a : ℂ) (h : Avoids γ a) (L : C(I, ℂ)),
    (∀ t : I, Complex.exp (L t) = γ.val t - a) →
    L 1 - L 0 = (windingNumber γ a h : ℂ) * period

def windingNumber_argument_type : Prop :=
  ∀ (γ : Loop ℂ) (a : ℂ) (h : Avoids γ a),
    ∃ θ : C(I, ℝ), (∀ t : I, γ.val t - a =
      (‖γ.val t - a‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) ∧
      θ 1 - θ 0 = 2 * Real.pi * windingNumber γ a h

/-- A homotopy through closed curves, with the basepoint allowed to move. -/
def windingNumber_homotopy_type : Prop :=
  ∀ (γ δ : Loop ℂ) (a : ℂ) (hγ : Avoids γ a) (hδ : Avoids δ a)
    (H : C(I × I, ℂ)),
    (∀ t : I, H (0, t) = γ.val t) →
    (∀ t : I, H (1, t) = δ.val t) →
    (∀ s : I, H (s, 1) = H (s, 0)) →
    (∀ p : I × I, H p ≠ a) →
    windingNumber γ a hγ = windingNumber δ a hδ

def windingNumber_uniform_type : Prop :=
  ∀ (γ : Loop ℂ) (a : ℂ) (hγ : Avoids γ a), ∃ ε : ℝ, 0 < ε ∧
    ∀ (δ : Loop ℂ), (∀ t : I, dist (γ.val t) (δ.val t) < ε) →
      ∃ hδ : Avoids δ a, windingNumber γ a hγ = windingNumber δ a hδ

def loopPath (γ : Loop ℂ) : Path (γ.val 0) (γ.val 0) :=
  ⟨γ.val, rfl, γ.property⟩

abbrev concatLoop_type := (γ δ : Loop ℂ) → γ.val 0 = δ.val 0 → Loop ℂ

def concatLoop : concatLoop_type := fun γ δ h =>
  let p := (loopPath γ).trans ((loopPath δ).cast h h)
  ⟨p.toContinuousMap, p.target.trans p.source.symm⟩

def windingNumber_concat_type : Prop :=
  ∀ (γ δ : Loop ℂ) (h : γ.val 0 = δ.val 0) (a : ℂ)
    (hγ : Avoids γ a) (hδ : Avoids δ a) (hγδ : Avoids (concatLoop γ δ h) a),
    windingNumber (concatLoop γ δ h) a hγδ = windingNumber γ a hγ + windingNumber δ a hδ

def mulLoop (γ δ : Loop ℂ) : Loop ℂ :=
  ⟨γ.val * δ.val, by change γ.val 1 * δ.val 1 = γ.val 0 * δ.val 0
                     rw [γ.property, δ.property]⟩

def powLoop (γ : Loop ℂ) (n : ℕ) : Loop ℂ :=
  ⟨γ.val ^ n, by change γ.val 1 ^ n = γ.val 0 ^ n
                 rw [γ.property]⟩

def conjLoop (γ : Loop ℂ) : Loop ℂ :=
  ⟨⟨fun t => conj (γ.val t), Complex.continuous_conj.comp γ.val.continuous⟩,
    congrArg conj γ.property⟩

def windingNumber_mul_type : Prop :=
  ∀ (γ δ : Loop ℂ) (hγ : Avoids γ 0) (hδ : Avoids δ 0) (h : Avoids (mulLoop γ δ) 0),
    windingNumber (mulLoop γ δ) 0 h = windingNumber γ 0 hγ + windingNumber δ 0 hδ

def windingNumber_pow_type : Prop :=
  ∀ (γ : Loop ℂ) (n : ℕ) (hγ : Avoids γ 0) (h : Avoids (powLoop γ n) 0),
    windingNumber (powLoop γ n) 0 h = n * windingNumber γ 0 hγ

/-- A pointwise integral power of a nonvanishing loop. -/
def zpowLoop (γ : Loop ℂ) (hγ : Avoids γ 0) (n : ℤ) : Loop ℂ :=
  ⟨⟨fun t => γ.val t ^ n, γ.val.continuous.zpow₀ n (fun t => Or.inl (hγ t))⟩,
    congrArg (fun z : ℂ => z ^ n) γ.property⟩

theorem zpowLoop_avoids (γ : Loop ℂ) (hγ : Avoids γ 0) (n : ℤ) :
    Avoids (zpowLoop γ hγ n) 0 := fun t => zpow_ne_zero n (hγ t)

def windingNumber_zpow_type : Prop :=
  ∀ (γ : Loop ℂ) (hγ : Avoids γ 0) (n : ℤ),
    windingNumber (zpowLoop γ hγ n) 0 (zpowLoop_avoids γ hγ n) = n * windingNumber γ 0 hγ

def windingNumber_conj_type : Prop :=
  ∀ (γ : Loop ℂ) (a : ℂ) (hγ : Avoids γ a) (h : Avoids (conjLoop γ) (conj a)),
    windingNumber (conjLoop γ) (conj a) h = - windingNumber γ a hγ

/-- The positive, once around parametrization, with radius zero allowed. -/
def circleParam (c : ℂ) (r : ℝ) (t : I) : ℂ := circleMap c r (2 * Real.pi * t.val)

theorem circleParam_closed (c : ℂ) (r : ℝ) : circleParam c r 1 = circleParam c r 0 := by
  simp [circleParam, circleMap, Complex.exp_two_pi_mul_I]

theorem continuous_circleParam (c : ℂ) (r : ℝ) : Continuous (circleParam c r) := by
  unfold circleParam circleMap
  fun_prop

/-- Apply a map to one positive circle in its domain. -/
def circleImageLoop (K : Set ℂ) (F : ℂ → ℂ) (hF : ContinuousOn F K)
    (c : ℂ) (r : ℝ) (hc : ∀ t : I, circleParam c r t ∈ K) : Loop ℂ :=
  ⟨⟨F ∘ circleParam c r, hF.comp_continuous (continuous_circleParam c r) hc⟩,
    congrArg F (circleParam_closed c r)⟩

theorem circleParam_mem_closedBall (c : ℂ) {r : ℝ} (hr : 0 ≤ r) (t : I) :
    circleParam c r t ∈ closedBall c r := circleMap_mem_closedBall c hr _

def windingNumber_disk_type : Prop :=
  ∀ (c : ℂ) (r : ℝ), ∀ hr : 0 ≤ r, ∀ (F : ℂ → ℂ)
    (hF : ContinuousOn F (closedBall c r)) (a : ℂ)
    (hn : ∀ z ∈ closedBall c r, F z ≠ a),
    windingNumber (circleImageLoop _ F hF c r (circleParam_mem_closedBall c hr)) a
      (fun t => hn _ (circleParam_mem_closedBall c hr t)) = 0

def windingNumber_positiveCircle_type : Prop :=
  ∀ (c : ℂ) (r : ℝ), 0 < r → ∀ (h : Avoids (circleImageLoop univ id continuousOn_id c r
      (fun _ => mem_univ _)) c),
    windingNumber _ c h = 1

def contourLoop (p : D12Complex.PiecewiseC1Path) (hp : p.IsClosed) : Loop ℂ := by
  let time : I → ℝ := fun t => p.path.a + (p.path.b - p.path.a) * (t : ℝ)
  have ht (t : I) : time t ∈ Icc p.path.a p.path.b := by
    have hd := sub_nonneg.mpr p.path.ordered
    have h₀ := mul_nonneg hd t.property.1
    have h₁ := mul_nonneg hd (sub_nonneg.mpr t.property.2)
    exact ⟨by dsimp [time]; linarith, by dsimp [time]; linarith⟩
  refine ⟨⟨p ∘ time, p.path.continuousOn.comp_continuous (by dsimp [time]; fun_prop) ht⟩, ?_⟩
  simpa [time, Function.comp_def] using (show p p.path.b = p p.path.a from hp)

def windingNumber_contourIndex_type : Prop :=
  ∀ (p : D12Complex.PiecewiseC1Path) (hp : p.IsClosed) (a : ℂ)
    (h : Avoids (contourLoop p hp) a),
    p.index a = (windingNumber (contourLoop p hp) a h : ℂ)

/-- A closed disk with the open interiors of finitely many disks removed.
The circles on the boundary are all traversed counterclockwise. -/
def perforatedDisk (c : ℂ) (r : ℝ) (n : ℕ) (b : Fin n → ℂ) (s : Fin n → ℝ) :=
  closedBall c r \ ⋃ i, ball (b i) (s i)

theorem outerCircle_mem_perforatedDisk {c : ℂ} {r : ℝ} {n : ℕ}
    {b : Fin n → ℂ} {s : Fin n → ℝ} (hr : 0 ≤ r)
    (hinside : ∀ i, closedBall (b i) (s i) ⊆ ball c r) (t : I) :
    circleParam c r t ∈ perforatedDisk c r n b s := by
  refine ⟨circleParam_mem_closedBall c hr t, ?_⟩
  intro hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  exact circleMap_notMem_ball c r _ (hinside i (ball_subset_closedBall hi))

theorem innerCircle_mem_perforatedDisk {c : ℂ} {r : ℝ} {n : ℕ}
    {b : Fin n → ℂ} {s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (hinside : ∀ i, closedBall (b i) (s i) ⊆ ball c r)
    (hpair : Pairwise fun i j => Disjoint (ball (b i) (s i)) (ball (b j) (s j)))
    (i : Fin n) (t : I) : circleParam (b i) (s i) t ∈ perforatedDisk c r n b s := by
  have hi := circleParam_mem_closedBall (b i) (hs i).le t
  refine ⟨ball_subset_closedBall (hinside i hi), ?_⟩
  intro hz
  obtain ⟨j, hj⟩ := mem_iUnion.mp hz
  by_cases hij : i = j
  · subst j
    exact circleMap_notMem_ball _ _ _ hj
  have hd := (hpair hij).closure_left isOpen_ball
  rw [closure_ball _ (hs i).ne'] at hd
  exact Set.disjoint_left.mp hd hi hj

def windingNumber_perforatedDisk_type : Prop :=
  ∀ (c : ℂ) (r : ℝ) (n : ℕ) (b : Fin n → ℂ) (s : Fin n → ℝ)
    (hr : 0 < r) (hs : ∀ i, 0 < s i)
    (hinside : ∀ i, closedBall (b i) (s i) ⊆ ball c r)
    (hpair : Pairwise fun i j => Disjoint (ball (b i) (s i)) (ball (b j) (s j))),
    ∀ (F : ℂ → ℂ) (hF : ContinuousOn F (perforatedDisk c r n b s))
      (hn : ∀ z ∈ perforatedDisk c r n b s, F z ≠ 0),
    let hc := outerCircle_mem_perforatedDisk hr.le hinside
    let hb := innerCircle_mem_perforatedDisk hs hinside hpair
    windingNumber (circleImageLoop _ F hF c r hc) 0 (fun t => hn _ (hc t)) =
      ∑ i : Fin n, windingNumber (circleImageLoop _ F hF (b i) (s i) (hb i)) 0
        (fun t => hn _ (hb i t))

end YeChenII.WindingSpec
