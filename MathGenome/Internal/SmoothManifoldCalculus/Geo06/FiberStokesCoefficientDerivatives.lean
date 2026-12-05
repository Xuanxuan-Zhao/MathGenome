import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberStokesCoefficientDerivatives
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! First derivatives of the fixed compact coordinate integrals in D04.05. -/
set_option autoImplicit false
noncomputable section

namespace Geo06.FiberStokesCoefficientDerivatives

open Specs.Geo06.FiberStokesCoefficientDerivatives
open Filter MeasureTheory Metric Set
open scoped Topology BigOperators
universe u v w

abbrev fixBaseArguments : fixBaseArgumentsType.{u} := @fixBaseArgumentsValue.{u}
abbrev fixFiberArguments : fixFiberArgumentsType.{u} := @fixFiberArgumentsValue.{u}

@[simp] theorem fixBaseArguments_apply
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l r : ℕ} (v : Fin l → E) (A : Form E (l + r)) (w : Fin r → E) :
    fixBaseArguments v A w = A (Fin.append v w) := rfl

@[simp] theorem fixFiberArguments_apply
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l r : ℕ} (w : Fin r → E) (A : Form E (l + r)) (v : Fin l → E) :
    fixFiberArguments w A v = A (Fin.append v w) := rfl

/-- A fixed compact chart support requires joint continuity only on the
product of the parameter neighborhood with that support. The integrand may
be extended by zero across the edge of a half-space chart. -/
theorem hasFDerivAt_integral_compact_of_mem_nhds
    {X : Type u} {Y : Type v} {Z : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (K : Set Y) (hK : IsCompact K) (s : Set X) (x₀ : X) (hs : s ∈ 𝓝 x₀)
    (F : X × Y → Z) (G : X × Y → X →L[ℝ] Z)
    (hF : ContinuousOn F (s ×ˢ K)) (hG : ContinuousOn G (s ×ˢ K))
    (hD : ∀ x ∈ s, ∀ y ∈ K, HasFDerivAt (fun z => F (z, y)) (G (x, y)) x) :
    HasFDerivAt (fun x => ∫ y in K, F (x, y) ∂μ)
      (∫ y in K, G (x₀, y) ∂μ) x₀ := by
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.1 hs
  have hr₂ : 0 < r / 2 := half_pos hr
  have hs₂ : closedBall x₀ (r / 2) ⊆ s :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrK
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ (r / 2)).prod hK).exists_bound_of_continuousOn
    (hG.mono fun _ hx => ⟨hs₂ hx.1, hx.2⟩)
  have hFs (x : X) (hx : x ∈ s) : ContinuousOn (fun y => F (x, y)) K :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx, hy⟩)
  have hx₀ : x₀ ∈ s := mem_of_mem_nhds hs
  have hGs : ContinuousOn (fun y => G (x₀, y)) K :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx₀, hy⟩)
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  have hAE : ∀ᵐ y ∂μ.restrict K, y ∈ K := self_mem_ae_restrict hK.isClosed.measurableSet
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := ball x₀ (r / 2)) (bound := fun _ => C) (ball_mem_nhds _ hr₂)
  · exact Filter.mem_of_superset hs fun x hx => (hFs x hx).aestronglyMeasurable hK.isClosed.measurableSet
  · exact (hFs x₀ hx₀).integrableOn_compact hK
  · exact hGs.aestronglyMeasurable hK.isClosed.measurableSet
  · exact hAE.mono fun y hy x hx => hC (x, y) ⟨ball_subset_closedBall hx, hy⟩
  · exact integrable_const C
  · exact hAE.mono fun y hy x hx => hD x (hs₂ (ball_subset_closedBall hx)) y hy

/-- A finite chart localization may use a different measure space support
for each coefficient term. Differentiation sums the derivatives of those
fixed compact integrals. -/
theorem hasFDerivAt_sum_integral_compact
    {ι : Type w} {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (I : Finset ι) (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (K : ι → Set Y) (hK : ∀ i ∈ I, IsCompact (K i))
    (s : Set X) (x₀ : X) (hs : s ∈ 𝓝 x₀)
    (F : ι → X × Y → ℝ) (G : ι → X × Y → X →L[ℝ] ℝ)
    (hF : ∀ i ∈ I, ContinuousOn (F i) (s ×ˢ K i))
    (hG : ∀ i ∈ I, ContinuousOn (G i) (s ×ˢ K i))
    (hD : ∀ i ∈ I, ∀ x ∈ s, ∀ y ∈ K i, HasFDerivAt (fun z => F i (z, y)) (G i (x, y)) x) :
    HasFDerivAt (fun x => ∑ i ∈ I, ∫ y in K i, F i (x, y) ∂μ)
      (∑ i ∈ I, ∫ y in K i, G i (x₀, y) ∂μ) x₀ := by
  have h := HasFDerivAt.sum (u := I) fun i hi =>
    hasFDerivAt_integral_compact_of_mem_nhds μ (K i) (hK i hi) s x₀ hs
      (F i) (G i) (hF i hi) (hG i hi) (hD i hi)
  convert h using 1
  funext x
  rw [Finset.sum_apply]

theorem hasFDerivAt_integral_compact
    {X : Type u} {Y : Type v} {Z : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (K : Set Y) (hK : IsCompact K)
    (F : X × Y → Z) (G : X × Y → X →L[ℝ] Z) (x₀ : X)
    (hF : Continuous F) (hG : Continuous G)
    (hD : ∀ x y, HasFDerivAt (fun z => F (z, y)) (G (x, y)) x) :
    HasFDerivAt (fun x => ∫ y in K, F (x, y) ∂μ)
      (∫ y in K, G (x₀, y) ∂μ) x₀ := by
  exact hasFDerivAt_integral_compact_of_mem_nhds μ K hK univ x₀ Filter.univ_mem
    F G hF.continuousOn hG.continuousOn (fun x _ y _ => hD x y)

theorem removeNth_append_right
    {A : Type u} {l r : ℕ} (v : Fin l → A) (w : Fin (r + 1) → A) (j : Fin (r + 1)) :
    (j.natAdd l).removeNth (Fin.append (m := l) (n := r + 1) v w) = Fin.append v (j.removeNth w) := by
  funext i
  refine Fin.addCases (m := l) (n := r) (fun k => ?_) (fun k => ?_) i
  · have hk : (k.castAdd r).castSucc < j.natAdd l := by
      simp [Fin.lt_def]; omega
    rw [Fin.removeNth_apply, Fin.succAbove_of_castSucc_lt _ _ hk]
    have hi : (k.castAdd r).castSucc = k.castAdd (r + 1) := Fin.ext rfl
    rw [hi, Fin.append_left, Fin.append_left]
  · rw [Fin.append_right, Fin.removeNth_apply, Fin.removeNth_apply]
    have hi : (j.natAdd l).succAbove (k.natAdd l) = (j.succAbove k).natAdd l := by
      apply Fin.ext
      by_cases hk : k.castSucc < j
      · have h : (k.natAdd l).castSucc < j.natAdd l := by
          simpa [Fin.lt_def] using hk
        simp only [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt _ _ hk,
          Fin.val_natAdd, Fin.val_castSucc]
      · have hk' := le_of_not_gt hk
        have h : j.natAdd l ≤ (k.natAdd l).castSucc := by
          simpa [Fin.le_def] using hk'
        simp only [Fin.succAbove_of_le_castSucc _ _ h, Fin.succAbove_of_le_castSucc _ _ hk',
          Fin.val_natAdd, Fin.val_succ]
        omega
    rw [hi, Fin.append_right]

/-- Splitting the alternating differential in base-first argument order.
The fiber derivative sums have the additional factor determined by the
number of preceding base arguments. -/
theorem extDeriv_base_first
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {l r : ℕ} {F : X × Y → ((X × Y) [⋀^Fin (l + r)]→L[ℝ] ℝ)} {z : X × Y}
    (hF : DifferentiableAt ℝ F z)
    (v : Fin l → X) (w : Fin (r + 1) → Y) :
    let args := Fin.append (fun i => (v i, 0)) (fun i => (0, w i))
    extDeriv F z args =
      (∑ i : Fin l, (-1 : ℤ) ^ i.val •
        fderiv ℝ (fun x => F x ((i.castAdd (r + 1)).removeNth args)) z (v i, 0)) +
      (-1 : ℤ) ^ l • (∑ j : Fin (r + 1), (-1 : ℤ) ^ j.val •
        fderiv ℝ (fun x => F x (Fin.append (fun i => (v i, 0)) (j.removeNth (fun i => (0, w i))))) z (0, w j)) := by
  let args := Fin.append (fun i => (v i, (0 : Y))) (fun i => ((0 : X), w i))
  let t : Fin (l + (r + 1)) → ℝ := fun i =>
    (-1 : ℤ) ^ i.val • fderiv ℝ (fun x => F x (i.removeNth args)) z (args i)
  calc
    extDeriv F z args = ∑ i, t i := extDeriv_apply hF args
    _ = _ := by
      rw [Fin.sum_univ_add (a := l) (b := r+1) t, Finset.smul_sum]
      congr 1
      · simp only [t, args, Fin.append_left, Fin.val_castAdd]
      · apply Finset.sum_congr rfl
        intro j _
        simp only [t, args, Fin.append_right, Fin.val_natAdd, pow_add, mul_smul, removeNth_append_right]

private theorem fderiv_partial_first
    {X : Type u} {Y : Type v} {Z : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : X × Y → Z} {x : X} {y : Y} (hF : DifferentiableAt ℝ F (x, y)) (v : X) :
    fderiv ℝ (fun u => F (u, y)) x v = fderiv ℝ F (x, y) (v, 0) := by
  have h := hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
  exact congrFun (congrArg DFunLike.coe h.fderiv) v

private theorem fderiv_partial_second
    {X : Type u} {Y : Type v} {Z : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : X × Y → Z} {x : X} {y : Y} (hF : DifferentiableAt ℝ F (x, y)) (w : Y) :
    fderiv ℝ (fun t => F (x, t)) y w = fderiv ℝ F (x, y) (0, w) := by
  have h := hF.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
  exact congrFun (congrArg DFunLike.coe h.fderiv) w

/-- The two sums differentiate the corresponding coefficient with the other
factor held fixed. The sign of the vertical sum is the number of base slots. -/
theorem extDeriv_base_first_partials
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {l r : ℕ} {F : X × Y → ((X × Y) [⋀^Fin (l + r)]→L[ℝ] ℝ)}
    {x : X} {y : Y} (hF : DifferentiableAt ℝ F (x, y))
    (v : Fin l → X) (w : Fin (r + 1) → Y) :
    let args := Fin.append (fun i => (v i, 0)) (fun i => (0, w i))
    extDeriv F (x, y) args =
      (∑ i : Fin l, (-1 : ℤ) ^ i.val •
        fderiv ℝ (fun u => F (u, y) ((i.castAdd (r + 1)).removeNth args)) x (v i)) +
      (-1 : ℤ) ^ l • (∑ j : Fin (r + 1), (-1 : ℤ) ^ j.val •
        fderiv ℝ (fun t => F (x, t) (Fin.append (fun i => (v i, 0))
          (j.removeNth (fun i => (0, w i))))) y (w j)) := by
  dsimp only
  rw [extDeriv_base_first hF]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [fderiv_partial_first (hF.continuousAlternatingMap_apply_const _)]
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_partial_second (hF.continuousAlternatingMap_apply_const _)]

/-- On a fixed compact chart support, the base exterior derivative commutes
with integration of the base alternating coefficients. -/
theorem extDeriv_integral_compact
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {l : ℕ} (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (K : Set Y) (hK : IsCompact K) (s : Set X) (x₀ : X) (hs : s ∈ 𝓝 x₀)
    (F : X × Y → (X [⋀^Fin l]→L[ℝ] ℝ))
    (G : X × Y → X →L[ℝ] (X [⋀^Fin l]→L[ℝ] ℝ))
    (hF : ContinuousOn F (s ×ˢ K)) (hG : ContinuousOn G (s ×ˢ K))
    (hD : ∀ x ∈ s, ∀ y ∈ K, HasFDerivAt (fun z => F (z, y)) (G (x, y)) x) :
    extDeriv (fun x => ∫ y in K, F (x, y) ∂μ) x₀ =
      ∫ y in K, extDeriv (fun x => F (x, y)) x₀ ∂μ := by
  have h := hasFDerivAt_integral_compact_of_mem_nhds μ K hK s x₀ hs F G hF hG hD
  have hx₀ : x₀ ∈ s := mem_of_mem_nhds hs
  have hGs : ContinuousOn (fun y => G (x₀, y)) K :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx₀, hy⟩)
  unfold extDeriv
  rw [h.fderiv]
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := l) ℝ X ℝ
  have hInt := ContinuousOn.integrableOn_compact
    (E := X →L[ℝ] (X [⋀^Fin l]→L[ℝ] ℝ)) (μ := μ) hK hGs
  refine (ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (Fₗ := X [⋀^Fin (l + 1)]→L[ℝ] ℝ) L hInt).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [self_mem_ae_restrict (μ := μ) hK.isClosed.measurableSet] with y hy
  rw [(hD x₀ hx₀ y hy).fderiv]
  rfl

/-- In the base part of the alternating derivative, the removed slot is
one of the base slots and all fiber slots keep their order. -/
theorem removeNth_append_left
    {A : Type u} {l r : ℕ} (v : Fin (l + 1) → A) (w : Fin (r + 1) → A)
    (i : Fin (l + 1)) :
    ((i.castAdd (r + 1)).removeNth (Fin.append (m := l + 1) (n := r + 1) v w)) ∘
        Fin.cast (Nat.add_right_comm l r 1) =
      Fin.append (i.removeNth v) w := by
  funext j
  refine Fin.addCases (m := l) (n := r + 1) (fun k => ?_) (fun k => ?_) j
  · rw [Function.comp_apply, Fin.removeNth_apply, Fin.append_left, Fin.removeNth_apply]
    have h : (i.castAdd (r + 1)).succAbove
        (Fin.cast (Nat.add_right_comm l r 1) (k.castAdd (r + 1))) =
        (i.succAbove k).castAdd (r + 1) := by
      apply Fin.ext
      by_cases hk : k.castSucc < i
      · rw [Fin.succAbove_of_castSucc_lt _ _ hk,
          Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hk)]
        rfl
      · have hk' := le_of_not_gt hk
        rw [Fin.succAbove_of_le_castSucc _ _ hk',
          Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using hk')]
        rfl
    rw [h, Fin.append_left]
  · rw [Function.comp_apply, Fin.removeNth_apply, Fin.append_right]
    have hle : i.castAdd (r + 1) ≤
        (Fin.cast (Nat.add_right_comm l r 1) (k.natAdd l)).castSucc := by
      simp only [Fin.le_def, Fin.val_castAdd, Fin.val_castSucc, Fin.val_cast, Fin.val_natAdd]
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    have h : (Fin.cast (Nat.add_right_comm l r 1) (k.natAdd l)).succ = k.natAdd (l + 1) :=
      Fin.ext (by simp only [Fin.val_succ, Fin.val_cast, Fin.val_natAdd]; omega)
    rw [h, Fin.append_right]

/-- Evaluate the derivative of a product form on (l+1) base vectors and
(r+1) fiber vectors. The two integrands that occur in fiberwise Stokes
are the exterior derivatives of the two adjacent mixed coefficients. -/
theorem extDeriv_base_first_of_components
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {l r : ℕ} {F : X × Y → ((X × Y) [⋀^Fin ((l + 1) + r)]→L[ℝ] ℝ)}
    {x : X} {y : Y} (hF : DifferentiableAt ℝ F (x, y))
    (v : Fin (l + 1) → X) (w : Fin (r + 1) → Y)
    (A : X → (X [⋀^Fin l]→L[ℝ] ℝ)) (B : Y → (Y [⋀^Fin r]→L[ℝ] ℝ))
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B y)
    (horiz : ∀ u (v' : Fin l → X), A u v' =
      F (u, y) ((Fin.append (fun i => (v' i, 0)) (fun j => (0, w j))) ∘
        Fin.cast (Nat.add_right_comm l r 1).symm))
    (vert : ∀ t (w' : Fin r → Y), B t w' =
      F (x, t) (Fin.append (fun i => (v i, 0)) (fun j => (0, w' j)))) :
    extDeriv F (x, y) (Fin.append (m := l + 1) (n := r + 1) (fun i => (v i, 0)) (fun i => (0, w i))) =
      extDeriv A x v + (-1 : ℤ) ^ (l + 1) • extDeriv B y w := by
  rw [extDeriv_base_first_partials hF v w, extDeriv_apply hA, extDeriv_apply hB]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply congrFun
    apply congrArg (fun f : X → ℝ => ⇑(fderiv ℝ f x))
    funext u
    rw [horiz]
    congr 1
    have h := removeNth_append_left (fun i => (v i, (0 : Y))) (fun i => ((0 : X), w i)) i
    exact funext fun j => congrFun h (Fin.cast (Nat.add_right_comm l r 1).symm j)
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply congrFun
    apply congrArg (fun f : Y → ℝ => ⇑(fderiv ℝ f y))
    funext t
    rw [vert]
    rfl

/-- The horizontal differential commutes with a fixed chart integral.
The vertical differential remains inside the integral with the base-first
sign. On a half-space the compact set is taken in the model domain. -/
theorem integral_extDeriv_base_first
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {l r : ℕ} (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (K : Set Y) (hK : IsCompact K) (s : Set X) (x : X) (hs : s ∈ 𝓝 x)
    (v : Fin (l + 1) → X) (w : Fin (r + 1) → Y)
    (F : X × Y → ((X × Y) [⋀^Fin ((l + 1) + r)]→L[ℝ] ℝ))
    (A : X × Y → (X [⋀^Fin l]→L[ℝ] ℝ)) (B : Y → (Y [⋀^Fin r]→L[ℝ] ℝ))
    (G : X × Y → X →L[ℝ] (X [⋀^Fin l]→L[ℝ] ℝ))
    (hF : ∀ y ∈ K, DifferentiableAt ℝ F (x, y))
    (hA : ContinuousOn A (s ×ˢ K)) (hG : ContinuousOn G (s ×ˢ K))
    (hD : ∀ u ∈ s, ∀ y ∈ K, HasFDerivAt (fun t => A (t, y)) (G (u, y)) u)
    (hB : ∀ y ∈ K, DifferentiableAt ℝ B y)
    (hBi : IntegrableOn (fun y => extDeriv B y w) K μ)
    (horiz : ∀ u y (v' : Fin l → X), A (u, y) v' =
      F (u, y) ((Fin.append (fun i => (v' i, 0)) (fun j => (0, w j))) ∘
        Fin.cast (Nat.add_right_comm l r 1).symm))
    (vert : ∀ t (w' : Fin r → Y), B t w' =
      F (x, t) (Fin.append (fun i => (v i, 0)) (fun j => (0, w' j)))) :
    (∫ y in K, extDeriv F (x, y)
      (Fin.append (m := l + 1) (n := r + 1) (fun i => (v i, 0)) (fun i => (0, w i))) ∂μ) =
      extDeriv (fun u => ∫ y in K, A (u, y) ∂μ) x v +
        (-1 : ℝ) ^ (l + 1) • (∫ y in K, extDeriv B y w ∂μ) := by
  have hx : x ∈ s := mem_of_mem_nhds hs
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := l) ℝ X ℝ
  let ev := ContinuousAlternatingMap.apply ℝ X ℝ v
  have hGs : ContinuousOn (fun y => G (x, y)) K :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx, hy⟩)
  have hLG : ContinuousOn (fun y => L (G (x, y))) K := L.continuous.comp_continuousOn hGs
  have he : ∀ᵐ y ∂μ.restrict K, L (G (x, y)) = extDeriv (fun u => A (u, y)) x := by
    filter_upwards [self_mem_ae_restrict (μ := μ) hK.isClosed.measurableSet] with y hy
    unfold extDeriv
    rw [(hD x hx y hy).fderiv]
    rfl
  have hInt : IntegrableOn (fun y => extDeriv (fun u => A (u, y)) x) K μ :=
    (hLG.integrableOn_compact hK).congr he
  have hIntEval : IntegrableOn (fun y => extDeriv (fun u => A (u, y)) x v) K μ :=
    ev.integrable_comp hInt
  have hHm := extDeriv_integral_compact μ K hK s x hs A G hA hG hD
  have hEval :
      (∫ y in K, extDeriv (fun u => A (u, y)) x v ∂μ) =
        extDeriv (fun u => ∫ y in K, A (u, y) ∂μ) x v := by
    rw [hHm]
    exact ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (Fₗ := ℝ) ev hInt
  have hSplit : ∀ᵐ y ∂μ.restrict K,
      extDeriv F (x, y) (Fin.append (m := l + 1) (n := r + 1)
        (fun i => (v i, 0)) (fun i => (0, w i))) =
        extDeriv (fun u => A (u, y)) x v + (-1 : ℝ) ^ (l + 1) • extDeriv B y w := by
    filter_upwards [self_mem_ae_restrict (μ := μ) hK.isClosed.measurableSet] with y hy
    have hh := extDeriv_base_first_of_components (hF y hy) v w (fun u => A (u, y)) B
      (hD x hx y hy).differentiableAt (hB y hy) (fun u v' => horiz u y v') vert
    simpa only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one] using hh
  refine (integral_congr_ae hSplit).trans ?_
  have hb : Integrable (fun y => (-1 : ℝ) ^ (l + 1) • extDeriv B y w) (μ.restrict K) :=
    Integrable.fun_smul ((-1 : ℝ) ^ (l + 1)) hBi
  rw [integral_add hIntEval hb, integral_smul, hEval]

/-- A slice keeps its fiber coordinate fixed, so the derivative in the
open base domain is determined by the relative coefficient. -/
private theorem continuousOn_base_fderiv_of_local_extensions
    {X : Type u} {Y : Type v} {Z : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (s : Set X) (hs : IsOpen s) (K : Set Y) (F : X × Y → Z)
    (hF : ∀ p ∈ s ×ˢ K, LocallyExtendsAt (s ×ˢ K) F p) :
    ContinuousOn F (s ×ˢ K) ∧
    ContinuousOn (fun p : X × Y => fderiv ℝ (fun z => F (z, p.2)) p.1) (s ×ˢ K) ∧
    ∀ x ∈ s, ∀ y ∈ K, DifferentiableAt ℝ (fun z => F (z, y)) x := by
  let D (p : X × Y) := fderiv ℝ (fun z => F (z, p.2)) p.1
  have hDeriv (N : Set (X × Y)) (E : X × Y → Z) (hN : IsOpen N)
      (hE : ContDiffOn ℝ 1 E N) (he : EqOn E F (N ∩ (s ×ˢ K)))
      (p : X × Y) (hp : p ∈ N ∩ (s ×ˢ K)) :
      HasFDerivAt (fun z => F (z, p.2))
        ((fderiv ℝ E p).comp (ContinuousLinearMap.inl ℝ X Y)) p.1 := by
    have hEAt : DifferentiableAt ℝ E p :=
      (hE.contDiffAt (hN.mem_nhds hp.1)).differentiableAt (by decide)
    have hDeriv := hEAt.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
    apply hDeriv.congr_of_eventuallyEq
    have hcont : Continuous (fun z : X => (z, p.2)) := continuous_id.prodMk continuous_const
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hN.mem_nhds hp.1),
      hs.mem_nhds hp.2.1] with z hzN hzS
    exact (he ⟨hzN, hzS, hp.2.2⟩).symm
  have hDs : ∀ x ∈ s, ∀ y ∈ K, HasFDerivAt (fun z => F (z, y)) (D (x, y)) x := by
    intro x hx y hy
    obtain ⟨N, E, hN, hpN, hE, he⟩ := hF (x, y) ⟨hx, hy⟩
    exact (hDeriv N E hN hE he (x, y) ⟨hpN, hx, hy⟩).differentiableAt.hasFDerivAt
  have hFc : ContinuousOn F (s ×ˢ K) := by
    intro p hp
    obtain ⟨N, E, hN, hpN, hE, he⟩ := hF p hp
    apply ((hE.contDiffAt (hN.mem_nhds hpN)).continuousAt.continuousWithinAt).congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hpN), self_mem_nhdsWithin] with z hzN hz
      exact (he ⟨hzN, hz⟩).symm
    · exact (he ⟨hpN, hp⟩).symm
  have hDc : ContinuousOn D (s ×ˢ K) := by
    intro p hp
    obtain ⟨N, E, hN, hpN, hE, he⟩ := hF p hp
    have hc : ContinuousOn (fderiv ℝ E) N := hE.continuousOn_fderiv_of_isOpen hN (by decide)
    let inl := ContinuousLinearMap.inl ℝ X Y
    let post := (ContinuousLinearMap.apply ℝ (X →L[ℝ] Z) inl).comp
      (ContinuousLinearMap.compL ℝ X (X × Y) Z)
    have hL : ContinuousOn (fun z => (fderiv ℝ E z).comp inl) N :=
      post.continuous.comp_continuousOn hc
    have hEq (q : X × Y) (hq : q ∈ N ∩ (s ×ˢ K)) :
        (fderiv ℝ E q).comp inl = D q := (hDeriv N E hN hE he q hq).fderiv.symm
    apply ((hL p hpN).continuousAt (hN.mem_nhds hpN)).continuousWithinAt.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hpN), self_mem_nhdsWithin] with z hzN hz
      exact (hEq z ⟨hzN, hz⟩).symm
    · exact (hEq p ⟨hpN, hp⟩).symm
  exact ⟨hFc, hDc, fun x hx y hy => (hDs x hx y hy).differentiableAt⟩

/-- Coefficients with local ambient (C^1) extensions along a fixed compact
support can be differentiated under the integral. Different extensions at
different points give the same base derivative because the parameter set is
open and each comparison holds with the fiber coordinate fixed. -/
theorem hasFDerivAt_integral_compact_of_local_extensions
    {X : Type u} {Y : Type v} {Z : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (K : Set Y) (hK : IsCompact K) (s : Set X) (hs : IsOpen s) {x₀ : X} (hx₀ : x₀ ∈ s)
    (F : X × Y → Z)
    (hF : ∀ p ∈ s ×ˢ K, ∃ (N : Set (X × Y)) (E : X × Y → Z),
      IsOpen N ∧ p ∈ N ∧ ContDiffOn ℝ 1 E N ∧ EqOn E F (N ∩ (s ×ˢ K))) :
    HasFDerivAt (fun x => ∫ y in K, F (x, y) ∂μ)
      (∫ y in K, fderiv ℝ (fun z => F (z, y)) x₀ ∂μ) x₀ := by
  obtain ⟨hFc, hDc, hD⟩ := continuousOn_base_fderiv_of_local_extensions s hs K F hF
  exact hasFDerivAt_integral_compact_of_mem_nhds μ K hK s x₀
    (hs.mem_nhds hx₀) F _ hFc hDc (fun x hx y hy => (hD x hx y hy).hasFDerivAt)

section LocalSplitting

variable {X : Type u} {Y : Type v}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {l r : ℕ}

private theorem weighted_horizontal_locally_extends
    (s : Set X) (D K : Set Y) (hKD : K ⊆ D) (w : Fin (r + 1) → Y)
    (P : X × Y → Form (X × Y) ((l + 1) + r)) (ρ : Y → ℝ)
    (hP : ∀ p ∈ s ×ˢ K, LocallyExtendsAt (s ×ˢ D) P p)
    (hρ : ∀ y ∈ K, LocallyExtendsAt D ρ y) :
    ∀ p ∈ s ×ˢ K, LocallyExtendsAt (s ×ˢ K)
      (fun q => ρ q.2 • horizontalCoefficient w (P q)) p := by
  intro p hp
  obtain ⟨N, G, hN, hpN, hG, hGP⟩ := hP p hp
  obtain ⟨Q, R, hQ, hpQ, hR, hRρ⟩ := hρ p.2 hp.2
  refine ⟨N ∩ Prod.snd ⁻¹' Q, fun q => R q.2 • horizontalCoefficient w (G q),
    hN.inter (hQ.preimage continuous_snd), ⟨hpN, hpQ⟩, ?_, ?_⟩
  · have hR' := hR.comp_inter (s := N) contDiff_snd.contDiffOn
    have hG' := (horizontalCoefficient (X := X) (l := l) w).contDiff.fun_comp_contDiffOn
      (hG.mono (inter_subset_left : N ∩ Prod.snd ⁻¹' Q ⊆ N))
    exact hR'.smul hG'
  · intro q hq
    exact congrArg₂ (fun a ω => a • horizontalCoefficient w ω)
      (hRρ ⟨hq.1.2, hKD hq.2.2⟩) (hGP ⟨hq.1.1, hq.2.1, hKD hq.2.2⟩)

private theorem weighted_mixedDerivative_eq
    (s : Set X) (hs : IsOpen s) (D K : Set Y) (hKD : K ⊆ D) (x : X) (hx : x ∈ s)
    (v : Fin (l + 1) → X) (w : Fin (r + 1) → Y)
    (P : X × Y → Form (X × Y) ((l + 1) + r)) (ρ bulk vertical : Y → ℝ)
    (hMix : HasMixedDerivatives s D K x v w P bulk vertical) (y : Y) (hy : y ∈ K) :
    ρ y * bulk y =
      extDeriv (fun u => ρ y • horizontalCoefficient w (P (u, y))) x v +
        (-1 : ℝ) ^ (l + 1) * (ρ y * vertical y) := by
  obtain ⟨N, G, hN, hxy, hG, hGP, hb, hv⟩ := hMix y hy
  let A := fun u => horizontalCoefficient w (G (u, y))
  let B := fun t => verticalCoefficient v (G (x, t))
  have hGAt := (hG.contDiffAt (hN.mem_nhds hxy)).differentiableAt (by decide)
  have hA : DifferentiableAt ℝ A x :=
    (horizontalCoefficient w).differentiableAt.comp x
      (hGAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y).differentiableAt)
  have hB : DifferentiableAt ℝ B y :=
    (verticalCoefficient v).differentiableAt.comp y
      (hGAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y).differentiableAt)
  have hSplit := extDeriv_base_first_of_components hGAt v w A B hA hB
    (fun u v' => horizontalCoefficient_apply w (G (u, y)) v')
    (fun t w' => verticalCoefficient_apply v (G (x, t)) w')
  have hBulk : bulk y = extDeriv A x v + (-1 : ℝ) ^ (l + 1) * extDeriv B y w := by
    rw [hb]
    simpa only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one,
      smul_eq_mul] using hSplit
  have hEq : (fun u => ρ y • horizontalCoefficient w (P (u, y))) =ᶠ[𝓝 x]
      (fun u => ρ y • A u) := by
    have hc : Continuous (fun u : X => (u, y)) := continuous_id.prodMk continuous_const
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hN.mem_nhds hxy),
      hs.mem_nhds hx] with u huN hu
    exact congrArg (fun ω => ρ y • horizontalCoefficient w ω)
      (hGP ⟨huN, hu, hKD hy⟩).symm
  have hExt : extDeriv (fun u => ρ y • horizontalCoefficient w (P (u, y))) x =
      ρ y • extDeriv A x := by
    calc
      _ = extDeriv (fun u => ρ y • A u) x :=
        congrArg (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := l) ℝ X ℝ)
          hEq.fderiv_eq
      _ = _ := extDeriv_fun_smul (ρ y) A
  rw [hExt, hBulk, hv, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  change ρ y * (extDeriv A x v + (-1 : ℝ) ^ (l + 1) * extDeriv B y w) = _
  ring

variable [ProperSpace X] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

private theorem extDeriv_integral_eval_of_local_extensions
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (s : Set X) (hs : IsOpen s) (x : X) (hx : x ∈ s) (K : Set Y) (hK : IsCompact K)
    (H : X × Y → Form X l) (hH : ∀ p ∈ s ×ˢ K, LocallyExtendsAt (s ×ˢ K) H p)
    (v : Fin (l + 1) → X) :
    IntegrableOn (fun y => extDeriv (fun u => H (u, y)) x v) K μ ∧
      (∫ y in K, extDeriv (fun u => H (u, y)) x v ∂μ) =
        extDeriv (fun u => ∫ y in K, H (u, y) ∂μ) x v := by
  let G := fun p : X × Y => fderiv ℝ (fun u => H (u, p.2)) p.1
  obtain ⟨hHc, hGc, hD⟩ := continuousOn_base_fderiv_of_local_extensions s hs K H hH
  have hGs : ContinuousOn (fun y => G (x, y)) K :=
    hGc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx, hy⟩)
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := l) ℝ X ℝ
  let ev := ContinuousAlternatingMap.apply ℝ X ℝ v
  have hInt : IntegrableOn (fun y => extDeriv (fun u => H (u, y)) x) K μ :=
    (L.continuous.comp_continuousOn hGs).integrableOn_compact hK
  refine ⟨ev.integrable_comp hInt, ?_⟩
  rw [extDeriv_integral_compact μ K hK s x (hs.mem_nhds hx)
    H G hHc hGc (fun u hu y hy => (hD u hu y hy).hasFDerivAt)]
  exact ev.integral_comp_comm hInt

/-- The mixed bulk derivative splits on each piece of a fixed compact
localization, with the vertical sign given by the number of base slots. -/
theorem integral_extDeriv_base_first_of_local_extensions :
    integral_extDeriv_base_first_of_local_extensionsType.{u, v} := by
  intro X Y _ _ _ _ _ _ _ _ l r μ _ s hs x hx D K hK hKD v w P ρ bulk vertical hP hρ hMix hVert
  let H := fun q : X × Y => ρ q.2 • horizontalCoefficient w (P q)
  obtain ⟨hInt, hComm⟩ := extDeriv_integral_eval_of_local_extensions μ s hs x hx K hK H
    (weighted_horizontal_locally_extends s D K hKD w P ρ hP hρ) v
  have hSplit : ∀ᵐ y ∂μ.restrict K, ρ y * bulk y =
      extDeriv (fun u => H (u, y)) x v + (-1 : ℝ) ^ (l + 1) * (ρ y * vertical y) := by
    filter_upwards [self_mem_ae_restrict (μ := μ) hK.isClosed.measurableSet] with y hy
    exact weighted_mixedDerivative_eq s hs D K hKD x hx v w P ρ bulk vertical hMix y hy
  refine (integral_congr_ae hSplit).trans ?_
  have ht := hVert.const_mul ((-1 : ℝ) ^ (l + 1))
  rw [integral_add hInt ht, integral_const_mul, hComm]

/-- The same formula holds for the finite sum of localized coefficients. -/
theorem sum_integral_extDeriv_base_first_of_local_extensions :
    sum_integral_extDeriv_base_first_of_local_extensionsType.{u, v, w} := by
  intro X Y _ _ _ _ _ _ _ _ l r ι I μ _ s hs x hx D K hK hKD v w P ρ bulk vertical hP hρ hMix hVert
  let H := fun i (q : X × Y) => ρ i q.2 • horizontalCoefficient (w i) (P i q)
  let A := fun i u => ∫ y in K i, H i (u, y) ∂μ
  let J := fun i => ∫ y in K i, fderiv ℝ (fun u => H i (u, y)) x ∂μ
  have hJ (i) (hi : i ∈ I) : HasFDerivAt (A i) (J i) x :=
    hasFDerivAt_integral_compact_of_local_extensions μ (K i) (hK i hi) s hs hx (H i)
      (weighted_horizontal_locally_extends s (D i) (K i) (hKD i hi) (w i) (P i) (ρ i)
        (hP i hi) (hρ i hi))
  have hSum : HasFDerivAt (fun u => ∑ i ∈ I, A i u) (∑ i ∈ I, J i) x := by
    convert HasFDerivAt.sum (u := I) hJ using 1
    funext u
    rw [Finset.sum_apply]
  have hExterior : extDeriv (fun u => ∑ i ∈ I, A i u) x v =
      ∑ i ∈ I, extDeriv (A i) x v := by
    let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := l) ℝ X ℝ
    change L (fderiv ℝ (fun u => ∑ i ∈ I, A i u) x) v =
      ∑ i ∈ I, L (fderiv ℝ (A i) x) v
    rw [hSum.fderiv, map_sum, ContinuousAlternatingMap.sum_apply]
    exact Finset.sum_congr rfl fun i hi => by rw [(hJ i hi).fderiv]
  change _ = extDeriv (fun u => ∑ i ∈ I, A i u) x v + _
  rw [hExterior, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi =>
    integral_extDeriv_base_first_of_local_extensions μ s hs x hx (D i) (K i)
      (hK i hi) (hKD i hi) v (w i) (P i) (ρ i) (bulk i) (vertical i)
      (hP i hi) (hρ i hi) (hMix i hi) (hVert i hi)

end LocalSplitting

section SignedCharts

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.OrientationData
  SmoothManifolds.PartitionData SmoothManifolds.TangentBundleData SmoothManifolds.ExteriorData
  SmoothManifolds.FormPullbackData SmoothManifolds.LocalIntegrationData
open Topology

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}

theorem chartMultiplier_locallyExtendsAt :
    chartMultiplier_locallyExtendsAtType.{u} := by
  intro n a M _ S s c hc ρ hρ y hy
  rcases hy with ⟨y, hy, rfl⟩
  let e := c.toHomeomorphSourceTarget
  let q : c.target := ⟨y, hy⟩
  let p : c.source := e.symm q
  have hp : (p : M) ∈ c.source := p.property
  obtain ⟨U, hU, hpU, F, hF, heq⟩ := (hρ (p : M)).2 c hc hp
  have hpy : c p.val = y := c.right_inv hy
  have hyU : y.val ∈ U := hpy ▸ hpU
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.1 heq
  let ε := s.sign c hc p
  let T : Set c.target := {t | (e.symm t).val ∈ V ∧ s.sign c hc (e.symm t) = ε}
  have hT : IsOpen T := (hV.preimage (continuous_subtype_val.comp e.symm.continuous)).inter
    ((s.locallyConstant c hc).isOpen_fiber ε |>.preimage e.symm.continuous)
  have hInd : IsInducing (fun t : c.target => t.val.val) :=
    IsInducing.subtypeVal.comp IsInducing.subtypeVal
  obtain ⟨W, hW, hWT⟩ := hInd.isOpen_iff.1 hT
  have hyW : y.val ∈ W := by
    have hqT : q ∈ T := ⟨hpV, rfl⟩
    change q ∈ (fun t : c.target => t.val.val) ⁻¹' W
    rwa [hWT]
  let ev := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  refine ⟨U ∩ W, fun z => signValue ε * F z 0, hU.inter hW, ⟨hyU, hyW⟩, ?_, ?_⟩
  · have hEval : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => F z 0) (U ∩ W) :=
      ev.contDiff.fun_comp_contDiffOn (hF.mono inter_subset_left)
    exact contDiffOn_const.mul hEval
  · rintro _ ⟨hz, z, hzt, rfl⟩
    let t : c.target := ⟨z, hzt⟩
    have htW : t.val.val ∈ W := hz.2
    have htT : t ∈ T := hWT.symm ▸ htW
    have hval := congrFun (hVsub htT.1) 0
    change F (c (c.symm z)).val 0 = ρ (c.symm z) at hval
    rw [c.right_inv hzt] at hval
    classical
    unfold chartMultiplier extendModel
    simp only [dite_eq_left z.property, dite_eq_left hzt]
    change signValue ε * F z.val 0 = signValue (s.sign c hc (e.symm t)) * ρ (c.symm z)
    rw [htT.2, hval]

theorem signedCoordinateCoefficient_eq_chartMultiplier_mul :
    signedCoordinateCoefficient_eq_chartMultiplier_mulType.{u} := by
  classical
  intro n a M _ S s K c hc ρ ω y
  unfold signedCoordinateCoefficient chartMultiplier coordinateCoefficient extendModel
  by_cases hm : y ∈ modelSet n a
  · simp only [dite_eq_left hm, modelSignedCoefficient, modelCoefficient]
    by_cases ht : (⟨y, hm⟩ : ModelSpace n a) ∈ c.target
    · simp only [dite_eq_left ht, topCoefficient, map_smul, smul_apply, smul_eq_mul, mul_assoc]
    · simp [ht]
  · simp [hm]

end SignedCharts

end Geo06.FiberStokesCoefficientDerivatives
