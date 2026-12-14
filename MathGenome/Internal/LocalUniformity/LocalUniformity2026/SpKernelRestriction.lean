import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpKernelRestriction
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpCommutator
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Group
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped BigOperators ContDiff Matrix Topology

namespace LocalUniformity.SpKernelRestriction

open SpInvariantSpec SpInterpolateSpec SpKernelSpec SpGapsSpec
open SpKernelCharacterSpec SpKernelRestrictionSpec

universe w u v

noncomputable section

/-- The largest fibre of the integer label keeps an inverse-linear fraction
in the radius of the interval of possible labels. -/
theorem retain_equal_values {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (label : α → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hlabel : ∀ e ∈ s, |(label e : ℝ)| ≤ B) :
    ∃ k : ℤ, let F := s.filter (fun e => label e = k)
      F.Nonempty ∧ (s.card : ℝ) ≤ (2 * B + 1) * F.card := by
  classical
  let I : Finset ℤ := Finset.Icc (-⌊B⌋) ⌊B⌋
  have hmap : ∀ e ∈ s, label e ∈ I := by
    intro e he
    have hh := abs_le.mp (hlabel e he)
    have hlo : ((-label e : ℤ) : ℝ) ≤ B := by push_cast; linarith [hh.1]
    have h₁ := Int.le_floor.mpr hlo
    have h₂ := Int.le_floor.mpr hh.2
    exact Finset.mem_Icc.mpr ⟨by omega, h₂⟩
  have himage : (s.image label).Nonempty := hs.image _
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (s.image label)
    (fun k => (s.filter (fun e => label e = k)).card) himage
  let F := s.filter (fun e => label e = k)
  refine ⟨k, ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
  have hcount : s.card ≤ F.card * I.card := by
    refine Finset.card_le_mul_card_image_of_maps_to hmap F.card ?_
    intro a ha
    by_cases hm : a ∈ s.image label
    · exact hmax a hm
    · have he : (s.filter fun e => label e = a) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e h
        obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp h
        exact hm (Finset.mem_image.mpr ⟨e, h₁, h₂⟩)
      simp [he]
  have hfloor : (0 : ℤ) ≤ ⌊B⌋ := Int.le_floor.mpr (by simpa using hB)
  have hI : (I.card : ℤ) = 2 * ⌊B⌋ + 1 := by
    dsimp [I]
    rw [Int.card_Icc_of_le (-⌊B⌋) ⌊B⌋ (by omega)]
    omega
  have hIR : (I.card : ℝ) ≤ 2 * B + 1 := by
    have h := congrArg (Int.cast : ℤ → ℝ) hI
    push_cast at h
    linarith [Int.floor_le B]
  calc
    (s.card : ℝ) ≤ (F.card : ℝ) * I.card := by exact_mod_cast hcount
    _ ≤ (F.card : ℝ) * (2 * B + 1) := mul_le_mul_of_nonneg_left hIR (by positivity)
    _ = _ := mul_comm _ _

/-- The ratio of the old dilations equals the dilation with the centre
moved to the reference record. -/
theorem dilation_ratio {ι : Type w} (R : RootData.{w,u,v} ι) (i : ι)
    (c ε : ℝ) (e e' : Record (R.vertices i)) :
    dilation R i c ε e / dilation R i c ε e' =
      dilation R i (gap (R.scale i) (R.positions i) e') ε e := by
  unfold dilation
  rw [← Real.exp_sub]
  congr 1
  ring

/-- Exact division of two recurrence identities, with the change of
left factor applied at both arguments. -/
theorem divide_recurrences {G : Type*} [Group G] (g a E E' : ℝ → G)
    (γ γ' : G) {α β : ℝ} (hβ : β ≠ 0)
    (h : ∀ t, g (α * t) = E t * g t * γ)
    (h' : ∀ t, g (β * t) = E' t * g t * γ') (t : ℝ) :
    let x := (α / β) * t
    (a x)⁻¹ * g x =
      ((a x)⁻¹ * E (t / β) * (E' (t / β))⁻¹ * a t) *
        ((a t)⁻¹ * g t) * ((γ')⁻¹ * γ) := by
  dsimp only
  have harg : α / β * t = α * (t / β) := by ring
  have harg' : β * (t / β) = t := by field_simp
  have hh := h' (t / β)
  rw [harg'] at hh
  conv_lhs => rw [harg, h]
  have hsolve : g (t / β) = (E' (t / β))⁻¹ * g t * (γ')⁻¹ := by
    rw [hh]
    group
  have h'arg : a (α * (t / β)) = a (α / β * t) := congrArg a harg.symm
  rw [h'arg, hsolve]
  group

/-- Uniform retention from the two character evaluations. -/
theorem select_lattice_fiber {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (label : α → ℤ) (σ : α → ℝ) (χW U r S K K₁ K₂ : ℝ)
    (hr : 0 < r) (hUK : U ≤ K * r) (hK : 0 ≤ K) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hσ : ∀ e ∈ s, σ e ∈ Set.Icc (1 : ℝ) 2)
    (hW : |χW| ≤ K₁ * (U / r))
    (hdef : ∀ e ∈ s, |σ e * χW - (label e : ℝ)| ≤ K₂ * Real.sqrt (Real.log S)) :
    ∃ j : ℤ, let F := s.filter (fun e => label e = j)
      F.Nonempty ∧ (s.card : ℝ) ≤
        (4 * K₁ * K + 2 * K₂ + 1) * F.card * (1 + Real.sqrt (Real.log S)) := by
  let q := Real.sqrt (Real.log S)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hb : 0 ≤ 2 * K₁ * K + K₂ * q := by positivity
  have hU : U / r ≤ K := (div_le_iff₀ hr).mpr hUK
  have hWK : |χW| ≤ K₁ * K := hW.trans (mul_le_mul_of_nonneg_left hU hK₁)
  have hl : ∀ e ∈ s, |(label e : ℝ)| ≤ 2 * K₁ * K + K₂ * q := by
    intro e he
    have hh := hσ e he
    have hσ₀ : 0 ≤ σ e := zero_le_one.trans hh.1
    calc
      |(label e : ℝ)| = |σ e * χW + ((label e : ℝ) - σ e * χW)| := by ring_nf
      _ ≤ |σ e * χW| + |(label e : ℝ) - σ e * χW| := abs_add_le _ _
      _ ≤ 2 * (K₁ * K) + K₂ * q := by
        rw [abs_mul, abs_of_nonneg hσ₀, abs_sub_comm]
        exact add_le_add (mul_le_mul hh.2 hWK (abs_nonneg _) (by norm_num)) (hdef e he)
      _ = _ := by ring
  obtain ⟨j, hj, hc⟩ := retain_equal_values s hs label _ hb hl
  refine ⟨j, hj, hc.trans ?_⟩
  have hbound : 2 * (2 * K₁ * K + K₂ * q) + 1 ≤
      (4 * K₁ * K + 2 * K₂ + 1) * (1 + q) := by
    nlinarith [mul_nonneg hK₂ hq, mul_nonneg (mul_nonneg hK₁ hK) hq]
  calc
    _ ≤ (4 * K₁ * K + 2 * K₂ + 1) * (1 + q) * ((s.filter fun e => label e = j).card : ℝ) :=
      mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = _ := by simp only [q]; ring

/-- The character-normalized left factor removes the value of the
homomorphism, and equal lattice labels cancel in the ratio. -/
theorem kernel_membership_after_division {G : Type*} [Group G] (ψ : G →* Multiplicative ℝ)
    (g a F : ℝ → G) (γ γ' : G) (α : ℝ)
    (ha : ∀ t, ψ (a t) = ψ (g t)) (hγ : ψ γ = ψ γ')
    (h : ∀ t, (a (α * t))⁻¹ * g (α * t) = F t * ((a t)⁻¹ * g t) * ((γ')⁻¹ * γ)) :
    ((γ')⁻¹ * γ) ∈ ψ.ker ∧ ∀ t, (a t)⁻¹ * g t ∈ ψ.ker ∧ F t ∈ ψ.ker := by
  have hdiff : ((γ')⁻¹ * γ) ∈ ψ.ker := by simp [hγ]
  have hg : ∀ t, (a t)⁻¹ * g t ∈ ψ.ker := by intro t; simp [ha t]
  refine ⟨hdiff, fun t => ⟨hg t, ?_⟩⟩
  have hh := congrArg ψ (h t)
  simp only [map_mul, MonoidHom.mem_ker.mp hdiff, MonoidHom.mem_ker.mp (hg t),
    MonoidHom.mem_ker.mp (hg (α * t)), mul_one] at hh
  exact MonoidHom.mem_ker.mpr hh.symm

variable {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι} {J : ι → Type*}

open private normalized_dilation dilation_bounds logCoords_inv iteratedDeriv_dilate
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInvariant
open private root_nilpotency window_scales logArgument logArgument_smooth logArgument_deriv_bound
  logCoords_mul_bound from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInterpolate
open private fromCoords_repr rational_norm_le_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart

/-- Exact data for one kernel restriction. References are optional away from
the scales on which the kernel outcome is used. -/
def recenteredData (A : DescentData R) (H : (i : ι) → Subgroup (R.group i).G)
    (a : (i : ι) → ℝ → (R.group i).G)
    (F : (i : ι) → Finset (Record (R.vertices i)))
    (ref : (i : ι) → Option (Record (R.vertices i))) : DescentData R where
  subgroup := H
  g i t := (a i t)⁻¹ * A.g i t
  factorCount := A.factorCount + 1
  factor i j t := Fin.snoc (α := fun _ => (R.group i).G) (fun j => A.factor i j t) (a i t) j
  center i := (ref i).elim 0 (gap (R.scale i) (R.positions i))
  sign := A.sign
  retained := F
  error i e t :=
    (a i (dilation R i ((ref i).elim 0 (gap (R.scale i) (R.positions i))) (A.sign i) e * t))⁻¹ *
      A.error i e (t / (ref i).elim 1 (dilation R i (A.center i) (A.sign i))) *
      ((ref i).elim 1 (fun e' =>
        A.error i e' (t / dilation R i (A.center i) (A.sign i) e')))⁻¹ * a i t
  latticeConstant i e := ((ref i).elim 1 (A.latticeConstant i))⁻¹ * A.latticeConstant i e

theorem recenteredData_factorization (A : DescentData R)
    (H : (i : ι) → Subgroup (R.group i).G) (a : (i : ι) → ℝ → (R.group i).G)
    (F : (i : ι) → Finset (Record (R.vertices i)))
    (ref : (i : ι) → Option (Record (R.vertices i)))
    (i : ι) (t : ℝ) :
    let B := recenteredData A H a F ref
    (List.ofFn (fun j => B.factor i j t)).prod * B.g i t =
      (List.ofFn (fun j => A.factor i j t)).prod * A.g i t := by
  dsimp only [recenteredData]
  rw [List.ofFn_succ_last, List.prod_append]
  simp [mul_assoc]

theorem recenteredData_recurrence (A : DescentData R)
    (H : (i : ι) → Subgroup (R.group i).G) (a : (i : ι) → ℝ → (R.group i).G)
    (F : (i : ι) → Finset (Record (R.vertices i)))
    (ref : (i : ι) → Option (Record (R.vertices i))) (i : ι)
    {e e' : Record (R.vertices i)} (href : ref i = some e')
    (h : ∀ t, A.g i (dilation R i (A.center i) (A.sign i) e * t) =
      A.error i e t * A.g i t * A.latticeConstant i e)
    (h' : ∀ t, A.g i (dilation R i (A.center i) (A.sign i) e' * t) =
      A.error i e' t * A.g i t * A.latticeConstant i e') (t : ℝ) :
    let B := recenteredData A H a F ref
    B.g i (dilation R i (B.center i) (B.sign i) e * t) =
      B.error i e t * B.g i t * B.latticeConstant i e := by
  have hh := divide_recurrences (A.g i) (a i) (A.error i e) (A.error i e')
    (A.latticeConstant i e) (A.latticeConstant i e') (show dilation R i (A.center i) (A.sign i) e' ≠ 0 from Real.exp_ne_zero _) h h' t
  dsimp only at hh
  rw [dilation_ratio] at hh
  simpa only [recenteredData, href, Option.elim_some] using hh

theorem normalized_left_log_polynomial {l : Filter ι} (g : (i : ι) → ℝ → (R.group i).G)
    (χ : (i : ι) → (R.group i).Algebra →ₗ[ℝ] ℝ) (v : (i : ι) → (R.group i).Algebra)
    (m H Hχ Hv : ℕ) (hg : LogPolynomialWith l R m H g)
    (hχ : ∀ᶠ i in l, ∀ x, |χ i x| ≤ R.scale i ^ Hχ * ‖(R.basis i).basis.equivFun x‖)
    (hv : ∀ᶠ i in l, ‖(R.basis i).basis.equivFun (v i)‖ ≤ R.scale i ^ Hv)
    (hN : ∀ᶠ i in l, 0 ≤ R.scale i) :
    LogPolynomialWith l R m (Hχ + H + Hv)
      (fun i t => (R.group i).exp (χ i ((R.group i).log (g i t)) • v i)) := by
  filter_upwards [hg, hχ, hv, hN] with i ⟨X, hX, hlog⟩ hχ hv hN
  refine ⟨fun j => χ i (X j) • v i, ?_, ?_⟩
  · intro j
    rw [map_smul, norm_smul, Real.norm_eq_abs, pow_add, pow_add]
    exact mul_le_mul ((hχ (X j)).trans (mul_le_mul_of_nonneg_left (hX j) (by positivity)))
      hv (norm_nonneg _) (by positivity)
  · intro t
    rw [(Bch.diffeomorphism (R.group i)).1, hlog, map_sum, Finset.sum_smul]
    simp only [map_smul, smul_eq_mul, mul_smul]
/-- The reciprocal reference dilation and the ratio of two old dilations
both send any fixed root window to another fixed enlargement. -/
theorem recentered_dilation_bounds {A : DescentData R} {D : ℕ} {U : ι → ℝ}
    (hR : IsRootScale l R) (hU : IsSelected l A D U)
    (C : ℝ) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ i in l, ∀ e e' : ↥(A.retained i),
      let δ := dilation R i (A.center i) (A.sign i) e
      let δ' := dilation R i (A.center i) (A.sign i) e'
      0 < δ' ∧ δ'⁻¹ ≤ 1 ∧ |δ / δ'| ≤ 3 ∧
      ∀ t ∈ window R i C,
        δ'⁻¹ * t ∈ window R i C' ∧ (δ / δ') * t ∈ window R i C' := by
  obtain ⟨K, hsel⟩ := hU
  have hs : ∀ᶠ i in l,
      IsSelectionScale D K (R.scale i) (R.radius i) (A.center i) (A.sign i) (U i) ∧
      A.retained i ⊆ A.retained i ∧
      ∀ e ∈ A.retained i, normalizedGap (R.scale i) (R.positions i)
        (A.center i) (A.sign i) (U i) e ∈ Set.Icc (1 : ℝ) 2 :=
    hsel.mono fun _ hi => ⟨hi.1, Finset.Subset.refl _, fun e he => hi.2 ⟨e, he⟩⟩
  obtain ⟨L, hL, hdisp⟩ := dilation_bounds hR (F := A.retained) hs hC
  obtain ⟨M, hroot⟩ := hR.2.1
  refine ⟨C + 2 * L, by positivity, ?_⟩
  filter_upwards [hroot, hsel, hdisp] with i hr hs hd e e'
  dsimp only
  let δ := dilation R i (A.center i) (A.sign i) e
  let δ' := dilation R i (A.center i) (A.sign i) e'
  have hN : 1 < R.scale i := hr.1.2.1
  have hr₀ : 0 ≤ R.radius i := zero_le_one.trans hr.1.2.2.2.2.1
  have hU : 0 < U i :=
    (div_pos (Real.rpow_pos_of_pos (Real.log_pos hN) _) (by norm_num)).trans_le hs.1.2.2.1
  have hδ' : 1 ≤ δ' := by
    change 1 ≤ Real.exp _
    rw [Real.one_le_exp_iff]
    have hσ : 0 ≤ sigma A U i e' := zero_le_one.trans (hs.2 e').1
    change 0 ≤ A.sign i * (gap (R.scale i) (R.positions i) e' - A.center i) / R.scale i
    have hnorm := normalized_dilation (z := R.positions i) (e := e'.val) hN hs.1
    rw [← hnorm]
    exact div_nonneg (mul_nonneg hU.le hσ) (by linarith)
  have hδ'₀ : 0 < δ' := zero_lt_one.trans_le hδ'
  have hInv := inv_le_one_of_one_le₀ hδ'
  have hδ := (hd e e.property).1
  have hδratio : |δ / δ'| ≤ 3 := by
    rw [abs_div, abs_of_pos hδ'₀]
    exact (div_le_self (abs_nonneg _) hδ').trans hδ
  refine ⟨hδ'₀, hInv, hδratio, ?_⟩
  intro t ht
  have hdisp₁ := (hd e e.property).2 t ht
  have hdisp₂ := (hd e' e'.property).2 t ht
  have hsmall (x : ℝ) (hx : |x| ≤ 2 * L * R.radius i) :
      |δ'⁻¹ * x| ≤ 2 * L * R.radius i := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hδ'₀)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hInv).trans hx
  have hInvDiff : |δ'⁻¹ * t - t| ≤ 2 * L * R.radius i := by
    rw [show δ'⁻¹ * t - t = δ'⁻¹ * (-(δ' * t - t)) by field_simp; ring]
    exact hsmall _ (by rw [abs_neg]; linarith [show 0 ≤ L * R.radius i by positivity])
  have hRatioDiff : |δ / δ' * t - t| ≤ 2 * L * R.radius i := by
    rw [show δ / δ' * t - t = δ'⁻¹ * ((δ * t - t) - (δ' * t - t)) by field_simp; ring]
    exact hsmall _ ((abs_sub _ _).trans (by linarith))
  have hwindow (s : ℝ) (hs : |s - t| ≤ 2 * L * R.radius i) : s ∈ window R i (C + 2 * L) := by
    change |s - R.root i| ≤ _
    rw [show s - R.root i = (s - t) + (t - R.root i) by ring]
    exact (abs_add_le _ _).trans (by
      have ht' : |t - R.root i| ≤ C * R.radius i := ht
      linarith)
  exact ⟨hwindow _ hInvDiff, hwindow _ hRatioDiff⟩

open scoped Polynomial
open private jet jet_polynomial_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInterpolate

/-- At fixed degree the first consecutive integer evaluations bound every
coefficient by the same constant times their maximum absolute value. -/
theorem coefficient_bound_from_samples (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : ℝ[X]) (B : ℝ), p.natDegree ≤ n → 0 ≤ B →
      (∀ j ≤ n, |p.eval (j : ℝ)| ≤ B) →
      ∀ j ≤ n, |p.coeff j| ≤ C * B := by
  obtain ⟨η, hη, hp⟩ := SpInterpolate.scalar_interpolation n 0
  choose C hC hCbound using hp
  let K := 1 + ∑ j : Fin (n + 1), C j
  have hK (j : Fin (n + 1)) : C j ≤ K := by
    have hk := Finset.single_le_sum
      (f := fun j : Fin (n + 1) => C j) (fun a _ => (hC a).le) (Finset.mem_univ j)
    dsimp [K]
    linarith
  refine ⟨K, le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hC j).le), ?_⟩
  intro p B hp hB hSamples j hj
  let p' := fun x => p.eval x
  have hp' : ExponentialPolynomial n 0 0 p' := by
    refine ⟨fun j _ => p.coeff j, fun x => ?_⟩
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
    have hs (a : Fin (n + 1)) :
        (∑ _ : Fin (0 + 1), p.coeff a * x ^ (a : ℕ)) = p.coeff a * x ^ (a : ℕ) := by simp
    simp_rw [hs]
    rw [show p' x = p.eval x by rfl, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp) x]
    exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => p.coeff i * x ^ i) (n + 1)).symm
  have hjet := hCbound j 0 B 1 p' (by simpa using hη.le) hB le_rfl (by simp) hp'
    (fun j hj' => hSamples j (by simpa using hj')) 0 (by simp)
  change |jet p' 0 j| ≤ _ at hjet
  rw [jet_polynomial_zero p j, abs_mul,
    abs_of_nonneg (show 0 ≤ (j.factorial : ℝ) by positivity), one_pow, mul_one] at hjet
  have hfact : 1 ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  exact ((le_mul_of_one_le_right (abs_nonneg _) hfact).trans hjet).trans
    (mul_le_mul_of_nonneg_right (hK ⟨j, Nat.lt_succ_of_le hj⟩) hB)
private theorem normalized_time_bounds {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}
    {A : DescentData R} {D : ℕ} {U : ι → ℝ}
    (hR : IsRootScale l R) (hU : IsSelected l A D U)
    (C : ℝ) (hC : 0 < C) (j : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l,
      1 ≤ R.radius i ∧ 0 < U i ∧ (U i)⁻¹ ≤ 2 * logScale R i ^ SpScaleSpec.K0 D ∧
      ∀ t ∈ window R i C,
        let τ := fun t => R.scale i / U i * Real.log (t / R.root i)
        ContDiffAt ℝ j τ t ∧
        |iteratedDeriv j τ t| ≤ K * (R.radius i / U i) := by
  obtain ⟨L, hL, hwindow⟩ := window_scales hR hU hC (by norm_num : 0 < (1 : ℝ))
  obtain ⟨K₀, hh⟩ := hR.2.1
  obtain ⟨K₁, hsel⟩ := hU
  let K := L * (j.factorial : ℝ) + max 1 K₁
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  filter_upwards [hwindow, hh, hsel] with i hwin hi hS
  obtain ⟨_, hupos, _, _, huinv, _, _, hy, hwin⟩ := hwin
  have hr : 1 ≤ R.radius i := hi.1.2.2.2.2.1
  have hN : 0 < R.scale i := zero_lt_one.trans hi.1.2.1
  have hsmall : U i ≤ max 1 K₁ * R.radius i :=
    hS.1.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith))
  refine ⟨hr, hupos, huinv, fun t ht => ?_⟩
  obtain ⟨ht1, htL, hτ⟩ := hwin t ht
  have ht0 := zero_lt_one.trans_le ht1
  let κ := R.scale i / U i
  change ContDiffAt ℝ j (logArgument κ (R.root i)) t ∧
    |iteratedDeriv j (logArgument κ (R.root i)) t| ≤ K * (R.radius i / U i)
  refine ⟨(logArgument_smooth κ hy ht0).of_le (by simp), ?_⟩
  cases j with
  | zero =>
    rw [iteratedDeriv_zero]
    refine hτ.trans ?_
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hupos).2
    simp only [K, Nat.factorial_zero, Nat.cast_one, mul_one, add_mul,
      div_mul_cancel₀ _ hupos.ne']
    linarith
  | succ n =>
    have hκ : |κ| / t ≤ L * (U i)⁻¹ := by
      rw [abs_of_pos (div_pos hN hupos)]
      apply (div_le_iff₀ ht0).2
      rw [div_eq_mul_inv, mul_right_comm]
      exact mul_le_mul_of_nonneg_right htL (by positivity)
    refine (logArgument_deriv_bound κ hy ht1 n).trans ?_
    refine (mul_le_mul_of_nonneg_right hκ (by positivity)).trans ?_
    have hK : L * (n.factorial : ℝ) ≤ K := by
      apply le_add_of_le_of_nonneg ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
        (by linarith)
    rw [div_eq_mul_inv]
    calc
      _ = (L * (n.factorial : ℝ)) * (U i)⁻¹ := by ring
      _ ≤ (K * R.radius i) * (U i)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hK.trans (le_mul_of_one_le_right (by dsimp [K]; positivity) hr)
      _ = _ := by ring


/-- Scalar analogue of the logarithmic coordinate bounds. -/
private def ScalarControlled (R : RootData.{w,u,v} ι) (l : Filter ι) (b : ℕ → ℕ)
    (F : ι → ℝ → ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ j : ℕ, ∀ᶠ i in l, ∀ t ∈ window R i C,
    ContDiffAt ℝ j (F i) t ∧ |iteratedDeriv j (F i) t| ≤ logScale R i ^ b j

private theorem scalar_character_time {A : DescentData R} {D : ℕ} {U μ : ι → ℝ}
    (hR : IsRootScale l R) (hU : IsSelected l A D U)
    {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (hμ : ∀ᶠ i in l, |μ i| ≤ K₁ * (U i / R.radius i)) :
    ScalarControlled R l (fun _ => 1)
      (fun i t => μ i * (R.scale i / U i * Real.log (t / R.root i))) := by
  intro C hC j
  obtain ⟨K, hK, htime⟩ := normalized_time_bounds hR hU C hC j
  have hlog := (Real.tendsto_log_atTop.comp hR.1).eventually_ge_atTop (K₁ * K)
  filter_upwards [htime, hμ, hlog] with i hi hμi hlogi
  intro t ht
  obtain ⟨hr, hu, _, htime⟩ := hi
  obtain ⟨hs, hb⟩ := htime t ht
  refine ⟨contDiffAt_const.mul hs, ?_⟩
  rw [iteratedDeriv_const_mul_field, abs_mul, pow_one]
  calc
    _ ≤ (K₁ * (U i / R.radius i)) * (K * (R.radius i / U i)) :=
      mul_le_mul hμi hb (abs_nonneg _) (by positivity)
    _ = K₁ * K := by
      have hr' : R.radius i ≠ 0 := by linarith
      field_simp
    _ ≤ _ := hlogi

private theorem exp_scalar_control {v : (i : ι) → (R.group i).Algebra} {F : ι → ℝ → ℝ}
    {b : ℕ → ℕ} {q : ℕ}
    (hF : ScalarControlled R l b F)
    (hv : ∀ᶠ i in l, ‖(R.basis i).basis.equivFun (v i)‖ ≤ logScale R i ^ q)
    (hS : ∀ᶠ i in l, 0 ≤ logScale R i) :
    ControlledWith l R (fun j => q + b j)
      (fun i (_ : Unit) t => (R.group i).exp (F i t • v i)) := by
  intro C hC j
  filter_upwards [hF C hC j, hv, hS] with i hF hv hS
  intro _ t ht m
  obtain ⟨hsm, hb⟩ := hF t ht
  have hef : (fun s => ChartSpec.logCoords (R.basis i).basis ((R.group i).exp (F i s • v i)) m) =
      fun s => (R.basis i).basis.equivFun (v i) m * F i s := by
    funext s
    unfold ChartSpec.logCoords
    rw [(Bch.diffeomorphism (R.group i)).1, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rfl
  rw [hef]
  refine ⟨contDiffAt_const.mul hsm, ?_⟩
  rw [iteratedDeriv_const_mul_field, abs_mul, pow_add]
  refine mul_le_mul ?_ hb (abs_nonneg _) (by positivity)
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ m).trans hv

private theorem linear_log_control {b : ℕ → ℕ} {q : ℕ}
    (hR : IsRootScale l R) (G : (i : ι) → ℝ → (R.group i).G)
    (χ : (i : ι) → (R.group i).Algebra →ₗ[ℝ] ℝ)
    (hG : ControlledWith l R b (fun i (_ : Unit) => G i))
    (hχ : ∀ᶠ i in l, ∀ m, |χ i ((R.basis i).basis m)| ≤ logScale R i ^ q) :
    ScalarControlled R l (fun j => q + b j + 1)
      (fun i t => χ i ((R.group i).log (G i t))) := by
  intro C hC j
  have hlog := (Real.tendsto_log_atTop.comp hR.1).eventually_ge_atTop (max 1 (R.dimension : ℝ))
  filter_upwards [hG C hC j, hχ, hlog] with i hG hχ hS
  intro t ht
  let f := fun m s => ChartSpec.logCoords (R.basis i).basis (G i s) m
  let a := fun m => χ i ((R.basis i).basis m)
  have hF : (fun s => χ i ((R.group i).log (G i s))) = fun s => ∑ m, a m * f m s := by
    funext s
    have h := congrArg (χ i) ((R.basis i).basis.sum_repr ((R.group i).log (G i s))).symm
    simpa only [map_sum, map_smul, smul_eq_mul, a, f, ChartSpec.logCoords, mul_comm] using h
  have hdiff : ∀ m, ContDiffAt ℝ j (fun s => a m * f m s) t :=
    fun m => contDiffAt_const.mul (hG () t ht m).1
  rw [hF]
  refine ⟨ContDiffAt.sum fun m _ => hdiff m, ?_⟩
  rw [iteratedDeriv_fun_sum fun m _ => hdiff m]
  have hS₁ : (0 : ℝ) ≤ logScale R i := zero_le_one.trans ((le_max_left ..).trans hS)
  have hterm (m : Fin R.dimension) :
      |iteratedDeriv j (fun s => a m * f m s) t| ≤ logScale R i ^ (q + b j) := by
    rw [iteratedDeriv_const_mul_field, abs_mul, pow_add]
    exact mul_le_mul (hχ m) (hG () t ht m).2 (abs_nonneg _) (by positivity)
  rw [← Real.norm_eq_abs, pow_succ]
  calc
    _ ≤ ∑ m, ‖iteratedDeriv j (fun s => a m * f m s) t‖ := norm_sum_le _ _
    _ ≤ ∑ _m : Fin R.dimension, logScale R i ^ (q + b j) := by
      apply Finset.sum_le_sum
      intro m _
      simpa only [Real.norm_eq_abs] using hterm m
    _ = logScale R i ^ (q + b j) * (R.dimension : ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_max_right ..).trans hS) (by positivity)


/-- The small evaluation of the reference direction controls the normalized
character factor together with the controlled logarithmic correction. -/
theorem normalized_left_control {A : DescentData R} {D : ℕ} {U μ : ι → ℝ}
    (hR : IsRootScale l R) (hU : IsSelected l A D U)
    (L : (i : ι) → ℝ → (R.group i).G)
    (χ : (i : ι) → (R.group i).Algebra →ₗ[ℝ] ℝ)
    (v : (i : ι) → (R.group i).Algebra)
    (b : ℕ → ℕ) (q q' : ℕ) (K₁ : ℝ) (hK₁ : 0 ≤ K₁)
    (hL : ControlledWith l R b (fun i (_ : Unit) => L i))
    (hχ : ∀ᶠ i in l, ∀ m, |χ i ((R.basis i).basis m)| ≤ logScale R i ^ q)
    (hv : ∀ᶠ i in l, ‖(R.basis i).basis.equivFun (v i)‖ ≤ logScale R i ^ q')
    (hμ : ∀ᶠ i in l, |μ i| ≤ K₁ * (U i / R.radius i))
    (heq : ∀ᶠ i in l, ∀ t > 0,
      χ i ((R.group i).log (A.g i t)) =
        χ i ((R.group i).log (L i t)) + μ i * (R.scale i / U i * Real.log (t / R.root i))) :
    ControlledWith l R (fun j => q' + (q + b j + 2))
      (fun i (_ : Unit) t => (R.group i).exp (χ i ((R.group i).log (A.g i t)) • v i)) := by
  have hnonneg : ∀ᶠ i in l, 0 ≤ logScale R i :=
    (Real.tendsto_log_atTop.comp hR.1).eventually_ge_atTop 0
  apply exp_scalar_control (b := fun j => q + b j + 2) (q := q') ?_ hv hnonneg
  have hclin := linear_log_control hR L χ hL hχ
  have htime := scalar_character_time hR hU hK₁ hμ
  intro C hC j
  obtain ⟨_, _, hW⟩ := window_scales hR hU hC (by norm_num : 0 < (1 : ℝ))
  have hlog : ∀ᶠ i in l, 2 ≤ logScale R i :=
    (Real.tendsto_log_atTop.comp hR.1).eventually_ge_atTop 2
  filter_upwards [hW, heq, hclin C hC j, htime C hC j, hlog] with i hwin hi hclin htime hlog
  intro t ht
  have ht' : 0 < t := zero_lt_one.trans_le ((hwin.2.2.2.2.2.2.2.2 t ht).1)
  let f := fun s => χ i ((R.group i).log (L i s))
  let g := fun s => μ i * (R.scale i / U i * Real.log (s / R.root i))
  have hcongr : (fun s => χ i ((R.group i).log (A.g i s))) =ᶠ[𝓝 t]
      (fun s => f s + g s) := (lt_mem_nhds ht').mono fun s hs => hi s hs
  obtain ⟨hf, hfbound⟩ := hclin t ht
  obtain ⟨hg, hgbound⟩ := htime t ht
  refine ⟨(hf.add hg).congr_of_eventuallyEq hcongr, ?_⟩
  rw [hcongr.iteratedDeriv_eq, iteratedDeriv_fun_add hf hg]
  have hS₁ : 1 ≤ logScale R i := (by norm_num : (1 : ℝ) ≤ 2).trans hlog
  have hle : logScale R i ^ 1 ≤ logScale R i ^ (q + b j + 1) := pow_le_pow_right₀ hS₁ (by omega)
  calc
    _ ≤ |iteratedDeriv j f t| + |iteratedDeriv j g t| := abs_add_le _ _
    _ ≤ logScale R i ^ (q + b j + 1) + logScale R i ^ (q + b j + 1) :=
      add_le_add hfbound (hgbound.trans hle)
    _ = logScale R i ^ (q + b j + 1) * 2 := by ring
    _ ≤ _ := by
      rw [show q + b j + 2 = (q + b j + 1) + 1 by omega, pow_succ]
      exact mul_le_mul_of_nonneg_left hlog (by positivity)
/-- A scalar product costs only the usual finite Leibniz factor for a fixed
derivative order. The bounds on lower jets may include order zero. -/
private theorem jet_product_bound {f g : ℝ → ℝ} {t : ℝ} {j : ℕ} {P Q : ℝ}
    (hf : ContDiffAt ℝ j f t) (hg : ContDiffAt ℝ j g t)
    (hP : 0 ≤ P)
    (hfb : ∀ k ≤ j, |iteratedDeriv k f t| ≤ P)
    (hgb : ∀ k ≤ j, |iteratedDeriv k g t| ≤ Q) :
    |iteratedDeriv j (fun x => f x * g x) t| ≤
      (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) * (P * Q) := by
  rw [iteratedDeriv_fun_mul hf hg, Finset.sum_mul, ← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [norm_mul, norm_mul, Real.norm_natCast, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hfb k hk') (hgb (j - k) (Nat.sub_le ..)) (abs_nonneg _) hP)
    (by positivity)

/-- Polynomial substitution preserves bounded jets quantitatively, with the
coefficient bound entering linearly. The constant depends only on the variable
set, the degree, and the derivative order. -/
private theorem polynomial_substitution_jet_bound {I : Type} [Fintype I]
    (D j : ℕ) : ∃ C : ℝ, 0 < C ∧
      ∀ (p : MvPolynomial I ℚ) (F : I → ℝ → ℝ) (t M P : ℝ),
        0 ≤ M → 1 ≤ P → p.totalDegree ≤ D →
        (∀ a, |(p.coeff a : ℝ)| ≤ M) →
        (∀ i, ContDiffAt ℝ j (F i) t) →
        (∀ i k, k ≤ j → |iteratedDeriv k (F i) t| ≤ P) →
        |iteratedDeriv j (fun x => ChartSpec.eval p (fun i => F i x)) t| ≤ C * M * P ^ D := by
  classical
  let S := ∑ n ∈ Finset.range (j + 1), ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)
  have hS : 1 ≤ S := by
    have hi : 0 ∈ Finset.range (j + 1) := by simp
    have h := Finset.single_le_sum (s := Finset.range (j + 1))
      (f := fun n => ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ))
      (fun n _ => Finset.sum_nonneg fun k _ => by positivity) hi
    simpa using h
  let C := (D + 1 : ℝ) ^ Fintype.card I * S ^ D
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro p F t M P hM hP hp hcoeff hF hFb
  have hprod : ∀ l : List I,
      ContDiffAt ℝ j (fun x => (l.map fun i => F i x).prod) t ∧
      ∀ n ≤ j,
        |iteratedDeriv n (fun x => (l.map fun i => F i x).prod) t| ≤ (S * P) ^ l.length := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero]
      refine ⟨contDiffAt_const, fun n _ => ?_⟩
      cases n with
      | zero => simp [iteratedDeriv_zero]
      | succ n => simp [iteratedDeriv_succ']
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      refine ⟨(hF i).mul ih.1, fun n hn => ?_⟩
      have hb :=
        jet_product_bound ((hF i).of_le (by exact_mod_cast hn))
          (ih.1.of_le (by exact_mod_cast hn)) (by positivity : 0 ≤ P)
          (fun k hk => hFb i k (hk.trans hn)) (fun k hk => ih.2 k (hk.trans hn))
      have hh : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) ≤ S :=
        Finset.single_le_sum (s := Finset.range (j + 1)) (f := fun n =>
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ))
          (fun n _ => Finset.sum_nonneg fun k _ => by positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      exact hb.trans ((mul_le_mul_of_nonneg_right hh (by positivity)).trans
        (by rw [pow_succ]; ring_nf; rfl))
  have hmonomial (a : I →₀ ℕ) : ∃ l : List I,
      l.length = a.sum (fun _ n => n) ∧ ∀ x, (l.map fun i => F i x).prod = a.prod (fun i n => F i x ^ n) := by
    classical
    obtain ⟨l, hl⟩ := Quotient.exists_rep a.toMultiset
    change (l : Multiset I) = a.toMultiset at hl
    refine ⟨l, ?_, ?_⟩
    · change (Multiset.card (l : Multiset I)) = _
      rw [hl]
      exact Finsupp.card_toMultiset a
    · intro x
      change (Multiset.map (fun i => F i x) (l : Multiset I)).prod = _
      rw [hl]
      rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset]
      exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
  have hpmon (a : I →₀ ℕ) (ha : a ∈ p.support) :
      ContDiffAt ℝ j (fun x => a.prod (fun i n => F i x ^ n)) t ∧
      |iteratedDeriv j (fun x => a.prod (fun i n => F i x ^ n)) t| ≤ (S * P) ^ D := by
    obtain ⟨l, hl, h⟩ := hmonomial a
    have heq := funext h
    rw [← heq]
    refine ⟨(hprod l).1, ((hprod l).2 j le_rfl).trans ?_⟩
    have hdeg : l.length ≤ D := hl ▸ (MvPolynomial.le_totalDegree ha).trans hp
    exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hS hP) hdeg
  let J := Finset.univ (α := I → Fin (D + 1))
  have hcard : p.support.card ≤ (D + 1) ^ Fintype.card I := by
    have heqCard : J.card = (D + 1) ^ Fintype.card I := by simp [J]
    rw [← heqCard]
    apply Finset.card_le_card_of_injOn (s := p.support) (t := J)
      (fun a i => ⟨a i % (D + 1), Nat.mod_lt _ (by omega)⟩)
    · simp [J]
    · intro a ha a' ha' heq
      ext i
      have hle (a : I →₀ ℕ) (ha : a ∈ p.support) : a i ≤ D :=
        ((MvPolynomial.le_degreeOf_of_mem_support i ha).trans
          (MvPolynomial.degreeOf_le_totalDegree p i)).trans hp
      have hv := congrArg Fin.val (congrFun heq i)
      simpa only [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hle a ha)),
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hle a' ha'))] using hv
  have hfun : (fun x => ChartSpec.eval p (fun i => F i x)) =
      fun x => ∑ a ∈ p.support, (p.coeff a : ℝ) * a.prod (fun i n => F i x ^ n) := by
    funext x
    rfl
  rw [hfun, iteratedDeriv_fun_sum (fun a ha => contDiffAt_const.mul (hpmon a ha).1)]
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ p.support, M * (S * P) ^ D := by
      apply Finset.sum_le_sum
      intro a ha
      rw [iteratedDeriv_const_mul_field, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hcoeff a) (hpmon a ha).2 (abs_nonneg _) hM
    _ = (p.support.card : ℝ) * (M * (S * P) ^ D) := by simp
    _ ≤ (D + 1 : ℝ) ^ Fintype.card I * (M * (S * P) ^ D) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = C * M * P ^ D := by simp only [C, mul_pow]; ring

/-- Quantitative BCH closure for a product of controlled left factors. -/
private theorem controlled_mul (d s : ℕ) :
    ∃ D E : ℕ, ∀ {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι} {J : ι → Type*}
      (F G : (i : ι) → J i → ℝ → (R.group i).G) (a : ℕ) (b : ℕ → ℕ),
      R.dimension = d → R.filtrationDegree = s → Tendsto R.scale l atTop →
      (∀ᶠ i in l, (R.basis i).structureConstantsHeightAtMost (logScale R i ^ a)) →
      Monotone b → ControlledWith l R b F → ControlledWith l R b G →
      ControlledWith l R (fun j => (a + 2) * E + D * b j + 1)
        (fun i u t => F i u t * G i u t) := by
  obtain ⟨D, C₀, hchart⟩ := Chart.multiplication.{u,v} s
  obtain ⟨E, hbudget⟩ := Grids.budget.2.1 d C₀
  refine ⟨D, E, ?_⟩
  intro ι R l J F G a b hd hs hN hstructure hb hF hG C hC j
  obtain ⟨K, hK, hpoly⟩ := polynomial_substitution_jet_bound (I := Fin 2 × Fin d) D j
  have hFjet := (eventually_all (ι := Fin (j + 1))).mpr fun n => hF C hC n
  have hGjet := (eventually_all (ι := Fin (j + 1))).mpr fun n => hG C hC n
  have hlarge : ∀ᶠ i in l, max 2 K ≤ logScale R i :=
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop _
  filter_upwards [hFjet, hGjet, hstructure, hlarge] with i hF hG hstructure hS
  intro u t ht m
  let S := logScale R i
  let M := ⌈S ^ a⌉₊
  have hS₂ : 2 ≤ S := (le_max_left ..).trans hS
  have hS₁ : 1 ≤ S := by linarith
  have hM : 1 ≤ M := by exact_mod_cast (one_le_pow₀ hS₁ (n := a)).trans (Nat.le_ceil (S ^ a))
  have hRat : ChartSpec.RationalBasis (R.basis i).basis M := by
    intro j k m
    obtain ⟨q, hq, hh⟩ := hstructure j k m
    exact ⟨q, hq, hh.trans (Nat.le_ceil _)⟩
  have hnil : (R.group i).lowerCentral (s + 1) = ⊥ := hs ▸ root_nilpotency R i
  subst d
  obtain ⟨p, hdeg, hcoef, _, hEval, _⟩ :=
    (hchart (R.group i) R.dimension M (R.basis i).basis hnil hM hRat).1
  have hsize : (2 : ℝ) * M ≤ S ^ (a + 2) := by
    have hceil := (Nat.ceil_lt_add_one (show 0 ≤ S ^ a by positivity)).le
    have hbound : (4 : ℝ) ≤ S ^ 2 := by
      calc
        (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ S ^ 2 := pow_le_pow_left₀ (by norm_num) hS₂ 2
    rw [pow_add]
    exact (by linarith [one_le_pow₀ hS₁ (n := a)] : (2 : ℝ) * M ≤ S ^ a * 4).trans
      (mul_le_mul_of_nonneg_left hbound (by positivity))
  have hbudget' : (RationalOpsSpec.iteratedBudget R.dimension M C₀ : ℝ) ≤ S ^ ((a + 2) * E) := by
    have hc : (GridsSpec.budget R.dimension M C₀ : ℝ) ≤ (2 * (M : ℝ)) ^ E := by
      exact_mod_cast hbudget M hM
    rw [pow_mul]
    exact hc.trans (pow_le_pow_left₀ (by positivity) hsize _)
  let z : Fin 2 × Fin R.dimension → ℝ → ℝ := fun nm x =>
    Fin.cases (ChartSpec.logCoords (R.basis i).basis (F i u x))
      (fun _ => ChartSpec.logCoords (R.basis i).basis (G i u x)) nm.1 nm.2
  have heq : (fun x => ChartSpec.logCoords (R.basis i).basis (F i u x * G i u x) m) =
      fun x => ChartSpec.eval (p m) (fun nm => z nm x) := by
    funext x
    rw [← hEval (fun nm => z nm x) m]
    change _ = ChartSpec.logCoords (R.basis i).basis
      ((R.group i).exp (ChartSpec.fromCoords (R.basis i).basis
        (ChartSpec.logCoords (R.basis i).basis (F i u x))) *
      (R.group i).exp (ChartSpec.fromCoords (R.basis i).basis
        (ChartSpec.logCoords (R.basis i).basis (G i u x)))) m
    have hfrom (g : (R.group i).G) :
        ChartSpec.fromCoords (R.basis i).basis (ChartSpec.logCoords (R.basis i).basis g) =
          (R.group i).log g := fromCoords_repr _ _
    rw [hfrom, hfrom, (Bch.diffeomorphism (R.group i)).2.1, (Bch.diffeomorphism (R.group i)).2.1]
  have hsm (nm : Fin 2 × Fin R.dimension) : ContDiffAt ℝ j (z nm) t := by
    rcases nm with ⟨n, m⟩
    fin_cases n
    · exact (hF ⟨j, Nat.lt_succ_self j⟩ u t ht m).1
    · exact (hG ⟨j, Nat.lt_succ_self j⟩ u t ht m).1
  have hjet (nm : Fin 2 × Fin R.dimension) (n : ℕ) (hn : n ≤ j) :
      |iteratedDeriv n (z nm) t| ≤ S ^ b j := by
    rcases nm with ⟨j₀, m⟩
    fin_cases j₀
    · exact (hF ⟨n, Nat.lt_succ_of_le hn⟩ u t ht m).2.trans (pow_le_pow_right₀ hS₁ (hb hn))
    · exact (hG ⟨n, Nat.lt_succ_of_le hn⟩ u t ht m).2.trans (pow_le_pow_right₀ hS₁ (hb hn))
  have hcoeff (ν : Fin 2 × Fin R.dimension →₀ ℕ) :
      |((p m).coeff ν : ℝ)| ≤ S ^ ((a + 2) * E) := by
    rw [← Real.norm_eq_abs]
    exact (rational_norm_le_height _).trans ((by exact_mod_cast hcoef m ν :
      (RationalOpsSpec.height ((p m).coeff ν) : ℝ) ≤
        (RationalOpsSpec.iteratedBudget R.dimension M C₀ : ℝ)).trans hbudget')
  rw [heq]
  constructor
  · change ContDiffAt ℝ j
      (fun x => ∑ ν ∈ (p m).support, ((p m).coeff ν : ℝ) * ν.prod (fun n k => z n x ^ k)) t
    apply ContDiffAt.sum
    intro ν hν
    apply contDiffAt_const.mul
    unfold Finsupp.prod
    exact contDiffAt_prod fun n _ => (hsm n).pow _
  · refine (hpoly (p m) z t _ _ (by positivity) (one_le_pow₀ hS₁)
      (hdeg m) hcoeff hsm hjet).trans ?_
    have hKS : K ≤ S := (le_max_right ..).trans hS
    change _ ≤ S ^ ((a + 2) * E + D * b j + 1)
    rw [pow_succ, pow_add, mul_comm D (b j), pow_mul S (b j) D]
    calc
      _ ≤ S * S ^ ((a + 2) * E) * (S ^ b j) ^ D := by gcongr
      _ = _ := by ring

private theorem controlled_inv {b : ℕ → ℕ} {F : (i : ι) → J i → ℝ → (R.group i).G}
    (hF : ControlledWith l R b F) :
    ControlledWith l R b (fun i a t => (F i a t)⁻¹) := by
  intro C hC j
  filter_upwards [hF C hC j] with i hi
  intro a t ht m
  simp only [logCoords_inv]
  exact ⟨(hi a t ht m).1.neg, by simpa only [iteratedDeriv_fun_neg, abs_neg] using (hi a t ht m).2⟩


private theorem controlled_dilate {b : ℕ → ℕ} {F : (i : ι) → J i → ℝ → (R.group i).G}
    (hF : ControlledWith l R b F) (hR : Tendsto R.scale l atTop)
    (δ : (i : ι) → J i → ℝ)
    (hδ : ∀ C : ℝ, 0 < C → ∃ K C' : ℝ, 0 < K ∧ 0 < C' ∧ ∀ᶠ i in l,
      ∀ a : J i, |δ i a| ≤ K ∧ ∀ t ∈ window R i C, δ i a * t ∈ window R i C') :
    ControlledWith l R (fun j => b j + 1) (fun i a t => F i a (δ i a * t)) := by
  intro C hC j
  obtain ⟨K, C', hK, hC', hwin⟩ := hδ C hC
  have hlog : ∀ᶠ i in l, max 1 (K ^ j) ≤ logScale R i :=
    (Real.tendsto_log_atTop.comp hR).eventually_ge_atTop _
  filter_upwards [hF C' hC' j, hwin, hlog] with i hi hwin hS
  intro a t ht m
  let f := fun s => ChartSpec.logCoords (R.basis i).basis (F i a s) m
  have h := hi a (δ i a * t) ((hwin a).2 t ht) m
  have hS₀ : 0 ≤ logScale R i := zero_le_one.trans ((le_max_left ..).trans hS)
  refine ⟨h.1.comp t (contDiffAt_const.mul contDiffAt_id), ?_⟩
  change |iteratedDeriv j (fun s => f (δ i a * s)) t| ≤ _
  rw [iteratedDeriv_dilate, abs_mul, abs_pow, pow_succ, mul_comm (logScale R i ^ b j)]
  exact mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) (hwin a).1 j).trans
    ((le_max_right ..).trans hS)) h.2 (abs_nonneg _) hS₀
private theorem controlledWith_mono {J : ι → Type*} {b b' : ℕ → ℕ}
    {g : (i : ι) → J i → ℝ → (R.group i).G}
    (hN : Tendsto R.scale l atTop) (hb : ∀ j, b j ≤ b' j)
    (hg : ControlledWith l R b g) : ControlledWith l R b' g := by
  intro C hC j
  filter_upwards [hg C hC j, (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1] with
    i hi hS a t ht m
  exact ⟨(hi a t ht m).1, (hi a t ht m).2.trans (pow_le_pow_right₀ hS (hb j))⟩

private theorem controlledWith_controlled {J : ι → Type*} {b : ℕ → ℕ}
    {g : (i : ι) → J i → ℝ → (R.group i).G} (hg : ControlledWith l R b g) :
    Controlled l R g := fun C hC j => ⟨b j, hg C hC j⟩

/-- Errors evaluated at a fixed number of iterates stay within one enlargement
of the root window and use the original order-zero budget. -/
private theorem eventually_logPower_le_scale (hN : Tendsto R.scale l atTop) (b : ℕ) :
    ∀ᶠ i in l, logScale R i ^ b ≤ R.scale i := by
  have h := ((isLittleO_log_rpow_rpow_atTop (b : ℝ)
    (s := 1) (by norm_num)).comp_tendsto hN).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h, (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 0,
    hN.eventually_ge_atTop 0] with i hi hS hN
  change 0 ≤ Real.log (R.scale i) at hS
  simpa only [Function.comp_apply, Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hS b), abs_of_nonneg hN, one_mul, logScale] using hi


section Character

open LieAlgebrasAndRepresentations.NilpotentBCH
open scoped BchPolynomialSpec
private theorem bch_one {L : Type*} [LieRing L] [LieAlgebra ℝ L] (x y : L) :
    BchPolynomialSpec.lawValue 1 x y = x + y := by
  have hh := BchPolynomial.firstTerms x y
  change product (k := ℚ) 1 x y = x + y
  rw [show (1 : ℕ) = 0 + 1 from rfl, product_succ]
  have hzero : product (k := ℚ) 0 x y = 0 := by
    simpa [product, truncatedPolynomial] using hh.1
  rw [hzero, zero_add]
  exact hh.2.1

attribute [local instance 100] LieRing.ofAssociativeRing


private theorem log_mem_lie {N : NilpotentLieGroup.{u,v}}
    {P : Subgroup N.G} {S : LieSubalgebra ℝ N.Algebra}
    (hP : (P : Set N.G) = N.exp '' (S : Set N.Algebra)) {x : N.G} (hx : x ∈ P) :
    N.log x ∈ S := by
  change x ∈ (P : Set N.G) at hx
  rw [hP] at hx
  obtain ⟨X, hX, rfl⟩ := hx
  rwa [(Bch.diffeomorphism N).1]

/-- The ambient form is additive on the current subgroup, where it kills brackets. -/
theorem horizontal_on_subgroup {N : NilpotentLieGroup.{u,v}} {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥)
    {P : Subgroup N.G} {S : LieSubalgebra ℝ N.Algebra}
    (hP : (P : Set N.G) = N.exp '' (S : Set N.Algebra))
    (χ : N.Algebra →ₗ[ℝ] ℝ)
    (hχ : ∀ x y, N.exp x ∈ P → N.exp y ∈ P → χ ⁅x, y⁆ = 0)
    {g h : N.G} (hg : g ∈ P) (hh : h ∈ P) :
    χ (N.log (g * h)) = χ (N.log g) + χ (N.log h) := by
  have hN : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  have hS : LieModule.lowerCentralSeries ℝ S S s = ⊥ := by
    apply LieIdeal.bot_of_map_eq_bot (f := S.incl) Subtype.val_injective
    exact bot_unique ((LieIdeal.map_lowerCentralSeries_le (f := S.incl) s).trans hN.le)
  let f : S →ₗ⁅ℝ⁆ ℝ :=
    { χ.comp S.toSubmodule.subtype with
      map_lie' := fun {x y} => by
        change χ ⁅(x : N.Algebra), (y : N.Algebra)⁆ = ⁅χ x, χ y⁆
        rw [hχ _ _ (by change _ ∈ (P : Set N.G); rw [hP]; exact ⟨x, x.property, rfl⟩)
          (by change _ ∈ (P : Set N.G); rw [hP]; exact ⟨y, y.property, rfl⟩)]
        simp [LieRing.of_associative_ring_bracket, mul_comm] }
  have hℝ : LieModule.lowerCentralSeries ℝ ℝ ℝ 1 = ⊥ := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, LieModule.lowerCentralSeries_succ,
      LieModule.lowerCentralSeries_zero]
    let : LieModule.IsTrivial ℝ ℝ := ⟨fun x y => by
      simp [LieRing.of_associative_ring_bracket, mul_comm]⟩
    exact LieSubmodule.trivial_lie_oper_zero _ _
  let x : S := ⟨N.log g, log_mem_lie hP hg⟩
  let y : S := ⟨N.log h, log_mem_lie hP hh⟩
  have hB := BchPolynomial.naturality s s hS hN S.incl x y
  have hF := BchPolynomial.naturality s 1 hS hℝ f x y
  rw [Bch.coordinateLaw N s hs]
  calc
    _ = χ (S.incl (BchPolynomialSpec.lawValue s x y)) := congrArg χ hB.symm
    _ = _ := hF.trans (bch_one _ _)

def restrictedCharacter {N : NilpotentLieGroup.{u,v}} {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥)
    {P : Subgroup N.G} {S : LieSubalgebra ℝ N.Algebra}
    (hP : (P : Set N.G) = N.exp '' (S : Set N.Algebra))
    (χ : N.Algebra →ₗ[ℝ] ℝ)
    (hχ : ∀ x y, N.exp x ∈ P → N.exp y ∈ P → χ ⁅x, y⁆ = 0) :
    P →* Multiplicative ℝ :=
  MonoidHom.mk' (fun x : P => Multiplicative.ofAdd (χ (N.log x))) fun x y =>
    horizontal_on_subgroup hs hP χ hχ x.property y.property

private theorem exp_smul_mem {N : NilpotentLieGroup.{u,v}}
    {P : Subgroup N.G} {S : LieSubalgebra ℝ N.Algebra}
    (hP : (P : Set N.G) = N.exp '' (S : Set N.Algebra))
    {x : N.Algebra} (hx : N.exp x ∈ P) (t : ℝ) : N.exp (t • x) ∈ P := by
  have hxS := log_mem_lie hP hx
  rw [(Bch.diffeomorphism N).1] at hxS
  change _ ∈ (P : Set N.G)
  rw [hP]
  exact ⟨_, S.smul_mem t hxS, rfl⟩

end Character

section Membership

variable {A : DescentData R} {i : ι}

theorem normalized_recurrence_memberships
    (S : LieSubalgebra ℝ (R.group i).Algebra)
    (hS : (A.subgroup i : Set (R.group i).G) = (R.group i).exp '' (S : Set _))
    (χ : (R.group i).Algebra →ₗ[ℝ] ℝ)
    (hχ : ∀ x y, (R.group i).exp x ∈ A.subgroup i →
      (R.group i).exp y ∈ A.subgroup i → χ ⁅x, y⁆ = 0)
    (r : (R.group i).Algebra) (hrP : (R.group i).exp r ∈ A.subgroup i)
    (hr : χ r = 1) (B : Subgroup (R.group i).G)
    (hB : ∀ g, g ∈ B ↔ g ∈ A.subgroup i ∧ χ ((R.group i).log g) = 0)
    (E : ℝ → (R.group i).G) (γ γ' : (R.group i).G) (δ : ℝ)
    (hG : ∀ t, A.g i t ∈ A.subgroup i)
    (hE : ∀ t, E t ∈ A.subgroup i)
    (hγ : γ ∈ intersectionLattice A i) (hγ' : γ' ∈ intersectionLattice A i)
    (hval : χ ((R.group i).log γ) = χ ((R.group i).log γ'))
    (h : ∀ t, let a := fun t => (R.group i).exp (χ ((R.group i).log (A.g i t)) • r)
      (a (δ * t))⁻¹ * A.g i (δ * t) = E t * ((a t)⁻¹ * A.g i t) * (γ'⁻¹ * γ)) :
    let a := fun t => (R.group i).exp (χ ((R.group i).log (A.g i t)) • r)
    γ'⁻¹ * γ ∈ (R.model i).lattice ⊓ B ∧ ∀ t, (a t)⁻¹ * A.g i t ∈ B ∧ E t ∈ B := by
  let N := R.group i
  let a := fun t => N.exp (χ (N.log (A.g i t)) • r)
  let G : ℝ → A.subgroup i := fun t => ⟨A.g i t, hG t⟩
  let F : ℝ → A.subgroup i := fun t => ⟨a t, exp_smul_mem hS hrP _⟩
  let E' : ℝ → A.subgroup i := fun t => ⟨E t, hE t⟩
  let z : A.subgroup i := ⟨γ, hγ.2⟩
  let z' : A.subgroup i := ⟨γ', hγ'.2⟩
  let ψ := restrictedCharacter (root_nilpotency R i) hS χ hχ
  have hψ (x : A.subgroup i) : ψ x = Multiplicative.ofAdd (χ (N.log x)) := rfl
  have hF (t : ℝ) : ψ (F t) = ψ (G t) := by
    rw [hψ, hψ]
    change Multiplicative.ofAdd (χ (N.log (a t))) = Multiplicative.ofAdd (χ (N.log (A.g i t)))
    dsimp only [a]
    rw [(Bch.diffeomorphism N).1, map_smul, smul_eq_mul, hr, mul_one]
  have hz : ψ z = ψ z' := congrArg Multiplicative.ofAdd hval
  have hrec (t : ℝ) : (F (δ * t))⁻¹ * G (δ * t) =
      E' t * ((F t)⁻¹ * G t) * (z'⁻¹ * z) := Subtype.ext (h t)
  obtain ⟨hlat, hres⟩ := kernel_membership_after_division ψ G F E' z z' δ hF hz hrec
  have hToB (x : A.subgroup i) (hx : x ∈ ψ.ker) : (x : N.G) ∈ B := by
    apply (hB _).mpr
    refine ⟨x.property, ?_⟩
    have hzero := MonoidHom.mem_ker.mp hx
    rw [hψ] at hzero
    exact congrArg Multiplicative.toAdd hzero
  exact ⟨⟨(R.model i).lattice.mul_mem ((R.model i).lattice.inv_mem hγ'.1) hγ.1,
    hToB _ hlat⟩, fun t => ⟨hToB _ (hres t).1, hToB _ (hres t).2⟩⟩

end Membership

section OrdinaryPolynomial

open scoped Polynomial
open Polynomial

private theorem substitution_natDegree {I : Type*} (P : MvPolynomial I ℚ)
    (Z : I → ℝ[X]) (m : ℕ) (hZ : ∀ i, (Z i).natDegree ≤ m) :
    (MvPolynomial.eval₂ (Polynomial.C.comp (Rat.castHom ℝ)) Z P).natDegree ≤
      m * P.totalDegree := by
  classical
  rw [MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro a ha
  refine (natDegree_C_mul_le ..).trans ((natDegree_prod_le ..).trans ?_)
  calc
    _ ≤ ∑ i ∈ a.support, m * a i := Finset.sum_le_sum fun i _ =>
      (natDegree_pow_le_of_le (a i) (hZ i)).trans_eq (Nat.mul_comm _ _)
    _ = m * a.sum (fun _ e => e) := by rw [Finsupp.sum, Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (MvPolynomial.le_totalDegree ha)

private theorem coord_polynomial {N : NilpotentLieGroup.{u,v}} {d m : ℕ}
    (B : Module.Basis (Fin d) ℝ N.Algebra) {g : ℝ → N.G}
    (X : Fin (m + 1) → N.Algebra) (hX : ∀ t, N.log (g t) = ∑ j : Fin (m + 1), t ^ (j : ℕ) • X j)
    (a : Fin d) : ∃ P : ℝ[X], P.natDegree ≤ m ∧ ∀ t, P.eval t = ChartSpec.logCoords B (g t) a := by
  refine ⟨∑ j, Polynomial.C (B.repr (X j) a) * Polynomial.X ^ (j : ℕ),
    natDegree_sum_le_of_forall_le Finset.univ _ (fun j _ => (natDegree_C_mul_X_pow_le ..).trans (Nat.le_of_lt_succ j.isLt)), ?_⟩
  intro t
  rw [ChartSpec.logCoords, hX, map_sum, Finsupp.finsetSum_apply, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem product_coordinate_polynomials (m s : ℕ) :
    ∃ D : ℕ, ∀ {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}
      {g h : (i : ι) → ℝ → (R.group i).G} {H₁ H₂ b : ℕ},
      R.filtrationDegree = s → Tendsto R.scale l atTop →
      (∀ᶠ i in l, (R.basis i).structureConstantsHeightAtMost (logScale R i ^ b)) →
      LogPolynomialWith l R m H₁ g → LogPolynomialWith l R m H₂ h →
      ∀ᶠ i in l, ∃ P : Fin R.dimension → ℝ[X], (∀ a, (P a).natDegree ≤ D) ∧
        ∀ t a, (P a).eval t = ChartSpec.logCoords (R.basis i).basis (g i t * h i t) a := by
  obtain ⟨D, C, hc⟩ := Chart.multiplication.{u,v} s
  refine ⟨m * D, ?_⟩
  intro ι R l g h H₁ H₂ b hs hN hS hg hh
  filter_upwards [hg, hh, hS, (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1] with
    i ⟨X, _, hX⟩ ⟨Y, _, hY⟩ hHeight hlog
  classical
  let B := (R.basis i).basis
  let M := ⌈logScale R i ^ b⌉₊
  have hM : 1 ≤ M := by exact_mod_cast (one_le_pow₀ hlog (n := b)).trans (Nat.le_ceil _)
  have hRat : ChartSpec.RationalBasis B M := by
    intro a b c
    obtain ⟨x, hx, hh⟩ := hHeight a b c
    exact ⟨x, hx, hh.trans (Nat.le_ceil _)⟩
  obtain ⟨Q, hQ, _, _, hEval, _⟩ :=
    (hc (R.group i) R.dimension M B (hs ▸ root_nilpotency R i) hM hRat).1
  choose P₀ hP₀ eP₀ using fun a => coord_polynomial B X hX a
  choose P₁ hP₁ eP₁ using fun a => coord_polynomial B Y hY a
  let Z : Fin 2 × Fin R.dimension → ℝ[X] := fun a => Fin.cases P₀ (fun _ => P₁) a.1 a.2
  have hZ (a : Fin 2 × Fin R.dimension) : (Z a).natDegree ≤ m := by
    obtain ⟨j, a⟩ := a
    fin_cases j
    · exact hP₀ a
    · exact hP₁ a
  refine ⟨fun a => MvPolynomial.eval₂ (Polynomial.C.comp (Rat.castHom ℝ)) Z (Q a),
    fun a => (substitution_natDegree _ Z m hZ).trans (Nat.mul_le_mul_left _ (hQ a)), ?_⟩
  intro t a
  change Polynomial.evalRingHom t (MvPolynomial.eval₂ (Polynomial.C.comp (Rat.castHom ℝ)) Z (Q a)) = _
  rw [MvPolynomial.eval₂_comp_left]
  have hcast : (Polynomial.evalRingHom t).comp (Polynomial.C.comp (Rat.castHom ℝ)) =
      Rat.castHom ℝ := by ext x; simp
  rw [hcast]
  let z := fun j => (Z j).eval t
  change ChartSpec.eval (Q a) z = _
  rw [← hEval z a]
  have hx : (fun j => z (0, j)) = ChartSpec.logCoords B (g i t) := funext fun j => eP₀ j t
  have hy : (fun j => z (1, j)) = ChartSpec.logCoords B (h i t) := funext fun j => eP₁ j t
  change ChartSpec.logCoords B
    ((R.group i).exp (ChartSpec.fromCoords B (fun j => z (0, j))) *
      (R.group i).exp (ChartSpec.fromCoords B (fun j => z (1, j)))) a = _
  have hfrom (x : (R.group i).G) :
      ChartSpec.fromCoords B (ChartSpec.logCoords B x) = (R.group i).log x := fromCoords_repr B _
  rw [hx, hy, hfrom, hfrom, (Bch.diffeomorphism (R.group i)).2.1,
    (Bch.diffeomorphism (R.group i)).2.1]

private theorem logPolynomial_inverse {m H : ℕ} {g : (i : ι) → ℝ → (R.group i).G}
    (hg : LogPolynomialWith l R m H g) :
    LogPolynomialWith l R m H (fun i t => (g i t)⁻¹) := by
  filter_upwards [hg] with i ⟨X, hX, hp⟩
  refine ⟨fun j => -X j, fun j => by simpa using hX j, fun t => ?_⟩
  apply (R.basis i).basis.equivFun.injective
  funext a
  change ChartSpec.logCoords (R.basis i).basis (g i t)⁻¹ a = _
  rw [logCoords_inv]
  simp only [ChartSpec.logCoords, hp, smul_neg, Finset.sum_neg_distrib, map_neg,
    Pi.neg_apply, Module.Basis.equivFun_apply]

private theorem logPolynomial_mono {m m' H H' : ℕ} {g : (i : ι) → ℝ → (R.group i).G}
    (hN : ∀ᶠ i in l, 1 ≤ R.scale i) (hm : m ≤ m') (hH : H ≤ H')
    (hg : LogPolynomialWith l R m H g) : LogPolynomialWith l R m' H' g := by
  filter_upwards [hN, hg] with i hN ⟨X, hX, hp⟩
  let F (j : ℕ) : (R.group i).Algebra := if hj : j < m + 1 then X ⟨j, hj⟩ else 0
  refine ⟨fun j => F j, ?_, fun t => ?_⟩
  · intro j
    dsimp only [F]
    split_ifs with hj
    · exact (hX ⟨j, hj⟩).trans (pow_le_pow_right₀ hN hH)
    · simp [pow_nonneg (zero_le_one.trans hN)]
  · calc
      _ = ∑ j : Fin (m + 1), t ^ (j : ℕ) • F j := by
        rw [hp]
        exact Finset.sum_congr rfl fun j _ => by rw [show F j = X j by simp only [F, dite_eq_left j.isLt]]
      _ = ∑ j ∈ Finset.range (m + 1), t ^ j • F j :=
        Fin.sum_univ_eq_sum_range (fun j : ℕ => t ^ j • F j) _
      _ = ∑ j ∈ Finset.range (m' + 1), t ^ j • F j := by
        apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm))
        intro j _ hj
        rw [show F j = 0 from dite_eq_right (Finset.mem_range.not.mp hj)]; simp
      _ = _ := (Fin.sum_univ_eq_sum_range (fun j : ℕ => t ^ j • F j) _).symm

end OrdinaryPolynomial

set_option maxHeartbeats 600000 in
/-- Evaluate the unshifted ordinary polynomial using its original coefficients. -/
private theorem logPolynomial_eval_bound {m H p : ℕ} {g : (i : ι) → ℝ → (R.group i).G}
    (hN : Tendsto R.scale l atTop) (hg : LogPolynomialWith l R m H g) :
    ∀ᶠ i in l, ∀ t : ℝ, |t| ≤ R.scale i ^ p →
      ‖ChartSpec.logCoords (R.basis i).basis (g i t)‖ ≤ R.scale i ^ (p * m + H + 1) := by
  filter_upwards [hg, hN.eventually_ge_atTop (m + 1 : ℝ)] with i ⟨X, hX, hpoly⟩ hN t ht
  have hN₁ : 1 ≤ R.scale i := by linarith [Nat.cast_nonneg (α := ℝ) m]
  change ‖(R.basis i).basis.equivFun ((R.group i).log (g i t))‖ ≤ _
  rw [hpoly, map_sum]
  calc
    _ ≤ ∑ j : Fin (m + 1), ‖(R.basis i).basis.equivFun (t ^ (j : ℕ) • X j)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (m + 1), R.scale i ^ (p * m + H) := by
      apply Finset.sum_le_sum
      intro j _
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_pow, pow_add, pow_mul]
      have htj := (pow_le_pow_left₀ (abs_nonneg _) ht (j : ℕ)).trans
        (pow_le_pow_right₀ (one_le_pow₀ hN₁) (Nat.lt_succ_iff.mp j.isLt))
      exact mul_le_mul htj (hX j) (norm_nonneg _) (by positivity)
    _ = (m + 1 : ℝ) * R.scale i ^ (p * m + H) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [pow_succ, mul_comm (m + 1 : ℝ)]
      exact mul_le_mul_of_nonneg_left hN (by positivity)

open scoped Polynomial

private theorem product_log_polynomial (d s m : ℕ) :
    ∃ n c : ℕ, ∀ {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}
      {g h : (i : ι) → ℝ → (R.group i).G} {H b : ℕ},
      R.dimension = d → R.filtrationDegree = s → Tendsto R.scale l atTop →
      (∀ᶠ i in l, (R.basis i).structureConstantsHeightAtMost (logScale R i ^ b)) →
      LogPolynomialWith l R m (H + 2) g → LogPolynomialWith l R m H h →
      LogPolynomialWith l R n (c * (1 + H)) (fun i t => g i t * h i t) := by
  obtain ⟨n, hdegree⟩ := product_coordinate_polynomials.{w,u,v} m s
  obtain ⟨B, hprod⟩ := logCoords_mul_bound.{u,v} d s
  obtain ⟨K, hK, hcoeff⟩ := coefficient_bound_from_samples n
  refine ⟨n, (m + 4) * B + 1, ?_⟩
  intro ι R l g h H b hd hs hN hS hg hh
  have hpol := hdegree hs hN hS hg hh
  have hg' := logPolynomial_eval_bound (p := 1) hN hg
  have hh' := logPolynomial_eval_bound (p := 1) hN hh
  have hsamples : ∀ᶠ i in l, ∀ j : ℕ, j ≤ n →
      ‖ChartSpec.logCoords (R.basis i).basis (g i j * h i j)‖ ≤
        R.scale i ^ ((m + H + 3) * B) := by
    filter_upwards [hg', hh', hS, eventually_logPower_le_scale hN b,
      hN.eventually_ge_atTop (max (n : ℝ) (d + 2))] with i hg' hh' hS hSN hNi j hj
    have hNd : (d + 2 : ℝ) ≤ R.scale i := (le_max_right ..).trans hNi
    have hN1 : 1 ≤ R.scale i := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hj' : |(j : ℝ)| ≤ R.scale i ^ 1 := by
      rw [abs_of_nonneg (by positivity), pow_one]
      exact (Nat.cast_le.mpr hj).trans ((le_max_left ..).trans hNi)
    rw [pow_mul]
    have hsmall : R.scale i ≤ R.scale i ^ (m + H + 3) := by
      simpa only [pow_one] using pow_le_pow_right₀ hN1 (by omega : 1 ≤ m + H + 3)
    have hnil : (R.group i).lowerCentral (s + 1) = ⊥ := hs ▸ root_nilpotency R i
    have hh'' : ‖ChartSpec.logCoords (R.basis i).basis (h i ↑j)‖ ≤ R.scale i ^ (m + H + 3) :=
      (hh' _ hj').trans (pow_le_pow_right₀ hN1 (by omega))
    have hg'' : ‖ChartSpec.logCoords (R.basis i).basis (g i ↑j)‖ ≤ R.scale i ^ (m + H + 3) := by
      simpa [Nat.add_assoc] using hg' _ hj'
    subst d
    exact hprod _ (R.basis i).basis _ _ _
      (hNd.trans hsmall) hnil (fun a b c => by
        obtain ⟨q, hq, hqbound⟩ := hS a b c
        exact ⟨q, hq, hqbound.trans (hSN.trans hsmall)⟩) hg'' hh''
  filter_upwards [hpol, hsamples, hN.eventually_ge_atTop K] with i ⟨P, hdeg, hP⟩ hv hNi
  let N := R.scale i
  let T := (R.basis i).basis.equivFun
  have hN1 : 1 ≤ N := hK.trans hNi
  refine ⟨fun j => T.symm (fun a => (P a).coeff j), ?_, ?_⟩
  · intro j
    change ‖T (T.symm _)‖ ≤ _
    rw [LinearEquiv.apply_symm_apply]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro a
    rw [Real.norm_eq_abs]
    refine (hcoeff (P a) (N ^ ((m + H + 3) * B)) (hdeg a) (by positivity) (fun t ht => ?_) j (Nat.le_of_lt_succ j.isLt)).trans ?_
    · rw [hP, ← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ a).trans (hv t ht)
    · calc
        _ ≤ N * N ^ ((m + H + 3) * B) := mul_le_mul_of_nonneg_right hNi (by positivity)
        _ = N ^ ((m + H + 3) * B + 1) := by rw [pow_succ, mul_comm]
        _ ≤ _ := pow_le_pow_right₀ hN1 (by
          have h : m + H + 3 ≤ (m + 4) * (1 + H) := by nlinarith
          calc
            _ ≤ ((m + 4) * (1 + H)) * B + (1 + H) :=
              Nat.add_le_add (Nat.mul_le_mul_right B h) (by omega)
            _ = ((m + 4) * B + 1) * (1 + H) := by ring)
  · intro t
    apply T.injective
    funext a
    change ChartSpec.logCoords (R.basis i).basis (g i t * h i t) a = _
    rw [← hP, map_sum]
    simp only [map_smul, LinearEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg a)) t, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private structure KernelChoice (A : DescentData R) (U : ι → ℝ) (i : ι)
    (p : ℕ) (K K₁ K₂ : ℝ) where
  reference : ↥(A.retained i)
  form : (R.group i).Algebra →ₗ[ℝ] ℝ
  lift : (R.group i).Algebra
  kernel : Subgroup (R.group i).G
  form_height : ∀ a, RationalEntryHeightAtMost (form ((R.basis i).basis a)) (logScale R i ^ p)
  lift_mem : (R.group i).exp lift ∈ A.subgroup i
  lift_value : form lift = 1
  lift_height : ∀ a, RationalEntryHeightAtMost ((R.basis i).basis.repr lift a) (logScale R i ^ p)
  horizontal : ∀ x y, (R.group i).exp x ∈ A.subgroup i → (R.group i).exp y ∈ A.subgroup i →
    form ⁅x, y⁆ = 0
  integer_values : ∀ γ ∈ intersectionLattice A i, ∃ n : ℤ, form ((R.group i).log γ) = (n : ℝ)
  kernel_iff : ∀ g, g ∈ kernel ↔ g ∈ A.subgroup i ∧ form ((R.group i).log g) = 0
  kernel_height : (R.basis i).subgroupHeightAtMost kernel (logScale R i ^ p)
  dimension_drop : ∃ d, HasLieDimension R i (A.subgroup i) (d + 1) ∧ HasLieDimension R i kernel d
  reference_value : |form (W A U i reference)| ≤ K₁ * (U i / R.radius i)
  discrepancy_value : ∀ e : ↥(A.retained i),
    |form ((R.group i).log (SpCommutatorSpec.discrepancy A U i reference e))| ≤
      K₂ * Real.sqrt (Real.log (logScale R i))
  retained : Finset (Record (R.vertices i))
  subset : retained ⊆ A.retained i
  recenter : ↥retained
  value : ℤ
  retained_value : ∀ e ∈ retained, form ((R.group i).log (A.latticeConstant i e)) = (value : ℝ)
  mass : (A.retained i).card ≤
    (4 * K₁ * K + 2 * K₂ + 1) * retained.card * (1 + Real.sqrt (Real.log (logScale R i)))

private theorem choose_kernel_fiber {A : DescentData R} {U : ι → ℝ} {i : ι}
    {p D : ℕ} {K K₁ K₂ : ℝ} (hK : 0 ≤ K) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hradius : 0 < R.radius i)
    (hselect : IsCharacterTestList D K (R.scale i) (R.primeScale i) (R.radius i) (R.positions i)
      (A.center i) (A.sign i) (U i) (A.retained i))
    (hlat : ∀ e ∈ A.retained i, A.latticeConstant i e ∈ intersectionLattice A i)
    (h : ∃ e₀, KernelPayload A U i e₀ p K₁ K₂) :
    Nonempty (KernelChoice A U i p K K₁ K₂) := by
  classical
  obtain ⟨e₀, χ, r, H, hχ, hr, hrχ, hrHeight, hhor, hint, _, hker, hHeight, hdim, hW, hdef⟩ := h
  have hdimCopy := hdim
  obtain ⟨_, ⟨S, hS, _⟩, _⟩ := hdimCopy
  have hvalues (e : Record (R.vertices i)) (he : e ∈ A.retained i) :=
    hint (A.latticeConstant i e) (hlat e he)
  let label (e : Record (R.vertices i)) : ℤ :=
    if he : e ∈ A.retained i then (hvalues e he).choose else 0
  have hlabel (e : Record (R.vertices i)) (he : e ∈ A.retained i) :
      χ ((R.group i).log (A.latticeConstant i e)) = (label e : ℝ) := by
    simpa [label, he] using (hvalues e he).choose_spec
  let σ := normalizedGap (R.scale i) (R.positions i) (A.center i) (A.sign i) (U i)
  have hdef' (e : Record (R.vertices i)) (he : e ∈ A.retained i) :
      |σ e * χ (W A U i e₀) - (label e : ℝ)| ≤ K₂ * Real.sqrt (Real.log (logScale R i)) := by
    let N := R.group i
    let L := A.latticeConstant i e
    let P := N.exp (σ e • W A U i e₀)
    have hL : L ∈ A.subgroup i := (hlat e he).2
    have hWmem : N.exp (σ e • W A U i e₀) ∈ A.subgroup i := by
      have hL₀ := (hlat e₀ e₀.property).2
      rw [W, smul_smul]
      exact exp_smul_mem hS (by change N.exp (N.log (A.latticeConstant i ↑e₀)) ∈ _; rwa [(Bch.diffeomorphism N).2.1]) _
    have hadd := horizontal_on_subgroup (root_nilpotency R i) hS χ hhor
      (A.subgroup i |>.mul_mem hWmem ((A.subgroup i).inv_mem hL)) hL
    change χ (N.log ((P * L⁻¹) * L)) = χ (N.log (P * L⁻¹)) + χ (N.log L) at hadd
    rw [inv_mul_cancel_right, show P = N.exp (σ e • W A U i e₀) from rfl,
      (Bch.diffeomorphism N).1, map_smul, smul_eq_mul, hlabel e he] at hadd
    convert hdef ⟨e, he⟩ using 2
    exact (sub_eq_iff_eq_add.mpr hadd)
  obtain ⟨j, hj, hmass⟩ := select_lattice_fiber (A.retained i) ⟨e₀, e₀.property⟩ label σ
    (χ (W A U i e₀)) (U i) (R.radius i) (logScale R i) K K₁ K₂ hradius
    hselect.2.1.2.2.2 hK hK₁ hK₂ hselect.2.2.2 hW hdef'
  obtain ⟨e', he'⟩ := hj
  refine ⟨⟨e₀, χ, r, H, hχ, hr, hrχ, hrHeight, hhor, hint, hker, hHeight, hdim, hW, hdef,
    _, Finset.filter_subset _ _, ⟨e', he'⟩, j, ?_, hmass⟩⟩
  intro e he
  obtain ⟨he, hval⟩ := Finset.mem_filter.mp he
  exact (hlabel e he).trans (congrArg (Int.cast : ℤ → ℝ) hval)

private theorem abs_le_rationalHeight {x S : ℝ} (h : RationalEntryHeightAtMost x S) :
    |x| ≤ S := by
  obtain ⟨r, rfl, hr⟩ := h
  rw [← Real.norm_eq_abs]
  exact (rational_norm_le_height r).trans hr

private theorem character_bound {χ : (i : ι) → (R.group i).Algebra →ₗ[ℝ] ℝ}
    {p : ℕ} (hN : Tendsto R.scale l atTop)
    (hχ : ∀ᶠ i in l, ∀ a, |χ i ((R.basis i).basis a)| ≤ logScale R i ^ p) :
    ∀ᶠ i in l, ∀ x, |χ i x| ≤ logScale R i ^ (p + 1) * ‖(R.basis i).basis.equivFun x‖ := by
  filter_upwards [hχ, (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop (R.dimension : ℝ)] with
    i hχ hlog x
  let B := (R.basis i).basis
  have hS : 0 ≤ logScale R i := (Nat.cast_nonneg _).trans hlog
  have hsum : χ i x = ∑ a, B.repr x a * χ i (B a) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (χ i) (B.sum_repr x).symm
  rw [hsum, pow_succ, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑ a, ‖B.repr x a * χ i (B a)‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Fin R.dimension, ‖B.equivFun x‖ * logScale R i ^ p := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm (B.equivFun x) a) (by simpa [Real.norm_eq_abs] using hχ a)
        (norm_nonneg _) (norm_nonneg _)
    _ = (R.dimension : ℝ) * (‖B.equivFun x‖ * logScale R i ^ p) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [show logScale R i ^ p * logScale R i * ‖B.equivFun x‖ =
        logScale R i * (‖B.equivFun x‖ * logScale R i ^ p) by ring]
      exact mul_le_mul_of_nonneg_right hlog (by positivity)

private theorem controlled_eventually_relabel {I J : ι → Type*} {b : ℕ → ℕ}
    {f : (i : ι) → I i → ℝ → (R.group i).G} {g : (i : ι) → J i → ℝ → (R.group i).G}
    (hf : ControlledWith l R b f)
    (he : ∀ᶠ i in l, ∀ a, ∃ o, g i a = f i o) : ControlledWith l R b g := by
  intro C hC j
  filter_upwards [hf C hC j, he] with i hf he a
  obtain ⟨o, ho⟩ := he a
  simp only [ho]
  exact hf o

private theorem control_recentered_inputs {A : DescentData R} {D : ℕ} {U : ι → ℝ}
    {a : (i : ι) → ℝ → (R.group i).G}
    {F : (i : ι) → Finset (Record (R.vertices i))}
    {ref : (i : ι) → Option (Record (R.vertices i))}
    {b c : ℕ → ℕ} (hR : IsRootScale l R) (hU : IsSelected l A D U)
    (ha : ControlledWith l R c fun i (_ : Unit) => a i)
    (hE : ControlledWith l R b fun i (e : ↥(A.retained i)) => A.error i e)
    (hF : ∀ᶠ i in l, F i ⊆ A.retained i ∧ ∃ e' : ↥(F i), ref i = some e'.val) :
    let J := fun i => ↥(F i)
    let β := fun i => (ref i).elim 1 (dilation R i (A.center i) (A.sign i))
    let α := fun i (e : J i) => dilation R i ((ref i).elim 0 (gap (R.scale i) (R.positions i)))
      (A.sign i) e
    (ControlledWith l R (fun j => c j + 1) fun i e t => (a i (α i e * t))⁻¹) ∧
    (ControlledWith l R (fun j => b j + 1) fun i (e : J i) t => A.error i e (t / β i)) ∧
    (ControlledWith l R (fun j => b j + 1) fun i (_ : J i) t =>
      ((ref i).elim 1 (fun e' => A.error i e' (t / dilation R i (A.center i) (A.sign i) e')))⁻¹) ∧
    (ControlledWith l R c fun i (_ : J i) => a i) := by
  dsimp only
  let J := fun i => ↥(F i)
  let β := fun i => (ref i).elim 1 (dilation R i (A.center i) (A.sign i))
  let α := fun i (e : J i) => dilation R i ((ref i).elim 0 (gap (R.scale i) (R.positions i)))
      (A.sign i) e
  have hβ : ∀ C : ℝ, 0 < C → ∃ K C' : ℝ, 0 < K ∧ 0 < C' ∧ ∀ᶠ i in l,
      ∀ _ : J i, |(β i)⁻¹| ≤ K ∧ ∀ t ∈ window R i C, (β i)⁻¹ * t ∈ window R i C' := by
    intro C hC
    obtain ⟨C', hC', hh⟩ := recentered_dilation_bounds hR hU C hC
    refine ⟨1, C', one_pos, hC', ?_⟩
    filter_upwards [hF, hh] with i ⟨hsub, e', he'⟩ hh e
    obtain ⟨hpos, hsize, _, hwin⟩ := hh ⟨e, hsub e.property⟩ ⟨e', hsub e'.property⟩
    exact ⟨by simpa [β, he', abs_of_pos (inv_pos.mpr hpos)] using hsize,
      fun t ht => by simpa [β, he'] using (hwin t ht).1⟩
  have hα : ∀ C : ℝ, 0 < C → ∃ K C' : ℝ, 0 < K ∧ 0 < C' ∧ ∀ᶠ i in l,
      ∀ e : J i, |α i e| ≤ K ∧ ∀ t ∈ window R i C, α i e * t ∈ window R i C' := by
    intro C hC
    obtain ⟨C', hC', hh⟩ := recentered_dilation_bounds hR hU C hC
    refine ⟨3, C', by norm_num, hC', ?_⟩
    filter_upwards [hF, hh] with i ⟨hsub, e', he'⟩ hh e
    obtain ⟨_, _, hsize, hwin⟩ := hh ⟨e, hsub e.property⟩ ⟨e', hsub e'.property⟩
    rw [dilation_ratio] at hsize hwin
    exact ⟨by simpa [α, he'] using hsize, fun t ht => by simpa [α, he'] using (hwin t ht).2⟩
  let Eref := fun i (_ : J i) t => (ref i).elim 1 (fun e' => A.error i e' t)
  have hEref : ControlledWith l R b Eref :=
    controlled_eventually_relabel hE (hF.mono fun i ⟨hsub, e', he'⟩ _ =>
      ⟨⟨e', hsub e'.property⟩, by simp [Eref, he']⟩)
  have hEnew : ControlledWith l R b (fun i (e : J i) => A.error i e) :=
    controlled_eventually_relabel hE (hF.mono fun i ⟨hsub, _⟩ e => ⟨⟨e, hsub e.property⟩, rfl⟩)
  have ha' : ControlledWith l R c (fun i (_ : J i) => a i) :=
    controlled_eventually_relabel ha (Eventually.of_forall fun _ _ => ⟨(), rfl⟩)
  refine ⟨controlled_inv (controlled_dilate ha' hR.1 α hα), ?_, ?_, ha'⟩
  · simpa only [div_eq_inv_mul] using controlled_dilate hEnew hR.1 (fun i _ => (β i)⁻¹) hβ
  · apply controlled_eventually_relabel
      (controlled_inv (controlled_dilate hEref hR.1 (fun i _ => (β i)⁻¹) hβ))
    filter_upwards [hF] with i ⟨_, e', he'⟩ e
    exact ⟨e, by funext t; simp [Eref, β, he', div_eq_inv_mul]⟩

private theorem control_appended_factors {A : DescentData R} {b : ℕ → ℕ}
    {a : (i : ι) → ℝ → (R.group i).G}
    (hA : ControlledWith l R b A.factor) (ha : ControlledWith l R b (fun i (_ : Unit) => a i)) :
    ControlledWith l R b (fun i j t =>
      Fin.snoc (α := fun _ => (R.group i).G) (fun j => A.factor i j t) (a i t) j) := by
  intro C hC j
  filter_upwards [hA C hC j, ha C hC j] with i hA ha v
  refine Fin.lastCases ?_ (fun u => ?_) v
  · simpa only [Fin.snoc_last] using ha ()
  · simpa only [Fin.snoc_castSucc] using hA u

private theorem residual_root_bound (d k : ℕ) :
    ∃ c : ℕ, ∀ {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}
      {A : DescentData R} {a : (i : ι) → ℝ → (R.group i).G} {b : ℕ} {j : ℕ → ℕ},
      R.dimension = d → R.filtrationDegree = k → IsRootScale l R →
      (∀ᶠ i in l,
        (R.basis i).structureConstantsHeightAtMost (logScale R i ^ b) ∧
        ‖ChartSpec.logCoords (R.basis i).basis (A.g i (R.root i))‖ ≤ logScale R i ^ b) →
      ControlledWith l R j (fun i (_ : Unit) => a i) →
      ∀ᶠ i in l, ‖ChartSpec.logCoords (R.basis i).basis ((a i (R.root i))⁻¹ * A.g i (R.root i))‖ ≤
        logScale R i ^ (c * (1 + b + j 0)) := by
  obtain ⟨c, hmul⟩ := logCoords_mul_bound.{u,v} d k
  refine ⟨c, ?_⟩
  intro ι R l A a b j hd hk hR hB ha
  obtain ⟨M, hM⟩ := hR.2.1
  filter_upwards [hM, hB, controlled_inv ha 1 one_pos 0,
    (Real.tendsto_log_atTop.comp hR.1).eventually_ge_atTop (d + 2 : ℝ)] with i hM hB ha hlog
  change (d + 2 : ℝ) ≤ logScale R i at hlog
  have hN : 1 ≤ logScale R i := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hsmall : ∀ s ≤ 1 + b + j 0, logScale R i ^ s ≤ logScale R i ^ (1 + b + j 0) :=
    fun s hs => pow_le_pow_right₀ hN hs
  have hr : R.root i ∈ window R i 1 := by
    have h := hM.1.2.2.2.2.1
    simpa [window] using (zero_le_one.trans h)
  have hlogA : ‖ChartSpec.logCoords (R.basis i).basis ((a i (R.root i))⁻¹)‖ ≤ logScale R i ^ j 0 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro t
    simpa [Real.norm_eq_abs] using (ha () _ hr t).2
  have hnil : (R.group i).lowerCentral (k + 1) = ⊥ := hk ▸ root_nilpotency R i
  rw [mul_comm c, pow_mul]
  subst d
  exact hmul _ (R.basis i).basis _ _ _
    (hlog.trans (by simpa only [pow_one] using hsmall 1 (by omega))) hnil (fun a b' c => by
      obtain ⟨q, hq, hb⟩ := hB.1 a b' c
      exact ⟨q, hq, hb.trans (hsmall b (by omega))⟩)
    (hlogA.trans (hsmall (j 0) (by omega))) (hB.2.trans (hsmall b (by omega)))

private theorem rational_height_mono {x S T : ℝ}
    (h : RationalEntryHeightAtMost x S) (hST : S ≤ T) : RationalEntryHeightAtMost x T := by
  obtain ⟨q, hq, hb⟩ := h
  exact ⟨q, hq, hb.trans hST⟩

private theorem subgroup_height_mono {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {Y : FilteredNilmanifold N k} {B : AdaptedIntegralBasis Y d}
    {H : Subgroup N.G} {S T : ℝ}
    (h : B.subgroupHeightAtMost H S) (hST : S ≤ T) : B.subgroupHeightAtMost H T := by
  obtain ⟨hRat, V, e, X, heq, hX⟩ := h
  exact ⟨hRat, V, e, X, heq, fun i j => rational_height_mono (hX i j) hST⟩

set_option maxHeartbeats 1400000 in
theorem kernelRestriction_conditional : kernelRestrictionStatement.{w,u,v} := by
  classical
  intro d k m
  obtain ⟨Dmul, Emul, hmul⟩ := controlled_mul.{w,u,v} d k
  obtain ⟨n, cP, hpoly⟩ := product_log_polynomial.{w,u,v} d k m
  obtain ⟨cRoot, hroot⟩ := residual_root_bound.{w,u,v} d k
  let M := 3 * Emul + Dmul + 2
  let C := 1 + n + cP + 3 + 3 * cRoot + 3 * M ^ 3
  refine ⟨fun _ => C, fun _ => by dsimp [C]; omega, ?_⟩
  intro K K₁ K₂ hK hK₁ hK₂
  let Mass := 4 * K₁ * K + 2 * K₂ + 1
  have hMass : 0 < Mass := by dsimp [Mass]; positivity
  refine ⟨Mass⁻¹, inv_pos.mpr hMass, ?_⟩
  intro ι l R A U D H p b q hd hk hb hq hA hAB htest hL hKern
  let T (j : ℕ) := 1 + b j + q j + p
  let Bexp (j : ℕ) := C * T j
  let c (j : ℕ) := p + (p + q j + 2)
  have hT : Monotone T := fun j j' hj => by dsimp [T]; have := hb hj; have := hq hj; omega
  have hTpos (j : ℕ) : 1 ≤ T j := by dsimp [T]; omega
  have hBexp (j : ℕ) : T j ≤ Bexp j := by
    exact Nat.le_mul_of_pos_left _ (by dsimp [C]; omega)
  have hc (j : ℕ) : c j ≤ 2 * T j := by dsimp [c, T]; omega
  have hbT (j : ℕ) : b j ≤ T j := by dsimp [T]; omega
  have hpT (j : ℕ) : p ≤ T j := by dsimp [T]; omega
  have hR := hA.1
  have hN := hR.1
  have hS1 : ∀ᶠ i in l, 1 ≤ logScale R i :=
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1
  have hN1 : ∀ᶠ i in l, 1 ≤ R.scale i := hN.eventually_ge_atTop 1
  have hselected : IsSelected l A D U :=
    ⟨K, htest.mono fun i hi => ⟨hi.2.1, fun e => hi.2.2.2 e e.property⟩⟩
  have hlast := hA.2.2.2.2.2.2.2
  have hchoice : ∀ᶠ i in l, Nonempty (KernelChoice A U i p K K₁ K₂) := by
    filter_upwards [htest, hlast, hKern] with i ht ⟨_, _, _, he⟩ h
    exact choose_kernel_fiber (zero_le_one.trans hK) hK₁.le hK₂.le
      (zero_lt_one.trans_le ht.1.2.2.2.2.1) ht (fun e h => (he e h).1) h
  let pick (i : ι) : Option (KernelChoice A U i p K K₁ K₂) :=
    if h : Nonempty (KernelChoice A U i p K K₁ K₂) then some (Classical.choice h) else none
  have hsome : ∀ᶠ i in l, ∃ x, pick i = some x := hchoice.mono fun i hi =>
    ⟨Classical.choice hi, dite_eq_left hi⟩
  let χ (i : ι) : (R.group i).Algebra →ₗ[ℝ] ℝ := (pick i).elim 0 KernelChoice.form
  let r (i : ι) : (R.group i).Algebra := (pick i).elim 0 KernelChoice.lift
  let G (i : ι) : Subgroup (R.group i).G := (pick i).elim ⊥ KernelChoice.kernel
  let F (i : ι) : Finset (Record (R.vertices i)) := (pick i).elim ∅ KernelChoice.retained
  let ref (i : ι) : Option (Record (R.vertices i)) := (pick i).map (fun x => x.recenter.val)
  let L (i : ι) : ℝ → (R.group i).G := (pick i).elim (fun _ => 1) (fun x => L₁ A U i x.reference)
  let μ (i : ι) : ℝ := (pick i).elim 0 (fun x => x.form (W A U i x.reference))
  let a (i : ι) (t : ℝ) : (R.group i).G := (R.group i).exp (χ i ((R.group i).log (A.g i t)) • r i)
  let B : DescentData R := recenteredData A G a F ref
  have hF : ∀ᶠ i in l, F i ⊆ A.retained i ∧ ∃ e' : ↥(F i), ref i = some e'.val := by
    filter_upwards [hsome] with i ⟨x, hx⟩
    simpa [F, ref, hx] using And.intro x.subset (show ∃ e' : ↥x.retained,
      some x.recenter.val = some e'.val from ⟨x.recenter, rfl⟩)
  have hχ : ∀ᶠ i in l, ∀ v, |χ i ((R.basis i).basis v)| ≤ logScale R i ^ p := by
    filter_upwards [hsome] with i ⟨x, hx⟩ v
    simpa [χ, hx] using abs_le_rationalHeight (x.form_height v)
  have hr : ∀ᶠ i in l, ‖(R.basis i).basis.equivFun (r i)‖ ≤ logScale R i ^ p := by
    filter_upwards [hsome, hS1] with i ⟨x, hx⟩ hS
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    simpa [r, hx, Real.norm_eq_abs, Module.Basis.equivFun_apply] using abs_le_rationalHeight (x.lift_height j)
  have hμ : ∀ᶠ i in l, |μ i| ≤ K₁ * (U i / R.radius i) := by
    filter_upwards [hsome] with i ⟨x, hx⟩
    simpa [μ, hx] using x.reference_value
  have hLc : ControlledWith l R q (fun i (_ : Unit) => L i) :=
    controlled_eventually_relabel hL (hsome.mono fun i ⟨x, hx⟩ _ => ⟨x.reference, by simp [L, hx]⟩)
  have hχg : ∀ᶠ i in l, ∀ t > 0,
      χ i ((R.group i).log (A.g i t)) = χ i ((R.group i).log (L i t)) +
        μ i * (R.scale i / U i * Real.log (t / R.root i)) := by
    filter_upwards [hsome, SpInterpolate.factorization l R A D U hR hselected,
      SpInterpolate.subgroup_factors l R A U hA] with i ⟨x, hx⟩ heq hmem t ht
    obtain ⟨_, ⟨S, hS, _⟩, _⟩ := x.dimension_drop
    let τ := R.scale i / U i * Real.log (t / R.root i)
    have h := horizontal_on_subgroup (root_nilpotency R i) hS x.form x.horizontal
      (hmem x.reference t).2.2 (hmem x.reference τ).1
    rw [← heq x.reference t ht, (Bch.diffeomorphism (R.group i)).1,
      map_smul, smul_eq_mul, mul_comm τ] at h
    simpa [χ, L, μ, hx, τ] using h
  have ha : ControlledWith l R c (fun i (_ : Unit) => a i) :=
    normalized_left_control hR hselected L χ r q p p K₁ hK₁.le hLc hχ hr hμ hχg
  have haPoly : LogPolynomialWith l R m (H + 2) a := by
    have hχ' : ∀ᶠ i in l, ∀ x, |χ i x| ≤ R.scale i ^ 1 * ‖(R.basis i).basis.equivFun x‖ := by
      filter_upwards [character_bound hN hχ, eventually_logPower_le_scale hN (p + 1)] with i hχ hlog x
      exact (hχ x).trans (by rw [pow_one]; exact mul_le_mul_of_nonneg_right hlog (norm_nonneg _))
    have hr' : ∀ᶠ i in l, ‖(R.basis i).basis.equivFun (r i)‖ ≤ R.scale i ^ 1 := by
      filter_upwards [hr, eventually_logPower_le_scale hN p] with i hr hlog
      simpa using hr.trans hlog
    simpa [a, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      normalized_left_log_polynomial A.g χ r m H 1 1 hAB.1 hχ' hr'
        (hN1.mono fun _ hi => zero_le_one.trans hi)
  have hstr := hAB.2.2.2.mono fun _ hi => hi.1
  have hpolyB : LogPolynomialWith l R n (cP * (1 + H)) B.g :=
    hpoly hd hk hN hstr (logPolynomial_inverse haPoly) hAB.1
  have hdegA : m ≤ C * (m + 1) := by
    have hC : 1 ≤ C := by dsimp [C]; omega
    exact (Nat.le_succ m).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hdegB : n ≤ C * (m + 1) := by
    exact (show n ≤ C by dsimp [C]; omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hpowA : H + 2 ≤ C * (1 + H) := by
    have hC : 3 ≤ C := by dsimp [C]; omega
    exact (show H + 2 ≤ 3 * (1 + H) by omega).trans (Nat.mul_le_mul_right _ hC)
  have hpolyA' := logPolynomial_mono hN1 hdegA hpowA haPoly
  have hpolyB' := logPolynomial_mono hN1 hdegB
    (Nat.mul_le_mul_right _ (show cP ≤ C by dsimp [C]; omega)) hpolyB
  have ha' : ControlledWith l R Bexp (fun i (_ : Unit) => a i) :=
    controlledWith_mono hN (fun j => (hc j).trans (Nat.mul_le_mul_right _
      (show 2 ≤ C by dsimp [C]; omega))) ha
  have hfacB : ControlledWith l R Bexp B.factor :=
    control_appended_factors (controlledWith_mono hN (fun j => (hbT j).trans (hBexp j)) hAB.2.1) ha'
  have hErr : ControlledWith l R Bexp (fun i (e : ↥(B.retained i)) => B.error i e) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := control_recentered_inputs hR hselected ha hAB.2.2.1 hF
    let E (j : ℕ) := 3 * T j
    have hbase_b (j : ℕ) : b j + 1 ≤ E j := by dsimp [E, T]; omega
    have hbase_c (j : ℕ) : c j + 1 ≤ E j := by have := hc j; have := hTpos j; dsimp [E]; omega
    let step (a : ℕ → ℕ) (j : ℕ) := (b 0 + 2) * Emul + Dmul * a j + 1
    have hE : Monotone E := fun i j hij => Nat.mul_le_mul_left _ (hT hij)
    have hE1 (j : ℕ) : T j ≤ E j := Nat.le_mul_of_pos_left _ (by decide)
    have hstepHi {a : ℕ → ℕ} (ha : ∀ j, T j ≤ a j) (j : ℕ) :
        step a j ≤ M * a j := by
      have hh : b 0 + 2 ≤ 3 * a j := by
        have hb0 := hb (Nat.zero_le j)
        have ht := ha j
        dsimp [T] at ht
        omega
      have ht := (hTpos j).trans (ha j)
      have hh' := Nat.mul_le_mul_right Emul hh
      dsimp [step, M]
      nlinarith
    have hM : 1 ≤ M := by dsimp [M]; omega
    have h12 := hmul _ _ (b 0) E hd hk hN hstr hE
      (controlledWith_mono hN hbase_c h₁) (controlledWith_mono hN hbase_b h₂)
    -- Use a common envelope at each of the three products.
    have h12' := controlledWith_mono hN (hstepHi hE1) h12
    have hME (j : ℕ) : E j ≤ M * E j := Nat.le_mul_of_pos_left _ (by omega)
    have h12₃ := hmul _ _ (b 0) (fun j => M * E j) hd hk hN hstr
      (fun _ _ hij => Nat.mul_le_mul_left _ (hE hij)) h12'
      (controlledWith_mono hN (fun j => (hbase_b j).trans (hME j)) h₃)
    have h12₃' := controlledWith_mono hN (hstepHi fun j => (hE1 j).trans (hME j)) h12₃
    have hME2 (j : ℕ) : E j ≤ M * (M * E j) :=
      (hME j).trans (Nat.mul_le_mul_left M (hME j))
    have hall := hmul _ _ (b 0) (fun j => M * (M * E j)) hd hk hN hstr
      (fun _ _ hij => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hE hij))) h12₃'
      (controlledWith_mono hN (fun j => (Nat.le_succ (c j)).trans ((hbase_c j).trans (hME2 j))) h₄)
    apply controlledWith_mono hN _ hall
    intro j
    refine (hstepHi (fun j => (hE1 j).trans (hME2 j)) j).trans ?_
    have hC : 3 * M ^ 3 ≤ C := by dsimp [C]; omega
    simpa only [E, Bexp, pow_succ, pow_zero, one_mul, mul_assoc, mul_left_comm, mul_comm] using
      Nat.mul_le_mul_right (T j) hC
  have hrootB : ∀ᶠ i in l,
      ‖ChartSpec.logCoords (R.basis i).basis (B.g i (R.root i))‖ ≤ logScale R i ^ Bexp 0 := by
    have hz := hroot hd hk hR (hAB.2.2.2.mono fun _ hi => ⟨hi.1, hi.2.2⟩) ha
    filter_upwards [hz, hS1] with i hz hS
    refine hz.trans (pow_le_pow_right₀ hS ?_)
    have ht : 1 + b 0 + c 0 ≤ 3 * T 0 := by have := hc 0; dsimp [T] at *; omega
    have hC : cRoot * 3 ≤ C := by dsimp [C]; omega
    exact (Nat.mul_le_mul_left _ ht).trans (by
      simpa only [Bexp, Nat.mul_assoc] using Nat.mul_le_mul_right (T 0) hC)
  have hheightB : ∀ᶠ i in l, (R.basis i).subgroupHeightAtMost (B.subgroup i) (logScale R i ^ Bexp 0) := by
    filter_upwards [hsome, hS1] with i ⟨x, hx⟩ hS
    have he : B.subgroup i = x.kernel := by simp [B, recenteredData, G, hx]
    exact he ▸ subgroup_height_mono x.kernel_height (pow_le_pow_right₀ hS ((hpT 0).trans (hBexp 0)))
  have hstateBounds : StateBounds l R B Bexp (C * (m + 1)) (C * (1 + H)) := by
    refine ⟨hpolyB', hfacB, hErr, ?_⟩
    filter_upwards [hstr, hheightB, hrootB, hS1] with i hs hh hr hS
    exact ⟨fun j k a => rational_height_mono (hs j k a)
      (pow_le_pow_right₀ hS ((hbT 0).trans (hBexp 0))), hh, hr⟩
  have hBcenter : ∃ K' : ℝ, 0 < K' ∧ ∀ᶠ i in l, |B.center i| ≤ K' * R.radius i := by
    refine ⟨K, zero_lt_one.trans_le hK, ?_⟩
    filter_upwards [htest, hsome] with i ht ⟨x, hx⟩
    simpa [B, recenteredData, ref, hx] using ht.1.2.2.2.2.2.2.2.2.2.2 x.recenter.val
      (x.subset x.recenter.property)
  have hBstateLast : ∀ᶠ i in l,
      (B.sign i = 1 ∨ B.sign i = -1) ∧ B.retained i ⊆ R.records i ∧
      (∀ t, B.g i t ∈ B.subgroup i ∧
        R.trajectory i t = (List.ofFn (fun j => B.factor i j t)).prod * B.g i t) ∧
      ∀ e ∈ B.retained i, B.latticeConstant i e ∈ intersectionLattice B i ∧
        ∀ t, B.error i e t ∈ B.subgroup i ∧
          B.g i (dilation R i (B.center i) (B.sign i) e * t) =
            B.error i e t * B.g i t * B.latticeConstant i e := by
    filter_upwards [hsome, hlast] with i ⟨x, hx⟩ ⟨hs, hsub, hgt, he⟩
    have hχx : χ i = x.form := by simp [χ, hx]
    have hrx : r i = x.lift := by simp [r, hx]
    have hGx : B.subgroup i = x.kernel := by simp [B, recenteredData, G, hx]
    have hFx : B.retained i = x.retained := by simp [B, recenteredData, F, hx]
    have href : ref i = some x.recenter.val := by simp [ref, hx]
    have hrec e (hev : e ∈ x.retained) t :=
      recenteredData_recurrence A G a F ref i href (fun t => ((he e (x.subset hev)).2 t).2)
        (fun t => ((he x.recenter (x.subset x.recenter.property)).2 t).2) t
    obtain ⟨_, ⟨S, hS, _⟩, _⟩ := x.dimension_drop
    have hmembers e (hev : e ∈ x.retained) :
        B.latticeConstant i e ∈ intersectionLattice B i ∧
        ∀ t, B.g i t ∈ B.subgroup i ∧ B.error i e t ∈ B.subgroup i := by
      have haeq (t : ℝ) : a i t = (R.group i).exp (x.form ((R.group i).log (A.g i t)) • x.lift) := by
        dsimp only [a]
        rw [hχx, hrx]
      have hEa t : B.error i e t ∈ A.subgroup i := by
        simp only [B, recenteredData, href, Option.elim_some, haeq]
        apply (A.subgroup i).mul_mem
        · apply (A.subgroup i).mul_mem
          · exact (A.subgroup i).mul_mem ((A.subgroup i).inv_mem (exp_smul_mem hS x.lift_mem _))
              (((he e (x.subset hev)).2 _).1)
          · exact (A.subgroup i).inv_mem (((he x.recenter (x.subset x.recenter.property)).2 _).1)
        · exact exp_smul_mem hS x.lift_mem _
      have hl : B.latticeConstant i e = (A.latticeConstant i x.recenter)⁻¹ * A.latticeConstant i e := by
        simp [B, recenteredData, href]
      have hres := normalized_recurrence_memberships S hS x.form x.horizontal x.lift
        x.lift_mem x.lift_value x.kernel x.kernel_iff (B.error i e) (A.latticeConstant i e)
        (A.latticeConstant i x.recenter) (dilation R i (B.center i) (B.sign i) e)
        (fun t => (hgt t).1) hEa (he e (x.subset hev)).1 (he x.recenter (x.subset x.recenter.property)).1
        ((x.retained_value e hev).trans (x.retained_value _ x.recenter.property).symm) (by
          intro t
          have hh := hrec e hev t
          change (a i _)⁻¹ * A.g i _ = B.error i e t * ((a i t)⁻¹ * A.g i t) * B.latticeConstant i e at hh
          simpa only [haeq, hl] using hh)
      refine ⟨?_, fun t => ?_⟩
      · simpa only [intersectionLattice, hGx, hl] using hres.1
      · refine ⟨?_, by simpa only [hGx] using (hres.2 t).2⟩
        change (a i t)⁻¹ * A.g i t ∈ B.subgroup i
        rw [haeq, hGx]
        exact (hres.2 t).1
    refine ⟨hs, fun e he' => hsub (x.subset (hFx ▸ he')), fun t => ?_, fun e he' => ?_⟩
    · exact ⟨((hmembers _ x.recenter.property).2 t).1,
        (hgt t).2.trans (recenteredData_factorization A G a F ref i t).symm⟩
    · have he'' : e ∈ x.retained := hFx ▸ he'
      exact ⟨(hmembers e he'').1, fun t => ⟨((hmembers e he'').2 t).2, hrec e he'' t⟩⟩
  have hBstate : IsDescentState l R B := by
    refine ⟨hR, ⟨⟨Bexp 0, hheightB⟩, SpInvariant.intersectionGeometry l R _ hR ⟨Bexp 0, hheightB⟩⟩,
      ⟨C * (m + 1), C * (1 + H), hpolyB'⟩, ⟨Bexp 0, hrootB⟩,
      controlledWith_controlled hfacB, controlledWith_controlled hErr, hBcenter, hBstateLast⟩
  refine ⟨B, χ, r, hBstate, hstateBounds, ha', hpolyA', ?_⟩
  filter_upwards [hsome, hS1] with i ⟨x, hx⟩ hS
  have hFx : B.retained i = x.retained := by simp [B, recenteredData, F, hx]
  have hχx : χ i = x.form := by simp [χ, hx]
  have hrx : r i = x.lift := by simp [r, hx]
  have hGx : B.subgroup i = x.kernel := by simp [B, recenteredData, G, hx]
  have href : ref i = some x.recenter.val := by simp [ref, hx]
  let e' : ↥(B.retained i) := ⟨x.recenter, hFx.symm ▸ x.recenter.property⟩
  refine ⟨hFx.symm ▸ x.subset, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => rfl,
    x.reference, e', x.value, ?_, ?_, ?_, ?_⟩
  · rw [hFx, inv_mul_eq_div]
    exact (div_le_iff₀ hMass).mpr (by simpa only [Mass, mul_assoc, mul_left_comm, mul_comm] using x.mass)
  · rw [hrx]; exact x.lift_mem
  · rw [hrx, hχx]; exact x.lift_value
  · rw [hrx]
    exact fun j => rational_height_mono (x.lift_height j)
      (pow_le_pow_right₀ hS ((hpT 0).trans (hBexp 0)))
  · rw [hχx]; exact x.horizontal
  · rw [hχx]; exact x.integer_values
  · rw [hχx, hGx]; exact x.kernel_iff
  · rw [hGx]; exact x.dimension_drop
  · rw [hχx]; exact x.reference_value
  · rw [hχx]; exact x.discrepancy_value
  · simp [B, recenteredData, e', href]
  · intro e he
    exact ⟨by rw [hχx]; exact x.retained_value e (hFx ▸ he),
      by simp [B, recenteredData, href, e'], fun t => by simp [B, recenteredData, href, e', a]⟩

end

end LocalUniformity.SpKernelRestriction

universe v8_closure_d96777d22c2ac336_u0 v8_closure_d96777d22c2ac336_u1 v8_closure_d96777d22c2ac336_u2
theorem _root_.«LocalUniformity».«SpKernelRestriction».«kernelRestriction» : _root_.«LocalUniformity».«SpKernelRestrictionSpec».«kernelRestrictionStatement».{v8_closure_d96777d22c2ac336_u0, v8_closure_d96777d22c2ac336_u1, v8_closure_d96777d22c2ac336_u2} :=
  @_root_.«LocalUniformity».«SpKernelRestriction».«kernelRestriction_conditional».{v8_closure_d96777d22c2ac336_u0, v8_closure_d96777d22c2ac336_u1, v8_closure_d96777d22c2ac336_u2}
