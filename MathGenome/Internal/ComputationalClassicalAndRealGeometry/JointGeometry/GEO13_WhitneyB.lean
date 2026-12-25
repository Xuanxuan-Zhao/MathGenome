import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_WhitneyA
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RadialError
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_WhitneyB
import Mathlib.Topology.OpenPartialHomeomorph.Composition

namespace JointGeometry.GEO13

open Set Filter
open scoped Topology InnerProductSpace
open Specs.JointGeometry.GEO13_WhitneyB
open Specs.JointGeometry.GEO13_RadialError (flatProjection radialError)
open Specs.JointGeometry.GEO13_Strata (secantDirection)
open private dAnd dNot from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private definable_range from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Injection
open private dLinearPreimage dRestrictedMap dCoordinateBox nhds_coordinateBoxes
  full_iff_interior_real tendsto_apply_operator from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FaultCharts
open private isOpen_coordinateBox from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_TameDerivative
open private definable_manifold_subset_dimension_le from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_WhitneyA

noncomputable section

set_option maxHeartbeats 1000000

universe v w

local notation "Coords" => fun n : ℕ => Fin n → ℝ
local notation "Euc" => fun n : ℕ => EuclideanSpace ℝ (Fin n)

variable {E : Expansion.{0,v,w} ℝ} {n d k : ℕ}

private theorem dimension_biUnion_lt {ι : Type} (ho : IsOMinimal E)
    (s : Finset ι) (B : ι → Set (Coords n)) {j : ℕ}
    (hd : ∀ i ∈ s, Definable E (B i))
    (hl : ∀ i ∈ s, intrinsicDimension E (B i) < (j : WithBot ℕ)) :
    intrinsicDimension E (⋃ i ∈ s, B i) < (j : WithBot ℕ) := by
  let C := B '' (s : Set ι)
  have hC : C.Finite := s.finite_toSet.image B
  have heq : ⋃ i ∈ s, B i = ⋃₀ C := by ext x; simp [C]
  change Specs.JointGeometry.GEO13_Dimension.intrinsicDimension E (⋃ i ∈ s, B i) < _
  rw [heq, intrinsic_dimension_finite_union E ho C hC]
  · by_cases h : (intrinsicDimension E '' C).Nonempty
    · apply ((hC.image (intrinsicDimension E)).csSup_lt_iff h).mpr
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact hl i hi
    · rw [not_nonempty_iff_eq_empty.mp h, csSup_empty]
      exact WithBot.bot_lt_coe j
  · rintro _ ⟨i, hi, rfl⟩
    exact hd i hi

private theorem tangentSpace_mono {S A : Set (Coords n)} (h : S ⊆ A) (x : Coords n) :
    embeddedTangentSpace S x ≤ embeddedTangentSpace A x := by
  apply Submodule.span_mono
  rintro _ ⟨c, hc, hs, hd⟩
  exact ⟨c, hc, hs.mono fun _ ht => h ht, hd⟩

private theorem normalProjection_norm_le {P Q : Submodule ℝ (Euc n)} (h : P ≤ Q)
    (v : Euc n) : ‖Qᗮ.starProjection v‖ ≤ ‖Pᗮ.starProjection v‖ := by
  have heq := congrArg (fun f : Euc n →L[ℝ] Euc n => f v)
    (Submodule.starProjection_comp_starProjection_of_le (Submodule.orthogonal_le h))
  change Qᗮ.starProjection (Pᗮ.starProjection v) = Qᗮ.starProjection v at heq
  rw [← heq]
  exact Qᗮ.norm_starProjection_apply_le _

private theorem tendsto_zero_of_nonneg_le {α : Type*} {l : Filter α} {f g : α → ℝ}
    (h : Tendsto g l (𝓝 0)) (hf : ∀ a, 0 ≤ f a) (hfg : f ≤ᶠ[l] g) :
    Tendsto f l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall hf) hfg

/-- Subdivision into smooth pieces allows the radial bound to be applied to a
definable set in the chart. Tangent spaces of the pieces are contained in the
curve-velocity tangent space of the whole set. -/
private theorem radialError_on_definable_set (ho : IsOMinimal E)
    {S : Set (Coords n)} (hS : Definable E S)
    (e : (Fin d ⊕ Fin k → ℝ) ≃L[ℝ] Coords n)
    (he : ∀ q : Coords d, ∀ w : Coords k,
      ⟪toEuclidean n (e (Sum.elim q 0)), toEuclidean n (e (Sum.elim 0 w))⟫_ℝ = 0)
    {V : Set (Coords d)} (hV : Definable E V) (hVo : IsOpen V) (hVn : V.Nonempty)
    (hplane : ∀ q ∈ V, e (Sum.elim q 0) ∉ S) :
    ∃ q ∈ V, Tendsto (fun x => radialError S x (flatProjection 0 e x))
      (𝓝[S] (e (Sum.elim q 0))) (𝓝 0) := by
  classical
  obtain ⟨parts, hparts, _, _, hcompat⟩ :=
    compatible_smooth_partition E ho (p := 1) (by decide) {S}
      (fun A hA => by simpa only [Finset.mem_singleton.mp hA] using hS)
  obtain ⟨pieces, hpieces, hcover⟩ := hcompat S (Finset.mem_singleton_self S)
  let B (A : Set (Coords n)) :=
    {q ∈ V | ¬ Tendsto (fun x => radialError A x (flatProjection 0 e x))
      (𝓝[A] (e (Sum.elim q 0))) (𝓝 0)}
  have hsub (A : Set (Coords n)) (hA : A ∈ pieces) : A ⊆ S := by
    rw [hcover]
    intro x hx
    exact mem_iUnion₂.mpr ⟨A, hA, hx⟩
  have hB (A : Set (Coords n)) (hA : A ∈ pieces) :
      Definable E (B A) ∧ intrinsicDimension E (B A) < (d : WithBot ℕ) := by
    obtain ⟨j, hj⟩ := (hparts A (hpieces hA)).2
    simpa only [zero_add] using radialError_generic E ho A hj 0 e he V hV hVo
      (fun q hq h => hplane q hq (hsub A hA (by simpa only [zero_add] using h)))
  have hdim := dimension_biUnion_lt ho pieces B (fun A hA => (hB A hA).1)
    (fun A hA => (hB A hA).2)
  have hVdim : intrinsicDimension E V = (d : WithBot ℕ) :=
    (full_iff_interior_real ho hV).mpr (hVo.interior_eq.symm ▸ hVn)
  obtain ⟨q, hq, hqB⟩ : ∃ q ∈ V, q ∉ ⋃ A ∈ pieces, B A := by
    by_contra! h
    have hmono := intrinsic_dimension_mono E ho h
    change intrinsicDimension E V ≤ _ at hmono
    rw [hVdim] at hmono
    exact (not_lt_of_ge hmono) hdim
  refine ⟨q, hq, ?_⟩
  have hfilter : 𝓝[S] (e (Sum.elim q (0 : Coords k))) =
      ⨆ A ∈ (↑pieces : Set (Set (Coords n))), 𝓝[A] (e (Sum.elim q (0 : Coords k))) :=
    (congrArg (fun A => 𝓝[A] (e (Sum.elim q (0 : Coords k)))) hcover).trans
      (nhdsWithin_biUnion pieces.finite_toSet id _)
  rw [hfilter]
  simp only [tendsto_iSup, Finset.mem_coe]
  intro A hA
  have hlim : Tendsto (fun x => radialError A x (flatProjection 0 e x))
      (𝓝[A] (e (Sum.elim q 0))) (𝓝 0) :=
    not_not.mp fun h => hqB (mem_iUnion₂.mpr ⟨A, hA, hq, h⟩)
  exact tendsto_zero_of_nonneg_le hlim (fun _ => norm_nonneg _)
    (Eventually.of_forall fun x => normalProjection_norm_le (tangentSpace_mono (hsub A hA) x) _)

private theorem flat_tangent_mem (e : (Fin d ⊕ Fin k → ℝ) ≃L[ℝ] Coords n)
    {V : Set (Coords d)} (hV : IsOpen V) {q : Coords d} (hq : q ∈ V) (w : Coords d) :
    toEuclidean n (e (Sum.elim w 0)) ∈
      embeddedTangentSpace ((fun y : Coords d => e (Sum.elim y 0)) '' V)
        (e (Sum.elim q 0)) := by
  let c (t : ℝ) := q + t • w
  have hc : Continuous c := by fun_prop
  apply Submodule.subset_span
  refine ⟨fun t => e (Sum.elim (c t) 0), by simp [c], ?_, ?_⟩
  · have ht : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ V :=
      hc.continuousAt.eventually_mem (hV.mem_nhds (by simpa [c] using hq))
    exact ht.mono fun t ht => ⟨c t, ht, rfl⟩
  · have hh : HasDerivAt (fun t : ℝ => Sum.elim (c t) (0 : Coords k)) (Sum.elim w 0) 0 := by
      apply hasDerivAt_pi.mpr
      intro i
      cases i with
      | inl i =>
        simpa [c] using (((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (q i))
      | inr i => exact hasDerivAt_const 0 (0 : ℝ)
    rw [ContinuousLinearEquiv.symm_apply_apply]
    change HasDerivAt (e.toContinuousLinearMap ∘ fun t => Sum.elim (c t) 0)
      (e.toContinuousLinearMap (Sum.elim w 0)) 0
    exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hh

private theorem secant_normal_bound {S : Set (Coords n)}
    (e : (Fin d ⊕ Fin k → ℝ) ≃L[ℝ] Coords n)
    (he : ∀ q : Coords d, ∀ w : Coords k,
      ⟪toEuclidean n (e (Sum.elim q 0)), toEuclidean n (e (Sum.elim 0 w))⟫_ℝ = 0)
    {x : Coords n} {q : Coords d} (hx : x ≠ e (Sum.elim q 0))
    (L : Submodule ℝ (Euc n))
    (hL : ∀ w : Coords d, toEuclidean n (e (Sum.elim w 0)) ∈ L) :
    ‖(embeddedTangentSpace S x)ᗮ.starProjection (secantDirection x (e (Sum.elim q 0)))‖ ≤
      radialError S x (flatProjection 0 e x) + ‖L.starProjection - tangentProjection S x‖ := by
  let J := toEuclidean n
  let z := e (Sum.elim q (0 : Coords k))
  let π := flatProjection 0 e x
  let a := J (π - z)
  let b := J (x - π)
  let v := J (x-z)
  let P := (embeddedTangentSpace S x)ᗮ.starProjection
  have hπ : π = e (Sum.elim (e.symm x ∘ Sum.inl) 0) := by simp [π, flatProjection]
  have ha : a = J (e (Sum.elim (e.symm x ∘ Sum.inl - q) 0)) := by
    dsimp [a, z]
    rw [hπ, ← map_sub]
    congr 2
    ext i
    cases i <;> simp
  have hb : b = J (e (Sum.elim 0 (e.symm x ∘ Sum.inr))) := by
    dsimp [b]
    rw [hπ, ← e.apply_symm_apply x, e.symm_apply_apply, ← map_sub]
    congr 2
    ext i
    cases i <;> simp
  have hv : v = a + b := by
    change J (x-z) = J (π-z) + J (x-π)
    rw [← map_add]
    congr 1
    abel
  have horth : ⟪a, b⟫_ℝ = 0 := by rw [ha, hb]; apply he
  have hs := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  rw [← hv] at hs
  have ha' : ‖a‖ ≤ ‖v‖ := by nlinarith [sq_nonneg ‖b‖, norm_nonneg a, norm_nonneg v]
  have hb' : ‖b‖ ≤ ‖v‖ := by nlinarith [sq_nonneg ‖a‖, norm_nonneg b, norm_nonneg v]
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr (fun h => hx (sub_eq_zero.mp (J.map_eq_zero_iff.mp h)))
  have hra : ‖v‖⁻¹ * ‖a‖ ≤ 1 := (inv_mul_le_one₀ hvp).mpr ha'
  have hrb : ‖v‖⁻¹ * ‖b‖ ≤ 1 := (inv_mul_le_one₀ hvp).mpr hb'
  have hPa : P a = (L.starProjection - tangentProjection S x) a := by
    change (embeddedTangentSpace S x)ᗮ.starProjection a = _
    rw [Submodule.starProjection_orthogonal_val, sub_apply,
      L.starProjection_eq_self_iff.mpr (ha.symm ▸ hL _)]
    rfl
  have hPb : b = ‖b‖ • secantDirection x π := by
    change b = ‖b‖ • (‖b‖⁻¹ • b)
    by_cases h : b = 0
    · simp [h]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]
  have hAn : ‖‖v‖⁻¹ • P a‖ ≤ ‖L.starProjection - tangentProjection S x‖ := by
    rw [hPa, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hvp.le)]
    calc
      _ ≤ ‖v‖⁻¹ * (‖L.starProjection - tangentProjection S x‖ * ‖a‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (inv_nonneg.mpr hvp.le)
      _ = ‖L.starProjection - tangentProjection S x‖ * (‖v‖⁻¹ * ‖a‖) := by ring
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hra
  have hBn : ‖‖v‖⁻¹ • P b‖ ≤ radialError S x π := by
    calc
      _ = (‖v‖⁻¹ * ‖b‖) * radialError S x π := by
        conv_lhs => rw [show P b = ‖b‖ • P (secantDirection x π) by rw [← map_smul, ← hPb]]
        rw [smul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rfl
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hrb
  change ‖P (‖v‖⁻¹ • v)‖ ≤ _
  rw [map_smul, show P v = P a + P b by rw [hv, map_add], smul_add]
  exact (norm_add_le _ _).trans (by rw [add_comm]; exact add_le_add hBn hAn)

private theorem no_whitneyBFault_flat {S : Set (Coords n)}
    (e : (Fin d ⊕ Fin k → ℝ) ≃L[ℝ] Coords n)
    (he : ∀ q : Coords d, ∀ w : Coords k,
      ⟪toEuclidean n (e (Sum.elim q 0)), toEuclidean n (e (Sum.elim 0 w))⟫_ℝ = 0)
    {V : Set (Coords d)} (hV : IsOpen V) {q : Coords d} (hq : q ∈ V) :
    let T := (fun y : Coords d => e (Sum.elim y 0)) '' V
    let y := e (Sum.elim q (0 : Coords k))
    Disjoint S T → ¬ WhitneyAFault S T y →
    Tendsto (fun x => radialError S x (flatProjection 0 e x)) (𝓝[S] y) (𝓝 0) →
    ¬ WhitneyBFault S T y := by
  intro T y hST hA hr ⟨hy, x, z, L, u, hx, _, hp, hbad⟩
  have hproj : Tendsto (fun j => tangentProjection S (x j).val) atTop (𝓝 L.starProjection) :=
    continuous_fst.continuousAt.tendsto.comp hp
  have hsec : Tendsto (fun j => secantDirection (x j).val (z j).val) atTop (𝓝 u) :=
    continuous_snd.continuousAt.tendsto.comp hp
  have hL : embeddedTangentSpace T y ≤ L := by
    by_contra h
    exact hA ⟨hy, x, L, hx, hproj, h⟩
  have hnorm : Tendsto (fun j => ‖L.starProjection - tangentProjection S (x j).val‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := L.starProjection)).sub hproj).norm
  have hyx : Tendsto (fun j => (x j).val) atTop (𝓝[S] y) :=
    tendsto_inf.mpr ⟨hx, tendsto_principal.mpr (Eventually.of_forall fun j => (x j).property)⟩
  let s (j : ℕ) := secantDirection (x j).val (z j).val
  have hn : Tendsto (fun j => ‖(embeddedTangentSpace S (x j).val)ᗮ.starProjection (s j)‖)
      atTop (𝓝 0) := by
    apply tendsto_zero_of_nonneg_le
      (by simpa only [add_zero] using (hr.comp hyx).add hnorm) (fun _ => norm_nonneg _)
    apply Eventually.of_forall
    intro j
    obtain ⟨w, hw, hz⟩ := (z j).property
    have hxz : (x j).val ≠ (z j).val :=
      fun h => Set.disjoint_left.mp hST (x j).property (h.symm ▸ (z j).property)
    dsimp [s]
    rw [← hz]
    exact secant_normal_bound e he (fun h => hxz (h.trans hz)) L
      (fun w => hL (flat_tangent_mem e hV hq w))
  have hu : Tendsto (fun j => ‖(embeddedTangentSpace S (x j).val)ᗮ.starProjection (s j)‖)
      atTop (𝓝 ‖u - L.starProjection u‖) := by
    simp only [Submodule.starProjection_orthogonal_val]
    exact (hsec.sub (tendsto_apply_operator hproj hsec)).norm
  apply hbad
  apply L.starProjection_eq_self_iff.mp
  exact (sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hu hn))).symm

private theorem nonempty_definable_open_box {O : Set (Coords n)} {x : Coords n}
    (hO : IsOpen O) (hx : x ∈ O) :
    ∃ Q : Set (Coords n), x ∈ Q ∧ Q ⊆ O ∧ IsOpen Q ∧ Definable E Q := by
  obtain ⟨s, hs, hsO⟩ := (nhds_coordinateBoxes x).mem_iff.mp (hO.mem_nhds hx)
  exact ⟨openBox (s ∘ Sum.inl) (s ∘ Sum.inr), hs, hsO,
    isOpen_coordinateBox, dCoordinateBox _ _⟩

private def coordinateSplitting (hd : d ≤ n) : (Fin d ⊕ Fin (n - d) → ℝ) ≃L[ℝ] Coords n :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n => ℝ)
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd)))

private theorem coordinateSplitting_orthogonal (hd : d ≤ n) (q : Coords d)
    (w : Coords (n - d)) :
    ⟪toEuclidean n (coordinateSplitting hd (Sum.elim q 0)),
      toEuclidean n (coordinateSplitting hd (Sum.elim 0 w))⟫_ℝ = 0 := by
  classical
  let σ : Fin d ⊕ Fin (n - d) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))
  rw [PiLp.inner_apply, ← Equiv.sum_comp σ]
  apply Finset.sum_eq_zero
  intro i _
  have hcoord (v : Fin d ⊕ Fin (n-d) → ℝ) :
      toEuclidean n (coordinateSplitting hd v) (σ i) = v i :=
    by
      change Equiv.piCongrLeft (fun _ : Fin n => ℝ) σ v (σ i) = v i
      exact Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) σ v i
  rw [hcoord, hcoord]
  cases i <;> simp

private theorem image_restricted_definable
    {h : OpenPartialHomeomorph (Coords n) (Coords n)}
    {A : Set (Coords n)} (hA : Definable E A) (hsub : A ⊆ h.source)
    (hh : DefinableMap E (fun x : h.source => h x.val)) :
    Definable E (h '' A) := by
  have hmap := definable_range (dRestrictedMap hh hA hsub)
  convert hmap using 1
  ext z
  exact ⟨fun ⟨x, hx, hzx⟩ => ⟨⟨x, hx⟩, hzx⟩, fun ⟨x, hzx⟩ => ⟨x, x.property, hzx⟩⟩

private theorem some_good_point_on_chart
    (ho : IsOMinimal E) {S T : Set (Coords n)} {p : ℕ}
    (hS : Definable E S) (hp : 0 < p) (hd : d ≤ n)
    (hST : Disjoint S T) (hcl : T ⊆ closure S)
    {y : Coords n} {e : Coords n ≃L[ℝ] (Coords d × Coords (n - d))}
    {U V : Set (Coords d)} {f : Coords d → Coords (n - d)} {W : Set (Coords n)}
    (hchart : IsLocalSmoothGraph p T y e U f W)
    (hV : IsOpen V) (hyV : (e y).1 ∈ V) (hVU : V ⊆ U)
    (hVF : ∀ q ∈ V, e.symm (q, f q) ∈ W ∩ {z | WhitneyBFault S T z ∧ ¬ WhitneyAFault S T z})
    (hf : DefinableMap E (fun q : V => f q.val)) : False := by
  let g (q : Coords d) := e.symm (q, f q)
  let y₀ := g (e y).1
  obtain ⟨Q, hyQ, hQW, hQo, hQd⟩ :=
    nonempty_definable_open_box (E := E) hchart.2.2.1 (hVF _ hyV).1
  have hg : ContinuousOn g V := e.symm.continuous.comp_continuousOn
    (continuousOn_id.prodMk (hchart.2.1.continuousOn.mono hVU))
  have hnear : V ∩ g ⁻¹' Q ∈ 𝓝 (e y).1 :=
    inter_mem (hV.mem_nhds hyV)
      ((hg _ hyV).continuousAt (hV.mem_nhds hyV) (hQo.mem_nhds hyQ))
  obtain ⟨O, hOsub, hOo, hyO⟩ := mem_nhds_iff.mp hnear
  obtain ⟨V₀, hyV₀, hV₀O, hV₀o, hV₀d⟩ := nonempty_definable_open_box (E := E) hOo hyO
  have hV₀V : V₀ ⊆ V := fun q hq => (hOsub (hV₀O hq)).1
  have hV₀Q : ∀ q ∈ V₀, g q ∈ Q := fun q hq => (hOsub (hV₀O hq)).2
  have hpchart : IsLocalSmoothGraph p T y₀ e U f Q :=
    ⟨hchart.1, hchart.2.1, hQo, hyQ, fun z hz => hchart.2.2.2.2 z (hQW hz)⟩
  obtain ⟨h, hsource, _, hhd, hhid, hhdef, hhflat⟩ :=
    localGraph_flattening E hpchart hV₀o (hV₀V.trans hVU) hV₀Q (dRestrictedMap hf hV₀d hV₀V)
  let h₀ := h.restrOpen Q hQo
  let s := coordinateSplitting hd
  let J := ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin d) (Fin (n-d)) (fun _ => ℝ)
  let l := e.trans (J.symm.trans s)
  let H := h₀.trans l.toHomeomorph.toOpenPartialHomeomorph
  have hHs : H.source = h.source ∩ Q := by
    simp [H, h₀]
  have hHmap (z : Coords n) : H z = l (h z) := rfl
  have hLplane (q : Coords d) : l (e.symm (q, 0)) = s (Sum.elim q 0) := by
    change s (J.symm (e (e.symm (q, 0)))) = _
    rw [e.apply_symm_apply]
    rfl
  have hHd : ContDiffOn ℝ 1 H H.source := by
    change ContDiffOn ℝ 1 (l ∘ h) H.source
    exact l.contDiff.comp_contDiffOn ((hhd.of_le (by exact_mod_cast hp)).mono (by rw [hHs]; exact inter_subset_left))
  have hHid : ContDiffOn ℝ 1 H.symm H.target := by
    change ContDiffOn ℝ 1 (h.symm ∘ l.symm) H.target
    apply (hhid.of_le (by exact_mod_cast hp)).comp l.symm.contDiff.contDiffOn
    intro z hz
    exact hz.2.1
  let S' := H '' (S ∩ H.source)
  let T' := H '' (T ∩ H.source)
  have hsrcdef : Definable E h.source := by
    rw [hsource]
    exact dLinearPreimage
      ((LinearMap.fst ℝ (Coords d) (Coords (n - d))).comp e.toLinearMap) hV₀d
  have hSa : Definable E (S ∩ H.source) := by
    rw [hHs]
    exact dAnd hS (dAnd hsrcdef hQd)
  have hS' : Definable E S' := by
    have hsub : S ∩ H.source ⊆ h.source := fun _ hz => (hHs ▸ hz.2).1
    have hdef := image_restricted_definable hSa hsub hhdef
    have heq : S' = l '' (h '' (S ∩ H.source)) :=
      (image_congr (fun z _ => hHmap z)).trans (image_image _ _ _).symm
    rw [heq]
    rw [show (l : Coords n → Coords n) = l.toLinearEquiv.toEquiv from rfl,
      Equiv.image_eq_preimage_symm]
    exact dLinearPreimage l.symm.toLinearMap hdef
  have hT' : T' = (fun q : Coords d => s (Sum.elim q 0)) '' V₀ := by
    change (fun z => l (h z)) '' (T ∩ H.source) = _
    rw [hHs, ← (image_image l h _), inter_comm h.source Q, ← inter_assoc, hhflat, image_image]
    exact image_congr (fun q _ => hLplane q)
  have hST' : Disjoint S' T' := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact Set.disjoint_left.mp hST ha.1 ((H.injOn hb.2 ha.2 hab) ▸ hb.1)
  obtain ⟨q, hq, hr⟩ := radialError_on_definable_set ho hS' s
    (coordinateSplitting_orthogonal hd) hV₀d hV₀o ⟨_, hyV₀⟩
    (fun q hq hs => Set.disjoint_left.mp hST' hs (hT'.symm ▸ mem_image_of_mem _ hq))
  have hm : s (Sum.elim q (0 : Coords (n - d))) ∈ T' :=
    hT'.symm ▸ mem_image_of_mem _ hq
  obtain ⟨z, ⟨hzT, hzsrc⟩, hzq⟩ := hm
  have hzQ : z ∈ Q := (hHs ▸ hzsrc).2
  have hzV : (e z).1 ∈ V₀ := by
    have hh : z ∈ h.source := (hHs ▸ hzsrc).1
    rwa [hsource] at hh
  have hzgraph := ((hpchart.2.2.2.2 z hzQ).mp hzT).2
  have hzg : g (e z).1 = z := by
    dsimp only [g]
    rw [← hzgraph, Prod.mk.eta, e.symm_apply_apply]
  have hboth := (hVF _ (hV₀V hzV)).2
  change WhitneyBFault S T (g (e z).1) ∧ ¬ WhitneyAFault S T (g (e z).1) at hboth
  rw [hzg] at hboth
  have hTransport := whitneyFaults_invariant H hzT hzsrc hST hcl hHd hHid
  have hnoA : ¬ WhitneyAFault S' T' (H z) :=
    fun hA => hboth.2 (hTransport.1.mpr hA)
  have hyesB : WhitneyBFault S' T' (H z) := hTransport.2.mp hboth.1
  rw [hzq, hT'] at hnoA hyesB
  rw [hT'] at hST'
  exact no_whitneyBFault_flat s (coordinateSplitting_orthogonal hd) hV₀o hq hST' hnoA hr hyesB

/-- The Whitney (b) faults of an incident pair have dimension strictly smaller
than that of the nonempty lower manifold. -/
theorem whitneyBFault_dimension : whitneyBFaultDimensionStatement.{v,w} := by
  intro n dS dT p E S T ho hS hT hST hcl hTn
  let A := {y | WhitneyAFault S T y}
  let B := {y | WhitneyBFault S T y}
  let F := B \ A
  have ⟨hAd, hBd⟩ := whitneyFaults_definable E hS hT hST hcl
  have hFd : Definable E F := dAnd hBd (dNot hAd)
  have hFT : F ⊆ T := fun _ hy => hy.1.1
  have hFlt : intrinsicDimension E F < (dT : WithBot ℕ) := by
    refine lt_of_le_of_ne (definable_manifold_subset_dimension_le ho hT hFd hFT) ?_
    intro hdim
    obtain ⟨y,e,U,f,W,V,_,hchart,hV,hyV,hVU,hVF,hf⟩ :=
      fullDimension_flatPatch E F T ho hT hFd hFT hdim
    exact some_good_point_on_chart ho hS.1 hT.2.1 hT.2.2.1 hST hcl hchart hV hyV hVU hVF hf
  have hAlt := whitneyAFault_dimension E ho hS hT hST hcl hTn
  let C (b : Bool) := if b then A else F
  have hC : intrinsicDimension E (⋃ i ∈ (Finset.univ : Finset Bool), C i) < (dT : WithBot ℕ) :=
    dimension_biUnion_lt ho Finset.univ C
      (by intro i _; cases i; exact hFd; exact hAd)
      (by intro i _; cases i; exact hFlt; exact hAlt)
  apply lt_of_le_of_lt (intrinsic_dimension_mono E ho ?_) hC
  intro y hy
  by_cases ha : y ∈ A
  · exact mem_iUnion₂.mpr ⟨true, Finset.mem_univ _, by simpa [C]⟩
  · exact mem_iUnion₂.mpr ⟨false, Finset.mem_univ _, by simpa [C] using (show y ∈ F from ⟨hy, ha⟩)⟩

end

end JointGeometry.GEO13
