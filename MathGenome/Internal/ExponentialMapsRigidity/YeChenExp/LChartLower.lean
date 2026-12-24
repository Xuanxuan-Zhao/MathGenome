import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LChartLower
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M141
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LLiftData
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import Mathlib.Analysis.Complex.AbsMax

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M141
noncomputable section

open Filter Function Set Topology
open scoped ENNReal
open Specs.YeChenExp.LChartLower

namespace YeChenExp

open private rectangle_compact rectangle_convex from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
open private height_cells_finite baseHeight_strictMono from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
open private annulusBaseHeight_full from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices
open private annulusTime_lt sliceInterpolation from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

universe u
variable {ι : Type u} {l : Ultrafilter ι} {param : ℂ} {μ : ℂ → ℂ}
  {r : ι → ℝ} {I : Set ℝ} {chart : ι → ℂ → ℂ} {p q d : ι → ℕ}
  {a b α γ X σ : ℝ} {U V : Set ℂ} {c : ι → ℂ} {φ ψ : ι → ℂ → ℂ}

private theorem exp_iterate_ne_zero (hp : param ≠ 0) {j : ℕ} (hj : 0 < j) (z : ℂ) :
    ((Specs.YeChenExp.Exp.f param)^[j]) z ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [Function.iterate_succ_apply']
  exact mul_ne_zero hp (Complex.exp_ne_zero _)

private theorem fullReturn_representation
    (h : ReturnData l (Specs.YeChenExp.Exp.f param) I chart p q a b)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ returnStrip I) :
    ∃ L : Set ℂ, IsCompact L ∧ L ⊆ returnStrip I ∧
      ∀ᶠ i in l.toFilter, ∀ Z ∈ K, ∃ W ∈ L,
        chart i W = ((Specs.YeChenExp.Exp.f param)^[returnTime (p i) (q i)]) (chart i Z) := by
  obtain ⟨_, _, ho, _, hord, _, _, _, hchart, hp, hq, _⟩ := h
  have ht := returnMultiple_converges l (Specs.YeChenExp.Exp.f param) I chart p q a b ho hord hchart hp hq 1
  simp only [Nat.cast_one, one_mul] at ht
  obtain ⟨x, x', y, y', hR, _, _, hdom, _⟩ := ht hK hKS
  refine ⟨_, rectangle_compact x x' y y', hR, ?_⟩
  filter_upwards [hdom] with i hi Z hZ
  obtain ⟨hw, he⟩ := returnMap_spec (hi hZ)
  exact ⟨_, interior_subset hw, he⟩

/-- Each point of the section is represented by an initial slice time and a
coordinate in a fixed compact rectangle. -/
theorem lift_section_representation
    (h : LiftAnnulusData l param μ r I chart p q a b α γ X σ U V c φ ψ) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ returnStrip I ∧
      ∀ᶠ i in l.toFilter,
        ∀ z ∈ annulusCrossSection (annulusPhi (Specs.YeChenExp.Exp.f param) (chart i) U V (p i) (q i) a b) X,
          ∃ t < returnTime (p i) (q i), ∃ Z ∈ K, z = ((Specs.YeChenExp.Exp.f param)^[t]) (chart i Z) := by
  obtain ⟨_, _, _, hr, hInterval, _, hX, _, _, _, hP, hQ, _⟩ := h
  obtain ⟨_, _, ho, _, _, ha, hb, hpq, _⟩ := hr
  have hXI : X ∈ I := hInterval.2 hX
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp ho X hXI
  let K := returnRectangle (X - η / 2) (X + η / 2) (-(max a b + η)) (max a b + η)
  have hKS : K ⊆ returnStrip I := by
    intro z hz
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change z.re ∈ Icc (X - η / 2) (X + η / 2) ∧ _ at hz
    constructor <;> linarith [hz.1.1, hz.1.2]
  refine ⟨K, rectangle_compact _ _ _ _, hKS, ?_⟩
  have hPa := (Metric.tendstoUniformlyOn_iff.mp hP) (η / 2) (by positivity)
  have hQa := (Metric.tendstoUniformlyOn_iff.mp hQ) (η / 2) (by positivity)
  filter_upwards [hpq, hPa, hQa] with i hi hPi hQi z hz
  obtain ⟨y, rfl⟩ := hz
  obtain ⟨hH, hCells⟩ := height_cells_finite hi.1 hi.2 ha hb
  obtain ⟨j, v, hj, hv, hy⟩ := hCells y
  let E := annulusSliceHeight (p i) (q i) a b j
  let B := annulusBaseHeight (p i) (q i) a b j
  have hE : 0 < E := by
    dsimp [E, annulusSliceHeight, Specs.YeChenExp.CAnnulusDef.annulusSliceHeight]
    split_ifs <;> assumption
  have hEm : E ≤ max a b := by
    dsimp [E, annulusSliceHeight, Specs.YeChenExp.CAnnulusDef.annulusSliceHeight]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  let t := annulusTime (p i) (q i) j
  let Z := annulusSliceCoordinate (Specs.YeChenExp.Exp.f param) (chart i) U V (p i) (q i) a b j X v
  refine ⟨t, annulusTime_lt (by unfold returnTime Specs.YeChenExp.CReturnDef.returnTime; omega) _,
    Z, ?_, ?_⟩
  · have hTransition :
        ‖annulusTransition (Specs.YeChenExp.Exp.f param) (chart i) U V (p i) (q i) j (X : ℂ) -
          ((X : ℂ) + (E : ℂ) * Complex.I)‖ < η / 2 := by
      have hXi : (X : ℂ) ∈ Complex.ofReal '' Icc α γ := ⟨X, hX, rfl⟩
      dsimp [E, annulusTransition, Specs.YeChenExp.CAnnulusDef.annulusTransition,
        annulusSliceHeight, Specs.YeChenExp.CAnnulusDef.annulusSliceHeight]
      split_ifs
      · rw [← dist_eq_norm, dist_comm]; exact hPi _ hXi
      · rw [← dist_eq_norm, dist_comm]; exact hQi _ hXi
    let W := annulusTransition (Specs.YeChenExp.Exp.f param) (chart i) U V (p i) (q i) j (X : ℂ)
    have hRe := (Complex.abs_re_le_norm (W - ((X : ℂ) + (E : ℂ) * Complex.I))).trans_lt hTransition
    have hIm := (Complex.abs_im_le_norm (W - ((X : ℂ) + (E : ℂ) * Complex.I))).trans_lt hTransition
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, sub_zero, zero_add] at hRe hIm
    have h₀ : (X : ℂ) ∈ K := by
      change (X : ℂ).re ∈ Icc _ _ ∧ (X : ℂ).im ∈ Icc _ _
      simp only [Complex.ofReal_re, Complex.ofReal_im, mem_Icc]
      have hm := ha.le.trans (le_max_left a b)
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have hW : W ∈ K := by
      change W.re ∈ Icc _ _ ∧ W.im ∈ Icc _ _
      rw [abs_lt] at hRe hIm
      exact ⟨⟨by linarith [hRe.1], by linarith [hRe.2]⟩,
        by linarith [hIm.1, ha.le.trans (le_max_left a b)], by linarith [hIm.2]⟩
    have hv₀ : 0 ≤ v / E := div_nonneg hv.1 hE.le
    have hv₁ : v / E ≤ 1 := (div_le_iff₀ hE).mpr (by simpa using hv.2.le)
    have hc := (rectangle_convex (X - η / 2) (X + η / 2)
      (-(max a b + η)) (max a b + η)) h₀ hW (sub_nonneg.mpr hv₁) hv₀
        (by ring : (1 - v / E) + v / E = 1)
    convert hc using 1
    dsimp only [Z]
    rw [sliceInterpolation]
    change (X : ℂ) + (v / E) • (W - (X : ℂ)) =
      (1 - v / E) • (X : ℂ) + (v / E) • W
    rw [smul_sub, sub_smul, one_smul]
    abel
  · rw [← hy]
    have hstep := annulusBaseHeight_succ (p i) (q i) a b (j : ℤ)
    have hmem : B + v ∈ Ico B (annulusBaseHeight (p i) (q i) a b ((j : ℤ) + 1)) :=
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hrange : B + v ∈ Ico 0 (returnHeight (p i) (q i) a b) := by
      have hm := baseHeight_strictMono (p := p i) (q := q i) ha hb
      have hle₀ := hm.monotone (show (0 : ℤ) ≤ j by positivity)
      rw [annulusBaseHeight_zero] at hle₀
      have hle₁ := hm.monotone
        (show (j : ℤ) + 1 ≤ (returnSliceCount (p i) (q i) : ℤ) by omega)
      rw [annulusBaseHeight_full hi.1 hi.2] at hle₁
      exact ⟨hle₀.trans hmem.1, hmem.2.trans_le hle₁⟩
    rw [annulusPhi_on_slice ha hb hH hj hrange hmem, add_sub_cancel_left]
    rfl

private theorem innerDisk_lower {H : ℝ} {Φ : ℝ → AddCircle H → ℂ}
    {X : ℝ} {g : ℂ → ℂ} {m : ℝ}
    (hclosed : IsClosed (annulusCrossSection Φ X)) (hg : Differentiable ℂ g)
    (hnz : ∀ z ∈ closure (annulusInnerDisk Φ X), g z ≠ 0)
    (hm : 0 < m) (hbound : ∀ z ∈ annulusCrossSection Φ X, m ≤ ‖g z‖) :
    ∀ z ∈ annulusInnerDisk Φ X, m ≤ ‖g z‖ := by
  intro z hz
  let A := (annulusCrossSection Φ X)ᶜ
  let B := connectedComponentIn A z
  have hzA : z ∈ A := hz.1
  have hB : B ⊆ annulusInnerDisk Φ X := by
    intro w hw
    exact ⟨connectedComponentIn_subset A z hw,
      (connectedComponentIn_eq hw).symm ▸ hz.2⟩
  have hfront : frontier B ⊆ annulusCrossSection Φ X := by
    intro w hw
    by_contra hwa
    have hwa' : w ∈ A := hwa
    let z' : A := ⟨z, hzA⟩
    have heq : B = Subtype.val '' connectedComponent z' := connectedComponentIn_eq_image hzA
    have hwcl : w ∈ closure B := frontier_subset_closure hw
    have hin : (⟨w, hwa'⟩ : A) ∈ connectedComponent z' := by
      apply (isClosed_connectedComponent (x := z')).closure_subset
      apply closure_subtype.mpr
      rwa [← heq]
    have hwB : w ∈ B := by rw [heq]; exact ⟨⟨w, hwa'⟩, hin, rfl⟩
    exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr
      (hclosed.isOpen_compl.connectedComponentIn)) hw hwB
  have hinv : DifferentiableOn ℂ (fun w => (g w)⁻¹) (closure B) := fun w hw =>
    ((hg w).inv (hnz w (closure_mono hB hw))).differentiableWithinAt
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hz.2 hinv.diffContOnCl
    (C := m⁻¹) (fun w hw => by
      rw [norm_inv]
      exact (inv_le_inv₀ (hm.trans_le (hbound w (hfront hw))) hm).mpr (hbound w (hfront hw))) (subset_closure (mem_connectedComponentIn hzA))
  rw [norm_inv] at hmax
  exact (inv_le_inv₀ (norm_pos_iff.mpr (hnz _ (subset_closure hz))) hm).mp hmax

private theorem lower_on_innerDisk
    (h : LiftAnnulusData l param μ r I chart p q a b α γ X σ U V c φ ψ)
    (hTd : ∀ᶠ i in l.toFilter, returnTime (p i) (q i) ≤ d i)
    (hcompact : ∀ K : Set ℂ, IsCompact K → K ⊆ returnStrip I →
      ∃ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ Z ∈ K, ∀ j ≤ d i,
        ε * r i ≤ ‖((Specs.YeChenExp.Exp.f param)^[j]) (chart i Z)‖) :
    ∃ ε > (0 : ℝ), ∀ᶠ i in l.toFilter,
      ∀ z ∈ liftDisk (Specs.YeChenExp.Exp.f param) (chart i) U V (p i) (q i) a b X,
        ∀ j ≤ d i, ε * r i ≤ ‖((Specs.YeChenExp.Exp.f param)^[j]) z‖ := by
  obtain ⟨K, hK, hKS, hsec⟩ := lift_section_representation h
  obtain ⟨hs, hr, _, hret, _, _, hX, _, _, _, _, _, hann⟩ := h
  obtain ⟨L, hL, hLS, hM⟩ := fullReturn_representation hret hK hKS
  obtain ⟨ε, hε, hlow⟩ := hcompact (K ∪ L) (hK.union hL) (union_subset hKS hLS)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hr, hsec, hTd, hM, hlow, hann, hret.2.2.2.2.2.2.2.1] with i
    hri hsi hTi hMi hli ⟨_, _, _, hemb, _, hzero, _⟩ hpos z hz j hj
  let f := Specs.YeChenExp.Exp.f param
  let T := returnTime (p i) (q i)
  let Φ := annulusPhi f (chart i) U V (p i) (q i) a b
  have hH := (height_cells_finite hpos.1 hpos.2 hret.2.2.2.2.2.1 hret.2.2.2.2.2.2.1).1
  let _ : Fact (0 < returnHeight (p i) (q i) a b) := ⟨hH⟩
  have hclosed : IsClosed (annulusCrossSection Φ X) := by
    have hcont : Continuous (Φ X) :=
      hemb.continuous.comp (continuous_const.prodMk continuous_id :
        Continuous (fun y : AddCircle (returnHeight (p i) (q i) a b) =>
          ((⟨X, hX⟩ : Icc α γ), y)))
    exact (isCompact_range hcont).isClosed
  apply innerDisk_lower hclosed (hret.1.iterate j) _ (mul_pos hε hri) _ z hz
  · intro w hw
    by_cases hj0 : j = 0
    · subst j
      exact fun he => hzero (he ▸ hw)
    · exact exp_iterate_ne_zero hs.1 (Nat.pos_of_ne_zero hj0) _
  · intro w hw
    obtain ⟨t, ht, Z, hZ, rfl⟩ := hsi w hw
    rw [← Function.iterate_add_apply]
    by_cases hle : j + t ≤ d i
    · exact hli Z (Or.inl hZ) _ hle
    · obtain ⟨W, hW, he⟩ := hMi Z hZ
      have ht' : T ≤ j + t := by omega
      rw [← Nat.sub_add_cancel ht', Function.iterate_add_apply, ← he]
      exact hli W (Or.inr hW) _ (by omega)

private theorem initialBounds_of_compact
    (hscale : Specs.YeChenExp.M141.singular_orbit_scale_type) {Γ : Set ℂ}
    (h : LiftAnnulusData l param μ r I chart p q a b α γ X σ U V c φ ψ)
    (hΓ : Specs.YeChenExp.CPuzzleDef.PuzzleBoundary param Γ) (hrec : Specs.YeChenExp.Exp.Recurs param)
    (hTd : ∀ᶠ i in l.toFilter, returnTime (p i) (q i) ≤ d i)
    (hcompact : ∀ K : Set ℂ, IsCompact K → K ⊆ returnStrip I →
      ∃ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ Z ∈ K, ∀ j ≤ d i,
        ε * r i ≤ ‖((Specs.YeChenExp.Exp.f param)^[j]) (chart i Z)‖)
    (hupper : ∀ K : Set ℂ, IsCompact K → K ⊆ returnStrip I →
      ∃ M > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ Z ∈ K, ‖chart i Z‖ ≤ M * r i) :
    InitialIterateBounds l param Γ r (returnStrip I) chart p q d U V a b X := by
  refine ⟨hcompact, ?_, lower_on_innerDisk h hTd hcompact⟩
  obtain ⟨hs, _, _, hret, hInt, _, hX, _⟩ := h
  let Z : ℂ := X
  have hZS : Z ∈ returnStrip I := hInt.2 hX
  have hKS : {Z} ⊆ returnStrip I := singleton_subset_iff.mpr hZS
  obtain ⟨L, hL, hLS, hM⟩ := fullReturn_representation hret isCompact_singleton hKS
  obtain ⟨M, hMpos, hbnd⟩ := hupper ({Z} ∪ L) (isCompact_singleton.union hL) (union_subset hKS hLS)
  obtain ⟨δ, C, β, hδ, hC, _, hN, _⟩ := hscale param μ Γ ⟨hs, hrec⟩ hΓ
  refine ⟨C, hC, M / δ, div_pos hMpos hδ, ?_⟩
  filter_upwards [hM, hbnd, hret.2.2.2.2.2.2.2.1] with i hi hbi hpq
  let T := returnTime (p i) (q i)
  have hT : 1 ≤ T := by change 1 ≤ p i + q i; omega
  obtain ⟨havoid, _, _, _, _, _, hR, _⟩ := hN T hT
  refine ⟨hR, ?_⟩
  obtain ⟨W, hW, hEq⟩ := hi Z (mem_singleton Z)
  have hstart := hbi Z (Or.inl (mem_singleton Z))
  have hend := hbi W (Or.inr hW)
  rw [hEq] at hend
  rw [div_mul_eq_mul_div]
  by_contra! hlt
  have hlt' : M * r i < δ * (Specs.YeChenExp.Exp.b param T).toReal := by
    simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hlt
  have hstart' : chart i Z ∈ Specs.YeChenExp.Base.disk 0 (δ * (Specs.YeChenExp.Exp.b param T).toReal) :=
    mem_ball_zero_iff.mpr (hstart.trans_lt hlt')
  have hend' : ((Specs.YeChenExp.Exp.f param)^[T]) (chart i Z) ∈
      Specs.YeChenExp.Base.disk 0 (δ * (Specs.YeChenExp.Exp.b param T).toReal) :=
    mem_ball_zero_iff.mpr (hend.trans_lt hlt')
  exact (Set.disjoint_left.mp (havoid T hT le_rfl)) ⟨_, hstart', rfl⟩ hend'

private theorem affine_compact_lower {ζ ξ Z₀ : ι → ℂ} {s : ι → ℝ}
    (h : LiftAnnulusData l param μ r univ chart p q a b α γ X σ U V c φ ψ)
    (hA : AffineLiftData l param r chart p q ζ ξ Z₀ s) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ returnStrip univ →
      ∃ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ Z ∈ K, ∀ j ≤ returnTime (p i) (q i),
        ε * r i ≤ ‖((Specs.YeChenExp.Exp.f param)^[j]) (chart i Z)‖ := by
  intro K hK _
  obtain ⟨hs, hr, _, hret, _⟩ := h
  obtain ⟨⟨_, Cζ, hCζ, hζ⟩, hs₀, hformula, _, M, ε, hε, hmark⟩ := hA
  obtain ⟨N, hN⟩ := hK.isBounded.exists_norm_le
  let R := max (max M N) 0 + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hM : M ≤ R := by dsimp [R]; linarith [le_max_left M N, le_max_left (max M N) 0]
  have hN' : N ≤ R := by dsimp [R]; linarith [le_max_right M N, le_max_left (max M N) 0]
  have hbox : returnRectangle (-(2 * R)) (2 * R) (-(2 * R)) (2 * R) ⊆
      returnStrip (univ : Set ℝ) := fun _ _ => mem_univ _
  obtain ⟨hf, _, ho, _, hOrd, _, _, _, hChart, hp, hq, _⟩ := hret
  have hu := returnIterates_univalent l (Specs.YeChenExp.Exp.f param) univ chart p q a b hf ho hOrd
    hChart hp hq 1 zero_lt_one _ _ _ _ hbox
  obtain ⟨Cmin, C, _, hC, hKoebe⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  let A := 1 + C * 8
  have hApos : 0 < A := by dsimp [A]; positivity
  have hbrect : Metric.ball (0 : ℂ) (2 * R) ⊆
      returnRectangle (-(2 * R)) (2 * R) (-(2 * R)) (2 * R) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    have h1 := (Complex.abs_re_le_norm w).trans hw.le
    have h2 := (Complex.abs_im_le_norm w).trans hw.le
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have hsmall := hs₀.eventually_lt_const (show 0 < Cζ⁻¹ / (2 * R) by positivity)
  refine ⟨ε / A, div_pos hε hApos, ?_⟩
  filter_upwards [hr, hformula, hζ, hsmall, hmark, hu] with i hri
    ⟨hsi, hξ, hfi⟩ hζi hsmalli ⟨hZ₀, hmi⟩ ⟨W, hW, hui⟩ Z hZ j hj
  let g := fun z : ℂ => ((Specs.YeChenExp.Exp.f param)^[j]) (chart i z)
  have hg : UnivalentOn (Metric.ball (0 : ℂ) (2 * R)) g := by
    have hu' := hui j (by simpa using (show (j : ℝ) ≤ (returnTime (p i) (q i) : ℝ) by exact_mod_cast hj))
    exact ⟨⟨Metric.isOpen_ball, fun z hz => hu'.1.2 _ (hW (hbrect hz))⟩,
      hu'.2.mono (hbrect.trans hW)⟩
  have hnormZ : ‖Z‖ ≤ R := (hN _ hZ).trans hN'
  have hnormM : ‖Z₀ i‖ ≤ R := hZ₀.trans hM
  have hg0 : ∀ z ∈ Metric.ball (0 : ℂ) (2 * R), g z ≠ 0 := by
    intro z hz
    by_cases hj0 : j = 0
    · have hz' := mem_ball_zero_iff.mp hz
      have hζ' : Cζ⁻¹ ≤ ‖ζ i‖ := by
        have hh : (1 : ℝ) ≤ Cζ * ‖ζ i‖ := hζi
        rwa [← one_div, div_le_iff₀ hCζ, mul_comm]
      subst j
      have hterm : ‖(s i : ℂ) * ξ i * z‖ < ‖ζ i‖ := by
        rw [norm_mul, norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hsi]
        exact (mul_lt_mul_of_pos_left hz' hsi).trans_le
          (((lt_div_iff₀ (by positivity : 0 < 2 * R)).mp hsmalli).le.trans hζ')
      change chart i z ≠ 0
      rw [hfi]
      apply mul_ne_zero (Complex.ofReal_ne_zero.mpr hri.ne')
      intro he
      have heq : ζ i = -((s i : ℂ) * ξ i * z) := eq_neg_of_add_eq_zero_left he
      exact (ne_of_lt hterm) (by rw [heq, norm_neg])
    · exact exp_iterate_ne_zero hs.1 (Nat.pos_of_ne_zero hj0) _
  have hsub : Metric.ball Z R ⊆ Metric.ball (0 : ℂ) (2 * R) := by
    intro w hw
    rw [mem_ball_zero_iff]
    have hn := norm_add_le Z (w - Z)
    rw [add_sub_cancel] at hn
    rw [Metric.mem_ball, dist_eq_norm] at hw
    linarith
  have hgZ : UnivalentOn (disk Z R) g :=
    ⟨⟨Metric.isOpen_ball, fun z hz => hg.1.2 _ (hsub hz)⟩, hg.2.mono hsub⟩
  have hder : R * ‖deriv g Z‖ ≤ 4 * ‖g Z‖ := by
    by_contra! hn
    have hh : (0 : ℂ) ∈ disk (g Z) (R * ‖deriv g Z‖ / 4) := by
      change dist (0 : ℂ) (g Z) < _
      rw [dist_zero_left]
      linarith
    obtain ⟨w, hw, he⟩ := quarter g Z R hR hgZ hh
    exact hg0 w (hsub hw) he
  have hdiff : ‖g (Z₀ i) - g Z‖ ≤ C * ‖deriv g Z‖ * ‖Z₀ i - Z‖ := by
    by_cases he : Z = Z₀ i
    · simp [he]
    · have h1 : Z ∈ Metric.closedBall (0 : ℂ) ((1 / 2) * (2 * R)) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have h2 : Z₀ i ∈ Metric.closedBall (0 : ℂ) ((1 / 2) * (2 * R)) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hquot := ((hKoebe g 0 (2 * R) (by positivity) hg Z h1 (Z₀ i) h2).2 he).2
      rw [norm_div] at hquot
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he)))).mp hquot
  have hdist : ‖Z₀ i - Z‖ ≤ 2 * R := (norm_sub_le ..).trans (by linarith)
  have hdiff' := hdiff.trans (mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ C * ‖deriv g Z‖))
  have hdiff'' : ‖g (Z₀ i) - g Z‖ ≤ (C * 8) * ‖g Z‖ := by
    calc
      _ ≤ (2 * C) * (R * ‖deriv g Z‖) := by convert hdiff' using 1; ring
      _ ≤ (2 * C) * (4 * ‖g Z‖) := mul_le_mul_of_nonneg_left hder (by positivity)
      _ = _ := by ring
  have hlast : ε * r i ≤ (1 + C * 8) * ‖g Z‖ := by
    have htri := norm_add_le (g (Z₀ i) - g Z) (g Z)
    rw [sub_add_cancel] at htri
    have hm := hmi j hj
    change ε * r i ≤ ‖g (Z₀ i)‖ at hm
    linarith
  change (ε / A) * r i ≤ ‖g Z‖
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hApos).mpr (by simpa [A, mul_comm] using hlast)

private theorem affine_recurrence {T : ι → ℕ}
    (hr : Tendsto r l.toFilter (𝓝 0))
    (hb : Tendsto (fun i => Specs.YeChenExp.Exp.b param (T i) / ENNReal.ofReal (r i)) l.toFilter (𝓝 0)) :
    Specs.YeChenExp.Exp.Recurs param := by
  refine ENNReal.tendsto_nhds_zero.mpr fun x hx => ?_
  obtain ⟨ε, hε, hεx⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hx
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨i, hri, hbi⟩ := ((hr.eventually_lt_const hε').and
    (hb.eventually_lt_const (show (0 : ℝ≥0∞) < 1 by simp))).exists
  have hle : Specs.YeChenExp.Exp.b param (T i) ≤ ENNReal.ofReal (r i) := by
    simpa only [one_mul] using
      (ENNReal.div_le_iff_le_mul (.inr ENNReal.one_ne_top) (.inl ENNReal.ofReal_ne_top)).mp hbi.le
  refine eventually_atTop.mpr ⟨T i, fun n hn => ?_⟩
  have hbmono : Specs.YeChenExp.Exp.b param n ≤ Specs.YeChenExp.Exp.b param (T i) := by
    apply Finset.le_inf
    intro j hj
    exact Finset.inf_le (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hn⟩)
  exact hbmono.trans (hle.trans
    ((ENNReal.ofReal_le_ofReal hri.le).trans (by simpa using hεx.le)))

/-- The affine lower bounds, conditional on the singular-orbit scale theorem. -/
theorem affine_initial_iterate_bounds_conditional
    (hscale : Specs.YeChenExp.M141.singular_orbit_scale_type) :
    affine_initial_iterate_bounds_type.{u} := by
  intro ι l param μ Γ r chart p q ζ ξ Z₀ s a b α γ X σ U V c φ ψ h hΓ
  obtain ⟨h, hA⟩ := h
  have hcompact := affine_compact_lower h hA
  refine initialBounds_of_compact hscale h hΓ (affine_recurrence h.2.2.1 hA.2.2.2.1)
    (Eventually.of_forall fun _ => le_rfl) hcompact ?_
  intro K hK _
  obtain ⟨N, hN⟩ := hK.isBounded.exists_norm_le
  obtain ⟨C, hC, hb⟩ := hA.1.1
  refine ⟨C + max N 0, by positivity, ?_⟩
  filter_upwards [h.2.1, hb, hA.2.2.1, hA.2.1.eventually_lt_const zero_lt_one] with
    i hri hbi ⟨hsi, hξ, hfi⟩ hs Z hZ
  rw [hfi, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hri, mul_comm]
  apply mul_le_mul_of_nonneg_right _ hri.le
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsi]
  have hb' : ‖ζ i‖ ≤ C := by simpa using hbi
  exact add_le_add hb' ((mul_le_of_le_one_left (norm_nonneg Z) hs.le).trans
    ((hN Z hZ).trans (le_max_left ..)))

/-- The parabolic lower bounds, conditional on the singular-orbit scale theorem. -/
theorem parabolic_initial_iterate_bounds_conditional
    (hscale : Specs.YeChenExp.M141.singular_orbit_scale_type) :
    parabolic_initial_iterate_bounds_type.{u} := by
  intro ι l param μ Γ r chart p q d mark P Pinv a b α γ X U V c φ ψ h hΓ
  obtain ⟨h, e, F, he, hpar⟩ := h
  obtain ⟨hdata, hpair, _, hchart, hratio⟩ := hpar
  obtain ⟨hreg, hsc, _, _, _, _, _, _, _, hlow, _⟩ := hdata
  have hmap : Filter.map e (Specs.YeChenExp.Limits.freeFilter F) = l.toFilter :=
    congrArg Ultrafilter.toFilter he
  have shift {Q : ι → Prop} (hq : ∀ᶠ n in Specs.YeChenExp.Limits.freeFilter F, Q (e n)) :
      ∀ᶠ i in l.toFilter, Q i := by
    rw [← hmap, Filter.eventually_map]
    exact hq
  refine initialBounds_of_compact hscale h hΓ hreg.2 ?_ ?_ ?_
  · apply shift
    have hgt := hratio.eventually_ge_atTop (1 : ℝ)
    filter_upwards [hgt] with n hn
    have ht : 0 < (returnTime (p (e n)) (q (e n)) : ℝ) := by
      by_contra! hh
      have heq : (returnTime (p (e n)) (q (e n)) : ℝ) = 0 := le_antisymm hh (by positivity)
      change 1 ≤ (d (e n) : ℝ) / (returnTime (p (e n)) (q (e n)) : ℝ) at hn
      rw [heq, div_zero] at hn
      norm_num at hn
    have hh := (le_div_iff₀ ht).mp hn
    norm_num at hh
    exact_mod_cast hh
  · intro K hK hKS
    by_cases hn : K.Nonempty
    · have hcont : ContinuousOn P K := (fun z hz =>
        (hpair.1.2 z (hKS hz)).continuousAt.continuousWithinAt)
      obtain ⟨ε, hε, hl⟩ := hlow (P '' K) (hK.image_of_continuousOn hcont) (hn.image P)
        (image_subset_iff.mpr (hpair.2.2.1.mono_left hKS))
      refine ⟨ε, hε, shift ?_⟩
      filter_upwards [hl, hchart] with n hli hci Z hZ j hj
      have hlo := hli (P Z) (mem_image_of_mem P hZ) j hj
      change ε ≤ ‖((Specs.YeChenExp.Exp.f param)^[j]) ((r (e n) : ℂ) * P Z) / (r (e n) : ℂ)‖ at hlo
      have hEq : chart (e n) Z = (r (e n) : ℂ) * P Z := hci Z (hKS hZ)
      have hrn : 0 < r (e n) := hsc.1 n
      rw [← hEq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrn] at hlo
      exact (le_div_iff₀ hrn).mp hlo
    · exact ⟨1, zero_lt_one, Eventually.of_forall fun _ _ hZ => (hn ⟨_, hZ⟩).elim⟩
  · intro K hK hKS
    have hc : ContinuousOn P K := fun z hz => (hpair.1.2 z (hKS hz)).continuousAt.continuousWithinAt
    obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hc).isBounded.exists_norm_le
    refine ⟨max M 0 + 1, by positivity, shift ?_⟩
    filter_upwards [hchart] with n hci Z hZ
    have hEq : chart (e n) Z = (r (e n) : ℂ) * P Z := hci Z (hKS hZ)
    have hrn : 0 < r (e n) := hsc.1 n
    rw [hEq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrn, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM _ (mem_image_of_mem P hZ)).trans
      (by linarith [le_max_left M 0])) (hsc.1 n).le

end YeChenExp

universe v8_closure_cc813f7b0c018367_u0
theorem _root_.«YeChenExp».«affine_initial_iterate_bounds» : _root_.«Specs».«YeChenExp».«LChartLower».«affine_initial_iterate_bounds_type».{v8_closure_cc813f7b0c018367_u0} :=
  @_root_.«YeChenExp».«affine_initial_iterate_bounds_conditional».{v8_closure_cc813f7b0c018367_u0} (@_root_.«YeChenExp».«singular_orbit_scale»)
theorem _root_.«YeChenExp».«parabolic_initial_iterate_bounds» : _root_.«Specs».«YeChenExp».«LChartLower».«parabolic_initial_iterate_bounds_type».{v8_closure_cc813f7b0c018367_u0} :=
  @_root_.«YeChenExp».«parabolic_initial_iterate_bounds_conditional».{v8_closure_cc813f7b0c018367_u0} (@_root_.«YeChenExp».«singular_orbit_scale»)
