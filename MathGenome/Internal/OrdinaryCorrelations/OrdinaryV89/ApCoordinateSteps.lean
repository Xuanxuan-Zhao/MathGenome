import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApCoordinateSteps
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

open Set Filter
open scoped Topology

namespace OrdinaryV89.ApCoordinateSteps

open Specs.OrdinaryV89.ApCoordinateSteps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "X" => Coordinates ι

private def replacementLinear (i : ι) (B : X →L[ℝ] ℝ) : X →L[ℝ] X :=
  ContinuousLinearMap.pi fun k => if k = i then B else ContinuousLinearMap.proj k

private theorem replacement_hasFDerivAt (i : ι) {g : X → ℝ} {x : X} {B : X →L[ℝ] ℝ}
    (h : HasFDerivAt g B x) :
    HasFDerivAt (Step.replace i g).apply (replacementLinear i B) x := by
  apply hasFDerivAt_pi.mpr
  intro k
  by_cases hk : k = i
  · subst k
    simpa [Step.apply, replacementLinear] using h
  · simp only [Step.apply, ite_eq_right hk,
      Function.update_of_ne hk]
    exact hasFDerivAt_apply (𝕜 := ℝ) k x

private theorem replacementLinear_det (i : ι) (B : X →L[ℝ] ℝ) :
    (replacementLinear i B).det = B (Pi.single i 1) := by
  let c (j : ι) := B (Pi.single j 1)
  change LinearMap.det (replacementLinear i B).toLinearMap = c i
  rw [← LinearMap.det_toMatrix']
  have hmat : LinearMap.toMatrix' (replacementLinear i B).toLinearMap =
      (1 : Matrix ι ι ℝ).updateRow i c := by
    ext k j
    by_cases hk : k = i
    · subst k
      simp [LinearMap.toMatrix'_apply, replacementLinear, c, Matrix.updateRow_apply]
    · simp [LinearMap.toMatrix'_apply, replacementLinear, hk, Matrix.updateRow_apply,
        Matrix.one_apply, Pi.single_apply]
  have hrow : (∑ j, c j • (1 : Matrix ι ι ℝ) j) = c := by
    funext k
    simp [Finset.sum_apply, Matrix.one_apply, eq_comm, mul_ite]
  rw [hmat, ← hrow, Matrix.det_updateRow_sum, hrow, Matrix.det_one, smul_eq_mul, mul_one]

theorem replacementDeterminant : ReplacementDeterminant := by
  intro ι _ _ i g x hg
  rw [(replacement_hasFDerivAt i hg.hasFDerivAt).fderiv]
  exact replacementLinear_det i (fderiv ℝ g x)

private def permLinear (σ : Equiv.Perm ι) : X ≃ₗ[ℝ] X where
  toFun := fun x k => x (σ k)
  invFun := fun x k => x (σ.symm k)
  left_inv := by intro x; funext k; simp
  right_inv := by intro x; funext k; simp
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private noncomputable def permEquiv (σ : Equiv.Perm ι) : X ≃L[ℝ] X :=
  (permLinear σ).toContinuousLinearEquiv

private theorem abs_det_perm (σ : Equiv.Perm ι) :
    |(permEquiv σ : X →L[ℝ] X).det| = 1 := by
  change |LinearMap.det (permLinear σ : X →ₗ[ℝ] X)| = 1
  rw [← LinearMap.det_toMatrix']
  have hmat : LinearMap.toMatrix' (permLinear σ : X →ₗ[ℝ] X) =
      (1 : Matrix ι ι ℝ).submatrix σ (Equiv.refl ι) := by
    ext k j
    simp [LinearMap.toMatrix'_apply, permLinear, Matrix.one_apply, Pi.single_apply]
  rw [hmat, Matrix.abs_det_submatrix_equiv_equiv, Matrix.det_one, abs_one]

private noncomputable def permStage (σ : Equiv.Perm ι) : Stage ι where
  step := .permute σ
  chart := (permEquiv σ).toHomeomorph.toOpenPartialHomeomorph
  realizes := rfl
  smooth := (permEquiv σ : X →L[ℝ] X).contDiff.contDiffOn
  inverseSmooth := ((permEquiv σ).symm : X →L[ℝ] X).contDiff.contDiffOn
  nonzero := by simp [Step.jacobian]

private theorem stage_differentiable (s : Stage ι) {x : X} (hx : x ∈ s.chart.source) :
    DifferentiableAt ℝ s.chart x :=
  ((s.smooth x hx).contDiffAt (s.chart.open_source.mem_nhds hx)).differentiableAt one_ne_zero

private theorem stage_jacobian (s : Stage ι) {x : X} (hx : x ∈ s.chart.source) :
    |(fderiv ℝ s.chart x).det| = s.step.jacobian x := by
  rw [s.realizes]
  cases hs : s.step with
  | permute σ =>
    change |(fderiv ℝ (permEquiv σ : X →L[ℝ] X) x).det| = 1
    rw [(permEquiv σ : X →L[ℝ] X).hasFDerivAt.fderiv, abs_det_perm]
  | replace i g =>
    change |(fderiv ℝ (Step.replace i g).apply x).det| = |coordinatePartial g x i|
    have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).differentiableAt
      (x := s.chart x)).comp x (stage_differentiable s hx)
    rw [s.realizes, hs] at h
    have hg : DifferentiableAt ℝ g x := by
      simpa [Function.comp_def, Step.apply] using h
    exact congrArg abs (replacementDeterminant i hg)

theorem compositionDeterminant : CompositionDeterminant := by
  intro ι _ f g x hf hg
  rw [(hg.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  exact LinearMap.det_comp _ _

theorem productDeterminant : ProductDeterminant := by
  intro ι _ _ ss
  induction ss with
  | nil =>
    intro x _
    have h := hasFDerivAt_id (𝕜 := ℝ) x
    exact ⟨h.differentiableAt, by
      change |(fderiv ℝ id x).det| = 1
      rw [h.fderiv]
      change |LinearMap.det (LinearMap.id : (ι → ℝ) →ₗ[ℝ] ι → ℝ)| = 1
      rw [LinearMap.det_id, abs_one]⟩
  | cons s ss IH =>
    intro x hx
    obtain ⟨hs, hss⟩ := hx
    obtain ⟨hd, hj⟩ := IH _ hss
    have hs' := stage_differentiable s hs
    refine ⟨hd.comp x hs', ?_⟩
    change |(fderiv ℝ (run ss ∘ s.chart) x).det| =
      s.step.jacobian x * jacobians ss (s.chart x)
    calc
      _ = |(fderiv ℝ (run ss) (s.chart x)).det * (fderiv ℝ s.chart x).det| :=
        congrArg abs (compositionDeterminant hs' hd)
      _ = _ := (abs_mul _ _).trans ((congrArg₂ (· * ·) hj (stage_jacobian s hs)).trans (mul_comm _ _))

omit [DecidableEq ι] in
/-- If the map fixes this coordinate on a neighborhood, so does its derivative. -/
private theorem derivative_fixed {U : Set X} {f : X → X} {p : X} {A : X →L[ℝ] X}
    (hU : IsOpen U) (hp : p ∈ U) (hA : HasFDerivAt f A p)
    {k : ι} (hfix : ∀ x ∈ U, f x k = x k) (v : X) : A v k = v k := by
  have hproj := hasFDerivAt_apply (𝕜 := ℝ) k (f p)
  have hcomp := hproj.comp p hA
  have heq : (fun x => f x k) =ᶠ[𝓝 p] (fun x => x k) := by
    filter_upwards [hU.mem_nhds hp] with x hx using hfix x hx
  have hder := (hcomp.congr_of_eventuallyEq heq.symm).unique
    (hasFDerivAt_apply (𝕜 := ℝ) k p)
  exact DFunLike.congr_fun hder v

/-- Surjectivity on vectors with zero fixed coordinates gives a nonzero pivot
in the active columns of any active row. -/
private theorem exists_pivot (S : Finset ι) (i : ι) (hi : i ∈ S)
    (A : X ≃L[ℝ] X) (hfix : ∀ k ∉ S, ∀ v : X, A v k = v k) :
    ∃ j ∈ S, A (Pi.single j 1) i ≠ 0 := by
  classical
  by_contra! h
  let v : X := A.symm (Pi.single i 1)
  have hAv : A v = Pi.single i 1 := A.apply_symm_apply _
  let B : X →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (A : X →L[ℝ] X)
  have hB : B v = 1 := by change A v i = 1; rw [hAv, Pi.single_eq_same]
  have hs (j : ι) : Pi.single j (v j) = v j • (Pi.single j 1 : X) := by
    ext k
    by_cases hkj : k = j <;> simp [hkj]
  have hz (j : ι) : B (Pi.single j (v j)) = 0 := by
    by_cases hj : j ∈ S
    · rw [hs, map_smul]
      change v j * A (Pi.single j 1) i = 0
      rw [h j hj, mul_zero]
    · have hvj : v j = 0 := by
        rw [← hfix j hj v, hAv, Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hj).symm]
      simp [hvj]
  have : B v = 0 := by
    calc
      B v = B (∑ j, Pi.single j (v j)) := congrArg B (Finset.univ_sum_single v).symm
      _ = 0 := by rw [map_sum]; simp [hz]
  exact one_ne_zero (hB.symm.trans this)

private theorem swap_symm_single (i j : ι) :
    (permEquiv (Equiv.swap i j)).symm (Pi.single i 1 : X) = Pi.single j 1 := by
  ext k
  change (Pi.single i 1 : X) ((Equiv.swap i j).symm k) = (Pi.single j 1 : X) k
  rw [Pi.single_apply, Pi.single_apply]
  have hk : (Equiv.swap i j).symm k = i ↔ k = j := by
    constructor
    · intro h
      have := congrArg (Equiv.swap i j) h
      simpa using this
    · rintro rfl
      simp
  rw [if_congr hk rfl rfl]

private theorem replacement_contDiffOn (i : ι) {V : Set X} {b : X → ℝ}
    (hb : ContDiffOn ℝ 1 b V) : ContDiffOn ℝ 1 (Step.replace i b).apply V := by
  apply contDiffOn_pi.mpr
  intro k
  by_cases hk : k = i
  · subst k
    simpa [Step.apply] using hb
  · simpa [Step.apply, Function.update_of_ne hk] using
      (contDiff_apply ℝ (fun _ : ι => ℝ) k (n := 1)).contDiffOn (s := V)


/-- Induct on the set of coordinates that the residual map may still change. -/
private theorem factor_active (S : Finset ι) :
    ∀ {U : Set X} {f : X → X} {p : X} {A : X ≃L[ℝ] X},
    IsOpen U → p ∈ U → ContDiffOn ℝ 1 f U →
    HasFDerivAt f (A : X →L[ℝ] X) p →
    (∀ k ∉ S, ∀ x ∈ U, f x k = x k) →
    ∃ (W : Set X) (ss : List (Stage ι)),
      IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
      (ss.map (fun s => s.step.replacements)).sum ≤ S.card ∧
      ∀ x ∈ W, traverses ss x ∧ run ss x = f x := by
  induction S using Finset.strongInductionOn with
  | _ S IH =>
    intro U f p A hU hp hf hA hfix
    by_cases hS : S.Nonempty
    · obtain ⟨i, hi⟩ := hS
      obtain ⟨j, hj, hpivot⟩ := exists_pivot S i hi A fun k hk =>
        derivative_fixed hU hp hA (hfix k hk)
      let σ := Equiv.swap i j
      let P := permEquiv σ
      let q := P p
      let V := P.symm ⁻¹' U
      let g := f ∘ P.symm
      let C := P.symm.trans A
      have hV : IsOpen V := hU.preimage P.symm.continuous
      have hq : q ∈ V := by simpa [q, V] using hp
      have hg : ContDiffOn ℝ 1 g V := hf.comp
        (P.symm : X →L[ℝ] X).contDiff.contDiffOn (fun _ hx => hx)
      have hAp : HasFDerivAt f (A : X →L[ℝ] X) (P.symm q) := by
        simpa only [q, P.symm_apply_apply] using hA
      have hC : HasFDerivAt g (C : X →L[ℝ] X) q :=
        hAp.comp q (P.symm : X →L[ℝ] X).hasFDerivAt
      let b (x : X) := g x i
      let T := (Step.replace i b).apply
      let B : X →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (C : X →L[ℝ] X)
      have hb : ContDiffOn ℝ 1 b V :=
        (contDiff_apply ℝ (fun _ : ι => ℝ) i (n := 1)).comp_contDiffOn hg
      have hB : HasFDerivAt b B q := (hasFDerivAt_apply (𝕜 := ℝ) i (g q)).comp q hC
      have hT : ContDiffOn ℝ 1 T V := replacement_contDiffOn i hb
      let M := replacementLinear i B
      have hM : M.det ≠ 0 := by
        change (replacementLinear i B).det ≠ 0
        rw [replacementLinear_det]
        change A ((permEquiv (Equiv.swap i j)).symm (Pi.single i 1)) i ≠ 0
        rw [swap_symm_single]
        exact hpivot
      let D := M.toContinuousLinearEquivOfDetNeZero hM
      have hD : HasFDerivAt T (D : X →L[ℝ] X) q := by
        have hcoe : (D : X →L[ℝ] X) = M :=
          ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero M hM
        rw [hcoe]
        exact replacement_hasFDerivAt i hB
      obtain ⟨e, he, hqe, heV, heSmooth, heDiff, _, _⟩ :=
        ApInverse.localInverse hV hq one_ne_zero hT hD
      have hstageSmooth : ContDiffOn ℝ 1 e e.source := by
        rw [he]
        exact hT.mono heV
      let s : Stage ι :=
        { step := .replace i b
          chart := e
          realizes := he
          smooth := hstageSmooth
          inverseSmooth := heSmooth
          nonzero := by
            intro x hx
            obtain ⟨L, hL, _⟩ := heDiff (e x) (e.map_source hx)
            rw [e.left_inv hx] at hL
            have hdiff := ((hb x (heV hx)).contDiffAt (hV.mem_nhds (heV hx))).differentiableAt
              one_ne_zero
            have hdet := replacementDeterminant i hdiff
            rw [hL.fderiv] at hdet
            change |coordinatePartial b x i| ≠ 0
            rw [← hdet, abs_ne_zero]
            exact IsUnit.ne_zero L.toLinearEquiv.isUnit_det' }
      let r := e q
      let G := g ∘ e.symm
      have hr : r ∈ e.target := e.map_source hqe
      have hG : ContDiffOn ℝ 1 G e.target :=
        hg.comp heSmooth (fun _ hx => heV (e.map_target hx))
      obtain ⟨L, _, hL⟩ := heDiff r hr
      have hCr : HasFDerivAt g (C : X →L[ℝ] X) (e.symm r) := by
        simpa only [r, e.left_inv hqe] using hC
      have hGder : HasFDerivAt G (↑(L.symm.trans C) : X →L[ℝ] X) r :=
        hCr.comp r hL
      have hGfix : ∀ k ∉ S.erase i, ∀ y ∈ e.target, G y k = y k := by
        intro k hk y hy
        let z := e.symm y
        have hz : z ∈ e.source := e.map_target hy
        have hTz : T z = y := (congrFun he z).symm.trans (e.right_inv hy)
        by_cases hki : k = i
        · subst k
          simpa [T, b, Step.apply, G, z] using congrFun hTz i
        · have hkS : k ∉ S := fun h => hk (Finset.mem_erase.mpr ⟨hki, h⟩)
          have hkj : k ≠ j := fun h => hkS (h ▸ hj)
          have hP : (P.symm z) k = z k := by
            change z ((Equiv.swap i j).symm k) = z k
            rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hki hkj]
          have hzk : z k = y k := by
            simpa [T, Step.apply, Function.update_of_ne hki] using congrFun hTz k
          exact (hfix k hkS (P.symm z) (heV hz)).trans (hP.trans hzk)
      obtain ⟨W', ss, hW', hrW', _, hcount, hrun⟩ :=
        IH (S.erase i) (Finset.erase_ssubset hi) e.open_target hr hG hGder hGfix
      let W := U ∩ P ⁻¹' (e.source ∩ e ⁻¹' W')
      refine ⟨W, permStage σ :: s :: ss, hU.inter ((e.isOpen_inter_preimage hW').preimage
        P.continuous), ⟨hp, hqe, hrW'⟩, inter_subset_left, ?_, ?_⟩
      · change 0 + (1 + (ss.map (fun s => s.step.replacements)).sum) ≤ S.card
        rw [zero_add, Nat.add_comm, ← Finset.card_erase_add_one hi]
        exact Nat.add_le_add_right hcount 1
      · intro x hx
        have hx' : P x ∈ e.source ∧ e (P x) ∈ W' := hx.2
        obtain ⟨htr, heq⟩ := hrun _ hx'.2
        refine ⟨⟨Set.mem_univ x, hx'.1, htr⟩, ?_⟩
        change run ss (e (P x)) = f x
        rw [heq]
        change f (P.symm (e.symm (e (P x)))) = f x
        rw [e.left_inv hx'.1, P.symm_apply_apply]
    · refine ⟨U, [], hU, hp, Subset.rfl, Nat.zero_le _, fun x hx => ⟨trivial, ?_⟩⟩
      funext k
      exact (hfix k (fun hk => hS ⟨k, hk⟩) x hx).symm

theorem localFactorization : LocalFactorization := by
  intro ι _ _ U f p A hU hp hf hA
  obtain ⟨W, ss, hW, hpW, hWU, hcount, hrun⟩ :=
    factor_active Finset.univ hU hp hf hA (fun k hk => (hk (Finset.mem_univ k)).elim)
  refine ⟨W, ss, hW, hpW, hWU, by simpa using hcount, ?_⟩
  intro x hx
  obtain ⟨ht, he⟩ := hrun x hx
  refine ⟨ht, he, ?_⟩
  have hEq : f =ᶠ[𝓝 x] run ss := by
    filter_upwards [hW.mem_nhds hx] with y hy using (hrun y hy).2.symm
  have hJ := (productDeterminant ss x ht).2
  change |LinearMap.det (fderiv ℝ f x).toLinearMap| = jacobians ss x
  rw [hEq.fderiv_eq]
  exact hJ

theorem localDiffeomorphismFactorization : LocalDiffeomorphismFactorization := by
  intro ι _ _ e p hp he hInv
  have hp' := e.map_source hp
  have hF := ((he p hp).contDiffAt (e.open_source.mem_nhds hp)).differentiableAt one_ne_zero
  have hG := ((hInv _ hp').contDiffAt (e.open_target.mem_nhds hp')).differentiableAt one_ne_zero
  have hId : id =ᶠ[𝓝 p] e.symm ∘ e := by
    filter_upwards [e.open_source.mem_nhds hp] with x hx
    exact (e.left_inv hx).symm
  have hLeft := ((hG.hasFDerivAt.comp p hF.hasFDerivAt).congr_of_eventuallyEq hId).unique
    (hasFDerivAt_id (𝕜 := ℝ) p)
  have hInjective : Function.Injective (fderiv ℝ e p) := by
    have hL : Function.LeftInverse (fderiv ℝ e.symm (e p)) (fderiv ℝ e p) :=
      fun v => DFunLike.congr_fun hLeft v
    exact hL.injective
  let L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ e p).toLinearMap hInjective).toContinuousLinearEquiv
  have hL : HasFDerivAt e (L : (ι → ℝ) →L[ℝ] (ι → ℝ)) p := hF.hasFDerivAt
  exact localFactorization e.open_source hp he hL

end OrdinaryV89.ApCoordinateSteps
