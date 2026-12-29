import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C01_06

noncomputable section
namespace FourVolumes.EQ01.C01_06
open Spatial.Spec Symbols.Spec Filter Topology ContDiff Spec
variable {n N M m : ℕ}

private lemma blocks (F : Expression n N M m) (x : Space n) (z h : Jet ℝ n N m) :
    fderiv ℝ (F x) z h = ∑ a, (coeff F z x a).mulVec (h a) := by
  simp only [coeff, LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,LinearMap.single_apply,
    ← map_sum, Finset.univ_sum_single,ContinuousLinearMap.coe_coe]

theorem linearization : Linearization := by
  intro n N M m F u v x h
  refine ⟨?_,fun _ => rfl⟩
  let z := jet m u x
  let w := jet m v x
  have hd : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z)
  have hf : HasFDerivAt (F x) (fderiv ℝ (F x) z) (z + (0:ℝ) • w) := by
    simpa [z] using h.hasFDerivAt
  have H := hf.comp_hasDerivAt 0 hd
  rw [blocks] at H
  exact H

theorem roots : Roots := by
  have d (r : ℝ) : HasDerivAt cubic (2*r*(r-1)+r^2) r := by
    simpa using! (((hasDerivAt_id' r).pow 2).mul ((hasDerivAt_id' r).sub_const 1))
  refine ⟨rfl,rfl,fun t => ?_⟩
  simp only [deriv_const',deriv_id, (d 0).deriv,(d 1).deriv]
  have h : (fun _ _ : Fin 1 => (1:ℝ)) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; simp [Matrix.one_apply,Subsingleton.elim i j]
  simp [cubic,h,Matrix.rank_one]
  exact Matrix.rank_zero

private lemma symbol (F : Expression n N M m) (p e : Space n) (z : Jet ℝ n N m)
    (h : DifferentiableAt ℝ (F p) z) :
    principalSymbol (coeff F z) p e = Complex.I ^ m •
      (LinearMap.toMatrix' (fderiv ℝ (fun v => F p (z + shift m N e v)) 0).toLinearMap).map Complex.ofReal := by
  let L := (shift m N e).toContinuousLinearMap
  have hf : HasFDerivAt (F p) (fderiv ℝ (F p) z) (z + L 0) := by simpa using h.hasFDerivAt
  have hd : fderiv ℝ (fun v => F p (z + shift m N e v)) 0 = (fderiv ℝ (F p) z).comp L :=
    (hf.comp 0 (L.hasFDerivAt.const_add z)).fderiv
  rw [hd]
  ext i j : 1
  simp only [principalSymbol,degreeSymbol,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.map_apply,LinearMap.toMatrix'_apply,ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply]
  rw [blocks, Finset.sum_apply,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a.1.val = m
  · have hl : L (Pi.single j 1) a = (∏ k, e k ^ a.2.val.count k) • Pi.single j 1 := by
      simp [L,shift,ha]
    rw [ite_eq_left ha,hl,Matrix.mulVec_smul,Matrix.mulVec_single_one]
    simp [complexify,frequencyPower,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,ha,mul_assoc]
  · have hl : L (Pi.single j 1) a = 0 := by simp [L,shift,ha]
    simp [hl,ha]

private lemma unitTest (D : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) (m : ℕ) :
    IsUnit (Complex.I ^ m • (LinearMap.toMatrix' D.toLinearMap).map Complex.ofReal) ↔
      D.IsInvertible := by
  let A := LinearMap.toMatrix' D.toLinearMap
  have hd : (A.map Complex.ofReal).det = (A.det : ℂ) := (Complex.ofRealHom.map_det A).symm
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul,hd]
  have hu : IsUnit A ↔ D.IsInvertible := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    have he : A.mulVec = D := funext (LinearMap.toMatrix'_mulVec D.toLinearMap)
    rw [he]
    exact ⟨fun h => ⟨(LinearEquiv.ofInjectiveEndo D.toLinearMap h).toContinuousLinearEquiv,rfl⟩,
      fun h => h.injective⟩
  rw [← hu,Matrix.isUnit_iff_isUnit_det]
  simp

theorem testBranch : TestBranch := by
  intro n N m F p e z h hz D A
  have hF : DifferentiableAt ℝ (F p) z :=
    (h.differentiableAt (by simp)).comp z (hasFDerivAt_prodMk_right p z).differentiableAt
  have hs := symbol F p e z hF
  have ht : Noncharacteristic A p e ↔ D.IsInvertible := by
    unfold Noncharacteristic A
    rw [hs]
    exact unitTest D m
  refine ⟨hs,ht,fun hn => ?_⟩
  let u : (Space n × Jet ℝ n N m) × (Fin N → ℝ) := ((p,z),0)
  let L := (shift m N e).toContinuousLinearMap
  let G := fun q : (Space n × Jet ℝ n N m) × (Fin N → ℝ) =>
    (q.1.1,q.1.2 + L q.2)
  have hg : ContDiffAt ℝ ∞ G u := by unfold G; fun_prop
  have he : G u = (p,z) := by simp [G,u]
  have hc : ContDiffAt ℝ ∞ (equation F e) u :=
    ContDiffAt.comp u (f := G) (g := Function.uncurry F) (by rwa [he]) hg
  have hi : (fderiv ℝ (equation F e) u ∘L .inr ℝ (Space n × Jet ℝ n N m) (Fin N → ℝ)).IsInvertible := by
    have hd : D = fderiv ℝ (equation F e) u ∘L .inr ℝ (Space n × Jet ℝ n N m) (Fin N → ℝ) :=
      ((hc.differentiableAt (by simp)).hasFDerivAt.comp 0
        (hasFDerivAt_prodMk_right (p,z) (0 : Fin N → ℝ))).fderiv
    rw [← hd]
    exact ht.mp hn
  have h0 : equation F e u = 0 := by simp [equation,u,hz]
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  exact ⟨hc.implicitFunction hne hi,hc.implicitFunction_apply_self hne hi,
    hc.contDiffAt_implicitFunction hne hi,
    (hc.eventually_apply_implicitFunction hne hi).mono fun _ hx => hx.trans h0,
    (hc.eventually_apply_eq_iff_implicitFunction hne hi).mono fun _ hx => by rwa [h0] at hx⟩

theorem lower : Lower := by
  intro n N M m Ω S F h p hp z w hz hw he dz dw e
  obtain ⟨A,B,H⟩ := h
  let π := @project ℝ n N (m+1) m (Nat.le_succ m)
  let L := (shift (m+1) N e).toContinuousLinearMap
  have fixed (y : Jet ℝ n N (m+1)) (v) : π (y + L v) = π y := by
    funext a
    have hn : a.1.val ≠ m+1 := Nat.ne_of_lt a.1.isLt
    simp [π,project,L,shift,hn]
  let R := fun v => ∑ a, (A p (π w) a).mulVec (top (L v) a)
  have eq (y : Jet ℝ n N (m+1)) (hy : S ∈ 𝓝 y) (hey : π y = π w) :
      fderiv ℝ (fun v => F p (y + shift (m+1) N e v)) 0 = fderiv ℝ R 0 := by
    have ht : Tendsto (fun v => y + L v) (𝓝 0) (𝓝 y) := by
      simpa using! (continuous_const (y := y) |>.add L.continuous).tendsto 0
    have hEq : (fun v => F p (y + L v) - F p y) =ᶠ[𝓝 0] R := by
      filter_upwards [ht.eventually (eventually_mem_set.mpr hy)] with v hv
      rw [H p hp _ hv,H p hp y (mem_of_mem_nhds hy)]
      change (∑ a, (A p (π (y + L v)) a).mulVec (top (y + L v) a)) + B p (π (y + L v)) -
        ((∑ a, (A p (π y) a).mulVec (top y a)) + B p (π y)) = R v
      rw [fixed,hey]
      simp only [top,Pi.add_apply,Matrix.mulVec_add,Finset.sum_add_distrib,R]
      abel
    have hd := hEq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_sub_const] at hd
    exact hd
  rw [symbol F p e z dz,symbol F p e w dw,eq z hz he,eq w hw rfl]

end FourVolumes.EQ01.C01_06
