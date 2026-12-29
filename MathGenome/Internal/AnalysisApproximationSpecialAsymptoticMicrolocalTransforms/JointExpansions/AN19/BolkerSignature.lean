import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerSignature
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.FresnelMultiplier
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open Module Filter Topology
open scoped Real ContDiff
namespace JointExpansions.AN19.Bolker
open AN15 Conversion
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

private lemma second {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Y → ℝ} {q : Y}
    (hf : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ f p)
    (A C : X →L[ℝ] Y) (L : X →L[ℝ] ℝ) (c : ℝ) (x y : X) :
    hess (fun w => f (q + A w) - f (q + C w) - (c + L w)) 0 x y =
      hess f q (A x) (A y) - hess f q (C x) (C y) := by
  let b := fun (R : X →L[ℝ] Y) w => q + R w
  have db (R : X →L[ℝ] Y) (w : X) : HasFDerivAt (b R) R w := by
    simpa only [zero_add] using! (hasFDerivAt_const q w (𝕜 := ℝ)).add R.hasFDerivAt
  have sm (R : X →L[ℝ] Y) : ∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ f (b R w) := by
    have t := (db R 0).continuousAt.tendsto
    rw [show b R 0 = q by simp [b]] at t
    exact t.eventually hf
  have dl (w : X) : HasFDerivAt (fun w => c + L w) L w := by
    simpa only [zero_add] using! (hasFDerivAt_const c w (𝕜 := ℝ)).add L.hasFDerivAt
  let g := fun (R : X →L[ℝ] Y) => R.precomp ℝ ∘ (fderiv ℝ f ∘ b R)
  have dg (R : X →L[ℝ] Y) :
      HasFDerivAt (g R) ((R.precomp ℝ).comp ((hess f (b R 0)).comp R)) 0 :=
    (R.precomp ℝ).hasFDerivAt.comp 0
      (((((sm R).self_of_nhds.fderiv_right (m := 1) (by simp)).differentiableAt
        one_ne_zero).hasFDerivAt).comp 0 (db R 0))
  have eq : fderiv ℝ (fun w => f (q + A w) - f (q + C w) - (c + L w)) =ᶠ[𝓝 0]
      fun w => g A w - g C w - L := by
    filter_upwards [sm A,sm C] with w ha hc
    exact ((((ha.differentiableAt (by simp)).hasFDerivAt.comp w (db A w)).sub
      ((hc.differentiableAt (by simp)).hasFDerivAt.comp w (db C w))).sub (dl w)).fderiv
  have d := (((dg A).sub (dg C)).sub (hasFDerivAt_const L (0 : X) (𝕜 := ℝ))).congr_of_eventuallyEq eq
  unfold hess
  rw [d.fderiv, sub_zero, show b A 0 = q by simp [b], show b C 0 = q by simp [b]]
  rfl

private lemma countBound {d : ℕ} (B : OrthonormalBasis (Fin d) ℝ (E d))
    (s : Fin d → ℝ) (hs : ∀ i, s i ≠ 0) (S : Submodule ℝ (E d))
    (hz : ∀ x ∈ S, ∑ i, s i * (B.repr x i)^2 = 0) :
    finrank ℝ S ≤ (Finset.univ.filter fun i => s i < 0).card := by
  let P : S →ₗ[ℝ] ({i // s i < 0} → ℝ) :=
    { toFun := fun x i => B.repr x.val i.val
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have inj : Function.Injective P := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    have zero (i) (hi : s i < 0) : B.repr x.val i = 0 := congrFun hx ⟨i,hi⟩
    have nn (i) (_ : i ∈ Finset.univ) : 0 ≤ s i * (B.repr x.val i)^2 := by
      by_cases hi : s i < 0
      · simp [zero i hi]
      exact mul_nonneg (le_of_not_gt hi) (sq_nonneg _)
    apply Subtype.ext
    apply B.repr.injective
    rw [Submodule.coe_zero,map_zero]
    ext i
    simpa [hs i] using (Finset.sum_eq_zero_iff_of_nonneg nn).mp (hz x.val x.property) i
      (Finset.mem_univ i)
  simpa [finrank_pi,Fintype.card_subtype] using LinearMap.finrank_le_finrank_of_injective inj

private lemma balanced {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (h : M.IsHermitian) (hd : M.det ≠ 0) (S : Submodule ℝ (E d))
    (dim : d ≤ 2 * finrank ℝ S) (hz : ∀ x ∈ S, dot x (M.toEuclideanLin x) = 0) :
    hessianSignature M = 0 := by
  have diag (x) (hx : x ∈ S) := (Fresnel.diag _ _ (Fresnel.eig h) x).symm.trans (hz x hx)
  have a := countBound _ _ (Fresnel.nz h hd) S diag
  have b := countBound h.eigenvectorBasis (fun i => -h.eigenvalues i)
    (fun i => neg_ne_zero.mpr (Fresnel.nz h hd i)) S (by
      intro x hx
      simp only [neg_mul, Finset.sum_neg_distrib,diag x hx,neg_zero])
  simp only [neg_lt_zero] at b
  have c := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => h.eigenvalues i < 0)
  have e : (fun i => ¬ h.eigenvalues i < 0) = (fun i => 0 < h.eigenvalues i) := by
    funext i
    exact propext (not_lt.trans (show 0 ≤ h.eigenvalues i ↔ 0 < h.eigenvalues i from ⟨fun h₁ => lt_of_le_of_ne h₁ (Ne.symm (Fresnel.nz h hd i)), le_of_lt⟩))
  simp only [e, Finset.card_univ,Fintype.card_fin] at c
  simp only [hessianSignature, h.roots_charpoly_eq_eigenvalues, Multiset.countP_map,
    Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
  change ((Finset.univ.filter fun i => 0 < h.eigenvalues i).card : ℤ) -
    (Finset.univ.filter fun i => h.eigenvalues i < 0).card = 0
  omega

private lemma regular {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : Form X) (sym : ∀ x y, B x y = B y x)
    {d : ℕ} (T : E d →ₗ[ℝ] X) (ht : Function.Injective T)
    (hc : IsCompl (LinearMap.ker B.toLinearMap) (LinearMap.range T))
    (M : Matrix (Fin d) (Fin d) ℝ)
    (hm : ∀ x y, dot x (M.toEuclideanLin y) = B (T x) (T y)) :
    M.IsHermitian ∧ M.det ≠ 0 := by
  constructor
  · apply Matrix.isSymmetric_toEuclideanLin_iff.mp
    intro x y
    rw [real_inner_comm]
    exact ((hm y x).trans (sym _ _)).trans (hm x y).symm
  have inj : Function.Injective M.toEuclideanLin := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    apply ht
    rw [map_zero]
    refine Submodule.disjoint_def.mp hc.disjoint _ ?_ ⟨x,rfl⟩
    change B (T x) = 0
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨k,hk,_,⟨z,rfl⟩,rfl⟩ := Submodule.mem_sup.mp
      (show y ∈ LinearMap.ker B.toLinearMap ⊔ LinearMap.range T by rw [hc.sup_eq_top]; trivial)
    change B k = 0 at hk
    rw [sym,map_add,add_apply,hk,← hm,hx]
    simp [dot]
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y eq
  exact congrArg (WithLp.ofLp) (inj (a₁ := WithLp.toLp 2 x) (a₂ := WithLp.toLp 2 y)
    (congrArg (WithLp.toLp 2) eq))

private lemma weight {d : ℕ} (e : ℕ) (D : ℝ) (hD : 0 < D)
    (M : Matrix (Fin d) (Fin d) ℝ) (hd : M.det ≠ 0) (hs : hessianSignature M = 0)
    (A : Principal.Frame) :
    0 < fiberDensity e D M A ∧ ∀ a : ℂ,
      (↑((2 * π : ℝ) ^ (-(e : ℝ) / 2)) : ℂ) *
        (a * star a * Complex.exp (Complex.I * π * ↑(hessianSignature M) / 4) *
          ↑(D / Real.sqrt |M.det|)) = ↑(‖A.coeff a‖ ^ 2 * fiberDensity e D M A) := by
  have p : 0 < density A.φ A.q := inv_pos.mpr (abs_pos.mpr A.reg)
  have r := A.pos
  have u := abs_pos.mpr hd
  constructor
  · unfold fiberDensity
    positivity
  intro a
  have norm : ‖A.coeff a‖ ^ 2 = ‖a‖ ^ 2 * (A.D * density A.φ A.q) := by
    simp only [Principal.Frame.coeff,Conversion.transition,norm_mul,mul_pow,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt r.le,Real.sq_sqrt p.le,
      Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
    ring
  rw [hs,norm]
  change _ * (a * (starRingEnd ℂ) a * _ * _) = _
  rw [Complex.mul_conj, ← Complex.sq_norm]
  unfold fiberDensity
  rw [mul_assoc (‖a‖ ^ 2),mul_div_cancel₀ _ (mul_pos r p).ne']
  simp
  ring

theorem signature_conditional : Expected.signature := by
  intro l n N Ω φ hp q hq hi ζ B K I
  have hf : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ φ p := by
    filter_upwards [hp.1.1.1.mem_nhds hq.1] with p h
    exact hp.1.2.1.contDiffAt (hp.1.1.1.mem_nhds h)
  let C : W l n N →L[ℝ] Space l n N := left.comp (ContinuousLinearMap.fst ℝ _ _)
  let R : W l n N →L[ℝ] Space l n N := right.comp (ContinuousLinearMap.snd ℝ _ _)
  let L : W l n N →L[ℝ] ℝ := ζ.comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let H := hess φ q
  have hs : ∀ x y, H x y = H y x := hf.self_of_nhds.isSymmSndFDerivAt (by simp)
  have form (x y : W l n N) :
      B x y = H (left x.1 + right x.2) (left y.1 + right y.2) -
        H (left x.1) (left y.1) := by
    unfold B mixedPhase
    simp only [map_add ζ]
    exact second hf (C + R) C L (ζ q.1.2) x y
  have sym (x y) : B x y = B y x := by rw [form,form,hs,hs (left x.1)]
  let F := fiberMap φ q
  have inj : Function.Injective F.flip := by
    apply (injective_iff_map_eq_zero _).2
    intro v hv
    have z (u : U l N) : H (right v) (left u) = 0 := by
      rw [hs]
      exact DFunLike.congr_fun hv u
    exact hi v (fun t => z (0,t)) (fun y => z (y,0))
  have sur := LinearMap.flip_injective_iff₂.mp inj
  have rk := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Subspace.dual_finrank_eq] at rk
  have du : finrank ℝ (U l N) = l + N := by simp [U,E,finrank_prod]
  have dv : finrank ℝ (V n N) = n + N := by simp [V,E,finrank_prod]
  rw [du,dv] at rk
  have test (u : U l N) (y : W l n N) : B (u,0) y = F u y.2 := by
    rw [form]
    simp only [map_zero,add_zero,map_add,add_sub_cancel_left]
    rfl
  have ker (w : W l n N) : w ∈ K ↔ w.2 = 0 ∧ F w.1 = 0 := by
    change B w = 0 ↔ _
    constructor
    · intro hw
      have h : w.2 = 0 := by
        apply inj
        rw [map_zero]
        apply LinearMap.ext
        intro u
        change F u w.2 = 0
        rw [← test u w,sym,hw]
        rfl
      refine ⟨h,?_⟩
      apply LinearMap.ext
      intro v
      change F w.1 v = 0
      rw [← test w.1 (0,v),show (w.1,0) = w by rw [← h],hw]
      rfl
    · rintro ⟨h,h'⟩
      apply ContinuousLinearMap.ext
      intro y
      rw [show w = (w.1,0) by rw [← h], test,h']
      rfl
  have ki : K ≤ I := fun w hw => ((ker w).mp hw).1
  have iso : ∀ w ∈ I, ∀ w' ∈ I, B w w' = 0 := by
    intro w hw y hy
    change w.2 = 0 at hw
    change y.2 = 0 at hy
    rw [form,hw,hy,map_zero,add_zero,add_zero,sub_self]
  let j := LinearMap.inl ℝ (U l N) (V n N)
  have ek : K = LinearMap.range (j.comp (LinearMap.ker F).subtype) := by
    ext w
    rw [ker]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨⟨w.1,h'⟩, Prod.ext rfl h.symm⟩
    · rintro ⟨u,rfl⟩
      exact ⟨rfl,u.property⟩
  have dk : finrank ℝ K = l - n := by
    have ij : Function.Injective j := LinearMap.inl_injective
    have ij' : Function.Injective (j.comp (LinearMap.ker F).subtype) := fun _ _ h => Subtype.ext (ij h)
    rw [ek,LinearMap.finrank_range_of_inj ij']
    omega
  have dq := K.finrank_quotient_add_finrank
  rw [show finrank ℝ (W l n N) = l + N + (n + N) by rw [finrank_prod,du,dv]] at dq
  have di : finrank ℝ (I.map K.mkQ) = n + N := by
    have eq : LinearMap.ker (K.mkQ.comp j) = LinearMap.ker F := by
      ext u
      rw [LinearMap.mem_ker,LinearMap.comp_apply,← LinearMap.mem_ker,Submodule.ker_mkQ,ker]
      exact and_iff_right rfl
    have r := (K.mkQ.comp j).finrank_range_add_finrank_ker
    rw [eq, LinearMap.range_comp,du] at r
    unfold I
    rw [LinearMap.ker_snd]
    unfold j at r
    omega
  refine ⟨ker,dk,ki,iso,di,by omega,?_⟩
  intro d T ht hc M hm
  obtain ⟨herm,det⟩ := regular B sym T ht hc M hm
  have dim := Submodule.finrank_add_eq_of_isCompl hc
  rw [LinearMap.finrank_range_of_inj ht,show finrank ℝ (E d) = d by simp [E],
    show finrank ℝ (W l n N) = l + N + (n + N) by rw [finrank_prod,du,dv]] at dim
  let P := (LinearMap.snd ℝ (U l N) (V n N)).comp T
  have r := P.finrank_range_add_finrank_ker
  rw [show finrank ℝ (E d) = d by simp [E]] at r
  have bound := (LinearMap.range P).finrank_le
  rw [dv] at bound
  have sig := balanced herm det (LinearMap.ker P) (by omega) (by
    intro x hx
    rw [hm]
    exact iso _ hx _ hx)
  exact ⟨det,sig,fun D hD => weight _ D hD M det sig⟩
end JointExpansions.AN19.Bolker

theorem _root_.«JointExpansions».«AN19».«Bolker».«signature» : _root_.«JointExpansions».«AN19».«Bolker».«Expected».«signature» :=
  @_root_.«JointExpansions».«AN19».«Bolker».«signature_conditional»
