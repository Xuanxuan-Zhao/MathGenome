import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.IntegerBessel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Bessel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C03_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C04_01
import MathGenome.Internal.HarmonicAnalysis01.AN06.Multipliers.Mihlin
import MathGenome.Internal.HarmonicAnalysis01.AN06.Multipliers.TemperedAgreement

/-! The first-order multipliers J⁻¹ and DᵢJ⁻¹ suffice for both inductions.
For the reverse estimate expand J² = I − Δ, putting one derivative on
the multiplier and the other on the input. All identities hold on the
tempered dual before choosing any Lᵖ representatives. -/

noncomputable section
open MeasureTheory AN06.Fourier.Tempered AN06.FunctionSpaces
open P102.U2.CZLpData (Exponent)
open P102.U4
open scoped ContDiff
namespace JointAnalysis.AN11.Integer
variable {d : ℕ}
open AN06.Multipliers
open scoped Nat
abbrev E := P102.Specs.U3.Euclidean
abbrev LP (d : ℕ) (p : Exponent) := Lp ℂ p.val (volume : Measure (E d))

/-- Restrict a smooth homogeneous symbol to the slice t = 1.
Scale each evaluation point onto the unit sphere in the product max norm.
The affine map used in the chain rule keeps its first coordinate positive. -/
private theorem scaledBound (g : ℝ × E d → ℂ)
    (hg : ContDiffOn ℝ ∞ g {0}ᶜ)
    (hscale : ∀ (r : ℝ), 0 < r → ∀ x, g (r, r • x) = g (1, x))
    (m : E d → ℂ) (hm : m.HasTemperateGrowth) (he : ∀ x, m x = g (1,x)) :
    (∃ A, Mihlin.SymbolBound m A) ∧ (∃ B : ℝ, ∀ x, ‖m x‖ ≤ B) := by
  let S := Metric.sphere (0 : ℝ × E d) 1
  have hs : S ⊆ ({0}ᶜ : Set (ℝ × E d)) := by
    intro z hz
    simp only [S, Metric.mem_sphere, dist_zero_right] at hz
    exact norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hu : UniqueDiffOn ℝ ({0}ᶜ : Set (ℝ × E d)) := isClosed_singleton.isOpen_compl.uniqueDiffOn
  let N := Mihlin.order d
  have hC (i : ℕ) : ∃ C : ℝ, ∀ z ∈ S, ‖iteratedFDerivWithin ℝ i g {0}ᶜ z‖ ≤ C :=
    (isCompact_sphere _ _).exists_bound_of_continuousOn
      ((hg.continuousOn_iteratedFDerivWithin (by simp) hu).mono hs)
  choose C hC using hC
  let K := ∑ i ∈ Finset.range (N+1), |C i|
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have bound (n : ℕ) (hn : n ≤ N) (x : E d) :
      ‖iteratedFDeriv ℝ n m x‖ ≤ (N ! : ℝ) * K * (max 1 ‖x‖)⁻¹ ^ n := by
    let r := (max 1 ‖x‖)⁻¹
    have hr : 0 < r := by unfold r; positivity
    let L : E d →L[ℝ] ℝ × E d := (0 : E d →L[ℝ] ℝ).prod (r • ContinuousLinearMap.id ℝ _)
    let f := fun y => (r, (0 : E d)) + L y
    have fe (y) : f y = (r, r • y) := by simp [f,L]
    have hf : ContDiff ℝ ∞ f := contDiff_const.add L.contDiff
    have hfx : f x ∈ S := by
      rw [fe, Metric.mem_sphere, dist_zero_right, Prod.norm_def, norm_smul, Real.norm_of_nonneg hr.le]
      conv_lhs => lhs; rw [← mul_one r]
      rw [← mul_max_of_nonneg _ _ hr.le, inv_mul_cancel₀ (by positivity : max 1 ‖x‖ ≠ 0)]
    have eq : m = g ∘ f := funext fun y => by rw [he, Function.comp_apply, fe, hscale r hr]
    rw [eq]
    refine (norm_iteratedFDeriv_comp_le' (D := r) (C := K) ?_ hu hg hf (by simp) x ?_ ?_).trans ?_
    · rintro _ ⟨y,rfl⟩
      rw [fe]
      exact fun h => hr.ne' (congrArg Prod.fst (show (r, r • y) = 0 from h))
    · intro i hi
      exact (hC i _ hfx).trans ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_range_succ_iff.mpr (hi.trans hn))))
    · intro i hi _
      have df : fderiv ℝ f = fun _ => L := funext fun y =>
        ((L.hasFDerivAt).const_add (r, (0 : E d))).fderiv
      rcases i with _ | _ | i
      · omega
      · rw [norm_iteratedFDeriv_one, df, pow_one]
        apply L.opNorm_le_bound hr.le
        intro y
        change ‖((0 : ℝ), r • y)‖ ≤ _
        simp [Prod.norm_def, norm_smul, Real.norm_of_nonneg hr.le, mul_nonneg hr.le (norm_nonneg y)]
      · rw [← norm_iteratedFDeriv_fderiv, df, iteratedFDeriv_succ_const]
        simp only [Pi.zero_apply, norm_zero]
        positivity
    · have hn' : (n ! : ℝ) ≤ N ! := by exact_mod_cast Nat.factorial_le hn
      change _ ≤ _ * _ * r ^ n
      gcongr
  refine ⟨⟨(N ! : ℝ) * K, (hm.1.of_le (by simp)).contDiffOn, ?_⟩,
    ⟨(N ! : ℝ) * K, fun x => by simpa using bound 0 (Nat.zero_le _) x⟩⟩
  intro n hn β x hx
  refine le_trans ?_ ((bound n hn x).trans ?_)
  · simpa [Function.comp_def, P102.U3.coordinateVector, OrthonormalBasis.norm_eq_one]
      using (iteratedFDeriv ℝ n m x).le_opNorm (P102.U3.coordinateVector ∘ β)
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    have := norm_pos_iff.mpr hx
    gcongr
    exact le_max_right _ _

open TemperedDistribution LineDeriv
abbrev T := AN06.Fourier.Tempered.Distribution
abbrev J (s : ℝ) : T d →L[ℂ] T d := besselPotential s
abbrev D (i : Fin d) (u : T d) : T d := ∂_{P102.U4.coordinateVector d i} u

def Acts (p : Exponent) (A : T d → T d) :=
  ∃ R : LP d p →L[ℂ] LP d p, ∀ f, regularLp (R f) = A (regularLp f)

private theorem first (p : Exponent) (L : ℝ × E d →L[ℝ] ℂ)
    (m : E d → ℂ) (hm : m.HasTemperateGrowth)
    (he : ∀ x, m x = L (1,x) * besselSymbol (-1) x) :
    Acts p (multiplier m) := by
  by_cases hd : 1 ≤ d
  · let q := fun z : ℝ × E d => z.1 ^ 2 + 4 * Real.pi ^ 2 * ‖z.2‖ ^ 2
    let g := fun z => L z * Complex.ofReal (q z ^ ((-1 : ℝ) / 2))
    have hq : ContDiff ℝ ∞ q :=
      (contDiff_fst.pow 2).add (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd))
    have hp (z) (hz : z ∈ ({0}ᶜ : Set (ℝ × E d))) : q z ≠ 0 := by
      unfold q
      by_cases h : z.1 = 0
      · have h' : z.2 ≠ 0 := fun e => hz (Prod.ext h e)
        positivity
      · positivity
    have hg : ContDiffOn ℝ ∞ g {0}ᶜ :=
      L.contDiff.contDiffOn.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hq.contDiffOn.rpow_const_of_ne hp))
    have scale (r : ℝ) (hr : 0 < r) (x : E d) : g (r, r • x) = g (1,x) := by
      have eq : q (r, r • x) = r ^ 2 * q (1,x) := by
        simp only [q,norm_smul, Real.norm_of_nonneg hr.le]; ring
      have eq' : (r, r • x) = r • ((1 : ℝ),x) := by simp [Prod.smul_mk]
      have pow : (r ^ 2) ^ ((-1 : ℝ) / 2) = r⁻¹ := by
        rw [← Real.rpow_natCast_mul hr.le]; norm_num; exact Real.rpow_neg_one r
      unfold g
      rw [eq, Real.mul_rpow (sq_nonneg _) (by unfold q; positivity), pow, eq',
        map_smul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
      have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      field_simp
    obtain ⟨⟨A,hA⟩, hb⟩ := scaledBound g hg scale m hm (fun x => by
      rw [he]; simp [g,q,besselSymbol,Specs.AN06.FunctionSpaces.besselSymbol])
    obtain ⟨_,h⟩ := Mihlin.mihlin d hd
    obtain ⟨_,ht,_,R,_,ha,_⟩ := h m A hA
    exact ⟨R p, TemperedAgreement.agreement hd p.one_lt p.lt_top hm hb ht (ha p)⟩
  · have : d = 0 := by omega
    subst d
    have e : m = fun _ => m 0 := funext fun x => congrArg m (Subsingleton.elim x 0)
    refine ⟨m 0 • ContinuousLinearMap.id ℂ _, fun f => ?_⟩
    change regularLp (m 0 • f) = fourierMultiplierCLM ℂ m _
    conv_rhs => rw [e, fourierMultiplierCLM_const]
    rw [map_smul]
    rfl

theorem actsJ (p : Exponent) : Acts p (J (d := d) (-1)) :=
  first p (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ _)) _
    (besselSymbol_hasTemperateGrowth d (-1)) (by intro x; simp)

def coord (i : Fin d) : E d → ℂ := fun x => ↑(inner ℝ x (coordinateVector d i))
theorem coordGrowth (i : Fin d) : (coord i).HasTemperateGrowth := by unfold coord; fun_prop

theorem actsD (p : Exponent) (i : Fin d) : Acts p (fun u => D i (J (-1) u)) := by
  let L := Complex.ofRealCLM.comp ((innerSL ℝ (coordinateVector d i)).comp
    (ContinuousLinearMap.snd ℝ ℝ (E d)))
  obtain ⟨R,hR⟩ := first p L (besselSymbol (-1) * coord i)
    ((besselSymbol_hasTemperateGrowth d _).mul (coordGrowth i)) (by
      intro x
      simp [coord,L,real_inner_comm, mul_comm])
  refine ⟨(2 * Real.pi * Complex.I) • R, fun f => ?_⟩
  unfold D
  dsimp only
  rw [smul_apply, map_smul, hR, lineDeriv_eq_fourierMultiplierCLM]
  exact congrArg (fun v : T d => (2 * Real.pi * Complex.I) • v)
    (fourierMultiplierCLM_fourierMultiplierCLM_apply
      (besselSymbol_hasTemperateGrowth d (-1)) (coordGrowth i) (regularLp f)).symm

theorem comm (s : ℝ) (i : Fin d) (u : T d) : D i (J s u) = J s (D i u) := by
  unfold D
  rw [lineDeriv_eq_fourierMultiplierCLM, lineDeriv_eq_fourierMultiplierCLM, map_smul]
  congr 1
  exact (fourierMultiplierCLM_fourierMultiplierCLM_apply
    (besselSymbol_hasTemperateGrowth d s) (coordGrowth i) u).trans (by
      rw [mul_comm]
      exact (fourierMultiplierCLM_fourierMultiplierCLM_apply
        (coordGrowth i) (besselSymbol_hasTemperateGrowth d s) u).symm)

theorem compose (s t : ℝ) (u : T d) : J s (J t u) = J (s+t) u :=
  DFunLike.congr_fun (besselPotential_comp d s t) u

theorem square (u : T d) : J 2 u = u - ∑ i, D i (D i u) := by
  have h : laplacian d u = ∑ i, D i (D i u) :=
    (TemperedDistribution.laplacianCLM_apply u).trans
      (TemperedDistribution.laplacian_eq_sum (EuclideanSpace.basisFun (Fin d) ℝ) u)
  rw [← h, laplacian_eq_multiplier]
  change multiplier (besselSymbol 2) u = _
  apply (AN06.Fourier.Tempered.fourier d).injective
  rw [multiplier_apply, ContinuousLinearEquiv.apply_symm_apply, map_sub, map_smul,
    multiplier_apply, ContinuousLinearEquiv.apply_symm_apply]
  apply DFunLike.ext
  intro ψ
  rw [multiply_apply]
  change _ = AN06.Fourier.Tempered.fourier d u ψ - (-(2 * (Real.pi : ℂ)) ^ 2) * multiply (fun ξ : E d => Complex.ofReal (‖ξ‖ ^ 2)) (AN06.Fourier.Tempered.fourier d u) ψ
  rw [multiply_apply, ← smul_eq_mul, ← map_smul, ← map_sub]
  congr 1
  apply SchwartzMap.ext
  intro x
  rw [schwartzMultiply_apply (besselSymbol_hasTemperateGrowth d _), sub_apply,
    smul_apply, schwartzMultiply_apply (by fun_prop : (fun ξ : E d => Complex.ofReal (‖ξ‖ ^ 2)).HasTemperateGrowth)]
  norm_num [besselSymbol, Specs.AN06.FunctionSpaces.besselSymbol]
  ring

theorem reconstruct (m : ℕ) (u : T d) :
    J (↑(m+1 : ℕ)) u = J (-1) (J m u) - ∑ i, D i (J (-1) (J m (D i u))) := by
  have h := congrArg (J (-1)) (square (J m u))
  rw [compose, compose] at h
  rw [Nat.cast_succ, show (m : ℝ) + 1 = -1 + 2 + m by ring, h, map_sub, map_sum]
  simp_rw [← comm]

def res (u : T d) : WholeTests d ℂ →L[ℂ] ℂ :=
  (show P102.Specs.U3.Tempered d from u).comp
    ⟨testToSchwartz d ℂ, (comparingTests d).1⟩

theorem res_inj : Function.Injective (res (d := d)) := by
  intro u v h
  apply DFunLike.ext
  exact congrFun ((comparingTests d).2.2.1.equalizer u.continuous v.continuous
    (funext fun ψ => DFunLike.congr_fun h ψ))

theorem resD (i : Fin d) (u : T d) :
    res (D i u) = distributionPartial {i} (res u) := by
  apply ContinuousLinearMap.ext
  intro ψ
  change D i u (testToSchwartz d ℂ ψ) = _
  unfold D
  rw [lineDerivOp_apply_apply]
  simp only [distributionPartial, Multiset.card_singleton, pow_one, Multiset.sort_singleton,
    smul_apply, smul_eq_mul, neg_one_mul, ContinuousLinearMap.comp_apply]
  rw [map_neg, neg_inj]
  change u _ = u (testToSchwartz d ℂ _)
  congr 1

def Rep (p : Exponent) (u : T d) (c : ℝ) :=
  ∃ f : LP d p, regularLp f = u ∧ ‖f‖ ≤ c

/-- A common bound for the individual weak derivative norms, including order zero.
The sum norm enters when passing to and from the finite Sobolev tuple. -/
def Weak (p : Exponent) (m : ℕ) (u : T d) (c : ℝ) :=
  ∀ α : MultiIndex d, α.card ≤ m →
    ∃ f : LP d p, res (regularLp f) = distributionPartial α (res u) ∧ ‖f‖ ≤ c

variable {p : Exponent} {m : ℕ} {u : T d} {c : ℝ}

theorem weak0 : Weak p 0 u c ↔ Rep p u c := by
  constructor
  · intro h
    obtain ⟨f,hf,hn⟩ := h 0 (by simp)
    rw [derivative_zero] at hf
    exact ⟨f,res_inj hf,hn⟩
  · rintro ⟨f,rfl,hn⟩ α hα
    have : α = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hα)
    subst α
    exact ⟨f,(derivative_zero _ _ _ _).symm,hn⟩

theorem weakSucc : Weak p (m+1) u c ↔ Weak p m u c ∧ ∀ i, Weak p m (D i u) c := by
  constructor
  · intro h
    refine ⟨fun α ha => h α (Nat.le_succ_of_le ha), fun i α ha => ?_⟩
    rw [resD, ← derivative_add]
    exact h _ (by simpa)
  · rintro ⟨h,k⟩ α ha
    induction α using Multiset.induction_on with
    | empty => exact h 0 (by simp)
    | cons i α _ =>
      rw [Multiset.card_cons] at ha
      have e := k i α (Nat.le_of_succ_le_succ ha)
      rw [resD, ← derivative_add, add_comm, Multiset.singleton_add] at e
      exact e

theorem step (d : ℕ) (p : Exponent) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (u : T d) (c : ℝ), Rep p u c →
    Rep p (J (-1) u) (K*c) ∧ ∀ i, Rep p (D i (J (-1) u)) (K*c) := by
  obtain ⟨R,hR⟩ := actsJ (d := d) p
  choose S hS using (fun i : Fin d => actsD p i)
  let K := ‖R‖ + ∑ i, ‖S i‖
  have hs : 0 ≤ ∑ i, ‖S i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨K,add_nonneg (norm_nonneg _) hs, ?_⟩
  rintro _ c ⟨f,rfl,hf⟩
  have aux (A : LP d p →L[ℂ] LP d p) (ha : ‖A‖ ≤ K) : ‖A f‖ ≤ K*c :=
    (A.le_opNorm f).trans (mul_le_mul ha hf (norm_nonneg _) ((norm_nonneg _).trans ha))
  exact ⟨⟨R f,hR f,aux R (le_add_of_nonneg_right hs)⟩, fun i =>
    ⟨S i f,hS i f,aux _ ((Finset.single_le_sum (f := fun j => ‖S j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (norm_nonneg _)))⟩⟩

theorem combine {v : Fin d → T d} (h : Rep p u c) (k : ∀ i, Rep p (v i) c) :
    Rep p (u - ∑ i, v i) ((1 + (d : ℝ))*c) := by
  obtain ⟨f,hf,nf⟩ := h
  choose g hg ng using k
  refine ⟨f - ∑ i, g i, by rw [map_sub, map_sum, hf]; simp_rw [hg], ?_⟩
  refine (norm_sub_le _ _).trans ((add_le_add nf ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun i _ => ng i)))).trans ?_)
  simp [add_mul]

theorem estimates (d m : ℕ) (p : Exponent) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (u : T d) (c : ℝ),
      (Weak p m u c → Rep p (J m u) (A*c)) ∧
      (Rep p (J m u) c → Weak p m u (B*c)) := by
  induction m with
  | zero =>
    refine ⟨1,1,zero_le_one,zero_le_one,fun u c => ?_⟩
    simp [weak0]
  | succ m ih =>
    obtain ⟨A,B,hA,hB,ih⟩ := ih
    obtain ⟨K,hK,h⟩ := step d p
    refine ⟨(1+d : ℝ)*K*A,B*K,by positivity,by positivity,fun u c => ⟨?_,?_⟩⟩
    · intro w
      obtain ⟨w0,wi⟩ := weakSucc.mp w
      rw [reconstruct, mul_assoc, mul_assoc]
      exact combine (h _ _ ((ih u c).1 w0)).1
        (fun i => (h _ _ ((ih (D i u) c).1 (wi i))).2 i)
    · intro a
      obtain ⟨a0,ai⟩ := h _ _ a
      have e : J (-1) (J (↑(m+1 : ℕ)) u) = J m u := by
        rw [compose,Nat.cast_succ,show -1 + ((m : ℝ) + 1) = m by ring]
      rw [e] at a0 ai
      rw [mul_assoc, weakSucc]
      refine ⟨(ih u _).2 a0, fun i => (ih (D i u) _).2 ?_⟩
      rw [← comm]
      exact ai i

abbrev DL (d : ℕ) (p : Exponent) := DomainLp (d := d) ℂ ⊤ p.val
abbrev W (d m : ℕ) (p : Exponent) := P102.U4.Sobolev (d := d) ℂ ⊤ m p.val

private theorem transport (p : Exponent) {μ ν : Measure (E d)} (h : μ = ν) :
    ∃ e : Lp ℂ p.val μ ≃ Lp ℂ p.val ν,
      ∀ f, ‖e f‖ = ‖f‖ ∧ (⇑(e f) : E d → ℂ) = ⇑f := by
  subst ν
  exact ⟨Equiv.refl _, fun f => ⟨rfl,rfl⟩⟩

theorem identify (d : ℕ) (p : Exponent) :
    ∃ e : DL d p ≃ LP d p, ∀ f, ‖e f‖ = ‖f‖ ∧
      res (regularLp (e f)) = regularDistribution ⊤ f ∧
      ∀ ψ : P102.Specs.U3.Test d, regularLp (e f) ψ = ∫ x, f x * ψ x := by
  obtain ⟨e,he⟩ := transport (d := d) p
    (show volume.restrict (↑(⊤ : TopologicalSpace.Opens (Space d)) : Set (Space d)) = volume by simp)
  refine ⟨e, fun f => ⟨(he f).1, ?_⟩⟩
  have h (ψ : P102.Specs.U3.Test d) : regularLp (e f) ψ = ∫ x, f x * ψ x := by
    rw [regularLp_apply, (he f).2]
    simp only [mul_comm]
  refine ⟨?_,h⟩
  apply ContinuousLinearMap.ext
  intro ψ
  change regularLp (e f) (testToSchwartz d ℂ ψ) = _
  rw [h, regularLp_pairing, lpTestPairing_eq_integral]
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  rfl

theorem fromW (w : W d m p) :
    ∃ u : T d, (∀ ψ : P102.Specs.U3.Test d, u ψ = ∫ x, sobolevUnderlying w x * ψ x) ∧
      Weak p m u ‖w‖ := by
  obtain ⟨e,he⟩ := identify d p
  refine ⟨_,(he (sobolevUnderlying w)).2.2, fun α ha => ?_⟩
  let a : SobolevIndex d m := ⟨α,ha⟩
  refine ⟨e (sobolevDerivative w a), ?_, ?_⟩
  · rw [(he _).2.1, (he _).2.1]
    exact (P102.U4.sobolev_derivative_distribution ⊤ m p.val w a).symm
  · rw [(he _).1, P102.U4.sobolev_norm]
    exact Finset.single_le_sum (f := fun i => ‖sobolevDerivative w i‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ a)

theorem toW (h : Weak p m u c) :
    ∃ w : W d m p, (∀ ψ : P102.Specs.U3.Test d, u ψ = ∫ x, sobolevUnderlying w x * ψ x) ∧
      ‖w‖ ≤ (Fintype.card (SobolevIndex d m) : ℝ) * c := by
  obtain ⟨e,he⟩ := identify d p
  have hh (α : MultiIndex d) (ha : α.card ≤ m) :
      ∃ f : DL d p, distributionPartial α (res u) = regularDistribution ⊤ f ∧ ‖f‖ ≤ c := by
    obtain ⟨g,hg,ng⟩ := h α ha
    obtain ⟨f,rfl⟩ := e.surjective g
    rw [(he f).2.1] at hg
    rw [(he f).1] at ng
    exact ⟨f,hg.symm,ng⟩
  obtain ⟨f,hf,_⟩ := hh 0 (by simp)
  rw [derivative_zero] at hf
  have hmem : f ∈ Set.range (@sobolevUnderlying d ℂ _ ⊤ m p.val _) := by
    rw [P102.U4.sobolev_range]
    intro α ha
    rw [← hf]
    exact ⟨_,(hh α ha).choose_spec.1⟩
  obtain ⟨w,rfl⟩ := hmem
  refine ⟨w,?_,?_⟩
  · rw [res_inj (hf.trans (he _).2.1.symm)]
    exact (he _).2.2
  · rw [P102.U4.sobolev_norm]
    calc
      _ ≤ ∑ _i : SobolevIndex d m, c := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨g,hg,ng⟩ := hh i.val i.property
        rw [hf] at hg
        rw [← P102.U4.sobolev_derivative_unique ⊤ m p.val w i g hg]
        exact ng
      _ = _ := by simp

end JointAnalysis.AN11.Integer

namespace JointAnalysis.AN11
open Integer

/-- AN11-C04-11, integer orders. The estimates use a common constant. -/
theorem integerBessel : Specs.JointAnalysis.AN11.integerBessel := by
  intro d m p
  obtain ⟨A,B,hA,hB,h⟩ := estimates d m p
  let N : ℝ := Fintype.card (SobolevIndex d m)
  let C := max 1 (max A (N * B))
  have ca : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have cb : N * B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_, ?_⟩
  · intro w
    obtain ⟨u,hu,hw⟩ := fromW w
    obtain ⟨f,hf,nf⟩ := (h u _).1 hw
    let v : Bessel.H (d := d) m p := ⟨u,f,hf⟩
    refine ⟨v,hu,?_⟩
    change Bessel.normH m p v ≤ C * ‖w‖
    rw [Bessel.normH_eq v f hf]
    exact nf.trans (mul_le_mul_of_nonneg_right ca (norm_nonneg _))
  · intro v
    obtain ⟨f,hf⟩ := v.property
    obtain ⟨w,hw,nw⟩ := toW ((h v.val ‖f‖).2 ⟨f,hf,le_rfl⟩)
    refine ⟨w,hw,?_⟩
    change ‖w‖ ≤ C * Bessel.normH m p v
    rw [Bessel.normH_eq v f hf]
    rw [← mul_assoc] at nw
    exact nw.trans (mul_le_mul_of_nonneg_right cb (norm_nonneg _))

end JointAnalysis.AN11
