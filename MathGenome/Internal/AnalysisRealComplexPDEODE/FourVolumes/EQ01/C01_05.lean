import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C01_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.PhaseChart
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.FinCases

noncomputable section
namespace FourVolumes.EQ01.C01_05
open Spatial.Spec Symbols.Spec Filter Topology Spec
open P102.U4 (coordinateVector)
variable {n N m : ℕ}

theorem nonuniform : Nonuniform := by
  constructor
  · intro x hx ξ h
    exact mul_pos hx.1 (sq_pos_of_ne_zero h)
  intro c hc
  obtain ⟨x,hx,h⟩ := exists_between (lt_min zero_lt_one hc)
  exact ⟨x, ⟨hx,(lt_min_iff.mp h).1⟩, by simpa using (lt_min_iff.mp h).2⟩

private lemma unitScale (M : Matrix (Fin N) (Fin N) ℂ) {c : ℂ} (hc : c ≠ 0) :
    IsUnit (c • M) ↔ IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.isUnit_iff_isUnit_det]
  simp [hc]

theorem solve : Solve := by
  intro n N m A p e
  have h : IsUnit (normal A p e) ↔ Noncharacteristic A p e :=
    unitScale _ (by simp)
  rw [← h]
  constructor
  · intro hu f r
    obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu (f - r)
    exact ⟨v,eq_sub_iff_add_eq.mp hv,fun w hw =>
      Matrix.mulVec_injective_iff_isUnit.mpr hu ((eq_sub_iff_add_eq.mpr hw).trans hv.symm)⟩
  intro hu
  rw [← Matrix.mulVec_injective_iff_isUnit, Function.Injective] at hu
  push Not at hu
  obtain ⟨v,w,hv,hw⟩ := hu
  exact ⟨v,w,hw,hv⟩

theorem quadratic : Quadratic := by
  intro n K inst A p e B t hs hn he
  constructor
  · rw [Noncharacteristic, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, isUnit_iff_ne_zero]
    intro h
    have h' := hs e
    rw [h,mul_zero] at h'
    exact he.ne' (Complex.ofReal_eq_zero.mp h'.symm)
  intro η hη
  have ht : t e ≠ 0 := by
    intro h
    exact (hn e (by intro he'; simp [he'] at he) h).not_ge he.le
  let a := B e e
  let b := B e η + B η e
  let c := B η η
  have expand (x : ℝ) : B (η + x • e) (η + x • e) = a * (x*x) + b*x + c := by
    simp [a,b,c,map_add]; ring
  let z := -(t η / t e)
  have hz : a * (z*z) + b*z + c < 0 := by
    rw [← expand]
    apply hn
    · intro h
      exact hη ⟨-z, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h⟩
    · simp [z,ht]
  have hd : 0 < discrim a b c := by
    unfold discrim
    have ha : 0 < a := he
    nlinarith [mul_neg_of_pos_of_neg ha hz, sq_nonneg (2*a*z+b)]
  let s := Real.sqrt (discrim a b c)
  have hs' : 0 < s := Real.sqrt_pos.mpr hd
  let r := (-b+s)/(2*a)
  let l := (-b-s)/(2*a)
  have hr : r ≠ l := by
    intro h
    have := (div_left_inj' (show (2:ℝ)*a ≠ 0 from mul_ne_zero two_ne_zero he.ne')).mp h
    linarith
  let f : Fin 2 → ℝ := fun i => if i = 0 then r else l
  have hf : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f,hr,hr.symm]
  refine ⟨⟨f,hf⟩, fun τ => ?_⟩
  rw [characteristicValue, hs, Complex.ofReal_eq_zero, expand,
    quadratic_eq_zero_iff (show a ≠ 0 from he.ne') (Real.mul_self_sqrt hd.le).symm]
  change τ = r ∨ τ = l ↔ ∃ i, f i = τ
  constructor
  · rintro (rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  rintro ⟨i,rfl⟩
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma cc (v : ℂ) : complexify v = v := by apply Complex.ext <;> simp [complexify]

theorem algebraic : Algebraic := by
  intro n N A p e u
  have hz (a : Index n 0) : a.2.val = 0 :=
    Multiset.card_eq_zero.mp (a.2.property.trans (Fin.eq_zero a.1 ▸ rfl))
  have hj (a : Index n 0) : jet 0 u p a = u p := by
    funext j
    unfold jet
    rw [hz a]
    simp [multiPartial,P201.multiPartial,P201Specs.multiPartial,P102.U4.multiPartial,
      P102.U4.partialWord]
  simp only [action,hj,normal,pow_zero,inv_one,one_smul,principalSymbol,degreeSymbol,
    Matrix.sum_mulVec, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hm : (A p a).map complexify = A p a := by ext i j : 1; exact cc _
  rw [hz a]
  simp [frequencyPower,hm,Fin.eq_zero a.1]

open private fp from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.PhaseChart
open Polynomial
private lemma polyWord (l : List (Fin n)) (e η : Space n) :
    ∃ P : ℂ[X], P.natDegree ≤ l.length ∧ P.coeff l.length = frequencyPower (↑l) e ∧
    ∀ t : ℝ, P.eval (t : ℂ) = frequencyPower (↑l) (η + t • e) := by
  induction l using List.reverseRec with
  | nil => exact ⟨1,by simp,by simp [frequencyPower],by simp [frequencyPower]⟩
  | append_singleton l i ih =>
    obtain ⟨P,h,c,v⟩ := ih
    simp only [List.length_append,List.length_singleton]
    refine ⟨C (Complex.I * η i) * P + C (Complex.I * e i) * P * X,
      natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (h.trans (Nat.le_succ _)))
        (natDegree_mul_le.trans (by rw [natDegree_X]; exact Nat.add_le_add_right ((natDegree_C_mul_le _ _).trans h) _)), ?_,fun t => ?_⟩
    · rw [coeff_add,coeff_mul_X,coeff_C_mul,coeff_C_mul,c,fp,
        natDegree_le_iff_coeff_eq_zero.mp h _ (by omega)]
      ring
    · rw [eval_add,eval_mul,eval_mul,eval_mul,eval_C,eval_C,eval_X,v,fp]
      simp; ring

theorem roots : Roots := by
  intro n m K inst A p e η
  constructor
  · intro c τ
    rw [characteristicValue,characteristicValue,add_smul,add_assoc,add_comm (c • e)]
  intro hn
  rw [Noncharacteristic,Matrix.isUnit_iff_isUnit_det,Matrix.det_fin_one,isUnit_iff_ne_zero] at hn
  have H (r : Index n m) : ∃ P : ℂ[X], P.natDegree ≤ r.1.val ∧
      P.coeff r.1.val = frequencyPower r.2.val e ∧
      ∀ t : ℝ, P.eval (t : ℂ) = frequencyPower r.2.val (η + t • e) := by
    simpa only [Multiset.length_sort,Multiset.sort_eq,r.2.property] using
      polyWord (r.2.val.sort (· ≤ ·)) e η
  choose P h using H
  let Q := ∑ r : Index n m with r.1.val = m,
    C ((Complex.I ^ m)⁻¹ * complexify (A p r 0 0)) * P r
  have hc : Q.coeff m = (Complex.I ^ m)⁻¹ * principalSymbol A p e 0 0 := by
    simp only [Q,finsetSum_coeff,coeff_C_mul,principalSymbol,degreeSymbol,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hc := (h r).2.1
    rw [show (P r).coeff m = (P r).coeff r.1.val from congrArg _ (Finset.mem_filter.mp hr).2.symm,hc]; ring
  refine ⟨Q,natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [hc]; exact mul_ne_zero (by simp) hn),hc,fun t => ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    simp only [Q,finsetSum_coeff,coeff_C_mul]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [natDegree_le_iff_coeff_eq_zero.mp (h r).1 k
      (lt_of_le_of_lt (Nat.le_of_lt_succ r.1.isLt) hk),mul_zero]
  · simp only [Q,eval_finsetSum,eval_mul,eval_C,characteristicValue,principalSymbol,
      degreeSymbol,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [(h r).2.2]; ring

private lemma lower (i : Fin n) (a : Index n m) (ha : a ≠ transverse m i) :
    a.2.val.count i < m := by
  by_contra! h
  obtain ⟨k,s⟩ := a
  change m ≤ s.val.count i at h
  have hl := Multiset.le_count_iff_replicate_le.mp h
  have he := Multiset.eq_of_le_of_card_le hl (by
    rw [Multiset.card_replicate,s.property]; exact Nat.le_of_lt_succ k.isLt)
  have hk : k = Fin.last m := Fin.ext (by
    have h' := congrArg Multiset.card he
    rw [Multiset.card_replicate,s.property] at h'
    exact h'.symm)
  subst k
  exact ha (congrArg (Sigma.mk (Fin.last m)) (Subtype.ext he.symm))

private lemma axisSymbol (B : Coefficients ℂ n N N m) (y : Space n) (i : Fin n) :
    principalSymbol B y (coordinateVector n i) = Complex.I ^ m • B y (transverse m i) := by
  unfold principalSymbol degreeSymbol
  rw [Finset.sum_eq_single (transverse m i)]
  · have hm : (B y (transverse m i)).map complexify = B y (transverse m i) := by
      ext j k : 1; exact cc _
    rw [hm]
    congr 1
    unfold frequencyPower
    rw [Finset.prod_eq_single i]
    · simp [transverse,Sym.replicate,coordinateVector]
    · intro j _ hj
      rw [Multiset.count_eq_zero.mpr (by change j ∉ Multiset.replicate m i; simp [Multiset.mem_replicate,hj]),pow_zero]
    · simp
  · intro a h ha
    have hm := (Finset.mem_filter.mp h).2
    have hex : ∃ j ∈ a.2.val, j ≠ i := by
      by_contra! he
      have hc := (Multiset.count_eq_card (a := i) (s := a.2.val)).mpr (fun j hj => (he j hj).symm)
      exact (lower i a ha).ne (hc.trans (a.2.property.trans hm))
    obtain ⟨j,hj,hne⟩ := hex
    have hz : frequencyPower a.2.val (coordinateVector n i) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [coordinateVector,hne]; exact hj
    rw [hz,zero_smul]
  · simp [transverse]

private lemma posReg (m : ℕ) : (↑(max m 1) : WithTop ℕ∞) ≠ 0 := by
  exact_mod_cast (show max m 1 ≠ 0 by omega)

private lemma chartData {φ : Space n → ℝ} {p : Space n} (h : RegularLevelAt m φ p) :
    ∃ (i : Fin n) (κ ι : Space n → Space n),
      (∀ x, κ x i = φ x) ∧ ContDiffAt ℝ (↑(max m 1)) κ p ∧
      ContDiffAt ℝ (↑(max m 1)) ι (κ p) ∧
      (∀ᶠ x in 𝓝 p, ι (κ x) = x) ∧ (∀ᶠ y in 𝓝 (κ p), κ (ι y) = y) := by
  have hex : ∃ i, gradient φ p i ≠ 0 := by
    by_contra! he
    exact h.2.2 (PiLp.ext he)
  obtain ⟨i,hi⟩ := hex
  let E := coordinateVector n i
  let L : Space n →L[ℝ] ℝ := EuclideanSpace.proj i
  let κ := fun x => x + (φ x - L x) • E
  have hk : ContDiffAt ℝ (↑(max m 1)) κ p :=
    contDiffAt_id.add ((h.2.1.sub L.contDiff.contDiffAt).smul contDiffAt_const)
  have he : L E = 1 := by simp [L,E,coordinateVector]
  have hcoord (x) : κ x i = φ x := by
    change L (x + (φ x - L x) • E) = φ x
    rw [map_add,map_smul,he,smul_eq_mul,mul_one]; ring
  let D := fderiv ℝ φ p
  have hd : HasFDerivAt κ ((ContinuousLinearMap.id ℝ (Space n)) + (D - L).smulRight E) p :=
    (hasFDerivAt_id p).add ((((h.2.1.differentiableAt (posReg m)).hasFDerivAt).sub
      L.hasFDerivAt).smul_const E)
  have hinj : Function.Injective (fderiv ℝ κ p).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change fderiv ℝ κ p v = 0 at hv
    rw [hd.fderiv] at hv
    change v + (D v - L v) • E = 0 at hv
    have hv' := congrArg L hv
    rw [map_add,map_smul,he,smul_eq_mul,mul_one,map_zero] at hv'
    have hdv : D v = 0 := by linarith
    have hvE : v = L v • E := by
      rw [hdv,zero_sub,neg_smul,← sub_eq_add_neg] at hv
      exact sub_eq_zero.mp hv
    have hzero := congrArg D hvE
    rw [hdv,map_smul,smul_eq_mul] at hzero
    have hl := (mul_eq_zero.mp hzero.symm).resolve_right (show D E ≠ 0 from hi)
    rw [hvE,hl,zero_smul]
  let F := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  have hf : HasFDerivAt κ (F : Space n →L[ℝ] Space n) p :=
    (hk.differentiableAt (posReg m)).hasFDerivAt
  exact ⟨i,κ,hk.localInverse hf (posReg m),hcoord,hk,hk.to_localInverse hf (posReg m),
    (hk.hasStrictFDerivAt' hf (posReg m)).eventually_left_inverse,
    (hk.hasStrictFDerivAt' hf (posReg m)).eventually_right_inverse⟩

theorem flatten : Flatten := by
  intro n N m A p φ h
  obtain ⟨i,κ,ι,hi,hκ,hι,hl,hr⟩ := chartData h
  have hk : ContDiffAt ℝ m κ p := hκ.of_le (by exact_mod_cast le_max_left m 1)
  obtain ⟨B,hB⟩ := PhaseChart.chartInverse A κ ι (fun _ => 1) (fun _ => 1)
  obtain ⟨ha,hs⟩ := hB p hl.self_of_nhds hk (fun _ _ => contDiffAt_const)
  have hp : PhaseChart.Spec.pull κ p (coordinateVector n i) = gradient φ p := by
    let L : Space n →L[ℝ] ℝ := EuclideanSpace.proj i
    have hc : L ∘ κ = φ := funext hi
    apply PiLp.ext
    intro j
    change _ = fderiv ℝ φ p (coordinateVector n j)
    rw [← hc,fderiv_comp p L.differentiableAt (hκ.differentiableAt (posReg m)),
      L.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply]
    simp [PhaseChart.Spec.pull,coordinateVector,L]
  have hb := hs (coordinateVector n i)
  rw [hp,Matrix.one_mul,Matrix.mul_one,axisSymbol] at hb
  have ht : B (κ p) (transverse m i) = normal A p (gradient φ p) := by
    rw [normal,← hb,inv_smul_smul₀ (by simp)]
  refine ⟨i,κ,ι,B,hi,hκ,hι,hl,hr,ht,lower i,fun u hu => ?_⟩
  have hu' := ha u hu
  simp only [Matrix.one_mulVec] at hu'
  rw [← ht]
  exact hu'.symm.trans (Finset.add_sum_erase Finset.univ (fun a => (B (κ p) a).mulVec (jet m u (κ p) a)) (Finset.mem_univ (transverse m i))).symm

private lemma kernelInclusion {φ ψ : Space n → ℝ} {p : Space n}
    (h : RegularLevelAt m φ p) (g : RegularLevelAt m ψ p)
    (he : ∀ᶠ x in 𝓝 p, φ x = 0 ↔ ψ x = 0) (v : Space n)
    (hv : fderiv ℝ φ p v = 0) : fderiv ℝ ψ p v = 0 := by
  obtain ⟨i,κ,ι,hi,hκ,hι,hl,hr⟩ := chartData h
  let E := coordinateVector n i
  let k := fun x => κ x - φ x • E
  have hk : k p = κ p := by simp [k,h.1]
  have dk := (hκ.differentiableAt (posReg m)).hasFDerivAt
  have df := (h.2.1.differentiableAt (posReg m)).hasFDerivAt
  have d : HasFDerivAt k (fderiv ℝ κ p - (fderiv ℝ φ p).smulRight E) p :=
    dk.sub (df.smul_const E)
  have ht : Tendsto k (𝓝 p) (𝓝 (κ p)) := hk ▸ d.continuousAt
  have hi' : ι (κ p) = p := hl.self_of_nhds
  have hu : Tendsto ι (𝓝 (κ p)) (𝓝 p) := by
    simpa only [hi'] using hι.continuousAt.tendsto
  have hz : (ψ ∘ ι) ∘ k =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [ht.eventually hr,(hu.comp ht).eventually he] with x hx hy
    apply hy.mp
    change φ (ι (k x)) = 0
    rw [← hi,hx]
    simp [k,hi,E,coordinateVector]
  have hy : (ψ ∘ ι) ∘ κ =ᶠ[𝓝 p] ψ := hl.mono fun x hx => congrArg ψ hx
  have dg : DifferentiableAt ℝ (ψ ∘ ι) (κ p) :=
    DifferentiableAt.comp _ (by rw [hi']; exact g.2.1.differentiableAt (posReg m))
      (hι.differentiableAt (posReg m))
  have dg' : DifferentiableAt ℝ (ψ ∘ ι) (k p) := by rwa [hk]
  rw [← hy.fderiv_eq,fderiv_comp p dg dk.differentiableAt]
  have zero := hz.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p dg' d.differentiableAt,hk,d.fderiv] at zero
  simpa [hv] using congrArg (fun L : Space n →L[ℝ] ℝ => L v) zero

variable {K : Type} [RCLike K]

theorem homogeneousSymbol (A : Coefficients K n N N m) (p e : Space n) (b : ℝ) :
    principalSymbol A p (b • e) = (b : ℂ)^m • principalSymbol A p e := by
  unfold principalSymbol degreeSymbol
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [smul_smul]
  congr 1
  have hs : ∑ j, a.2.val.count j = m :=
    (Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)).trans
      (a.2.property.trans (Finset.mem_filter.mp ha).2)
  have h (j : Fin n) : Complex.I * ((b • e) j : ℂ) = (b : ℂ) * (Complex.I * e j) := by
    simp; ring
  simp only [frequencyPower,h,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hs]

private lemma tangentTest (A : Coefficients K n N N m) {φ : Space n → ℝ} {p : Space n}
    (h : RegularLevelAt m φ p) :
    NoncharacteristicLevel A φ p ↔
      IntrinsicNoncharacteristic A p (LinearMap.ker (fderiv ℝ φ p).toLinearMap) := by
  let D := fderiv ℝ φ p
  have evalD (v : Space n) : D v = ∑ j, gradient φ p j * v j := by
    have hv : ∑ j, v j • coordinateVector n j = v := by
      simpa only [EuclideanSpace.basisFun_repr,coordinateVector] using
        (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
    conv => lhs; rw [← hv,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,smul_eq_mul,mul_comm]
  constructor
  · intro hn e he heT
    obtain ⟨i,hi⟩ : ∃ i, gradient φ p i ≠ 0 := by
      by_contra! he'
      exact h.2.2 (PiLp.ext he')
    let b := e i / gradient φ p i
    have hb : e = b • gradient φ p := by
      apply PiLp.ext
      intro j
      let c := gradient φ p j / gradient φ p i
      have hv : D (coordinateVector n j - c • coordinateVector n i) = 0 := by
        rw [map_sub,map_smul,smul_eq_mul]
        change gradient φ p j - c * gradient φ p i = 0
        simp [c,hi]
      have hh := heT _ hv
      simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib] at hh
      simp [coordinateVector] at hh
      change e j = b * gradient φ p j
      rw [sub_eq_zero.mp hh]
      unfold b c
      ring
    have hne : b ≠ 0 := by intro hz; rw [hz,zero_smul] at hb; exact he hb
    rw [hb,Noncharacteristic,homogeneousSymbol,unitScale _ (by simp [hne])]
    exact hn.2
  intro hn
  exact ⟨h,hn _ h.2.2 fun v hv => (evalD v).symm.trans hv⟩

theorem intrinsic : Intrinsic := by
  intro n N m K inst A p φ h
  refine ⟨tangentTest A h,fun ψ g he => ?_⟩
  have hk : LinearMap.ker (fderiv ℝ φ p).toLinearMap =
      LinearMap.ker (fderiv ℝ ψ p).toLinearMap := by
    ext v
    exact ⟨kernelInclusion h g he v,kernelInclusion g h (he.mono fun _ hx => hx.symm) v⟩
  rw [tangentTest A h,tangentTest A g,hk]

end FourVolumes.EQ01.C01_05
