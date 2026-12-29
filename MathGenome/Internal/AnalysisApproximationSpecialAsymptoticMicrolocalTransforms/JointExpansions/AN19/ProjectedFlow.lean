import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import MathGenome.Internal.ODEDynamics.D13Unified.Ch06.RegularPerturbation
import MathGenome.Internal.ODEDynamics.D13Unified.Ch11.Flowbox
import Mathlib.Topology.UnitInterval
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ProjectedFlow
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_03
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C04_04
noncomputable section
open TopologicalSpace Filter Topology Set
open scoped ContDiff
namespace JointExpansions.AN19.ProjectedFlow
open RealPrincipal.Geometry _root_.JointExpansions.AN19.Composition
open private cutoff cutoffSymbol from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_03
variable {n : ℕ} {U : Opens (E n)} {m : ℝ} {p : Phase n → ℝ}

lemma phaseOpen (U : Opens (E n)) : IsOpen (puncturedChart (U : Set (E n))) :=
  U.isOpen.prod (isOpen_ne_fun continuous_id continuous_const)

lemma weightSmooth (m : ℝ) {z : Phase n} (h : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (weight m) z :=
  (contDiffAt_snd.norm ℝ h).rpow_const_of_ne (norm_ne_zero_iff.mpr h)

lemma weightScale (m : ℝ) (z : Phase n) {r : ℝ} (hr : 0 < r) :
    weight m (z.1,r • z.2) = r ^ (1-m) * weight m z := by
  simp [weight,norm_smul,Real.norm_of_nonneg hr.le,Real.mul_rpow hr.le (norm_nonneg _)]

lemma grad_zero_prod {f g : E n → ℝ} {x : E n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (h : g x = 0) :
    gradient (fun y => f y * g y) x = f x • gradient g x := by
  simp [gradient, fderiv_fun_mul hf hg, h]

theorem rescaling_conditional : Expected.rescaling := by
  intro n U m p hp
  have pos (z : Phase n) (hz : z ∈ puncturedChart (U : Set (E n))) : 0 < weight m z :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr hz.2) _
  refine ⟨⟨(show ContDiffOn ℝ ∞ (weight m) (puncturedChart (U : Set (E n))) from
    fun z hz => (weightSmooth m hz.2).contDiffWithinAt).mul hp.1,?_⟩,?_,?_⟩
  · intro z hz r hr
    unfold reduced
    rw [weightScale m z hr,hp.2 z hz r hr,mul_mul_mul_comm,← Real.rpow_add hr,
      sub_add_cancel]
  · ext z
    change z ∈ puncturedChart (U : Set (E n)) ∧ weight m z * p z = 0 ↔ z ∈ puncturedChart (U : Set (E n)) ∧ p z = 0
    exact and_congr_right fun hz => by simp [(pos z hz).ne']
  intro z hz
  have hw := (weightSmooth m (show z.2 ≠ 0 from hz.1.2)).differentiableAt (by simp)
  have hd := (hp.1.contDiffAt ((phaseOpen U).mem_nhds hz.1)).differentiableAt (by simp)
  have e : principalHamiltonField (reduced m p) z = weight m z • principalHamiltonField p z := by
    have e₁ := grad_zero_prod (hw.comp z.2 (differentiableAt_const z.1 |>.prodMk differentiableAt_id))
      (hd.comp z.2 (differentiableAt_const z.1 |>.prodMk differentiableAt_id)) hz.2
    have e₂ := grad_zero_prod (hw.comp z.1 (differentiableAt_id.prodMk (differentiableAt_const z.2)))
      (hd.comp z.1 (differentiableAt_id.prodMk (differentiableAt_const z.2))) hz.2
    exact Prod.ext e₁ ((congrArg Neg.neg e₂).trans (smul_neg _ _).symm)
  refine ⟨pos z hz.1,e,not_congr ?_⟩
  rw [e]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨(weight m z)⁻¹ * c,?_⟩
    simpa [inv_smul_smul₀ (pos z hz.1).ne',Prod.smul_mk,smul_smul] using
      congrArg ((weight m z)⁻¹ • ·) hc
  · rintro ⟨c,hc⟩
    exact ⟨weight m z * c,by rw [hc,Prod.smul_mk,smul_zero,smul_smul]⟩

-- operators
lemma radialLower (l : ℝ) : ∃ c : ℝ, 0 < c ∧
    ∀ ξ : E n, 2 ≤ ‖ξ‖ → c * rho ξ ^ l ≤ ‖ξ‖ ^ l := by
  rcases le_total 0 l with hl|hl
  · refine ⟨(1/2 : ℝ)^l,by positivity,fun ξ h => ?_⟩
    have hρ : 0 ≤ rho ξ := Real.sqrt_nonneg _
    rw [← Real.mul_rpow (by norm_num) hρ]
    apply Real.rpow_le_rpow (by positivity) _ hl
    have e : rho ξ ≤ 2 * ‖ξ‖ := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    linarith
  · refine ⟨1,one_pos,fun ξ h => ?_⟩
    rw [one_mul]
    exact Real.rpow_le_rpow_of_nonpos (by linarith)
      (Real.le_sqrt_of_sq_le (by linarith)) hl

lemma weightOperator (U : Opens (E n)) (m : ℝ) :
    ∃ W : Kernel U, IsProperPsi (1-m) W ∧ IsClassicalPsi (1-m) W ∧
      HasPrincipal (1-m) W (weight m) ∧
      (∀ z ∈ puncturedChart (U : Set (E n)), KernelEllipticAt (1-m) W z) ∧
      ∃ a, HasLocalLeftSymbol U (1-m) W a ∧
        ∀ z, 2 ≤ ‖z.2‖ → a z = (weight m z : ℂ) := by
  obtain ⟨χ,hχ,_,hbig⟩ := cutoff n
  let w : Sym n := fun z => (weight m z : ℂ)
  have hw : HomogeneousOn U (1-m) w := by
    intro x _ ξ _ r hr
    simp [w,Complex.real_smul,weight,norm_smul,
      Real.norm_of_nonneg hr.le,Real.mul_rpow hr.le (norm_nonneg _)]
  have hd : ContDiffOn ℝ ∞ w ((U : Set _) ×ˢ {ξ | ξ ≠ 0}) :=
    fun z hz => (Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (weightSmooth m hz.2)).contDiffWithinAt
  let a := piece χ w
  have ha : IsSymbol U (1-m) a := cutoffSymbol U.isOpen hw hd hχ
  have hb (z : Phase n) (h : 2 ≤ ‖z.2‖) : a z = (weight m z : ℂ) := by
    simp [a,piece,w,hbig _ h]
  let f : ℕ → Sym n := fun j => if j = 0 then w else 0
  have hc : ClassicalExpansion U (1-m) a χ f := by
    refine ⟨ha,hχ,?_,?_⟩
    · rintro (_|j)
      · simpa [f] using And.intro hw hd
      · refine ⟨?_,?_⟩
        · intro x _ ξ _ r _
          simp [f]
        · simp only [f,ite_eq_right (Nat.succ_ne_zero j)]
          exact contDiffOn_const
    · intro N hN
      have e : remainderSym a χ f N = 0 := by
        funext z
        unfold remainderSym
        rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hN)]
        · simp [a,piece,f]
        · intro j _ hj
          simp [f,hj]
      rw [e]
      exact symbol_zero
  obtain ⟨b,hb'⟩ := ProperAction.cutoff U
  obtain ⟨W,_,hW,hL⟩ := ProperAction.quantize ha b hb'
  have hlocal : HasLocalLeftSymbol U (1-m) W a := ⟨W,⟨le_rfl,fun _ => rfl⟩,hL⟩
  refine ⟨W,hW,⟨hW.1,fun x hx => ⟨U,hx,a,hlocal,χ,f,hc⟩⟩,?_,?_,a,hlocal,hb⟩
  · intro x hx
    exact ⟨U,a,a,2,hx,hlocal,⟨ha,by rw [sub_self]; exact symbol_zero⟩,
      fun y _ ξ h => hb (y,ξ) h.le⟩
  intro z hz
  obtain ⟨c,hc',he⟩ := radialLower (n := n) (1-m)
  refine ⟨U,a,hlocal,ha,puncturedChart (U : Set (E n)),⟨⟨phaseOpen U,?_⟩,hz⟩,
    c,2,hc',by norm_num,?_⟩
  · intro y hy
    exact ⟨hy.1,hy.2,fun t ht => ⟨hy.1,smul_ne_zero ht.ne' hy.2⟩⟩
  · intro y _ hy
    rw [hb y hy,Complex.norm_real,weight,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact he _ hy

lemma productDual {W P Q : Kernel U} (h : ProperCalculus.ProductKernel W P Q)
    {A B} (ha : LocalMapping.DualAction P A) (hb : LocalMapping.DualAction W B) :
    LocalMapping.DualAction Q (B.comp A) := by
  obtain ⟨_,T,ht,he⟩ := h
  obtain ⟨S,hs,es⟩ := ha
  obtain ⟨R,hr,er⟩ := hb
  refine ⟨S.comp R,?_,fun u v => by simp only [ContinuousLinearMap.comp_apply,er,es]⟩
  intro u v
  rw [ContinuousLinearMap.comp_apply,he,hr,← hs,ht.1]
  unfold testPairing
  simp only [mul_comm]

set_option maxHeartbeats 800000 in
theorem reduction_conditional (wf : OperatorAction.Expected.wavefront) : Expected.reduction := by
  intro n U m P p hP cP _ hp
  obtain ⟨W,hW,cW,pW,eW,a,ha,ha'⟩ := weightOperator U m
  obtain ⟨Q,hQ,oQ,cQ,sQ⟩ := composition hW hP
  have eq : 1-m+m = 1 := sub_add_cancel _ _
  rw [eq] at oQ cQ sQ
  refine ⟨W,Q,hW,cW,pW,eW,hQ,oQ,cQ cW cP,?_,?_⟩
  · intro x hx
    obtain ⟨V,hxV,b,hb,χ,f,hf⟩ := cP.2 x hx
    have hVU : V ≤ U := by obtain ⟨_,⟨e,_⟩,_⟩ := hb; exact e
    have hav := restrict_local hVU ha
    obtain ⟨c,hc,_,hl,_⟩ := sQ V a b hav hb
    rw [eq] at hl
    obtain ⟨R,hR⟩ := hf.2.1.2.2
    have hpiece := piece_order hf 0
    simp only [Nat.cast_zero,sub_zero] at hpiece
    have hrem := rem_order hf 1
    rw [remainder_eq,Finset.sum_range_one,Nat.cast_one] at hrem
    have hprod := (C01_02.symbol_rules (local_symbol hav)).2.1 hpiece
    have herr := (C01_02.symbol_rules (local_symbol hav)).2.1 hrem
    rw [eq] at hprod
    rw [← add_sub_assoc,eq,mul_sub] at herr
    refine ⟨V,c,a * piece χ (f 0),max 2 R,hxV,hc,⟨hprod,?_⟩,?_⟩
    · simpa only [sub_add_sub_cancel] using symbol_add hl.2 herr
    intro y hy ξ hξ
    have hξ' : ξ ≠ 0 := norm_pos_iff.mp (by linarith [(max_lt_iff.mp hξ).1])
    have ef : f 0 (y,ξ) = (p (y,ξ) : ℂ) :=
      (hp y (hVU hy) ξ hξ' _).mp ⟨V,b,f 0,hy,hb,⟨χ,f,hf,fun _ _ _ _ => rfl⟩,rfl⟩
    rw [Pi.mul_apply,ha' (y,ξ) (max_lt_iff.mp hξ).1.le]
    simp [piece,hR _ (max_lt_iff.mp hξ).2,ef,reduced]
  · intro A hA
    obtain ⟨⟨B,hB⟩,act⟩ := wf hW
    refine ⟨B.comp A,productDual hQ hA hB,?_⟩
    intro u s
    obtain ⟨hs,ht,_⟩ := act B hB (s-m+1) (A u)
    rw [show s-m+1-(1-m) = s by ring] at hs
    exact ⟨hs.trans inter_subset_left,ht.trans inter_subset_left⟩

lemma projSmooth {z : Phase n} (h : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ cosphereProjection z :=
  contDiffAt_fst.prodMk (((contDiffAt_snd.norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul
    contDiffAt_snd)

lemma projScale (z : Phase n) {r : ℝ} (hr : 0 < r) :
    cosphereProjection (z.1,r • z.2) = cosphereProjection z := by
  simp [cosphereProjection,norm_smul,Real.norm_of_nonneg hr.le,mul_inv_rev,
    mul_smul,inv_smul_smul₀ hr.ne']

lemma projKernel {z : Phase n} (h : z.2 ≠ 0) (v : Phase n) :
    fderiv ℝ cosphereProjection z v = 0 ↔ ∃ c : ℝ, v = (0,c • z.2) := by
  constructor
  · intro hv
    let a : Phase n → ℝ := fun y => ‖y.2‖⁻¹
    have ha : DifferentiableAt ℝ a z :=
      ((contDiffAt_snd.norm ℝ h).inv (norm_ne_zero_iff.mpr h) :
        ContDiffAt ℝ ∞ a z).differentiableAt (by simp)
    have e := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk
      (ha.hasFDerivAt.smul (hasFDerivAt_snd))).fderiv
    change fderiv ℝ (fun y : Phase n => (y.1,a y • y.2)) z v = 0 at hv
    rw [show (fun y : Phase n => (y.1,a y • y.2)) = (fun y => (y.1,(a • Prod.snd) y)) from rfl,e] at hv
    have h₁ : v.1 = 0 := congrArg Prod.fst hv
    have h₂ : a z • v.2 + fderiv ℝ a z v • z.2 = 0 := congrArg Prod.snd hv
    have hn : a z ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr h)
    refine ⟨(a z)⁻¹ * (-fderiv ℝ a z v),Prod.ext h₁ ?_⟩
    change v.2 = _ • z.2
    rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_left h₂,inv_smul_smul₀ hn]
  · rintro ⟨c,rfl⟩
    let f : ℝ → Phase n := fun t => (z.1,t • z.2)
    have hf : HasDerivAt f (0,z.2) 1 := by
      simpa [f] using (hasDerivAt_const (1 : ℝ) z.1).prodMk ((hasDerivAt_id' (1 : ℝ)).smul_const z.2)
    have h1 : f 1 = z := by simp [f]
    have hd := ((projSmooth (z := f 1) (by rwa [h1])).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 1 hf
    have he : (fun _ : ℝ => cosphereProjection z) =ᶠ[𝓝 1] cosphereProjection ∘ f := by
      filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
      exact (projScale z ht).symm
    have hh := (hd.congr_of_eventuallyEq he).unique (hasDerivAt_const _ _)
    rw [h1] at hh
    rw [show ((0 : E n),c • z.2) = c • ((0 : E n),z.2) by simp [Prod.smul_mk],map_smul,hh,smul_zero]

lemma hamSmooth {z : Phase n} (hp : ContDiffAt ℝ ∞ p z) :
    ContDiffAt ℝ ∞ (principalHamiltonField p) z := by
  have h₁ : ContDiffAt ℝ ∞ (fun y : Phase n => fderiv ℝ (fun ξ => p (y.1,ξ)) y.2) z :=
    ContDiffAt.fderiv (f := fun y : Phase n => fun ξ => p (y.1,ξ))
      (hp.comp (z,z.2) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)) contDiffAt_snd (by simp)
  have h₂ : ContDiffAt ℝ ∞ (fun y : Phase n => fderiv ℝ (fun x => p (x,y.2)) y.1) z :=
    ContDiffAt.fderiv (f := fun y : Phase n => fun x => p (x,y.2))
      (hp.comp (z,z.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)) contDiffAt_fst (by simp)
  have hD : ContDiff ℝ ∞ (InnerProductSpace.toDual ℝ (E n)).symm :=
    (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearEquiv.contDiff
  exact (hD.contDiffAt.comp z h₁).prodMk (hD.contDiffAt.comp z h₂).neg

def dilation (r : ℝ) : Phase n →L[ℝ] Phase n :=
  (ContinuousLinearMap.fst ℝ (E n) (E n)).prod (r • ContinuousLinearMap.snd ℝ (E n) (E n))

lemma partial_right {z : Phase n} (h : DifferentiableAt ℝ p z) :
    fderiv ℝ (fun ξ => p (z.1,ξ)) z.2 =
      (fderiv ℝ p z).comp (ContinuousLinearMap.inr ℝ (E n) (E n)) :=
  (h.hasFDerivAt.comp (f := fun ξ => (z.1,ξ)) z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv

lemma partial_left {z : Phase n} (h : DifferentiableAt ℝ p z) :
    fderiv ℝ (fun x => p (x,z.2)) z.1 =
      (fderiv ℝ p z).comp (ContinuousLinearMap.inl ℝ (E n) (E n)) :=
  (h.hasFDerivAt.comp (f := fun x => (x,z.2)) z.1 (hasFDerivAt_prodMk_left z.1 z.2)).fderiv

lemma hamScale (hp : RealHomogeneousOn (puncturedChart (U : Set (E n))) 1 p)
    {z : Phase n} (hz : z ∈ puncturedChart (U : Set (E n))) {r : ℝ} (hr : 0 < r) :
    principalHamiltonField p (dilation r z) = dilation r (principalHamiltonField p z) := by
  let D : Phase n →L[ℝ] Phase n := dilation r
  have hd (y) (hy : y ∈ puncturedChart (U : Set (E n))) :=
    (hp.1.contDiffAt ((phaseOpen U).mem_nhds hy)).differentiableAt (by simp)
  have h := hd z hz
  have h' := hd (D z) ⟨hz.1,smul_ne_zero hr.ne' hz.2⟩
  have he : p ∘ D =ᶠ[𝓝 z] fun y => r * p y := by
    filter_upwards [(phaseOpen U).mem_nhds hz] with y hy
    change p (y.1,r • y.2) = _
    simpa only [Real.rpow_one] using hp.2 y hy r hr
  have eq := (h'.hasFDerivAt.comp z D.hasFDerivAt).unique
    ((h.hasFDerivAt.const_mul r).congr_of_eventuallyEq he)
  have e (y : Phase n) : fderiv ℝ p (D z) (D y) = r • fderiv ℝ p z y :=
    DFunLike.congr_fun eq y
  have e₁ : fderiv ℝ (fun ξ => p ((D z).1,ξ)) (D z).2 =
      fderiv ℝ (fun ξ => p (z.1,ξ)) z.2 := by
    rw [partial_right h',
        partial_right h]
    ext v
    have hv := e (0,v)
    rw [show D (0,v) = r • ((0 : E n),v) by simp [D,dilation,Prod.smul_mk],map_smul] at hv
    exact smul_right_injective ℝ hr.ne' hv
  have e₂ : fderiv ℝ (fun x => p (x,(D z).2)) (D z).1 =
      r • fderiv ℝ (fun x => p (x,z.2)) z.1 := by
    rw [partial_left h',
        partial_left h]
    ext v
    have hv := e (v,0)
    rw [show D (v,0) = (v,0) by simp [D,dilation]] at hv
    exact hv
  change principalHamiltonField p (D z) = (_,r • _)
  simp only [principalHamiltonField,gradient,e₁,e₂,map_smulₛₗ,starRingEnd_apply,star_trivial]
  exact Prod.ext rfl (smul_neg _ _).symm

theorem descent_conditional : Expected.descent := by
  intro n U q hq
  constructor
  · intro z hz
    exact ((projSmooth (z := z) hz.2).fderiv_right (m := ∞) (by simp) |>.clm_apply
      (hamSmooth (hq.1.contDiffAt ((phaseOpen U).mem_nhds hz)))).contDiffWithinAt
  intro z hz
  refine ⟨not_congr (projKernel hz.2 _),?_⟩
  intro r hr
  let D : Phase n →L[ℝ] Phase n := dilation r
  have h : cosphereProjection ∘ D = @cosphereProjection n := funext fun y => projScale y hr
  have hd := (projSmooth (z := D z) (smul_ne_zero hr.ne' hz.2)).differentiableAt (by simp)
  have he := (hd.hasFDerivAt.comp z D.hasFDerivAt).fderiv
  rw [h] at he
  change fderiv ℝ cosphereProjection (D z) (principalHamiltonField q (dilation r z)) = _
  rw [hamScale hq hz hr]
  exact (DFunLike.congr_fun he (principalHamiltonField q z)).symm

open D13Unified D13Unified.Ch06.StateDerivative Specs.D13Unified.Ch01.AutonomousParameters
section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
lemma derivRetract {f : X → Y} {g : Y → X} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (h : g ∘ f =ᶠ[𝓝 x] id) (u : X) :
    fderiv ℝ g (f x) (fderiv ℝ f x u) = u := by
  have he := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x hg hf,fderiv_id] at he
  exact DFunLike.congr_fun he u

omit [FiniteDimensional ℝ Y] in
lemma inverseSmooth (e : OpenPartialHomeomorph X Y)
    (h : ContDiffOn ℝ ∞ e e.source) (k : ContDiffOn ℝ 1 e.symm e.target) :
    ContDiffOn ℝ ∞ e.symm e.target := by
  let := FiniteDimensional.complete ℝ X
  intro y hy
  have hx := e.map_target hy
  have hs := h.contDiffAt (e.open_source.mem_nhds hx)
  have hd := hs.differentiableAt (by simp)
  have hi := (k.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hl : Function.LeftInverse (fderiv ℝ e.symm y) (fderiv ℝ e (e.symm y)) := by
    have h' : DifferentiableAt ℝ e.symm (e (e.symm y)) := by rwa [e.right_inv hy]
    have he := derivRetract hd h' (e.open_source.eventually_mem hx |>.mono fun _ hw => e.left_inv hw)
    rwa [e.right_inv hy] at he
  have hr : Function.RightInverse (fderiv ℝ e.symm y) (fderiv ℝ e (e.symm y)) :=
    derivRetract hi hd (e.open_target.eventually_mem hy |>.mono fun _ hw => e.right_inv hw)
  exact (e.contDiffAt_symm (f₀' := ContinuousLinearEquiv.equivOfInverse _ _ hl hr)
    hy hd.hasFDerivAt hs).contDiffWithinAt

def ode {S : Set X} (ho : IsOpen S) {v : X → X} (hv : ContDiffOn ℝ ∞ v S) :
    AutonomousODE X := ⟨S,ho,fun x => v x,continuousOn_iff_continuous_domRestrict.mp hv.continuousOn⟩

omit [FiniteDimensional ℝ X] in
lemma odeEval {S : Set X} (ho : IsOpen S) {v : X → X} (hv : ContDiffOn ℝ ∞ v S)
    {x : X} (hx : x ∈ S) : autonomousEvalValue (ode ho hv) x = v x := by
  simp [autonomousEvalValue,ode,hx]

lemma smoothBox {S : Set X} (ho : IsOpen S) {v : X → X} (hv : ContDiffOn ℝ ∞ v S)
    {x : X} (hx : x ∈ S) (hne : v x ≠ 0)
    (dim : Module.finrank ℝ X - 1 = Module.finrank ℝ Y) :
    ∃ (O : Set X) (V : Set (ℝ × Y)) (F : X → ℝ × Y) (G : ℝ × Y → X),
      IsOpen O ∧ x ∈ O ∧ O ⊆ S ∧ IsOpen V ∧ ContDiffOn ℝ ∞ F O ∧ ContDiffOn ℝ ∞ G V ∧
      (∀ y ∈ O, F y ∈ V ∧ G (F y) = y ∧ fderiv ℝ F y (v y) = (1,0)) ∧
      ∀ w ∈ V, G w ∈ O ∧ F (G w) = w := by
  let A := ode ho hv
  have hA : ContDiffOn ℝ ∞ (autonomousEvalValue A) A.domain :=
    hv.congr fun _ h => odeEval ho hv h
  have h1 : ContDiffOn ℝ 1 (autonomousEvalValue A) A.domain := hA.of_le (by simp)
  obtain ⟨b⟩ := Ch11.Flowbox.flowbox 1 le_rfl A (by simpa using h1) x hx
    (by rw [odeEval ho hv hx]; exact hne)
  let H := Fin (Module.finrank ℝ X - 1) → ℝ
  let L : H ≃L[ℝ] Y := (LinearEquiv.ofFinrankEq H Y (by simp [H,dim])).toContinuousLinearEquiv
  let T := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr L
  let e := b.coord
  have he : ContDiffOn ℝ ∞ e e.source := by
    apply contDiffOn_infty.mpr
    intro k
    have hR := Ch11.Flow.flow_regularity (k+1) (by omega) A (hA.of_le (by simp))
    let c : ℝ × H → ℝ × X := fun w => (w.1,x+b.frame (0,w.2))
    have hc : ContDiff ℝ k c :=
      contDiff_fst.prodMk (contDiff_const.add (b.frame.contDiff.comp
        (contDiff_const.prodMk contDiff_snd)))
    exact ((hR.2.1.of_le (show (k : WithTop ℕ∞) ≤ ↑(k+1 : ℕ) by exact_mod_cast Nat.le_succ k)).comp
      hc.contDiffOn b.flow_domain).congr b.formula
  have hi := inverseSmooth e he (by simpa using b.inverse_regular)
  refine ⟨e.target,T.symm ⁻¹' e.source,T ∘ e.symm,e ∘ T.symm,e.open_target,b.target_point,
    b.target_domain,e.open_source.preimage T.symm.continuous,T.contDiff.comp_contDiffOn hi,
    he.comp T.symm.contDiff.contDiffOn (fun _ h => h),?_,?_⟩
  · intro y hy
    have hw := e.map_target hy
    have hd := (he.contDiffAt (e.open_source.mem_nhds hw)).differentiableAt (by simp)
    have hd' := (hi.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
    refine ⟨by simpa using hw,by simp [e.right_inv hy],?_⟩
    have hvel : fderiv ℝ e (e.symm y) (1,0) = v y := by
      have hb := b.velocity _ hw
      change fderiv ℝ e (e.symm y) (1,0) = autonomousEvalValue A (e (e.symm y)) at hb
      rwa [e.right_inv hy,odeEval ho hv (b.target_domain hy)] at hb
    have hd'' : DifferentiableAt ℝ e.symm (e (e.symm y)) := by rwa [e.right_inv hy]
    have hinv := derivRetract hd hd''
      (e.open_source.eventually_mem hw |>.mono fun _ hh => e.left_inv hh) (1,0)
    rw [e.right_inv hy,hvel] at hinv
    rw [fderiv_comp _ T.differentiableAt hd',ContinuousLinearMap.comp_apply,hinv]
    rw [T.hasFDerivAt.fderiv]
    simp [T]
  · intro w hw
    exact ⟨e.map_source hw,by simp [e.left_inv (show T.symm w ∈ e.source from hw)]⟩
end

abbrev Trans (n : ℕ) := Fin (Module.finrank ℝ (E n) - 1) → ℝ
abbrev Slice (n : ℕ) := E n × Trans n
abbrev Frame (n : ℕ) := (ℝ × Trans n) ≃L[ℝ] E n

variable (A : Frame n)
def height (z : Phase n) := (A.symm z.2).1
def ray (z : Phase n) : Slice n := (z.1,(height A z)⁻¹ • (A.symm z.2).2)
def liftRay (y : Slice n) : Phase n := (y.1,A (1,y.2))
def unitRay (y : Slice n) := cosphereProjection (liftRay A y)

lemma heightSmooth : ContDiff ℝ ∞ (height A) := (A.symm.contDiff.comp contDiff_snd).fst
lemma heightScale (z : Phase n) (r : ℝ) :
    height A (dilation r z) = r * height A z := by
  change (A.symm (r • z.2)).1 = _
  rw [map_smul]
  rfl

lemma raySmooth {z : Phase n} (h : 0 < height A z) : ContDiffAt ℝ ∞ (ray A) z :=
  contDiffAt_fst.prodMk (((heightSmooth A).contDiffAt.inv h.ne').smul
    (A.symm.contDiff.comp contDiff_snd).snd.contDiffAt)

lemma rayScale (z : Phase n) {r : ℝ} (hr : 0 < r) :
    ray A (dilation r z) = ray A z := by
  unfold ray
  rw [heightScale]
  change (z.1,_ • (A.symm (r • z.2)).2) = _
  rw [map_smul,Prod.smul_snd,mul_inv_rev,mul_smul,inv_smul_smul₀ hr.ne']

lemma liftSmooth : ContDiff ℝ ∞ (liftRay A) :=
  contDiff_fst.prodMk (A.contDiff.comp (contDiff_const.prodMk contDiff_snd))

lemma liftNe (y : Slice n) : (liftRay A y).2 ≠ 0 := by
  simp [liftRay]

lemma unitSmooth : ContDiff ℝ ∞ (unitRay A) := by
  rw [contDiff_iff_contDiffAt]
  exact fun y => (projSmooth (z := liftRay A y) (liftNe A y)).comp y (liftSmooth A).contDiffAt

lemma lift_inv {z : Phase n} (h : 0 < height A z) :
    liftRay A (ray A z) = dilation (height A z)⁻¹ z := by
  refine Prod.ext rfl (A.symm.injective ?_)
  change A.symm (A (1,(height A z)⁻¹ • (A.symm z.2).2)) = A.symm ((height A z)⁻¹ • z.2)
  rw [A.symm_apply_apply,map_smul]
  exact Prod.ext (inv_mul_cancel₀ h.ne').symm rfl

lemma unit_inv {z : Phase n} (h : 0 < height A z) :
    unitRay A (ray A z) = cosphereProjection z := by
  unfold unitRay
  rw [lift_inv A h]
  exact projScale z (inv_pos.mpr h)

lemma ray_unit (y : Slice n) :
    ray A (unitRay A y) = y ∧ 0 < height A (unitRay A y) ∧ ‖(unitRay A y).2‖ = 1 := by
  have h := norm_pos_iff.mpr (liftNe A y)
  have e : unitRay A y = dilation ‖(liftRay A y).2‖⁻¹ (liftRay A y) := rfl
  rw [e,rayScale A _ (inv_pos.mpr h),heightScale]
  refine ⟨by simp [ray,height,liftRay],?_,?_⟩
  · simp [height,liftRay]
  · change ‖‖(liftRay A y).2‖⁻¹ • (liftRay A y).2‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h.ne']

def sliceField (q : Phase n → ℝ) (y : Slice n) :=
  fderiv ℝ (ray A) (liftRay A y) (principalHamiltonField q (liftRay A y))

lemma rayPush (hp : RealHomogeneousOn (puncturedChart (U : Set (E n))) 1 p)
    {z : Phase n} (hz : z ∈ puncturedChart (U : Set (E n))) (h : 0 < height A z) :
    fderiv ℝ (ray A) z (principalHamiltonField p z) = sliceField A p (ray A z) := by
  let r := (height A z)⁻¹
  have hr : 0 < r := inv_pos.mpr h
  have hd := (raySmooth A (z := dilation r z) (by rw [heightScale]; exact mul_pos hr h)).differentiableAt (by simp)
  have e := (hd.hasFDerivAt.comp z (dilation r).hasFDerivAt).fderiv
  rw [show ray A ∘ dilation r = ray A from funext fun w => rayScale A w hr] at e
  unfold sliceField
  rw [lift_inv A h,hamScale hp hz hr]
  exact DFunLike.congr_fun e _

lemma rayOpen {S : Set (Phase n)} (hs : ConicPhaseOpen U S) {O : Set (Slice n)}
    (ho : IsOpen O) :
    ConicPhaseOpen U {w | w ∈ S ∧ 0 < height A w ∧ ray A w ∈ O} := by
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,fun _ h => hs.2.1 h.1,?_⟩
  · intro w hw
    exact inter_mem (hs.1.mem_nhds hw.1) (inter_mem
      ((heightSmooth A).continuous.continuousAt (Ioi_mem_nhds hw.2.1))
      ((raySmooth A hw.2.1).continuousAt (ho.mem_nhds hw.2.2)))
  · intro w hw r hr
    refine ⟨hs.2.2 w hw.1 r hr,?_,?_⟩
    · change 0 < height A (dilation r w)
      rw [heightScale]
      exact mul_pos hr hw.2.1
    · change ray A (dilation r w) ∈ O
      rw [rayScale A w hr]; exact hw.2.2

set_option maxHeartbeats 800000 in
theorem box_conditional : Expected.box := by
  intro n U q hq S hs z hz hn
  have hz' := hs.2.1 hz
  obtain ⟨A,hA⟩ := Ch11.Flowbox.exists_frame z.2 (show z.2 ≠ 0 from hz'.2)
  have hzA : 0 < height A z := by
    change 0 < (A.symm z.2).1
    rw [← hA,A.symm_apply_apply]
    exact one_pos
  let D := liftRay A ⁻¹' S
  have hD : IsOpen D := hs.1.preimage (liftSmooth A).continuous
  have hDz : ray A z ∈ D := by
    change liftRay A (ray A z) ∈ S
    rw [lift_inv A hzA]
    exact hs.2.2 z hz _ (inv_pos.mpr hzA)
  have hd : ContDiffOn ℝ ∞ (sliceField A q) D := by
    intro y hy
    have h₁ : 0 < height A (liftRay A y) := by simp [height,liftRay]
    have h₂ := hq.1.contDiffAt ((phaseOpen U).mem_nhds (hs.2.1 hy))
    exact (((raySmooth A h₁).fderiv_right (m := ∞) (by simp)).clm_apply
      (hamSmooth h₂) |>.comp y (liftSmooth A).contDiffAt).contDiffWithinAt
  have hv : sliceField A q (ray A z) ≠ 0 := by
    intro he
    rw [← rayPush A hq hz' hzA] at he
    have heq : unitRay A ∘ ray A =ᶠ[𝓝 z] cosphereProjection := by
      filter_upwards [(heightSmooth A).continuous.continuousAt (Ioi_mem_nhds hzA)] with y hy
      exact unit_inv A hy
    have hf := heq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z ((unitSmooth A).differentiable (by simp) _) ((raySmooth A hzA).differentiableAt (by simp))] at hf
    apply ((descent_conditional hq).2 z hz').1.mpr hn
    unfold projectedHamiltonField
    rw [← hf,ContinuousLinearMap.comp_apply,he,map_zero]
  have dim : Module.finrank ℝ (Slice n) - 1 = Module.finrank ℝ (E (2*n-2)) := by
    simp [Slice,Trans,E,Module.finrank_prod]
    omega
  obtain ⟨O,V,F,G,ho,hoZ,hoD,hV,hF,hG,left,right⟩ := smoothBox hD hd hDz hv dim
  let W := {w | w ∈ S ∧ 0 < height A w ∧ ray A w ∈ O}
  have hw : ConicPhaseOpen U W := rayOpen A hs ho
  refine ⟨W,⟨hz,hzA,hoZ⟩,fun _ h => h.1,V,F ∘ ray A,hw,hV,
    ⟨hq.1.mono hw.2.1,fun w h => hq.2 w (hw.2.1 h)⟩,?_,?_,?_,?_,unitRay A ∘ G,
    (unitSmooth A).comp_contDiffOn hG,?_,?_⟩
  · exact hF.comp (fun w h => (raySmooth A h.2.1).contDiffWithinAt) (fun _ h => h.2.2)
  · exact fun _ h => (left _ h.2.2).1
  · intro w _ r hr
    exact congrArg F (rayScale A w hr)
  · intro w h
    rw [fderiv_comp w ((hF.contDiffAt (ho.mem_nhds h.2.2)).differentiableAt (by simp))
      ((raySmooth A h.2.1).differentiableAt (by simp)),ContinuousLinearMap.comp_apply,
      rayPush A hq (hw.2.1 h) h.2.1]
    exact (left _ h.2.2).2.2
  · intro v h
    obtain ⟨hO,hg⟩ := right v h
    obtain ⟨er,eh,en⟩ := ray_unit A (G v)
    have hu : unitRay A (G v) ∈ S :=
      hs.2.2 _ (hoD hO) _ (inv_pos.mpr (norm_pos_iff.mpr (liftNe A _)))
    exact ⟨⟨hu,eh,er.symm ▸ hO⟩,en,(congrArg F er).trans hg⟩
  · intro w h
    exact (congrArg (unitRay A) (left _ h.2.2).2.1).trans (unit_inv A h.2.1)

lemma ambientFlow {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {S : Set X} (ho : IsOpen S) {v : X → X} (hv : ContDiffOn ℝ ∞ v S)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → X}
    (hγ : ∀ t ∈ Icc a b, γ t ∈ S ∧ HasDerivWithinAt γ (v (γ t)) (Icc a b) t) :
    ∃ (D : Set (ℝ × X)) (f : ℝ × X → X), IsOpen D ∧ ContinuousOn f D ∧
      (∀ t ∈ Icc a b, (t,γ a) ∈ D ∧ f (t,γ a) = γ t) ∧
      (∀ x, (a,x) ∈ D → f (a,x) = x) ∧
      ∀ t x, (t,x) ∈ D → f (t,x) ∈ S ∧ HasDerivAt (fun r => f (r,x)) (v (f (t,x))) t := by
  let F := ode ho hv
  have hF : ContDiffOn ℝ 1 F.eval F.domain :=
    (hv.congr (f₁ := F.eval) (fun _ h => odeEval ho hv h)).of_le (by simp)
  have hr := Ch11.Flow.flow_regularity 1 le_rfl F (by simpa using! hF)
  let c : ℝ × X → ℝ × X := fun z => (z.1-a,z.2)
  have hc : Continuous c := (continuous_fst.sub continuous_const).prodMk continuous_snd
  let f := fun z : ℝ × X => flow F (z.1-a) z.2
  refine ⟨c ⁻¹' flowDomain F,f,hr.1.preimage hc,
    hr.2.1.continuousOn.comp hc.continuousOn (fun _ h => h),?_,?_,?_⟩
  · let δ : ℝ → X := fun s => γ (s+a)
    have hm : MapsTo (fun s => s+a) (Icc 0 (b-a)) (Icc a b) :=
      fun s hs => ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hh (s) (hs : s ∈ Icc 0 (b-a)) :
        HasDerivWithinAt δ (v (δ s)) (Icc 0 (b-a)) s := by
      simpa [δ,Function.comp_def] using (hγ _ (hm hs)).2.scomp s
        ((hasDerivAt_id' s).add_const a).hasDerivWithinAt hm
    have h0 : (0 : ℝ) ∈ Icc 0 (b-a) := left_mem_Icc.mpr (sub_nonneg.mpr hab)
    have ref := Ch06.RegularPerturbation.compact_reference F.toODE
      (F.locallyLipschitzInState_of_contDiffOn hF) h0 (x := δ)
      ⟨h0.2,fun s hs => (hh s hs).continuousWithinAt,fun s hs => (hγ _ (hm hs)).1,
        fun s hs => by
          rw [AutonomousODE.toODE_eval]
          have he : F.eval (δ s) = v (δ s) := odeEval ho hv (hγ _ (hm hs)).1
          rw [he]; exact hh s hs⟩
    rw [show δ 0 = γ a by simp [δ]] at ref
    intro t ht
    have ht' : t-a ∈ Icc 0 (b-a) := ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 _⟩
    exact ⟨⟨(hγ _ (left_mem_Icc.mpr hab)).1,ref.1 ht'⟩,
      (ref.2 ht').trans (by simp [δ])⟩
  · intro x hx
    change flow F (a-a) x = x
    rw [sub_self]
    exact (Ch11.Flow.flow_zero F hF x hx.1).2
  · intro t x hx
    have hy : f (t,x) ∈ S := hr.2.2 (c (t,x)) hx
    refine ⟨hy,?_⟩
    have h := (flow_ivp F hF (ξ := x) hx.1).1.2.2 (t-a) hx.2
    rw [AutonomousODE.toODE_eval] at h
    have he : F.eval (flow F (t-a) x) = v (f (t,x)) := odeEval ho hv hy
    rw [he] at h
    simpa only [one_smul] using! h.scomp t ((hasDerivAt_id' t).sub_const a)

lemma projectVelocity (hp : RealHomogeneousOn (puncturedChart (U : Set (E n))) 1 p)
    {z : Phase n} (hz : z ∈ puncturedChart (U : Set (E n))) :
    fderiv ℝ cosphereProjection z (dilation ‖z.2‖ (projectedHamiltonField p z)) =
      projectedHamiltonField p (cosphereProjection z) := by
  have h := norm_pos_iff.mpr (show z.2 ≠ 0 from hz.2)
  let y := cosphereProjection z
  have hy : y ∈ puncturedChart (U : Set (E n)) := ⟨hz.1,smul_ne_zero (inv_pos.mpr h).ne' hz.2⟩
  have heq : cosphereProjection ∘ @cosphereProjection n =ᶠ[𝓝 z] cosphereProjection := by
    filter_upwards [(phaseOpen U).mem_nhds hz] with w hw
    exact projScale w (inv_pos.mpr (norm_pos_iff.mpr hw.2))
  have dp := (projSmooth (z := z) hz.2).differentiableAt (by simp)
  have dy : DifferentiableAt ℝ cosphereProjection y :=
    (projSmooth (z := y) hy.2).differentiableAt (by simp)
  have h1 := heq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z dy dp] at h1
  have h2 : (↑(dilation ‖z.2‖ (n := n)) : Phase n → Phase n) y = z := by
    change (z.1,‖z.2‖ • ‖z.2‖⁻¹ • z.2) = z
    rw [smul_inv_smul₀ h.ne']
  have h3 : fderiv ℝ cosphereProjection y (projectedHamiltonField p z) =
      projectedHamiltonField p z := DFunLike.congr_fun h1 (principalHamiltonField p z)
  have h4 : projectedHamiltonField p y = projectedHamiltonField p z :=
    ((descent_conditional hp).2 z hz).2 _ (inv_pos.mpr h)
  have h5 : fderiv ℝ cosphereProjection z (dilation ‖z.2‖ (projectedHamiltonField p z)) =
      projectedHamiltonField p z := by
    have h6 : cosphereProjection ∘ dilation ‖z.2‖ = @cosphereProjection n :=
      funext fun w => projScale w h
    have h7 : DifferentiableAt ℝ cosphereProjection (dilation ‖z.2‖ y) := by rwa [h2]
    have h8 := (h7.hasFDerivAt.comp y (dilation ‖z.2‖).hasFDerivAt).fderiv
    rw [h6,h2] at h8
    -- The base component is unchanged by fiber dilation.
    exact (DFunLike.congr_fun h8 (projectedHamiltonField p z)).symm.trans h3
  exact h5.trans h4.symm

lemma unitProj {z : Phase n} (h : ‖z.2‖ = 1) : cosphereProjection z = z := by
  simp [cosphereProjection,h]

lemma projectedFlow {q : Phase n → ℝ}
    (hq : RealHomogeneousOn (puncturedChart (U : Set (E n))) 1 q)
    {a b d : ℝ} (hab : a ≤ b) {γ : ℝ → Phase n} (hγ : Trajectory U q d γ (Icc a b)) :
    ∃ (D : Set (ℝ × Phase n)) (f : ℝ × Phase n → Phase n), IsOpen D ∧ ContinuousOn f D ∧
      (∀ t ∈ Icc a b, (t,γ a) ∈ D ∧ f (t,γ a) = γ t) ∧
      (∀ x, (a,x) ∈ D → ‖x.2‖ = 1 → f (a,x) = x) ∧
      ∀ t x, (t,x) ∈ D → (f (t,x)).1 ∈ U ∧ ‖(f (t,x)).2‖ = 1 ∧
        HasDerivAt (fun r => f (r,x)) (d • projectedHamiltonField q (f (t,x))) t := by
  let v : Phase n → Phase n := fun z => d • dilation ‖z.2‖ (projectedHamiltonField q z)
  have hv : ContDiffOn ℝ ∞ v (puncturedChart (U : Set (E n))) := by
    intro z hz
    have h := (descent_conditional hq).1.contDiffAt ((phaseOpen U).mem_nhds hz)
    exact (contDiffAt_const (c := d) |>.smul (h.fst.prodMk
      ((contDiffAt_snd.norm ℝ hz.2).smul h.snd))).contDiffWithinAt
  have hg (t) (ht : t ∈ Icc a b) :
      γ t ∈ puncturedChart (U : Set (E n)) ∧ HasDerivWithinAt γ (v (γ t)) (Icc a b) t := by
    obtain ⟨hx,hn,hd⟩ := hγ t ht
    refine ⟨⟨hx,norm_ne_zero_iff.mp (by rw [hn]; norm_num)⟩,?_⟩
    unfold v
    rw [hn,show dilation (n := n) 1 = ContinuousLinearMap.id ℝ _ by
      apply ContinuousLinearMap.ext; intro y; change (y.1,(1:ℝ) • y.2) = y; simp]
    exact hd
  obtain ⟨D,g,ho,hg',href,hinit,hsol⟩ := ambientFlow (phaseOpen U) hv hab hg
  refine ⟨D,cosphereProjection ∘ g,ho,?_,?_,?_,?_⟩
  · intro z hz
    have h := (hsol z.1 z.2 hz).1
    exact (projSmooth (z := g z) h.2).continuousAt.comp_continuousWithinAt (hg' z hz)
  · intro t ht
    exact ⟨(href t ht).1,by rw [Function.comp_apply,(href t ht).2,unitProj (hγ t ht).2.1]⟩
  · intro x hx hn
    rw [Function.comp_apply,hinit x hx,unitProj hn]
  intro t x hx
  obtain ⟨hy,hd⟩ := hsol t x hx
  have hn := norm_pos_iff.mpr (show (g (t,x)).2 ≠ 0 from hy.2)
  refine ⟨hy.1,?_,?_⟩
  · change ‖‖(g (t,x)).2‖⁻¹ • (g (t,x)).2‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  · have h := ((projSmooth (z := g (t,x)) hy.2).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd
    unfold v at h
    rw [map_smul,projectVelocity hq hy] at h
    exact h

lemma compactTube {X : Type} [TopologicalSpace X] {a b : ℝ} {x : X}
    {D : Set (ℝ × X)} (h : ∀ t ∈ Icc a b, D ∈ 𝓝 (t,x)) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 t, (s,y) ∈ D := by
  have hh : D ∈ (𝓝ˢ (Icc a b)) ×ˢ 𝓝 x :=
    isCompact_Icc.mem_nhdsSet_prod_of_forall fun t ht => by
      rw [← nhds_prod_eq]; exact h t ht
  obtain ⟨J,hJ,V,hV,hsub⟩ := Filter.mem_prod_iff.mp hh
  filter_upwards [hV] with y hy
  intro t ht
  filter_upwards [mem_nhdsSet_iff_forall.mp hJ t ht] with s hs
  exact hsub ⟨hs,hy⟩

theorem tube_conditional : Expected.tube := by
  intro n U q hq S hs d _ a b hab γ hγ good O ho hO
  have boxes (t : Icc a b) := box_conditional hq S hs (γ t) (good _ t.2).1 (good _ t.2).2
  choose B hB using boxes
  have op (t : Icc a b) : IsOpen (B t) := by
    obtain ⟨_,_,h⟩ := (hB t).2.2
    exact h.1.1
  let c : Icc a b → Set (Icc a b) := fun t => {s | γ s ∈ B t}
  have hc : ContinuousOn γ (Icc a b) := fun t ht => (hγ t ht).2.2.continuousWithinAt
  have hcov : univ ⊆ ⋃ i, c i := fun t _ => mem_iUnion.mpr ⟨t,(hB t).1⟩
  obtain ⟨τ,h0,hmono,⟨m,hm⟩,part⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (fun i => (op i).preimage hc.domRestrict) (c := c) hcov
  choose idx hidx using part
  let W := B ∘ idx
  let N := m + 1
  obtain ⟨D,f,hD,hf,ref,init,sol⟩ := projectedFlow hq hab hγ
  have stay : ∀ᶠ x in 𝓝 (γ a), ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 t, (s,x) ∈ D :=
    compactTube fun t ht => hD.mem_nhds (ref t ht).1
  have allboxes : ∀ᶠ x in 𝓝 (γ a), ∀ i ∈ Iio N, ∀ t ∈ Icc (τ i : ℝ) (τ (i+1) : ℝ),
      ∀ᶠ s in 𝓝 t, f (s,x) ∈ W i := by
    apply (Filter.eventually_all_finite (finite_Iio N)).mpr
    intro i _
    apply compactTube (D := f ⁻¹' W i)
    intro t ht
    have ht' : t ∈ Icc a b := ⟨(τ i).2.1.trans ht.1,ht.2.trans (τ (i+1)).2.2⟩
    have hw : γ t ∈ W i := hidx i (show (⟨t,ht'⟩ : Icc a b) ∈ Icc (τ i) (τ (i+1)) from
      ⟨ht.1,ht.2⟩)
    exact (hf.continuousAt (hD.mem_nhds (ref t ht').1))
      ((op (idx i)).mem_nhds (by rw [(ref t ht').2]; exact hw))
  obtain ⟨V,hV,hVo,hx⟩ := mem_nhds_iff.mp ((ho.eventually_mem hO).and (stay.and allboxes))
  refine ⟨V,fun i => τ i,N,W,fun x t => f (t,x),hVo,hx,fun _ h => (hV h).1,h0,
    fun i j hij => hmono hij,Nat.succ_pos _,hm N (Nat.le_succ _),
    fun i _ => (hB (idx i)).2,fun t ht => (ref t ht).2,?_⟩
  intro x hv hn
  have hd (t) (ht : t ∈ Icc a b) : (t,x) ∈ D := ((hV hv).2.1 t ht).self_of_nhds
  refine ⟨init x (hd _ (left_mem_Icc.mpr hab)) hn,?_,(hV hv).2.2⟩
  intro t ht
  obtain ⟨hu,he,hd'⟩ := sol t x (hd t ht)
  exact ⟨hu,he,hd'.hasDerivWithinAt⟩

lemma clockChange {a b : ℝ} (hab : a ≤ b) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < v t) :
    ∃ c e σ, OrientedChange a b c e σ ∧ ∀ t ∈ Icc c e, HasDerivAt σ (v (σ t)) t := by
  let f : ℝ → ℝ := fun t => (v (projIcc a b hab t))⁻¹
  have hp (t) : 0 < f t := inv_pos.mpr (hpos _ (projIcc a b hab t).2)
  have hc : Continuous f :=
    (hv.domRestrict.comp continuous_projIcc).inv₀ fun t => (hpos _ (projIcc a b hab t).2).ne'
  let T : ℝ → ℝ := fun t => ∫ s in a..t, f s
  have hd (t) : HasDerivAt T (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have ht : Continuous T := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hm : StrictMono T := strictMono_of_deriv_pos fun t => by rw [(hd t).deriv]; exact hp t
  let σ := Function.invFun T
  have left (x) : σ (T x) = x := Function.leftInverse_invFun hm.injective x
  have right (t) (h : t ∈ Icc (T a) (T b)) : T (σ t) = t := by
    obtain ⟨s,_,hs⟩ := intermediate_value_Icc hab ht.continuousOn h
    exact Function.invFun_eq ⟨s,hs⟩
  have hm' : MapsTo σ (Icc (T a) (T b)) (Icc a b) := by
    intro t h
    exact ⟨hm.le_iff_le.mp (by rw [right t h]; exact h.1),
      hm.le_iff_le.mp (by rw [right t h]; exact h.2)⟩
  have hs (t) (h : t ∈ Icc (T a) (T b)) : HasDerivAt σ (v (σ t)) t := by
    have he : ∀ᶠ y in 𝓝 t, T (σ y) = y := by
      have hl := hm (show σ t - 1 < σ t by linarith)
      have hu := hm (show σ t < σ t + 1 by linarith)
      rw [right t h] at hl hu
      filter_upwards [Ioo_mem_nhds hl hu] with y hy
      obtain ⟨s,_,hs'⟩ := intermediate_value_Icc (show σ t - 1 ≤ σ t + 1 by linarith)
        ht.continuousOn (mem_Icc_of_Ioo hy)
      exact Function.invFun_eq ⟨s,hs'⟩
    have hcont : ContinuousAt σ t := by
      apply tendsto_order.mpr
      constructor
      · intro r hr
        have hi := hm hr
        rw [right t h] at hi
        filter_upwards [he,Ioi_mem_nhds hi] with y hy hy'
        exact hm.lt_iff_lt.mp (by rw [hy]; exact hy')
      · intro r hr
        have hi := hm hr
        rw [right t h] at hi
        filter_upwards [he,Iio_mem_nhds hi] with y hy hy'
        exact hm.lt_iff_lt.mp (by rw [hy]; exact hy')
    have hi := HasDerivAt.of_local_left_inverse hcont (hd (σ t)) (hp _).ne' he
    simpa [f,projIcc_of_mem hab (hm' h)] using hi
  refine ⟨T a,T b,σ,⟨hm.monotone hab,?_,left _,left _,?_,
    fun t h => ⟨_,hpos _ (hm' h),hs t h⟩⟩,hs⟩
  · intro x hx y hy hxy
    exact hm.lt_iff_lt.mp (by rw [right x hx,right y hy]; exact hxy)
  · exact Subset.antisymm hm'.image_subset fun x hx =>
      ⟨T x,⟨hm.monotone hx.1,hm.monotone hx.2⟩,left x⟩

lemma changeSegment {q : Phase n → ℝ} {γ : ℝ → Phase n} {a b : ℝ}
    (h : BicharacteristicSegment U p γ a b)
    (eq : characteristicSet U q = characteristicSet U p)
    (v : Phase n → ℝ) (hv : ContinuousOn v (puncturedChart (U : Set (E n))))
    (pos : ∀ z ∈ characteristicSet U p, 0 < v z)
    (scale : ∀ z ∈ characteristicSet U p, principalHamiltonField q z =
      v z • principalHamiltonField p z) :
    ∃ c e σ, OrientedChange a b c e σ ∧ BicharacteristicSegment U q (γ ∘ σ) c e := by
  have hg : ContinuousOn γ (Icc a b) := fun t ht => (h.2.1 t ht).2.continuousWithinAt
  obtain ⟨c,e,σ,ho,hd⟩ := clockChange h.1 (hv.comp hg (fun t ht => (h.2.1 t ht).1))
    (fun t ht => pos _ (h.2.2 ht))
  have hm : MapsTo σ (Icc c e) (Icc a b) := mapsTo_iff_image_subset.mpr ho.2.2.2.2.1.subset
  refine ⟨c,e,σ,ho,ho.1,?_,?_⟩
  · intro t ht
    obtain ⟨hu,hg'⟩ := h.2.1 _ (hm ht)
    refine ⟨hu,?_⟩
    rw [Function.comp_apply,scale _ (h.2.2 (hm ht))]
    exact hg'.scomp t (hd _ ht).hasDerivWithinAt hm
  · rw [eq]
    exact h.2.2.comp hm

theorem curves_conditional : Expected.curves := by
  intro n U m p hp γ a b
  obtain ⟨hq,eq,h⟩ := rescaling_conditional hp
  have hw : ContinuousOn (weight m) (puncturedChart (U : Set (E n))) :=
    fun z hz => (weightSmooth (z := z) m hz.2).continuousAt.continuousWithinAt
  constructor
  · intro hg
    obtain ⟨c,e,σ,ho,hδ⟩ := changeSegment hg eq _ hw (fun z hz => (h z hz).1)
      (fun z hz => (h z hz).2.1)
    refine ⟨c,e,σ,ho,hδ,?_⟩
    intro t ht
    obtain ⟨hu,hd⟩ := hδ.2.1 t ht
    let z := (γ ∘ σ) t
    have hn := norm_pos_iff.mpr (show z.2 ≠ 0 from hu.2)
    refine ⟨hu.1,?_,?_⟩
    · change ‖‖z.2‖⁻¹ • z.2‖ = 1
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
    · have he : projectedHamiltonField (reduced m p) (cosphereProjection z) =
          projectedHamiltonField (reduced m p) z :=
        ((descent_conditional hq).2 z hu).2 _ (inv_pos.mpr hn)
      rw [one_smul,Function.comp_apply,he]
      exact ((projSmooth (z := z) hu.2).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt t hd
  · intro hg
    refine changeSegment hg eq.symm (fun z => (weight m z)⁻¹)
      (hw.inv₀ fun z hz => (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz.2) (1-m)).ne') ?_ ?_
    · intro z hz
      exact inv_pos.mpr (h z (eq ▸ hz)).1
    · intro z hz
      have hh := h z (eq ▸ hz)
      rw [hh.2.1,inv_smul_smul₀ hh.1.ne']

end JointExpansions.AN19.ProjectedFlow

theorem _root_.«JointExpansions».«AN19».«ProjectedFlow».«box» : _root_.«JointExpansions».«AN19».«ProjectedFlow».«Expected».«box» :=
  @_root_.«JointExpansions».«AN19».«ProjectedFlow».«box_conditional»
theorem _root_.«JointExpansions».«AN19».«ProjectedFlow».«curves» : _root_.«JointExpansions».«AN19».«ProjectedFlow».«Expected».«curves» :=
  @_root_.«JointExpansions».«AN19».«ProjectedFlow».«curves_conditional»
theorem _root_.«JointExpansions».«AN19».«ProjectedFlow».«descent» : _root_.«JointExpansions».«AN19».«ProjectedFlow».«Expected».«descent» :=
  @_root_.«JointExpansions».«AN19».«ProjectedFlow».«descent_conditional»
theorem _root_.«JointExpansions».«AN19».«ProjectedFlow».«reduction» : _root_.«JointExpansions».«AN19».«ProjectedFlow».«Expected».«reduction» :=
  @_root_.«JointExpansions».«AN19».«ProjectedFlow».«reduction_conditional» (@_root_.«JointExpansions».«AN19».«OperatorAction».«wavefront»)
theorem _root_.«JointExpansions».«AN19».«ProjectedFlow».«rescaling» : _root_.«JointExpansions».«AN19».«ProjectedFlow».«Expected».«rescaling» :=
  @_root_.«JointExpansions».«AN19».«ProjectedFlow».«rescaling_conditional»
theorem _root_.«JointExpansions».«AN19».«ProjectedFlow».«tube» : _root_.«JointExpansions».«AN19».«ProjectedFlow».«Expected».«tube» :=
  @_root_.«JointExpansions».«AN19».«ProjectedFlow».«tube_conditional»
