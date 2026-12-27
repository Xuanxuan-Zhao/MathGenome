import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SchwartzExpansion
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D04_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SchwartzFrechet

open ExpandedFA.PartIV.Periodic JointAnalysis.AN07 P102.Specs.U3
open Specs.JointAnalysis.AN11.Schwartz TopologicalSpace Filter Topology
namespace JointAnalysis.AN11
open ExpansionSpec LocalSpec
noncomputable section
namespace Expansion
variable {a b d : ℕ}

variable {I : Type}

structure Grid (d : ℕ) (I : Type) where
  center : I → Euclidean d
  w : I → ℝ
  lower : ∀ i, 1 + ‖center i‖ ≤ w i
  upper : ∀ i, w i ≤ 2 * (1 + ‖center i‖)
  decay : ∃ p : ℕ, Summable fun i => (w i ^ p)⁻¹

def singleGrid (d : ℕ) : Grid d (Lattice d) where
  center i := WithLp.toLp 2 (integerVector i)
  w i := 1 + frequencyNorm i
  lower _ := le_rfl
  upper i := by change 1 + frequencyNorm i ≤ 2 * (1 + frequencyNorm i); linarith [frequencyNorm_nonneg i]
  decay := ⟨d+1,lattice_weight_inv_pow_summable d _ (by omega)⟩

lemma Grid.one (G : Grid d I) (i) : 1 ≤ G.w i :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (G.lower i)

def pairGrid (a b : ℕ) : Grid (a+b) (Pair a b) where
  center i := (splitCoords a b).symm ((singleGrid a).center i.1,(singleGrid b).center i.2)
  w := weight
  lower := by
    intro i
    let x := (splitCoords a b).symm ((singleGrid a).center i.1,(singleGrid b).center i.2)
    have h : ‖x‖^2 = frequencyNorm i.1 ^ 2 + frequencyNorm i.2 ^ 2 := by
      simp only [frequencyNorm, EuclideanSpace.norm_sq_eq]
      rw [Fin.sum_univ_add]
      simp [x,singleGrid]
    change 1 + ‖x‖ ≤ _
    unfold weight
    nlinarith [frequencyNorm_nonneg i.1,frequencyNorm_nonneg i.2]
  upper := by
    intro i
    let x := (splitCoords a b).symm ((singleGrid a).center i.1,(singleGrid b).center i.2)
    have h : ‖x‖^2 = frequencyNorm i.1 ^ 2 + frequencyNorm i.2 ^ 2 := by
      simp only [frequencyNorm, EuclideanSpace.norm_sq_eq]
      rw [Fin.sum_univ_add]
      simp [x,singleGrid]
    change weight i ≤ 2 * (1 + ‖x‖)
    unfold weight
    nlinarith [norm_nonneg x, sq_nonneg (frequencyNorm i.1 - frequencyNorm i.2)]
  decay := by
    obtain ⟨m,hm⟩ := (singleGrid a).decay
    obtain ⟨n,hn⟩ := (singleGrid b).decay
    have hp {r} (i : ExpandedFA.PartIV.Periodic.Lattice r) : 0 < (singleGrid r).w i :=
      zero_lt_one.trans_le ((singleGrid r).one i)
    have hb := hm.mul_of_nonneg hn (fun i => inv_nonneg.mpr (pow_nonneg (hp i).le _))
      (fun i => inv_nonneg.mpr (pow_nonneg (hp i).le _))
    have h1 (i : Pair a b) : (singleGrid a).w i.1 ≤ weight i :=
      le_add_of_nonneg_right (frequencyNorm_nonneg _)
    have h2 (i : Pair a b) : (singleGrid b).w i.2 ≤ weight i :=
      add_le_add_left (le_add_of_nonneg_right (frequencyNorm_nonneg _)) _
    refine ⟨m+n,hb.of_nonneg_of_le (fun i => inv_nonneg.mpr
      (pow_nonneg ((hp _).le.trans (h1 i)) _)) fun i => ?_⟩
    rw [← mul_inv, pow_add]
    exact inv_anti₀ (mul_pos (pow_pos (hp _) _) (pow_pos (hp _) _))
      (mul_le_mul (pow_le_pow_left₀ (hp _).le (h1 i) _) (pow_le_pow_left₀ (hp _).le (h2 i) _)
        (pow_nonneg (hp _).le _) (pow_nonneg ((hp _).le.trans (h1 i)) _))

lemma series_of_pointwise (t : I → Test d) (φ : Test d)
    (hab : ∀ q : Seminorm ℂ (Test d), Continuous q → Summable fun i => q (t i))
    (he : ∀ x, HasSum (fun i => t i x) (φ x)) : Series φ t := by
  let := (Schwartz.diagonal d).2.2.toPolynormableSpace
  let := (Schwartz.frechet d).2.2.2.2
  have hs : Summable t := by
    rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_sum_vanishing]
    intro U hU
    obtain ⟨q,hq,hsub⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ (Test d)).mem_iff.mp hU
    obtain ⟨s,hs⟩ := (cauchySeq_finset_iff_sum_vanishing (f := fun i => q (t i))).mp (summable_iff_cauchySeq_finset.mp (hab q hq))
      (Set.Iio 1) (gt_mem_nhds zero_lt_one)
    refine ⟨s,fun r hr => hsub ?_⟩
    rw [Seminorm.mem_ball_zero]
    refine lt_of_le_of_lt ?_ (show ∑ i ∈ r, q (t i) < 1 from hs r hr)
    clear hr
    classical
    induction r using Finset.induction_on with
    | empty => simp
    | @insert i r hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (map_add_le_add q _ _).trans (add_le_add le_rfl ih)
  obtain ⟨ψ,hψ⟩ := hs
  have h : ψ = φ := by
    ext x
    let A : Test d →L[ℂ] ℂ := (BoundedContinuousFunction.evalCLM ℂ x).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ _ _)
    exact (hψ.mapL A).unique (he x)
  exact ⟨h ▸ hψ,hab⟩

variable {K H : Compacts (Euclidean d)}
open ContDiffMapSupportedIn

def shift (y : Euclidean d) (f : Stage H) : Test d :=
  (f.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-y))).toSchwartzMap
    (f.contDiff.comp (contDiff_id.add contDiff_const))

lemma radius (H : Compacts (Euclidean d)) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x ∈ H, 1 + ‖x‖ ≤ R := by
  obtain ⟨C,h⟩ := H.isCompact.exists_bound_of_continuousOn continuousOn_id
  exact ⟨1 + |C|,by simp,fun x hx => add_le_add le_rfl ((h x hx).trans (le_abs_self _))⟩

lemma shift_bound (G : Grid d I) (q : Seminorm ℂ (Test d)) (hq : Continuous q)
    (H : Compacts (Euclidean d)) :
    ∃ (C : ℝ) (m : ℕ) (r : Seminorm ℂ (Stage H)), 0 ≤ C ∧ Continuous r ∧
      ∀ i f, q (shift (G.center i) f) ≤ C * G.w i ^ m * r f := by
  obtain ⟨s,A,_,ha⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (Euclidean d) ℂ) q hq
  obtain ⟨R,hR,hx⟩ := radius H
  have hr := zero_lt_one.trans_le hR
  let m := s.sup Prod.fst
  let r := s.sup (fun p => P102.U4.frechetSeminorm ℂ H p.2)
  refine ⟨A * R^m,m,r,by positivity,Seminorm.continuous_finsetSup fun p _ =>
    (ContDiffMapSupportedIn.withSeminorms ℂ _ _ ⊤ H).continuous_seminorm p.2,fun i f =>
      (ha _).trans ?_⟩
  have hw := zero_lt_one.trans_le (G.one i)
  have hn := apply_nonneg r f
  change (A : ℝ) * _ ≤ _
  rw [mul_assoc (A : ℝ),mul_assoc (A : ℝ), ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ A.coe_nonneg
  apply Seminorm.finset_sup_apply_le (by positivity)
  intro p hp
  apply SchwartzMap.seminorm_le_bound ℂ _ _ _ (by positivity)
  intro x
  change ‖x‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 (fun z => f (z + -G.center i)) x‖ ≤ _
  rw [iteratedFDeriv_comp_add_right]
  by_cases h : x + -G.center i ∈ H
  · have hb : ‖x‖ ≤ R * G.w i := by
      have ht' := norm_add_le (x - G.center i) (G.center i)
      rw [sub_add_cancel] at ht'
      have hu := hx _ h
      rw [← sub_eq_add_neg] at hu
      nlinarith [G.lower i,G.one i]
    exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hb _).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hR (G.one i))
        (Finset.le_sup (f := Prod.fst) hp)))
      ((norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
        ((Finset.le_sup (f := fun p : ℕ × ℕ => P102.U4.frechetSeminorm ℂ H p.2) hp) f))
      (norm_nonneg _) (by positivity)
  · rw [f.iteratedFDeriv_zero_on_compl h,Pi.zero_apply,norm_zero,mul_zero]
    positivity

def localize (θ : Stage K) (y : Euclidean d) : Test d →ₗ[ℂ] Stage K where
  toFun φ := ⟨fun x => θ x * φ (x+y),θ.contDiff.mul
    ((φ.smooth _).comp (contDiff_id.add contDiff_const)),
    fun x hx => by simp only [θ.zero_on_compl hx,Pi.zero_apply,zero_mul]⟩
  map_add' φ ψ := by ext x; exact mul_add _ _ _
  map_smul' c φ := by ext x; exact mul_left_comm _ _ _

lemma diag_bound (q : Seminorm ℂ (Test d)) (hq : Continuous q) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ φ, q φ ≤ C * pValue m m φ := by
  obtain ⟨s,A,_,ha⟩ := Seminorm.bound_of_continuous (Schwartz.diagonal d).2.2 q hq
  refine ⟨A,s.sup id,A.coe_nonneg,fun φ => (ha φ).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ A.coe_nonneg
  exact Seminorm.finset_sup_apply_le (apply_nonneg _ _)
    (fun i hi => (Schwartz.diagonal d).1 (Finset.le_sup (f := id) hi) φ)

lemma local_bound (G : Grid d I) (θ : Stage K) (M m : ℕ) :
    ∃ (C : ℝ) (l : ℕ), 0 ≤ C ∧ ∀ φ i,
      P102.U4.coordinateSupSeminorm ℂ K m (localize θ (G.center i) φ) ≤
        C * pValue l l φ / G.w i ^ M := by
  let q := (Finset.Iic (M,m)).sup (schwartzSeminormFamily ℂ (Euclidean d) ℂ)
  obtain ⟨A,l,hA,ha⟩ := diag_bound q (Seminorm.continuous_finsetSup
    (fun j _ => (schwartz_withSeminorms ℂ _ _).continuous_seminorm j))
  obtain ⟨R,hR,hx⟩ := radius K
  have hr := zero_lt_one.trans_le hR
  let B := (2*R)^M * 2^M * A
  have hb : 0 ≤ B := by unfold B; positivity
  let D (n : ℕ) := ∑ j ∈ Finset.range (n+1),
    (n.choose j : ℝ) * P102.U4.frechetSeminorm ℂ K j θ
  have hd (n) : 0 ≤ D n := Finset.sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (apply_nonneg _ _)
  let S := ∑ n ∈ Finset.range (m+1), D n
  have hs : 0 ≤ S := Finset.sum_nonneg fun n _ => hd n
  refine ⟨S * B,l,by positivity,fun φ i => (P102.U4.coordinateSup_le_frechet _ _ _ _).trans ?_⟩
  have hw := zero_lt_one.trans_le (G.one i)
  have hp := apply_nonneg (pValue l l) φ
  apply Seminorm.finset_sup_apply_le (by positivity)
  intro n hn
  apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ (by positivity) n _).mpr
  intro x h
  have hu : G.w i ≤ 2 * R * (1 + ‖x + G.center i‖) := by
    have ht := norm_sub_le (x + G.center i) x
    rw [add_sub_cancel_left] at ht
    nlinarith [hx x h,G.upper i,norm_nonneg (x + G.center i)]
  have hj (j : ℕ) : ‖iteratedFDeriv ℝ (n-j) φ (x + G.center i)‖ ≤
      B * pValue l l φ / G.w i ^ M := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le hu M) (norm_nonneg _)).trans ?_
    rw [mul_pow,mul_assoc]
    have hh : (1 + ‖x + G.center i‖)^M * ‖iteratedFDeriv ℝ (n-j) φ (x + G.center i)‖ ≤
        2^M * q φ := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (M,m))
          le_rfl ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) φ _
    unfold B
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left (ha φ) (by positivity)))
      (by positivity)
  refine (norm_iteratedFDeriv_mul_le θ.contDiff
    (show ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z => φ (z + G.center i)) from
      (φ.smooth _).comp (contDiff_id.add contDiff_const)) x (n := n) (by simp)).trans ?_
  calc
    _ ≤ D n * (B * pValue l l φ / G.w i ^ M) := by
      unfold D
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      rw [iteratedFDeriv_comp_add_right]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (norm_iteratedFDeriv_apply_le_seminorm_top ℂ) (by positivity)) (hj j)
        (norm_nonneg _) (mul_nonneg (by positivity) (apply_nonneg _ _))
    _ ≤ S * (B * pValue l l φ / G.w i ^ M) :=
      mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hd j) hn) (by positivity)
    _ = _ := by ring

def Growth (G : Grid d I) (f : I → Stage H) : Prop :=
  ∀ q : Seminorm ℂ (Stage H), Continuous q → ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧
    ∀ i, q (f i) ≤ C * G.w i ^ m

def Rapid (G : Grid d I) (c : I → Stage K →ₗ[ℂ] ℂ) : Prop :=
  ∀ N : ℕ, ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ φ i,
    ‖c i φ‖ ≤ C * P102.U4.coordinateSupSeminorm ℂ K m φ / G.w i ^ N

def atoms (G : Grid d I) (f : I → Stage H) (p : I × I) :=
  shift (G.center p.1) (f p.2)

def coeffs (G : Grid d I) (θ : Stage K) (c : I → Stage K →ₗ[ℂ] ℂ) (p : I × I) :=
  (c p.2).comp (localize θ (G.center p.1))

lemma poly (G : Grid d I) {f : I → Stage H} (hf : Growth G f)
    (q : Seminorm ℂ (Test d)) (hq : Continuous q) :
    ∃ (C : ℝ) (m n : ℕ), 0 ≤ C ∧ ∀ p,
      q (atoms G f p) ≤ C * G.w p.1 ^ m * G.w p.2 ^ n := by
  obtain ⟨A,m,r,hA,hr,ha⟩ := shift_bound G q hq H
  obtain ⟨B,n,hB,hb⟩ := hf r hr
  refine ⟨A*B,m,n,by positivity,fun p => (ha _ _).trans ?_⟩
  have hw := zero_lt_one.trans_le (G.one p.1)
  exact (mul_le_mul_of_nonneg_left (hb p.2) (show 0 ≤ A * G.w p.1^m by positivity)).trans
    (le_of_eq (by ring))

lemma fast (G : Grid d I) (θ : Stage K) {c : I → Stage K →ₗ[ℂ] ℂ} (hc : Rapid G c)
    (M N : ℕ) : ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ φ p,
      ‖coeffs G θ c p φ‖ ≤ C * pValue m m φ / G.w p.1 ^ M / G.w p.2 ^ N := by
  obtain ⟨A,k,hA,ha⟩ := hc N
  obtain ⟨B,m,hB,hb⟩ := local_bound G θ M k
  refine ⟨A*B,m,by positivity,fun φ p => (ha _ _).trans ?_⟩
  have hw := zero_lt_one.trans_le (G.one p.2)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_left (hb φ p.1) hA).trans (le_of_eq (by ring))

lemma absolute (G : Grid d I) (θ : Stage K) {c : I → Stage K →ₗ[ℂ] ℂ}
    {f : I → Stage H} (hf : Growth G f) (hc : Rapid G c) (φ : Test d)
    (q : Seminorm ℂ (Test d)) (hq : Continuous q) :
    Summable (fun i => q (coeffs G θ c i φ • atoms G f i)) := by
  obtain ⟨r,hr⟩ := G.decay
  have hw (i) := zero_lt_one.trans_le (G.one i)
  have hn : 0 ≤ fun i => (G.w i ^ r)⁻¹ := fun i => inv_nonneg.mpr (pow_nonneg (hw i).le _)
  obtain ⟨A,m,n,hA,ha⟩ := poly G hf q hq
  obtain ⟨B,k,hB,hb⟩ := fast G θ hc (m+r) (n+r)
  refine ((hr.mul_of_nonneg hr hn hn).mul_left (B * pValue k k φ * A)).of_nonneg_of_le
    (fun _ => apply_nonneg _ _) fun i => ?_
  rw [map_smul_eq_mul]
  have h1 := hw i.1
  have h2 := hw i.2
  have hp := apply_nonneg (pValue k k) φ
  refine (mul_le_mul (hb φ i) (ha i) (apply_nonneg _ _) (by positivity)).trans ?_
  exact le_of_eq (by rw [pow_add,pow_add]; field_simp)

def Unity (G : Grid d I) (θ : Stage K) : Prop :=
  ∀ x, HasSum (fun i => θ (x + -G.center i)) 1

lemma expand (G : Grid d I) {θ : Stage K} (hθ : Unity G θ) {c : I → Stage K →ₗ[ℂ] ℂ}
    {f : I → Stage H} (hf : Growth G f) (hc : Rapid G c)
    (he : ∀ ψ, Expands ψ (fun j => c j ψ • f j)) (φ : Test d) :
    Series φ (fun i => coeffs G θ c i φ • atoms G f i) := by
  let t := fun i => coeffs G θ c i φ • atoms G f i
  have hab := absolute G θ hf hc φ
  apply series_of_pointwise t φ hab
  intro x
  let A : Test d →L[ℂ] ℂ := (BoundedContinuousFunction.evalCLM ℂ x).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ _ _)
  have hsum : Summable (fun i => t i x) :=
    (show Summable (fun i => ‖A (t i)‖) from hab (A.toLinearMap.toSeminorm)
      (by exact A.continuous.norm)).of_norm
  have hrow (i : I) : HasSum (fun j => t (i,j) x) (θ (x + -G.center i) * φ x) := by
    obtain ⟨ψ,hψ,hs⟩ := he (localize θ (G.center i) φ)
    let B : Stage H →L[ℂ] ℂ := (BoundedContinuousFunction.evalCLM ℂ (x + -G.center i)).comp
      (ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℂ)
    have hB : B ψ = θ (x + -G.center i) * φ x := by
      change ψ _ = _
      rw [hψ]
      change θ _ * φ (x + -G.center i + G.center i) = _
      rw [neg_add_cancel_right]
    rw [← hB]
    exact hs.mapL B
  have hh := (hθ x).mul_right (φ x)
  rw [one_mul] at hh
  exact (hsum.hasSum.prod_fiberwise hrow).unique hh ▸ hsum.hasSum

lemma factor {f : ExpandedFA.PartIV.Periodic.Lattice d → Stage H}
    {c : ExpandedFA.PartIV.Periodic.Lattice d → Stage K →ₗ[ℂ] ℂ}
    {θ : Stage K} (hθ : Unity (singleGrid d) θ) (hf : LocalSpec.Factor f c)
    (hc : Rapid (singleGrid d) c) :
    ExpansionSpec.Factor (atoms (singleGrid d) f) (coeffs (singleGrid d) θ c) := by
  refine ⟨fun q hq => ?_,expand _ hθ hf.1 hc hf.2⟩
  obtain ⟨A,m,n,hA,ha⟩ := poly (singleGrid d) hf.1 q hq
  refine ⟨A,m+n,hA,fun i => (ha i).trans ?_⟩
  rw [mul_assoc,pow_add]
  have h1 : (singleGrid d).w i.1 ≤ weight i := le_add_of_nonneg_right (frequencyNorm_nonneg _)
  have h2 : (singleGrid d).w i.2 ≤ weight i :=
    add_le_add_left (le_add_of_nonneg_right (frequencyNorm_nonneg _)) _
  have hp := zero_lt_one.trans_le ((singleGrid d).one i.1)
  have hq' := zero_lt_one.trans_le ((singleGrid d).one i.2)
  have := hp.trans_le h1
  gcongr


lemma Grid.finite (G : Grid d I) (R : ℝ) (hR : 0 < R) :
    Set.Finite {i | G.w i ≤ R} := by
  obtain ⟨n,hn⟩ := G.decay
  have h := hn.tendsto_cofinite_zero.eventually (gt_mem_nhds (inv_pos.mpr (pow_pos hR n)))
  apply (show Set.Finite {i | ¬ (G.w i ^ n)⁻¹ < (R ^ n)⁻¹} from h).subset
  exact fun i hi => not_lt.mpr (inv_anti₀ (pow_pos (zero_lt_one.trans_le (G.one i)) _)
    (pow_le_pow_left₀ (zero_le_one.trans (G.one i)) hi _))

lemma windowSum (G : Grid d I) (χ : Euclidean d → ℝ) (hc : HasCompactSupport χ)
    (hd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => ∑' i, χ (x + -G.center i)) ∧
    ∀ x, Summable fun i => χ (x + -G.center i) := by
  classical
  obtain ⟨R,hR,hr⟩ := radius (d := d) ⟨tsupport χ,hc⟩
  have aux (x : Euclidean d) : ∃ s : Finset I, ∀ y ∈ Metric.ball x 1,
      ∀ i ∉ s, χ (y + -G.center i) = 0 := by
    have hR' := zero_lt_one.trans_le hR
    let B := 2 * (1 + ‖x‖ + R)
    refine ⟨(G.finite B (by unfold B; positivity)).toFinset,fun y hy i hi => ?_⟩
    by_contra hn
    apply hi
    rw [Set.Finite.mem_toFinset]
    change G.w i ≤ 2 * (1 + ‖x‖ + R)
    have h := hr _ (subset_tsupport χ hn)
    have ht := norm_sub_le y (y - G.center i)
    rw [sub_sub_cancel] at ht
    rw [← sub_eq_add_neg] at h
    have hy' := norm_le_norm_add_const_of_dist_le (Metric.mem_ball.mp hy).le
    linarith [G.upper i,Metric.mem_ball.mp hy]
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨s,hs⟩ := aux x
    have h : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => ∑ i ∈ s, χ (y + -G.center i)) :=
      ContDiff.sum fun i _ => hd.comp (contDiff_id.add contDiff_const)
    apply h.contDiffAt.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    exact tsum_eq_sum (hs y hy)
  · intro x
    obtain ⟨s,hs⟩ := aux x
    exact summable_of_ne_finset_zero (hs x (Metric.mem_ball_self zero_lt_one))

abbrev Z (d : ℕ) := ExpandedFA.PartIV.Periodic.Lattice d

lemma window (d : ℕ) :
    ∃ (Q : PeriodBox d) (K : Compacts (Euclidean d)) (θ : Stage K),
      (K : Set (Euclidean d)) ⊆ Q.region ∧ Unity (singleGrid d) θ := by
  let Q : PeriodBox d := ⟨fun _ => -1,fun _ => 3,fun _ => by norm_num⟩
  let L : Compacts (Euclidean d) := ⟨(coordinates d) ⁻¹' Set.Icc 0 (fun _ => 1),
    (coordinates d).toHomeomorph.isCompact_preimage.mpr isCompact_Icc⟩
  have hl : (L : Set (Euclidean d)) ⊆ Q.region := by
    intro x hx i
    change -1 < x i ∧ x i < -1 + 3
    have h1 : 0 ≤ x i := hx.1 i
    have h2 : x i ≤ 1 := hx.2 i
    constructor <;> linarith
  obtain ⟨χ,hχ,U,hU,_,he⟩ := P102.U4.cutoff d Q.region L hl
  let G := singleGrid d
  let D := fun x => ∑' i, χ (x + -G.center i)
  obtain ⟨hd,hs⟩ := windowSum G χ χ.hasCompactSupport χ.contDiff
  have hp (x) : 0 < D x := by
    let i : Z d := fun j => ⌊x j⌋
    have hi : x + -G.center i ∈ L := by
      constructor
      · intro j
        change (0 : ℝ) ≤ x j + -(⌊x j⌋ : ℝ)
        linarith [Int.floor_le (x j)]
      · intro j
        change x j + -(⌊x j⌋ : ℝ) ≤ 1
        linarith [Int.lt_floor_add_one (x j)]
    exact lt_of_lt_of_le (show 0 < χ (x + -G.center i) by rw [he _ (hU hi)]; norm_num)
      ((hs x).le_tsum i fun j _ => (hχ _).1)
  have hper (x : Euclidean d) (i : Z d) : D (x + -G.center i) = D x := by
    refine Eq.trans ?_ ((Equiv.addLeft i).tsum_eq (fun j => χ (x + -G.center j)))
    apply tsum_congr
    intro j
    have ha : G.center (i+j) = G.center i + G.center j := by
      ext k
      change ((i k + j k : ℤ) : ℝ) = (i k : ℝ) + (j k : ℝ)
      rw [Int.cast_add]
    change χ _ = χ (x + -G.center (i+j))
    rw [ha,neg_add,add_assoc]
  let K : Compacts (Euclidean d) := ⟨tsupport χ,χ.hasCompactSupport⟩
  let θ : Stage K := ⟨fun x => ((χ x / D x : ℝ) : ℂ),
    Complex.ofRealCLM.contDiff.comp (χ.contDiff.div hd (fun x => (hp x).ne')),
    fun x hx => by
      have h : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [h]⟩
  refine ⟨Q,K,θ,χ.tsupport_subset,fun x => ?_⟩
  have ht : HasSum (fun i => χ (x + -G.center i) / D x) 1 := by
    simpa only [show (∑' i, χ (x + -G.center i)) = D x from rfl,div_self (hp x).ne']
      using (hs x).hasSum.div_const (D x)
  have ht' := ht.mapL Complex.ofRealCLM
  rw [show Complex.ofRealCLM 1 = 1 from Complex.ofReal_one] at ht'
  refine ht'.congr_fun ?_
  intro i
  change ((χ _ / D (x + -G.center i) : ℝ) : ℂ) = _
  rw [hper]
  rfl

open LocalProof TorusProductSpec CutoffLiftSpec

lemma singleRapid (Q : PeriodBox d) (h : (K : Set (Euclidean d)) ⊆ Q.region) :
    Rapid (singleGrid d) (coeff Q h) := by
  intro N
  obtain ⟨C,m,hw⟩ := weighted_estimate d N
  refine ⟨C * (1+‖Q.side‖)^m,m,by positivity,fun φ i => ?_⟩
  have hi := zero_lt_one.trans_le ((singleGrid d).one i)
  rw [le_div_iff₀ (pow_pos hi _),mul_comm,mul_assoc]
  obtain ⟨hs,ht⟩ := hw (per Q h φ)
  exact (hs.le_tsum i (fun j _ => mul_nonneg
    (pow_nonneg (add_nonneg zero_le_one (frequencyNorm_nonneg j)) _) (norm_nonneg _))).trans
    (ht.trans (mul_le_mul_of_nonneg_left (Q.bound m K h φ) C.coe_nonneg))

lemma pairGrowth {J : Compacts (Euclidean (a+b))} (A : Smooth ℂ (a+b) →L[ℂ] Stage J) :
    Growth (pairGrid a b) (fun p => A (character ((blocks a b ℤ).symm p))) := by
  intro q hq
  obtain ⟨C,m,hC,h⟩ := growth A q hq
  refine ⟨C,m,hC,fun i => (h _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg zero_le_one (frequencyNorm_nonneg _)) ?_ _) hC)⟩
  have he : (singleGrid (a+b)).center ((blocks a b ℤ).symm i) = (pairGrid a b).center i := by
    apply (splitCoords a b).injective
    change _ = splitCoords a b ((splitCoords a b).symm _)
    rw [ContinuousLinearEquiv.apply_symm_apply]
    ext k
    · simp [singleGrid,blocks,integerVector]
    · simp [singleGrid,blocks,integerVector]
  change 1 + ‖(singleGrid (a+b)).center _‖ ≤ _
  rw [he]
  exact (pairGrid a b).lower i

variable {K₁ : Compacts (Euclidean a)} {K₂ : Compacts (Euclidean b)}
  {θ : Stage K₁} {η : Stage K₂}

lemma split_center (i : Pair a b) :
    splitCoords a b ((pairGrid a b).center i) =
      ((singleGrid a).center i.1,(singleGrid b).center i.2) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

lemma sum_product {J : Type} {f : I → ℂ} {g : J → ℂ}
    (hf : HasSum f 1) (hg : HasSum g 1) :
    HasSum (fun i : I × J => f i.1 * g i.2) 1 := by
  simpa only [one_mul] using hf.mul hg (summable_mul_of_summable_norm
    (f := f) (g := g) hf.summable.norm hg.summable.norm)

lemma prod_eval (θ : Stage K₁) (η : Stage K₂) (x : Euclidean (a+b)) (i : Pair a b) :
    productStage θ η (x + -(pairGrid a b).center i) =
      θ ((splitCoords a b x).1 + -(singleGrid a).center i.1) *
      η ((splitCoords a b x).2 + -(singleGrid b).center i.2) := by
  change θ (splitCoords a b (x + -(pairGrid a b).center i)).1 *
    η (splitCoords a b (x + -(pairGrid a b).center i)).2 = _
  rw [map_add,map_neg,split_center]
  rfl

lemma pairUnity (hθ : Unity (singleGrid a) θ) (hη : Unity (singleGrid b) η) :
    Unity (pairGrid a b) (productStage θ η) := by
  intro x
  have hx := hθ (splitCoords a b x).1
  have hy := hη (splitCoords a b x).2
  exact (sum_product hx hy).congr_fun (prod_eval θ η x)

lemma dense_span {t : I → Test d} {c : I → Test d →ₗ[ℂ] ℂ}
    (hs : ∀ φ, Series φ (fun i => c i φ • t i)) :
    Dense (Submodule.span ℂ (Set.range t) : Set (Test d)) := by
  intro φ
  apply mem_closure_of_tendsto (hs φ).1
  filter_upwards with s
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))


lemma local_tensor (θ : Stage K₁) (η : Stage K₂)
    {x : Test a} {y : Test b} {φ : Test (a+b)}
    (he : ∀ z, φ z = x (splitCoords a b z).1 * y (splitCoords a b z).2)
    (i : Pair a b) (z : Euclidean (a+b)) :
    localize (productStage θ η) ((pairGrid a b).center i) φ z =
    localize θ ((singleGrid a).center i.1) x (splitCoords a b z).1 *
    localize η ((singleGrid b).center i.2) y (splitCoords a b z).2 := by
  change (θ (splitCoords a b z).1 * η (splitCoords a b z).2) *
    φ (z + (pairGrid a b).center i) = _
  rw [he,map_add,split_center,mul_mul_mul_comm]
  rfl

variable (Q : PeriodBox a) (R : PeriodBox b)
    (hK : (K₁ : Set (Euclidean a)) ⊆ Q.region)
    (hL : (K₂ : Set (Euclidean b)) ⊆ R.region)
    (hM : (productCompact K₁ K₂ : Set (Euclidean (a+b))) ⊆ (Q.prod R).region)
    (χ : TestSpace ℂ Q.region) (ξ : TestSpace ℂ R.region)

def jointCoeff (i : Pair a b) := coeff (Q.prod R) hM ((blocks a b ℤ).symm i)
def jointAtom (i : Pair a b) := pairTransfer Q R χ ξ (character ((blocks a b ℤ).symm i))
def basis (i : Z a) := transfer Q χ (character i)

lemma jointRapid : Rapid (pairGrid a b) (jointCoeff Q R hM) := by
  intro N
  obtain ⟨C,m,hC,h⟩ := rapid (a := a) (b := b) (Q.prod R) hM N
  refine ⟨C,m,hC,fun φ i => ?_⟩
  have hi := h φ i
  rw [zpow_natCast] at hi
  exact hi

lemma jointExpands (hχ : ∀ x ∈ K₁, χ x = 1) (hξ : ∀ x ∈ K₂, ξ x = 1)
    (φ : Stage (productCompact K₁ K₂)) :
    Expands φ (fun i => jointCoeff Q R hM i φ • jointAtom Q R χ ξ i) := by
  have ho : ∀ x ∈ productCompact K₁ K₂, productTest χ ξ x = 1 := by
    intro x hx
    exact (congrArg₂ (· * ·) (hχ _ hx.1) (hξ _ hx.2)).trans (one_mul _)
  have hz : ∀ x ∉ (Q.prod R).region, productTest χ ξ x = 0 := by
    rw [Q.region_prod R]
    exact fun x hx => image_eq_zero_of_notMem_tsupport
      (fun h => hx ((productTest χ ξ).tsupport_subset h))
  obtain ⟨ψ,hψ,hs⟩ := reconstruct _ hM _ _ ho hz (pair_apply Q R χ ξ) φ
  exact ⟨ψ,hψ,((blocks a b ℤ).symm.hasSum_iff
    (f := fun k => coeff (Q.prod R) hM k φ • pairTransfer Q R χ ξ (character k))).mpr hs⟩

lemma jointTensor (i : Pair a b × Pair a b) (z : Euclidean (a+b)) :
    atoms (pairGrid a b) (jointAtom Q R χ ξ) i z =
    atoms (singleGrid a) (basis Q χ) (i.1.1,i.2.1) (splitCoords a b z).1 *
    atoms (singleGrid b) (basis R ξ) (i.1.2,i.2.2) (splitCoords a b z).2 := by
  change pairTransfer Q R χ ξ (character ((blocks a b ℤ).symm i.2))
    (z + -(pairGrid a b).center i.1) = _
  rw [pair_char,map_add,map_neg,split_center]
  rfl

lemma jointFactor (θ : Stage K₁) (η : Stage K₂)
    (x : Test a) (y : Test b) (φ : Test (a+b))
    (he : ∀ z, φ z = x (splitCoords a b z).1 * y (splitCoords a b z).2)
    (i : Pair a b × Pair a b) :
    coeffs (pairGrid a b) (productStage θ η) (jointCoeff Q R hM) i φ =
    coeffs (singleGrid a) θ (coeff Q hK) (i.1.1,i.2.1) x *
    coeffs (singleGrid b) η (coeff R hL) (i.1.2,i.2.2) y := by
  let X := localize θ ((singleGrid a).center i.1.1) x
  let Y := localize η ((singleGrid b).center i.1.2) y
  let Z' := localize (productStage θ η) ((pairGrid a b).center i.1) φ
  have hp : per (Q.prod R) hM Z' = tensor (per Q hK X) (per R hL Y) :=
    Q.product R (stageInclusion ℂ hK X) (stageInclusion ℂ hL Y)
      (stageInclusion ℂ hM Z') (local_tensor θ η he i.1)
  change testFourierCoeff (per (Q.prod R) hM Z') ((blocks a b ℤ).symm i.2) = _
  rw [hp]
  exact coeffTensor _ _ i.2

end Expansion
open Expansion LocalProof

theorem schwartzExpansion : ExpansionSpec.statement := by
  intro a b
  obtain ⟨Q,K,θ,hK,hθ⟩ := window a
  obtain ⟨R,L,η,hL,hη⟩ := window b
  obtain ⟨χ,hχ⟩ := chooseCut Q hK
  obtain ⟨ξ,hξ⟩ := chooseCut R hL
  have hM : (productCompact K L : Set (Euclidean (a+b))) ⊆ (Q.prod R).region := by
    rw [Q.region_prod R]
    exact fun _ hz => ⟨hK hz.1,hL hz.2⟩
  have hg : Growth (pairGrid a b) (jointAtom Q R χ ξ) :=
    pairGrowth (pairTransfer Q R χ ξ)
  have hs := expand (pairGrid a b) (pairUnity hθ hη) hg (jointRapid Q R hM)
    (jointExpands Q R hM χ ξ hχ hξ)
  exact ⟨atoms (singleGrid a) (basis Q χ), atoms (singleGrid b) (basis R ξ),
    coeffs (singleGrid a) θ (coeff Q hK), coeffs (singleGrid b) η (coeff R hL),
    coeffs (pairGrid a b) (productStage θ η) (jointCoeff Q R hM),
    atoms (pairGrid a b) (jointAtom Q R χ ξ),
    factor hθ (single Q hK χ hχ).2 (singleRapid Q hK),
    factor hη (single R hL ξ hξ).2 (singleRapid R hL),
    jointTensor Q R χ ξ, jointFactor Q R hK hL hM θ η,
    fast _ _ (jointRapid Q R hM),hs,dense_span hs⟩

end
end JointAnalysis.AN11
