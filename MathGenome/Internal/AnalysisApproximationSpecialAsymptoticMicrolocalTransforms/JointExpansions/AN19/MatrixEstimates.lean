import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.MatrixEstimates
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Topology
open scoped ContDiff Matrix.Norms.L2Operator
namespace JointExpansions.AN19.MatrixEstimates
open Bookkeeping C01_02
open private prodBd sumBd build firstBd smMix negBd monoBd congrBd baseBd oneWord valBd from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02
variable {n q : ℕ} [NeZero q]
private abbrev op {k : ℕ} := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin k)

private lemma lower (A : Sq q) (c : ℝ) :
    c ≤ least A ↔ ∀ v : Vec q, c * ‖v‖ ≤ ‖op A v‖ := by
  constructor
  · intro h v
    by_cases hv : v = 0
    · simp [hv]
    have hp := norm_pos_iff.mpr hv
    have e : ‖(‖v‖ : ℂ)⁻¹ • v‖ = 1 := norm_smul_inv_norm hv
    unfold least at h
    have b := h.trans (ciInf_le (by exact ⟨0, by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩)
      ⟨_,e⟩)
    dsimp at b
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le,
      inv_mul_eq_div] at b
    exact (le_div_iff₀ hp).mp b
  · intro h
    let : Nonempty {v : Vec q // ‖v‖ = 1} :=
      ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    exact le_ciInf fun v => by simpa [v.property] using h v.val

private lemma lip (A B : Sq q) : least A - ‖A-B‖ ≤ least B := by
  apply (lower _ _).mpr
  intro v
  have h := (lower A _).mp le_rfl v
  have b := (op (A-B)).le_opNorm v
  rw [Matrix.l2_opNorm_toEuclideanCLM, map_sub, sub_apply] at b
  rw [sub_mul]
  linarith [norm_sub_norm_le (op A v) (op B v)]

theorem stability : Expected.stability := by
  intro q _ A B
  have b := lip B A
  rw [norm_sub_rev] at b
  exact abs_le.mpr ⟨by linarith, by linarith [lip A B]⟩

theorem inverseCriterion : Expected.inverseCriterion := by
  intro q _ A c hc
  rw [lower]
  constructor
  · intro h
    have hu : IsUnit A := by
      apply Matrix.mulVec_injective_iff_isUnit.mp
      intro v w e
      have eq : op A (WithLp.toLp 2 v) = op A (WithLp.toLp 2 w) := by
        simp only [Matrix.toEuclideanCLM_toLp, e]
      have b := h (WithLp.toLp 2 v - WithLp.toLp 2 w)
      rw [map_sub, eq, sub_self, norm_zero] at b
      exact congrArg WithLp.ofLp (sub_eq_zero.mp (norm_le_zero_iff.mp
        (nonpos_of_mul_nonpos_right b hc)))
    refine ⟨hu, ?_⟩
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [le_inv_mul_iff₀ hc]
    have b := h (op (Ring.inverse A) v)
    rwa [← mul_apply_eq_comp, ← map_mul, Ring.mul_inverse_cancel _ hu,
      map_one, one_apply_eq_self] at b
  · rintro ⟨hu,b⟩ v
    have h := (op (Ring.inverse A)).le_opNorm (op A v)
    rw [Matrix.l2_opNorm_toEuclideanCLM, ← mul_apply_eq_comp, ← map_mul,
      Ring.inverse_mul_cancel _ hu, map_one, one_apply_eq_self] at h
    exact (le_inv_mul_iff₀ hc).mp (h.trans (mul_le_mul_of_nonneg_right b (norm_nonneg _)))


private def entry (i j : Fin q) : Sq q →L[ℝ] ℂ :=
  (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap

omit [NeZero q] in
private lemma entry_le (A : Sq q) (i j : Fin q) : ‖A i j‖ ≤ ‖A‖ := by
  let v : Vec q := EuclideanSpace.single j 1
  have b := (PiLp.norm_apply_le (op A v) i).trans ((op A).le_opNorm v)
  simpa [op,v,Matrix.mulVec, dotProduct,
    Matrix.l2_opNorm_toEuclideanCLM] using b

private def assemble (k : ℕ) : (Fin k → Fin k → ℂ) →L[ℝ] Sq k :=
  (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.toContinuousLinearMap

variable {S : Set (E n × E n)} {z : E n × E n} {a b : Mat n q q}
private def Good (S : Set (E n × E n)) (z : E n × E n) (N : ℕ) (A m : ℝ)
    (a : Mat n q q) : Prop :=
  EntrywiseSym (fun f => ContDiffOn ℝ ∞ f S ∧ Bound N A m f z) a

private lemma mulGood (q N : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {S : Set (E n × E n)} {z : E n × E n}
    {m l : ℝ} {a b : Mat n q q}, IsOpen S → z ∈ S → Good S z N A m a →
    Good S z N B l b → Good S z N C (m+l) (fun w => a w * b w) := by
  obtain ⟨C,hC,h⟩ := prodBd N A B hA hB
  refine ⟨q*C,by positivity,?_⟩
  intro n S z m l a b hs hz ha hb i j
  -- Smoothness is needed only on S, the open locus of invertibility.
  let row := fun k w => a w i k
  let col := fun k w => b w k j
  have sum := sumBd (N := N) (A := C) (m := m+l) hs hz
    (fun k => row k * col k) (fun k =>
      ⟨(ha i k).1.mul (hb k j).1, h hs hz (ha i k).1 (hb k j).1
        (ha i k).2 (hb k j).2⟩) Finset.univ
  rw [show (fun w => (a w * b w) i j) = ∑ k, row k * col k by
    ext w
    simp only [Finset.sum_apply, Pi.mul_apply, Matrix.mul_apply, row, col]]
  simpa only [Finset.card_univ, Fintype.card_fin] using sum

omit [NeZero q] in
private lemma derivEntry (ha : DifferentiableAt ℝ a z) (i j : Fin q) (v : E n × E n) :
    fderiv ℝ (fun w => a w i j) z v = fderiv ℝ a z v i j :=
  DFunLike.congr_fun (((entry i j).hasFDerivAt.comp z ha.hasFDerivAt).fderiv) v

omit [NeZero q] in
private lemma derivInv (ha : DifferentiableAt ℝ a z) (hu : IsUnit (a z)) (v : E n × E n) :
    fderiv ℝ (fun w => Ring.inverse (a w)) z v =
      -(Ring.inverse (a z) * fderiv ℝ a z v * Ring.inverse (a z)) := by
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).comp z ha.hasFDerivAt
  rw [show (fun w => Ring.inverse (a w)) = Ring.inverse ∘ a from rfl,h.fderiv]
  have e : Ring.inverse (a z) = ↑hu.unit⁻¹ := Ring.inverse_unit hu.unit
  rw [e]
  rfl

omit [NeZero q] in
private lemma invGood (q N : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {S : Set (E n × E n)} {z : E n × E n}
    {m : ℝ} {a : Mat n q q}, IsOpen S → z ∈ S → Good S z N A m a →
    ContDiffOn ℝ ∞ a S → (∀ w ∈ S, IsUnit (a w)) →
    ‖Ring.inverse (a z)‖ ≤ B * rho z.2 ^ (-m) →
    Good S z N C (-m) (fun w => Ring.inverse (a w)) := by
  induction N with
  | zero => exact ⟨B,hB,by
      intro n S z m a hs hz h ha hu hb i j
      refine ⟨?_,baseBd ((entry_le _ i j).trans hb)⟩
      intro w hw
      exact ((entry i j).contDiff.contDiffAt.comp w
        ((contDiffAt_ringInverse ℝ (hu w hw).unit).comp w
          (ha.contDiffAt (hs.mem_nhds hw)))).contDiffWithinAt⟩
  | succ N ih =>
    obtain ⟨C,hC,ih⟩ := ih
    obtain ⟨D,hD,p⟩ := mulGood q N C A hC hA
    obtain ⟨F,hF,r⟩ := mulGood q N D C hD hC
    refine ⟨max B F,le_max_of_le_left hB,?_⟩
    intro n S z m a hs hz h ha hu hb
    let b := fun w => Ring.inverse (a w)
    have k : Good S z N C (-m) b := ih hs hz
      (fun i j => ⟨(h i j).1,monoBd (h i j).2 (Nat.le_succ _) le_rfl⟩) ha hu hb
    intro i j
    refine ⟨(k i j).1,build hs hz (k i j).1 ((entry_le _ i j).trans
      (hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by unfold rho; positivity) _)))) ?_⟩
    intro α β he
    obtain ⟨v,hv⟩ := oneWord α β he
    let d : Mat n q q := fun w => Matrix.of fun i j => mixed α β (fun u => a u i j) w
    have hd : Good S z N A (m - degree β) d := fun i j =>
      ⟨smMix hs (h i j).1 α β,firstBd hs hz (h i j).1 (h i j).2 he⟩
    have t := negBd (r hs hz (p hs hz k hd) k i j).2
    rw [show -m + (m - degree β) + -m = -m - degree β by ring] at t
    apply congrBd (monoBd t le_rfl (le_max_right _ _))
    rw [hv]
    filter_upwards [hs.mem_nhds hz] with w hw
    have da := (ha.contDiffAt (hs.mem_nhds hw)).differentiableAt (by simp)
    have db : DifferentiableAt ℝ b w :=
      (differentiableAt_inverse (𝕜 := ℝ) (hu w hw)).comp w da
    have ed : d w = fderiv ℝ a w v := by
      ext i j
      change mixed α β _ w = _
      rw [hv]
      exact derivEntry da i j v
    change -((b w * d w * b w) i j) = fderiv ℝ (fun u => b u i j) w v
    rw [ed,derivEntry db]
    unfold b
    rw [derivInv da (hu w hw)]
    rfl

private lemma positive (ξ : E n) : 0 < rho ξ := by unfold rho; positivity

theorem inverseEstimates : Expected.inverseEstimates := by
  intro n q _ U m a ha K hK hcK c hc α β
  let N := degree α + degree β
  have u := (ha 0 0).1
  let T := U ×ˢ (Set.univ : Set (E n))
  have ho : IsOpen T := u.prod isOpen_univ
  have h : ContDiffOn ℝ ∞ a T :=
    (assemble q).contDiff.comp_contDiffOn
      (f := fun w i j => a w i j) (contDiffOn_pi.mpr fun i =>
        contDiffOn_pi.mpr fun j => (ha i j).2.1)
  let S := T ∩ a ⁻¹' {M | IsUnit M}
  have hs : IsOpen S := h.continuousOn.isOpen_inter_preimage ho Units.isOpen
  choose M hM b using fun ij : Fin q × Fin q =>
    finite_bounds ((ha ij.1 ij.2).2.2 K hK hcK) N
  obtain ⟨A,hA⟩ := Finite.bddAbove_range M
  have hA' (i j : Fin q) := hA (Set.mem_range_self (f := M) (i,j))
  obtain ⟨C,hC,k⟩ := invGood q N A c⁻¹ ((hM (0,0)).trans (hA' 0 0)) (by positivity)
  refine ⟨C,hC,?_⟩
  intro x hx ξ he
  have hp := positive ξ
  obtain ⟨hu,hb⟩ := (inverseCriterion _ _ (by positivity)).mp he
  rw [mul_inv, ← Real.rpow_neg hp.le] at hb
  have hz : (x,ξ) ∈ S := ⟨⟨hK hx,trivial⟩,hu⟩
  have g : Good S (x,ξ) N A m a := fun i j =>
    ⟨(ha i j).2.1.mono Set.inter_subset_left,monoBd (b (i,j) x hx ξ) le_rfl (hA' i j)⟩
  refine ⟨hu,?_⟩
  intro i j
  have r := k hs hz g (h.mono Set.inter_subset_left) (fun _ hw => hw.2) hb i j
  exact ⟨r.1.contDiffAt (hs.mem_nhds hz),r.2 α β le_rfl⟩

private abbrev Ray (n : ℕ) := (E n × E n) × ℝ
private def dil (y : Ray n) := (y.1.1,y.2 • y.1.2)
private def along (z : E n × E n) : Filter (Ray n) := 𝓝 z ×ˢ atTop

private lemma large (hz : z.2 ≠ 0) :
    Tendsto (fun y => ‖(dil y).2‖) (along z) atTop := by
  have t : Tendsto (@Prod.snd (E n × E n) ℝ) (along z) atTop := tendsto_snd
  have u : Tendsto (@Prod.fst (E n × E n) ℝ) (along z) (𝓝 z) := tendsto_fst
  apply (t.atTop_mul_pos (norm_pos_iff.mpr hz) (continuous_snd.continuousAt.tendsto.comp u).norm).congr'
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with y hy
  simp [dil,norm_smul, Real.norm_of_nonneg hy.le]

private lemma ratio :
    Tendsto (fun y => rho (dil y).2 / y.2) (along z) (𝓝 ‖z.2‖) := by
  have t : Tendsto (@Prod.snd (E n × E n) ℝ) (along z) atTop := tendsto_snd
  have u : Tendsto (@Prod.fst (E n × E n) ℝ) (along z) (𝓝 z) := tendsto_fst
  have b := ((((tendsto_const_nhds (x := (1:ℝ))).div_atTop t).pow 2).add
    ((continuous_snd.continuousAt.tendsto.comp u).norm.pow 2)).sqrt
  simp only [zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq (norm_nonneg _)] at b
  apply b.congr'
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with y hy
  dsimp [rho,dil]
  rw [norm_smul,Real.norm_of_nonneg hy.le]
  conv_rhs => arg 2; rw [← Real.sqrt_sq hy.le]
  rw [← Real.sqrt_div (by positivity)]
  congr 1
  field_simp

variable {U : Set (E n)} {m : ℝ}

private lemma rayLimit {f g : Sym n} (h : PrincipalHomogeneous U m f g)
    (hx : z.1 ∈ U) (hz : z.2 ≠ 0) :
    Tendsto (fun y => (y.2 ^ m)⁻¹ • f (dil y)) (along z) (𝓝 (g z)) := by
  obtain ⟨χ,b,⟨hf,hχ,hb,hr⟩,hg⟩ := h
  obtain ⟨K,hK,hxK,hKU⟩ := exists_compact_subset hf.1 hx
  obtain ⟨R,hR⟩ := hχ.2.2
  have e := hr 1 (by decide)
  simp only [Nat.cast_one] at e
  obtain ⟨M,_,hM⟩ := finite_bounds (e.2.2 K hKU hK) 0
  have b0 := hb 0
  simp only [Nat.cast_zero, sub_zero] at b0
  have t : Tendsto (@Prod.snd (E n × E n) ℝ) (along z) atTop := tendsto_snd
  have u : Tendsto (@Prod.fst (E n × E n) ℝ) (along z) (𝓝 z) := tendsto_fst
  have s : (U ×ˢ {ξ : E n | ξ ≠ 0}) ∈ 𝓝 z :=
    (hf.1.prod (isOpen_ne_fun continuous_id continuous_const)).mem_nhds ⟨hx,hz⟩
  have l : Tendsto (fun y => b 0 y.1) (along z) (𝓝 (g z)) := by
    rw [show g z = b 0 z from hg _ hx _ hz]
    exact (b0.2.continuousOn.continuousAt s).tendsto.comp u
  suffices Tendsto (fun y => (y.2 ^ m)⁻¹ • f (dil y) - b 0 y.1) (along z) (𝓝 0) by
    simpa using this.add l
  have bound := ((tendsto_const_nhds (x := M)).mul
    ((ratio (z := z)).rpow_const (p := m-1) (.inl (norm_ne_zero_iff.mpr hz)))).div_atTop t
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ bound
  filter_upwards [u.eventually s, (continuous_fst.continuousAt.tendsto.comp u).eventually (mem_interior_iff_mem_nhds.mp hxK),
    t.eventually (eventually_gt_atTop 0), (large hz).eventually (eventually_gt_atTop R)]
    with y hy hk ht hr'
  have d := valBd (hM _ hk (dil y).2)
  change ‖remainderSym f χ b 1 (dil y)‖ ≤ M * rho (dil y).2 ^ (m - 1) at d
  have ep : b 0 (dil y) = (y.2 ^ m) • b 0 y.1 := b0.1 _ hy.1 _ hy.2 _ ht
  simp only [remainderSym,Finset.sum_range_one,hR _ hr',one_mul,ep] at d
  have hp := Real.rpow_pos_of_pos ht m
  rw [← inv_smul_smul₀ hp.ne' (b 0 y.1), ← smul_sub,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_eq_div,
    Real.div_rpow (positive _).le ht.le, Real.rpow_sub_one ht.ne']
  convert div_le_div_of_nonneg_right d hp.le using 1
  field_simp

private lemma scaled (A : Sq q) (c t r : ℝ) (ht : 0 < t) (hr : 0 < r) :
    c * (r/t) ^ m ≤ least ((t ^ m)⁻¹ • A) ↔ c * r ^ m ≤ least A := by
  rw [lower,lower,Real.div_rpow hr.le ht.le]
  apply forall_congr'
  intro v
  have hp := Real.rpow_pos_of_pos ht m
  have eq : op ((t ^ m)⁻¹ • A) v = (t ^ m)⁻¹ • op A v := by
    rw [← Complex.coe_smul, map_smul, smul_apply, Complex.coe_smul]
  rw [eq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_eq_div,
    ← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hp]

private lemma unit_pos (A : Sq q) : IsUnit A ↔ 0 < least A := by
  constructor
  · intro h
    have hp : 0 < ‖Ring.inverse A‖ + 1 := by positivity
    exact lt_of_lt_of_le (inv_pos.mpr hp)
      ((inverseCriterion A _ (inv_pos.mpr hp)).mpr ⟨h,by rw [inv_inv]; linarith⟩)
  · intro h
    exact ((inverseCriterion A _ h).mp le_rfl).1

private lemma leastLimit {p : Mat n q q}
    (h : ∀ i j, PrincipalHomogeneous U m (fun w => a w i j) (fun w => p w i j))
    (hx : z.1 ∈ U) (hz : z.2 ≠ 0) :
    Tendsto (fun y => least ((y.2 ^ m)⁻¹ • a (dil y))) (along z) (𝓝 (least (p z))) := by
  have l : Tendsto (fun y => fun i j => (y.2 ^ m)⁻¹ • a (dil y) i j) (along z)
      (𝓝 (fun i j => p z i j)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => rayLimit (h i j) hx hz
  have k : Tendsto (fun y => (y.2 ^ m)⁻¹ • a (dil y)) (along z) (𝓝 (p z)) :=
    (assemble q).continuous.continuousAt.tendsto.comp l
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun y => stability _ _) (tendsto_iff_norm_sub_tendsto_zero.mp k)

omit [NeZero q] in
private lemma cone (ho : IsOpen U) (hx : z.1 ∈ U) (hz : z.2 ≠ 0)
    (P : E n × E n → Prop) (h : ∀ᶠ y in along z, P (dil y)) :
    ∃ V : Set (E n × E n), IsOpen V ∧ z ∈ V ∧
      (∀ w ∈ V, w.1 ∈ U ∧ w.2 ≠ 0 ∧ ∀ r : ℝ, 0 < r → (w.1,r • w.2) ∈ V) ∧
      ∃ R : ℝ, 0 < R ∧ ∀ w ∈ V, R ≤ ‖w.2‖ → P w := by
  obtain ⟨f,hf,g,hg,hfg⟩ := eventually_prod_iff.mp h
  obtain ⟨T,hT⟩ := eventually_atTop.1 hg
  let L := ‖z.2‖ + 1
  have hl : 0 < L := by unfold L; positivity
  let W := interior {w : E n × E n | f w ∧ ‖w.2‖ < L}
  have hw : z ∈ W := mem_interior_iff_mem_nhds.mpr
    (hf.and (continuous_snd.norm.continuousAt.eventually (gt_mem_nhds (by unfold L; linarith))))
  let V := {w : E n × E n | w.1 ∈ U ∧ w.2 ≠ 0 ∧
    ∃ t : ℝ, 0 < t ∧ (w.1,t⁻¹ • w.2) ∈ W}
  refine ⟨V,?_,⟨hx,hz,1,one_pos,by simpa using hw⟩,?_,max T 1 * L,
    mul_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) hl,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro w ⟨hu,hn,t,ht,hw'⟩
    have k : Continuous (fun w : E n × E n => (w.1,t⁻¹ • w.2)) :=
      by fun_prop
    filter_upwards [continuous_fst.continuousAt (ho.mem_nhds hu),
      continuous_snd.continuousAt (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hn),
      k.continuousAt (isOpen_interior.mem_nhds hw')] with v hv hv' hv''
    exact ⟨hv,hv',t,ht,hv''⟩
  · rintro w ⟨hu,hn,t,ht,hw'⟩
    refine ⟨hu,hn,fun r hr => ⟨hu,smul_ne_zero hr.ne' hn,r*t,by positivity,?_⟩⟩
    simp only [mul_inv_rev, mul_smul, inv_smul_smul₀ hr.ne']
    exact hw'
  · rintro w ⟨_,_,t,ht,hw'⟩ hb
    obtain ⟨hf',hb'⟩ := interior_subset hw'
    change ‖t⁻¹ • w.2‖ < L at hb'
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ t⁻¹),
      inv_mul_lt_iff₀ ht] at hb'
    have ht' := (le_max_left T 1).trans
      (le_of_mul_le_mul_right (hb.trans hb'.le) hl)
    simpa [dil,smul_inv_smul₀ ht.ne'] using hfg hf' (hT t ht')

theorem principalCriterion : Expected.principalCriterion := by
  intro n q _ U m a p h z hx hz
  have hp := norm_pos_iff.mpr hz
  have hl := leastLimit h hx hz
  have t : Tendsto (@Prod.snd (E n × E n) ℝ) (along z) atTop := tendsto_snd
  have u : Tendsto (@Prod.fst (E n × E n) ℝ) (along z) (𝓝 z) := tendsto_fst
  have l (c : ℝ) := (tendsto_const_nhds (x := c)).mul
    ((ratio (z := z)).rpow_const (p := m) (.inl hp.ne'))
  rw [unit_pos]
  constructor
  · rintro ⟨V,hV,hzV,hcone,c,R,hc,_,hb⟩
    have : (along z).NeBot := by unfold along; infer_instance
    refine lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hp m))
      (le_of_tendsto_of_tendsto (l c) hl ?_)
    filter_upwards [u.eventually (hV.mem_nhds hzV), t.eventually (eventually_gt_atTop 0),
      (large hz).eventually (eventually_ge_atTop R)] with y hy ht hr
    exact (scaled _ _ _ _ ht (positive _)).mpr (hb _ ((hcone _ hy).2.2 _ ht) hr)
  · intro hb
    let c := least (p z) / 2 / ‖z.2‖ ^ m
    have hn := Real.rpow_pos_of_pos hp m
    have hc : 0 < c := by unfold c; positivity
    have he : c * ‖z.2‖ ^ m < least (p z) := by
      unfold c
      rw [div_mul_cancel₀ _ hn.ne']
      linarith
    obtain ⟨χ,b,hb',_⟩ := h 0 0
    have ev : ∀ᶠ y in along z, c * rho (dil y).2 ^ m ≤ least (a (dil y)) := by
      obtain ⟨d,hd,hd'⟩ := exists_between he
      filter_upwards [(l c).eventually (gt_mem_nhds hd), hl.eventually (lt_mem_nhds hd'),
        t.eventually (eventually_gt_atTop 0)] with y hy hy' ht
      exact (scaled _ _ _ _ ht (positive _)).mp (le_trans (le_of_lt hy) (le_of_lt hy'))
    obtain ⟨V,ho,hzV,hV,R,hR,hb''⟩ := cone hb'.1.1 hx hz
      (fun w => c * rho w.2 ^ m ≤ least (a w)) ev
    exact ⟨V,ho,hzV,hV,c,R,hc,hR,hb''⟩

end JointExpansions.AN19.MatrixEstimates
