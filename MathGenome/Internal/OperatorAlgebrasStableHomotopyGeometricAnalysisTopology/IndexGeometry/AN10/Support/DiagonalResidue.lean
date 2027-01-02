import Mathlib.NumberTheory.Harmonic.Bounds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DiagonalResidue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.StarRegion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D04.Dixmier
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

noncomputable section
namespace IndexGeometry.AN10.DiagonalResidue
open Torus StarRegion LogIdeal.Spec MeasureTheory Filter Topology Asymptotics
open FourVolumeAnalysis.AN09 ExpandedFA.CompactSpectral.SingularApproximation
variable {d : ℕ} [NeZero d] {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma invertCount (a : ℕ+ → ℝ) (c : ℝ → ℕ) (r : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hc : Tendsto (fun s => s * (c s : ℝ)) (𝓝[>] 0) (𝓝 r))
    (up : ∀ n : ℕ+, ∀ s, 0 < s → c s < n.val → a n ≤ s)
    (lo : ∀ n : ℕ+, ∀ s, 0 < s → n.val ≤ c s → s ≤ a n) :
    Tendsto (fun n : ℕ+ => (n.val : ℝ) * a n) atTop (𝓝 r) := by
  have hr : 0 ≤ r := ge_of_tendsto hc (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_nonneg (le_of_lt hs) (Nat.cast_nonneg _))
  have hn (n : ℕ+) : 0 < (n.val : ℝ) := by exact_mod_cast n.pos
  have aux (t : ℝ) (ht : 0 < t) := hc.comp
    (show Tendsto (fun n : ℕ+ => t / (n.val : ℝ)) atTop (𝓝[>] 0) from
      tendsto_nhdsWithin_iff.mpr ⟨(tendsto_natCast_atTop_atTop.comp
        tendsto_PNat_val_atTop_atTop).const_div_atTop t,
        Eventually.of_forall fun n => div_pos ht (hn n)⟩)
  apply tendsto_order.mpr
  constructor
  · intro t ht
    by_cases h : t < 0
    · exact Eventually.of_forall fun n => h.trans_le (mul_nonneg (hn n).le (ha n))
    obtain ⟨u,tu,ur⟩ := exists_between ht
    have hu := lt_of_le_of_lt (le_of_not_gt h) tu
    filter_upwards [(aux u hu).eventually (lt_mem_nhds ur)] with n h
    change u < u / (n.val : ℝ) * (c _ : ℝ) at h
    have eq := div_mul_cancel₀ u (hn n).ne'
    have lt := lt_of_mul_lt_mul_left (eq.trans_lt h) (div_pos hu (hn n)).le
    have l : n.val < c (u / n.val) := by exact_mod_cast lt
    rw [mul_comm]
    exact tu.trans_le ((div_le_iff₀ (hn n)).mp (lo n _ (div_pos hu (hn n)) l.le))
  · intro t ht
    obtain ⟨u,ru,ut⟩ := exists_between ht
    have hu := hr.trans_lt ru
    filter_upwards [(aux u hu).eventually (gt_mem_nhds ru)] with n h
    change u / (n.val : ℝ) * (c _ : ℝ) < u at h
    have eq := div_mul_cancel₀ u (hn n).ne'
    have lt := lt_of_mul_lt_mul_left (h.trans_eq eq.symm) (div_pos hu (hn n)).le
    have l : c (u / n.val) < n.val := by exact_mod_cast lt
    rw [mul_comm]
    exact lt_of_le_of_lt ((le_div_iff₀ (hn n)).mp (up n _ (div_pos hu (hn n)) l)) ut

lemma logAverage (A : H →L[ℂ] H) (r : ℝ)
    (h : Tendsto (fun n : ℕ+ => (n.val : ℝ) * mu A n) atTop (𝓝 r)) :
    Tendsto (normalizedSum A) atTop (𝓝 r) := by
  let g (i : ℕ) := ((i : ℝ) + 1)⁻¹
  let a (i : ℕ) := mu A ⟨i+1, Nat.succ_pos i⟩
  let L (n : ℕ) := Real.log ((n : ℝ)+1)
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hg (n : ℕ) : ∑ i ∈ Finset.range n, g i = (harmonic n : ℝ) := by
    simp [g,harmonic]
  have hh : Tendsto (fun n : ℕ => (harmonic n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => show L n ≤ _ by
      simpa [L] using log_add_one_le_harmonic n) hl
  have hs : Tendsto (fun i : ℕ => (i+1 : ℝ) * a i) atTop (𝓝 r) := by
    have t : Tendsto (fun i : ℕ => (⟨i+1,Nat.succ_pos i⟩ : ℕ+)) atTop atTop :=
      tendsto_atTop.2 fun n => (eventually_ge_atTop n.val).mono fun i hi =>
        show n.val ≤ i + 1 from Nat.le_succ_of_le hi
    apply (h.comp t).congr'
    filter_upwards with i
    change ((↑(i+1 : ℕ) : ℝ) * a i) = _
    simp
  have ho : (fun i => a i - r*g i) =o[atTop] g := by
    apply isLittleO_of_tendsto (by intro i hi; exact False.elim ((inv_ne_zero (by positivity : (i:ℝ)+1 ≠ 0)) hi))
    apply (tendsto_sub_nhds_zero_iff.mpr hs).congr'
    filter_upwards with i
    dsimp [g]
    field_simp
  have sum := (ho.sum_range (fun i => by dsimp [g]; positivity)
    (by simp_rw [hg]; exact hh)).tendsto_div_nhds_zero
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum,hg] at sum
  have ratio : Tendsto (fun n => (harmonic n : ℝ) / L n) atTop (𝓝 1) := by
    have t := Real.tendsto_harmonic_sub_log_add_one.div_atTop hl
    apply (show Tendsto (fun n => ((harmonic n : ℝ) - L n) / L n + 1) atTop (𝓝 1)
      by simpa using t.add_const 1).congr'
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with n hn
    rw [sub_div, div_self hn.ne', sub_add_cancel]
  have t := (sum.add_const r).mul ratio
  rw [zero_add,mul_one] at t
  apply (t.comp tendsto_PNat_val_atTop_atTop).congr'
  filter_upwards [(hh.comp tendsto_PNat_val_atTop_atTop).eventually
    (eventually_gt_atTop 0)] with n hn
  change 0 < (harmonic n.val : ℝ) at hn
  change ((_ - r * (harmonic n.val : ℝ)) / _ + r) * (_ / L n.val) =
    (∑ i ∈ Finset.range n.val, a i) / Real.log (1 + (n.val : ℝ))
  rw [add_comm (1:ℝ), ← mul_div_assoc, add_mul,div_mul_cancel₀ _ hn.ne',sub_add_cancel]

open InnerProductSpace
variable [CompleteSpace V] (U : H ≃ₗᵢ[ℂ] Seq d V)

def liftBlocks (B : Freq d → V →L[ℂ] V) {K : ℝ} (hk : 0 ≤ K) (hb : ∀ k, ‖B k‖ ≤ K) :=
  U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lp.mapCLM (E := fun _ => V) (F := fun _ => V) 2 B hk hb).comp
      U.toContinuousLinearEquiv.toContinuousLinearMap)

lemma lift_apply (B : Freq d → V →L[ℂ] V) {K : ℝ} (hk : 0 ≤ K) (hb : ∀ k, ‖B k‖ ≤ K)
    (x : H) (k : Freq d) : U (liftBlocks U B hk hb x) k = B k (U x k) := by
  change U (U.symm _) k = _
  rw [U.apply_symm_apply]
  rfl

def vec (v : V) (k : Freq d) := U.symm (lp.single 2 k v)

def cut (a : Freq d → ℝ) (v : V) (q : Finset (Freq d)) : H →L[ℂ] H :=
  ∑ j ∈ q, (a j : ℂ) • rankOne ℂ (vec U v j) (vec U v j)

lemma cut_apply (a : Freq d → ℝ) (v : V) (q : Finset (Freq d)) (x : H) (k : Freq d) :
    U (cut U a v q x) k = if k ∈ q then
      (a k : ℂ) • rankOne ℂ v v (U x k) else 0 := by
  classical
  simp only [cut,_root_.sum_apply,_root_.smul_apply,
    rankOne_apply,map_sum,map_smul,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply]
  by_cases h : k ∈ q
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem k h]
    · rw [← U.inner_map_map (vec U v k) x]
      simp [vec,lp.inner_single_left]
    · intro j _ hj
      simp [vec,lp.single_apply, Pi.single_eq_of_ne (Ne.symm hj)]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro j hj
    simp [vec,lp.single_apply, Pi.single_eq_of_ne (show k ≠ j by grind)]

lemma cut_rank (a : Freq d → ℝ) (v : V) (q : Finset (Freq d)) :
    (cut U a v q).toLinearMap.rank ≤ (q.card : Cardinal) := by
  classical
  have hr : (cut U a v q).range ≤ Submodule.span ℂ (q.image (vec U v) : Set H) := by
    rintro _ ⟨x,rfl⟩
    change cut U a v q x ∈ _
    simp only [cut, _root_.sum_apply, _root_.smul_apply,rankOne_apply]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_image.mpr ⟨j,hj,rfl⟩)))
  exact (Submodule.rank_mono hr).trans ((rank_span_finset_le _).trans
    (by exact_mod_cast Finset.card_image_le))

lemma cut_compact (a : Freq d → ℝ) (v : V) (q : Finset (Freq d)) :
    IsCompactOperator (cut U a v q) := by
  let F := cut U a v q
  have fd : FiniteDimensional ℂ F.range := Module.rank_lt_aleph0_iff.mp
    ((cut_rank U a v q).trans_lt Cardinal.natCast_lt_aleph0)
  exact (((isCompactOperator_id_iff_finiteDimensional.mpr fd).comp_clm
    F.rangeRestrict).clm_comp F.range.subtypeL)

lemma coord_bound (A : H →L[ℂ] H) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ x k, ‖U (A x) k‖ ≤ s * ‖U x k‖) : ‖A‖ ≤ s := by
  apply A.opNorm_le_bound hs
  intro x
  rw [← U.norm_map (A x), ← U.norm_map x, ← Real.norm_of_nonneg hs, ← norm_smul]
  exact lp.norm_mono (by norm_num) fun k => by
    simpa [norm_smul,abs_of_nonneg hs] using h x k

lemma lower (a : Freq d → ℝ) (v : V) (hv : ‖v‖ = 1)
    (A : H →L[ℂ] H) (ha : ∀ x k, U (A x) k = (a k : ℂ) • rankOne ℂ v v (U x k))
    (q : Finset (Freq d)) (F : H →L[ℂ] H) {s : ℝ} (hs : 0 < s)
    (hq : ∀ k ∈ q, s < a k) (hf : F.toLinearMap.rank < (q.card : Cardinal)) :
    s ≤ ‖A-F‖ := by
  classical
  by_contra! h
  have hi : LinearIndependent ℂ (fun j : q => F (vec U v j)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    let x := ∑ j : q, c j • vec U v j
    have fx : F x = 0 := by simpa only [x,map_sum,map_smul] using hc
    have xk (j : q) : U x j = c j • v := by
      simp only [x,map_sum,map_smul,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply]
      rw [Finset.sum_eq_single j]
      · simp [vec]
      · intro i _ hij
        simp [vec,lp.single_apply,Pi.single_eq_of_ne (show j.val ≠ i.val from
          fun e => hij (Subtype.ext e.symm))]
      · simp
    have ge : s * ‖x‖ ≤ ‖A x‖ := by
      rw [← U.norm_map (A x), ← U.norm_map x, ← Real.norm_of_nonneg hs.le, ← norm_smul]
      apply lp.norm_mono (by norm_num)
      intro k
      rw [ha]
      by_cases hk : k ∈ q
      · have e : U x k = c ⟨k,hk⟩ • v := xk ⟨k,hk⟩
        simp [e,rankOne_apply,inner_self_eq_norm_sq_to_K,hv,norm_smul,
          abs_of_pos hs, abs_of_pos (hs.trans (hq k hk))]
        exact mul_le_mul_of_nonneg_right (hq k hk).le (norm_nonneg _)
      · have e : U x k = 0 := by
          simp only [x,map_sum,map_smul,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply]
          apply Finset.sum_eq_zero
          intro j _
          simp [vec,lp.single_apply,Pi.single_eq_of_ne (show k ≠ j.val by grind)]
        simp [e]
    have le := (A-F).le_opNorm x
    rw [_root_.sub_apply,fx,sub_zero] at le
    have zx : x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg x])
    intro j
    have t := congrArg norm (xk j)
    simpa [zx,norm_smul,hv] using t.symm
  let f : q → F.range := fun j => ⟨F (vec U v j), ⟨_,rfl⟩⟩
  have hi' : LinearIndependent ℂ f := hi.of_comp F.range.subtype
  have hh := hi'.cardinal_lift_le_rank
  simp only [Cardinal.mk_fintype,Fintype.card_coe,Cardinal.lift_natCast] at hh
  exact (not_lt_of_ge hh) (by simpa only [Cardinal.lift_natCast] using Cardinal.lift_lt.mpr hf)

open scoped ComplexOrder
open ContinuousLinearMap
set_option maxHeartbeats 800000

lemma positiveBlock (v : V) (hv : ‖v‖ = 1) (b : C(S d, ℝ)) (hb : ∀ θ, 0 ≤ b θ) :
    let r := (∫ θ, b θ ∂area d) / (d * (2 * Real.pi)^d)
    ∃ A : H →L[ℂ] H, (∀ x k, U (A x) k =
      (diagonal b k : ℂ) • rankOne ℂ v v (U x k)) ∧
      A.IsPositive ∧ MemLogIdeal A ∧
      Tendsto (fun n : ℕ+ => (n.val : ℝ) * mu A n) atTop (𝓝 r) ∧
      Tendsto (normalizedSum A) atTop (𝓝 r) := by
  classical
  intro r
  obtain ⟨fin,cnt⟩ := StarRegion.counting b hb
  let a := diagonal b
  have nn (k) : 0 ≤ a k := by
    unfold a diagonal symbol
    split
    · exact le_rfl
    · exact div_nonneg (hb _) (by positivity)
  obtain ⟨C,hC⟩ := ((fin 1 one_pos).1.image a).bddAbove
  let B (k : Freq d) := (a k : ℂ) • rankOne ℂ v v
  have bn (k) : ‖B k‖ = a k := by
    simp [B,norm_smul,norm_rankOne,hv,abs_of_nonneg (nn k)]
  have bd (k) : ‖B k‖ ≤ max 1 C := by
    rw [bn]
    by_cases h : 1 < a k
    · exact le_max_of_le_right (hC ⟨k,h,rfl⟩)
    · exact le_max_of_le_left (le_of_not_gt h)
  let A := liftBlocks U B (le_max_of_le_left zero_le_one) bd
  have ha (x k) : U (A x) k = (a k : ℂ) • rankOne ℂ v v (U x k) :=
    lift_apply U B _ bd x k
  let q (s : ℝ) (hs : 0 < s) := (fin s hs).1.toFinset
  have card (s hs) : (q s hs).card = (above b s).ncard := (Set.ncard_eq_toFinset_card _ (fin s hs).1).symm
  have err (s hs) : ‖A - cut U a v (q s hs)‖ ≤ s := by
    apply coord_bound U _ hs.le
    intro x k
    rw [_root_.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,cut_apply,ha]
    split
    · simp only [sub_self,norm_zero]; exact mul_nonneg hs.le (norm_nonneg _)
    · next h =>
      rw [sub_zero]
      apply (B k).le_of_opNorm_le _ (U x k)
      rw [bn]
      exact le_of_not_gt fun h' => h ((fin s hs).1.mem_toFinset.mpr h')
  have closed : IsClosed {T : H →L[ℂ] H | IsCompactOperator T ∧ 0 ≤ T} :=
    isClosed_setOfPred_isCompactOperator.inter isClosed_Ici
  have both : IsCompactOperator A ∧ 0 ≤ A := by
    apply closed.closure_subset
    rw [Metric.mem_closure_iff]
    intro ε hε
    let Q := q (ε/2) (half_pos hε)
    refine ⟨cut U a v Q, ⟨cut_compact U a v Q, ?_⟩, ?_⟩
    · apply Finset.sum_nonneg
      intro k _
      exact nonneg_iff_isPositive.mpr ((isPositive_rankOne_self _).smul_of_nonneg
        (Complex.zero_le_real.mpr (nn k)))
    · rw [dist_eq_norm]
      exact (err _ (half_pos hε)).trans_lt (half_lt_self hε)
  have best (n : ℕ+) : mu A n =
      ExpandedFA.CompactSpectral.SingularApproximation.Spec.ApproximationNumberValue A n.val := by
    change FourVolumeAnalysis.AN09.Specs.singularSeqValue A (n.val - 1) = _
    rw [singularSeq_best A both.1,Nat.sub_add_cancel n.pos]
  have lim : Tendsto (fun n : ℕ+ => (n.val : ℝ) * mu A n) atTop (𝓝 r) := by
    refine invertCount _ (fun s => (above b s).ncard) r
      (fun n => (singularSeq_properties A both.1).1 _) cnt ?_ ?_
    · intro n s hs h
      rw [best]
      refine (approximationNumber_le_error ℂ H H A _ n.val ?_).trans (err s hs)
      apply (cut_rank U a v _).trans_lt
      rw [card s hs]
      exact_mod_cast h
    · intro n s hs h
      rw [best]
      apply le_approximationNumber ℂ H H A n.val n.pos
      intro F hf
      refine lower U a v hv A ha (q s hs) F hs
        (fun k hk => (fin s hs).1.mem_toFinset.mp hk) (hf.trans_le ?_)
      rw [card s hs]
      exact_mod_cast h
  have avg := logAverage A r lim
  exact ⟨A,ha,nonneg_iff_isPositive.mp both.2,Dixmier.ofLimit both.1 avg,lim,avg⟩

theorem scalar : IndexGeometry.AN10.DiagonalResidue.Specs.scalar := by
  intro d _ b hb H _ _ _ U
  obtain ⟨A,h,p,m,l,t⟩ := positiveBlock U 1 norm_one b hb
  refine ⟨A,?_,p,m,l,t⟩
  intro x k
  simp [h]

def angular {W : Type} [TopologicalSpace W] [Zero W] (g : C(S d,W)) (k : Freq d) :=
  if h : point k = 0 then 0 else g ((homeomorphUnitSphereProd (E d)) ⟨point k,h⟩).1

def weight (k : Freq d) := (diagonal (1 : C(S d,ℝ)) k : ℂ)

def den (d : ℕ) := (d : ℂ) * (2 * Real.pi)^d

variable {ω : BoundedSequence →ₗ[ℂ] ℂ} {F : (H →L[ℂ] H) → ℂ}

def Good (v : V) (F : (H →L[ℂ] H) → ℂ) (g : C(S d,ℂ)) : Prop :=
  ∃ A : H →L[ℂ] H, MemLogIdeal A ∧ F A = (∫ θ, g θ ∂area d) / den d ∧
    ∀ x k, U (A x) k = (weight k * angular g k) • rankOne ℂ v v (U x k)

open DixmierAdd
lemma cornerTrace (v : V) (hv : ‖v‖ = 1) (w : TraceLaws ω F) (g : C(S d,ℂ)) :
    Good U v F g := by
  have plus {f g : C(S d,ℂ)} (hf : Good U v F f) (hg : Good U v F g) :
      Good U v F (f+g) := by
    obtain ⟨A,a,e,p⟩ := hf
    obtain ⟨B,b,l,q⟩ := hg
    refine ⟨A+B,memAdd a b,?_,?_⟩
    · simp only [w.2.1 A B a b,e,l,ContinuousMap.add_apply,
        integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),add_div]
    · intro x k
      have eq : angular (f+g) k = angular f k + angular g k := by
        unfold angular
        split <;> simp
      simp only [_root_.add_apply,map_add,lp.coeFn_add,Pi.add_apply,p,q,eq,mul_add,add_smul]
  have scale (z : ℂ) {f : C(S d,ℂ)} (hf : Good U v F f) : Good U v F (z • f) := by
    obtain ⟨A,a,e,p⟩ := hf
    refine ⟨z • A,memSmul a z,?_,?_⟩
    · simp only [w.2.2.1 z A a,e,ContinuousMap.smul_apply,smul_eq_mul,
        integral_const_mul,mul_div_assoc]
    · intro x k
      have eq : angular (z • f) k = z * angular f k := by
        unfold angular
        split <;> simp
      simp only [_root_.smul_apply,map_smul,lp.coeFn_smul,Pi.smul_apply,p,eq,smul_smul,
        mul_left_comm z]
  let emb (b : C(S d,ℝ)) : C(S d,ℂ) := ⟨fun θ => (b θ : ℂ),by fun_prop⟩
  have pos (b : C(S d,ℝ)) (hb : ∀ θ, 0 ≤ b θ) : Good U v F (emb b) := by
    obtain ⟨A,p,h,m,_,t⟩ := positiveBlock U v hv b hb
    obtain ⟨c,hc,e⟩ := w.2.2.2.2 A m h
    refine ⟨A,m,?_,?_⟩
    · rw [e, w.1.2.1 c _ (show Tendsto (fun n => c n) atTop
        (𝓝 (↑((∫ θ, b θ ∂area d) / (d * (2 * Real.pi)^d)) : ℂ)) by
          simp_rw [hc]
          exact (Complex.continuous_ofReal.tendsto _).comp t)]
      simp [emb,den,integral_complex_ofReal]
    · intro x k
      rw [p]
      congr 1
      unfold weight diagonal symbol angular
      split <;> simp [emb,div_eq_mul_inv,mul_comm]
  have realpart (b : C(S d,ℝ)) : Good U v F (emb b) := by
    let f : C(S d,ℝ) := ⟨fun θ => max (b θ) 0, by fun_prop⟩
    let h : C(S d,ℝ) := ⟨fun θ => max (-b θ) 0, by fun_prop⟩
    have e : emb b = emb f + (-1 : ℂ) • emb h := by
      ext θ
      by_cases hθ : 0 ≤ b θ
      · simp [emb,f,h,max_eq_left hθ,max_eq_right (neg_nonpos.mpr hθ)]
      · have ht := le_of_not_ge hθ
        simp [emb,f,h,max_eq_right ht,max_eq_left (neg_nonneg.mpr ht)]
    rw [e]
    exact plus (pos f fun _ => le_max_right ..) (scale _ (pos h fun _ => le_max_right ..))
  let re : C(S d,ℝ) := ⟨fun θ => (g θ).re,by fun_prop⟩
  let im : C(S d,ℝ) := ⟨fun θ => (g θ).im,by fun_prop⟩
  have e : g = emb re + Complex.I • emb im := by
    ext θ
    simp [emb,re,im]
    rw [mul_comm,Complex.re_add_im]
  rw [e]
  exact plus (realpart re) (scale _ (realpart im))

def coeff (v : V) (b : C(S d, V →L[ℂ] V)) : C(S d,ℂ) :=
  ⟨fun θ => inner ℂ v (b θ v), by fun_prop⟩

lemma extU {A B : H →L[ℂ] H} (h : ∀ x k, U (A x) k = U (B x) k) : A = B := by
  ext x
  exact U.injective (Subtype.ext (funext (h x)))

lemma column (v : V) (hv : ‖v‖ = 1) (w : TraceLaws ω F)
    (b : C(S d, V →L[ℂ] V)) (B D : H →L[ℂ] H)
    (hB : ∀ x k, U (B x) k = angular b k (U x k))
    (m : MemLogIdeal D) (hD : ∀ x k, U (D x) k = weight k • rankOne ℂ v v (U x k)) :
    F (B * D) = (∫ θ, coeff v b θ ∂area d) / den d := by
  let P := liftBlocks U (fun _ => rankOne ℂ v v) zero_le_one
    (fun _ => by simp [norm_rankOne,hv])
  have p (x k) : U (P x) k = rankOne ℂ v v (U x k) := lift_apply U _ _ _ x k
  have dp : D * P = D := by
    apply extU U
    intro x k
    simp [hD,p,inner_self_eq_norm_sq_to_K,hv]
  obtain ⟨A,_,e,h⟩ := cornerTrace U v hv w (coeff v b)
  have a : P * (B * D) = A := by
    apply extU U
    intro x k
    have c : angular (coeff v b) k = inner ℂ v (angular b k v) := by
      unfold angular
      split <;> simp [coeff]
    change U (P (B (D x))) k = _
    simp only [p,hB,hD,h,c,rankOne_apply,map_smul,smul_smul]
    congr 1
    ring
  rw [← e,← a,← w.2.2.2.1 _ P (Dixmier.mulMem m B).2,mul_assoc,dp]

lemma sumMem {ι : Type} (D : ι → H →L[ℂ] H) (m : ∀ i, MemLogIdeal (D i)) (s : Finset ι) :
    MemLogIdeal (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Dixmier.dixmier.2 H).1
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact memAdd (m i) ih

lemma sumTrace {ι : Type} (w : TraceLaws ω F) (D : ι → H →L[ℂ] H)
    (m : ∀ i, MemLogIdeal (D i)) (s : Finset ι) :
    F (∑ i ∈ s, D i) = ∑ i ∈ s, F (D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w.2.2.1 0 0 (Dixmier.dixmier.2 H).1
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,w.2.1 _ _ (m i) (sumMem D m s),ih]

lemma normProduct [Nontrivial H] (D B : H →L[ℂ] H) (m : MemLogIdeal D) :
    logNorm (B * D) ≤ ‖B‖ * logNorm D := by
  apply ciSup_le
  intro n
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_ciSup m.2 n) (norm_nonneg B))
  change partialSum (B*D) n.val / _ ≤ _ * (partialSum D n.val / _)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.log_pos
    (lt_add_of_pos_right 1 (Nat.cast_pos.mpr n.pos))).le
  simpa using KyFan.ideal H D B 1 m.1 n.val

lemma block_apply (b : C(S d, V →L[ℂ] V)) (k : Freq d) (x : V) :
    block b k x = weight k • angular b k x := by
  unfold block weight diagonal symbol angular
  split
  · simp
  · simp only [ContinuousMap.one_apply,one_div,Complex.coe_smul,_root_.smul_apply]

theorem matrix : IndexGeometry.AN10.DiagonalResidue.Specs.matrix := by
  intro d _ V _ _ _ _ H _ _ _ U
  classical
  let e := stdOrthonormalBasis ℂ V
  have : Nontrivial H := by
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    refine ⟨U.symm (lp.single 2 0 v),0,?_⟩
    apply norm_pos_iff.mp
    rw [U.symm.norm_map,lp.norm_single (by norm_num)]
    exact norm_pos_iff.mpr hv
  have existsD (i : Fin (Module.finrank ℂ V)) :
      ∃ D : H →L[ℂ] H, MemLogIdeal D ∧
        ∀ x k, U (D x) k = weight k • rankOne ℂ (e i) (e i) (U x k) := by
    obtain ⟨D,h,_,m,_⟩ := positiveBlock U (e i) (e.orthonormal.norm_eq_one i)
      1 (fun _ => zero_le_one)
    exact ⟨D,m,h⟩
  choose D m act using existsD
  let R := ∑ i, D i
  have mr : MemLogIdeal R := sumMem D m _
  have hr (x k) : U (R x) k = weight k • U x k := by
    simp only [R,_root_.sum_apply,map_sum,lp.coeFn_sum,Finset.sum_apply,act,
      ← Finset.smul_sum,rankOne_apply,e.sum_repr']
  refine ⟨max 1 (logNorm R),lt_of_lt_of_le one_pos (le_max_left ..),?_⟩
  intro b
  have bound (k) : ‖angular b k‖ ≤ ‖b‖ := by
    unfold angular
    split
    · rw [norm_zero]; exact norm_nonneg b
    · exact b.norm_coe_le_norm _
  let B := liftBlocks U (angular b) (norm_nonneg b) bound
  have hB (x k) : U (B x) k = angular b k (U x k) := lift_apply U _ _ bound _ _
  have bn : ‖B‖ ≤ ‖b‖ := coord_bound U _ (norm_nonneg b) fun x k => by
    rw [hB]
    exact (angular b k).le_of_opNorm_le (bound k) _
  refine ⟨?_, B * R, ?_, (Dixmier.mulMem mr B).2, ?_, ?_⟩
  · have z : point (0 : Freq d) = 0 := by ext; simp [point]
    simp [block,z]
  · intro x k
    change U (B (R x)) k = _
    rw [hB,hr,map_smul,block_apply]
  · apply (normProduct R B mr).trans
    rw [mul_comm _ ‖b‖]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg B)).trans
      (mul_le_mul_of_nonneg_right bn (le_max_of_le_left zero_le_one))
  intro ω F w
  have tr (θ) : LinearMap.trace ℂ V (b θ).toLinearMap = ∑ i, coeff (e i) b θ :=
    LinearMap.trace_eq_sum_inner _ e
  have integr (i) : Integrable (coeff (e i) b) (area d) :=
    (coeff (e i) b).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change F (B * ∑ i, D i) = _ / den d
  rw [Finset.mul_sum, sumTrace w (fun i => B * D i) (fun i => (Dixmier.mulMem (m i) B).2)]
  simp_rw [tr]
  rw [integral_finsetSum _ (fun i _ => integr i), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ =>
    column U (e i) (e.orthonormal.norm_eq_one i) w b B (D i) hB (m i) (act i)

end IndexGeometry.AN10.DiagonalResidue
