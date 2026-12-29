import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D03_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D03_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CubeModes
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.OrthantCount

noncomputable section
open MeasureTheory Filter
open scoped Topology Real InnerProductSpace
namespace JointExpansions.AN19.Spectral
namespace Weyl
open Bracketing CubeEmbedding TorusEmbedding
variable {n M : ℕ}

lemma normalizeEigen {p : FormData n} {c : ℝ} (hr : Resolvent p c)
    {ι : Type} (u : ι → Space p) (t : ι → ℝ) (hu : ∀ i, u i ≠ 0)
    (ho : ∀ i j, i ≠ j → hermitian (u i) (u j) = 0)
    (hd : Dense (Submodule.span ℂ (Set.range u) : Set (Space p)))
    (he : ∀ i, operatorGraph p (u i) ((t i : ℂ) • u i)) :
    ∃ b : HilbertBasis ι ℂ (Space p), ∀ i, 0 < t i + c ∧
      operatorGraph p (b i) ((t i : ℂ) • b i) := by
  let v := fun i => (‖u i‖ : ℂ)⁻¹ • u i
  have hv : Orthonormal ℂ v := by
    constructor
    · intro i
      simp [v,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu i))]
    · intro i j hij
      simp [v,inner_smul_left,inner_smul_right,show ⟪u i,u j⟫_ℂ = 0 from ho j i hij.symm]
  have hs : Submodule.span ℂ (Set.range u) ≤ Submodule.span ℂ (Set.range v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have nz : (‖u i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hu i)
    simpa [v,smul_smul,nz] using (Submodule.span ℂ (Set.range v)).smul_mem
      (‖u i‖ : ℂ) (Submodule.subset_span (Set.mem_range_self (f := v) i))
  have hsp : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    intro x _
    have sub : (Submodule.span ℂ (Set.range u) : Set (Space p)) ⊆
        (Submodule.span ℂ (Set.range v) : Set (Space p)) := hs
    exact (closure_mono sub) (hd x)
  refine ⟨HilbertBasis.mk hv hsp, ?_⟩
  rw [HilbertBasis.coe_mk hv hsp]
  obtain ⟨T,_,_,_,pos,graph⟩ := hr
  intro i
  have eq := (graph _ _).mp (he i)
  rw [← add_smul,← Complex.ofReal_add] at eq
  constructor
  · have h := pos (((t i + c : ℝ) : ℂ) • u i)
    rw [eq,hermitian,inner_smul_left,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K] at h
    simp [← Complex.ofReal_pow] at h
    have nz : t i + c ≠ 0 := by
      intro e
      simp [e] at eq
      exact hu i eq.symm
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left h (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hu i)))) (Ne.symm nz)
  · rw [graph,← add_smul,← Complex.ofReal_add]
    unfold v
    rw [smul_comm,map_smul,eq]

def shift (n : ℕ) (d : Bool) : (Fin n → ℕ) ≃ CubeModes.Index n d where
  toFun k := ⟨fun i => k i + if d then 1 else 0, by intro h i; simp [h]⟩
  invFun k i := k.val i - if d then 1 else 0
  left_inv k := by funext i; simp
  right_inv k := by
    ext i
    exact Nat.sub_add_cancel (by split <;> [exact k.property ‹_› i; omega])

lemma cubeCount (hn : 1 ≤ n) (L h : ℝ) (hL : 0 < L) (hh : 0 < h)
    (M : ℕ) (hM : 0 < M) (k : Fin n → Fin M) (d b : Bool) (v a : ℝ) :
    num b (cube hn L h hL hh M hM k d v) a =
      (cubeModes n d b (π*h/(L/M)) v a).ncard := by
  classical
  obtain ⟨c,hr,_⟩ := cubeInfo hn L h hL hh M hM k d v
  obtain ⟨u,_,hu,ho,hd,he⟩ := CubeModes.basis hn L h hL hh M hM k d v
  let e := shift n d
  let t := fun j => CubeModes.eigenvalue (L/M) h v (e j).val
  obtain ⟨B,hB⟩ := normalizeEigen hr (u ∘ e) t (fun i => hu _)
    (fun i j hij => ho _ _ (e.injective.ne hij))
    (by rwa [Set.range_comp,Set.range_eq_univ.mpr e.surjective,Set.image_univ]) (fun i => he _)
  have eq (j) : t j = v + ‖cubeFrequency d (π*h/(L/M)) j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [t,CubeModes.eigenvalue,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    cases d <;> simp [e,shift,cubeFrequency,Real.norm_eq_abs,sq_abs,mul_pow,abs_of_pos hL,abs_of_pos hh]
  have hf := cubeModes_finite n d b (d := π*h/(L/M)) (by positivity) v a
  rw [Set.ncard_eq_toFinset_card _ hf]
  cases b
  · exact count_eq hr hB (· < a) _ (fun j => by simp [cubeModes,eq])
  · exact count_eq hr hB (· ≤ a) _ (fun j => by simp [cubeModes,eq])


def density (n : ℕ) (a v : ℝ) := unitBallVolume n * Real.sqrt (max (a-v) 0)^n

lemma fiber (hn : 1 ≤ n) (a v : ℝ) :
    (∫ ξ : E n, Set.indicator {ξ : E n | ‖ξ‖ ^ 2 + v < a}
      (fun _ => (1 : ℝ)) ξ ∂euclideanVolume n) = density n a v := by
  have : NeZero n := ⟨by omega⟩
  have hs : {ξ : E n | ‖ξ‖ ^ 2 + v < a} =
      Metric.ball (0 : E n) (Real.sqrt (max (a-v) 0)) := by
    ext x
    simp only [Set.mem_ofPred_eq,Metric.mem_ball,dist_zero_right,Real.lt_sqrt (norm_nonneg _),
      lt_max_iff,not_lt.mpr (sq_nonneg ‖x‖),or_false,lt_sub_iff_add_lt]
  rw [hs]
  change (∫ ξ, (Metric.ball (0 : E n) _).indicator (1 : E n → ℝ) ξ ∂volume) = _
  rw [integral_indicator_one measurableSet_ball,Measure.real,
    Measure.addHaar_ball volume _ (Real.sqrt_nonneg _),finrank_euclideanSpace,Fintype.card_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),mul_comm]
  rfl

def tileSet (L : ℝ) (k : Fin n → Fin M) :=
  rect (fun i => (k i).val * (L/M)) (fun i => ((k i).val + 1 : ℝ) * (L/M))

lemma tileVol {L : ℝ} (hL : 0 < L) (hM : 0 < M) (k : Fin n → Fin M) :
    volume.real (tileSet L k) = (L/M)^n := by
  let s := fun i => Set.Ioo ((k i).val * (L/M)) (((k i).val + 1 : ℝ) * (L/M))
  have he : tileSet L k = WithLp.ofLp ⁻¹' Set.univ.pi s := by
    ext x
    simp [s,tileSet,rect,Set.mem_pi,Set.mem_Ioo]
  have hv (i) : volume (s i) = ENNReal.ofReal (L/M) := by
    unfold s
    rw [Real.volume_Ioo,add_mul,one_mul,add_sub_cancel_left]
  rw [Measure.real,he,(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ioo)).nullMeasurableSet,
    volume_pi_pi]
  change (∏ i, volume (s i)).toReal = _
  simp only [hv,Finset.prod_const,Finset.card_univ,Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal (show 0 ≤ L/M by positivity)]

def tag (V : E n → ℝ) (L : ℝ) (d : Bool) (k : Fin n → Fin M) :=
  (if d then sSup else sInf) (V '' closure (tileSet L k))

lemma tag_mem {L : ℝ} (hL : 0 < L) (hM : 0 < M) {V : E n → ℝ}
    (hc : Continuous V) (d : Bool) (k : Fin n → Fin M) :
    tag V L d k ∈ V '' closure (tileSet L k) := by
  have hk : IsCompact (closure (tileSet L k)) := rect_compact _ _
  have hn : (tileSet L k).Nonempty := by
    refine ⟨WithLp.toLp 2 (fun i => ((k i).val + 1/2 : ℝ) * (L/M)), fun i => ?_⟩
    have ht : 0 < L/(M : ℝ) := by positivity
    exact ⟨mul_lt_mul_of_pos_right (by linarith) ht,mul_lt_mul_of_pos_right (by linarith) ht⟩
  have ne := hn.closure.image V
  cases d
  · exact (hk.image hc).sInf_mem ne
  · exact (hk.image hc).sSup_mem ne

lemma tileSub {L : ℝ} (hL : 0 < L) (hM : 0 < M) (k : Fin n → Fin M) :
    tileSet L k ⊆ cell L n := by
  intro x hx i
  have ht : 0 < L/(M : ℝ) := by positivity
  have hi : (k i).val + (1 : ℝ) ≤ M := by exact_mod_cast (k i).isLt
  exact ⟨lt_of_le_of_lt (by positivity) (hx i).1, (hx i).2.trans_le
    ((mul_le_mul_of_nonneg_right hi ht.le).trans_eq (mul_div_cancel₀ _ (by positivity)))⟩

lemma tileDist {L : ℝ} (hL : 0 < L) (hM : 0 < M) (k : Fin n → Fin M) {x y : E n}
    (hx : x ∈ tileSet L k) (hy : y ∈ closure (tileSet L k)) :
    dist x y ≤ Real.sqrt n * (L/M) := by
  have h (z : E n) (hz : z ∈ tileSet L k) : dist x z ≤ Real.sqrt n * (L/M) := by
    rw [dist_eq_norm,PiLp.norm_eq_of_L2]
    have ht : 0 ≤ L/(M : ℝ) := by positivity
    calc
      _ ≤ Real.sqrt (∑ _ : Fin n, (L/M)^2) := by
        apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        intro i _
        apply pow_le_pow_left₀ (norm_nonneg _) _
        change ‖x i - z i‖ ≤ _
        rw [Real.norm_eq_abs,abs_le]
        constructor <;> linarith [(hx i).1,(hx i).2,(hz i).1,(hz i).2]
      _ = _ := by simp [Real.sqrt_mul (Nat.cast_nonneg n),Real.sqrt_sq ht]
  exact closure_minimal (show tileSet L k ⊆ {z | dist x z ≤ Real.sqrt n * (L/M)} from
    fun z hz => h z hz) (isClosed_le (by fun_prop) continuous_const) hy

def total (V : E n → ℝ) (L a : ℝ) (M : ℕ) (d : Bool) :=
  ∑ k : Fin n → Fin M, (L/M)^n * density n a (tag V L d k)

lemma approx {L : ℝ} (hL : 0 < L) {V : E n → ℝ} (hc : Continuous V)
    (a ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ d, |(∫ x in cell L n, density n a (V x)) - total V L a M d| < ε := by
  let f := fun x => density n a (V x)
  have hf : Continuous f := by unfold f density; fun_prop
  have hk : IsCompact (closure (cell L n)) := rect_compact (fun _ => 0) (fun _ => L)
  let η := ε / (2 * L^n)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hf.continuousOn) η hη
  obtain ⟨M,hM⟩ := exists_nat_gt (Real.sqrt n * L / δ)
  have hpos : 0 < (M : ℝ) := lt_of_le_of_lt (by positivity) hM
  have hm : 0 < M := by exact_mod_cast hpos
  have mesh : Real.sqrt n * (L/M) < δ := by
    rw [← mul_div_assoc,div_lt_iff₀ hpos,mul_comm δ]
    exact (div_lt_iff₀ hδ).mp hM
  refine ⟨M,hm,fun d => ?_⟩
  have hi (k : Fin n → Fin M) : IntegrableOn f (tileSet L k) volume :=
    (hf.continuousOn.integrableOn_compact hk).mono_set
      ((tileSub hL hm k).trans subset_closure)
  have bound (k : Fin n → Fin M) :
      |(∫ x in tileSet L k, f x) - (L/M)^n * density n a (tag V L d k)| ≤ η * (L/M)^n := by
    obtain ⟨y,hy,ey⟩ := tag_mem hL hm hc d k
    have : IsFiniteMeasure (volume.restrict (tileSet L k)) :=
      isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono
        ((tileSub hL hm k).trans subset_closure)).trans_lt hk.measure_lt_top))
    have hb : ∀ᵐ x ∂volume.restrict (tileSet L k), ‖f x - f y‖ ≤ η := by
      filter_upwards [ae_restrict_mem (show MeasurableSet (tileSet L k) from
        (rectOpen _ _).measurableSet)] with x hx
      rw [← dist_eq_norm]
      exact (hu x (subset_closure (tileSub hL hm k hx)) y
        (closure_mono (tileSub hL hm k) hy) ((tileDist hL hm k hx hy).trans_lt mesh)).le
    have B := norm_integral_le_of_norm_le_const hb
    rw [integral_sub (hi k) (integrable_const _),integral_const,Measure.real,
      Measure.restrict_apply_univ,← Measure.real, tileVol hL hm,smul_eq_mul,Real.norm_eq_abs] at B
    rw [← ey]
    exact B
  change |(∫ x in cell L n, f x) - _| < _
  rw [grid hL hm]
  change |(∫ x, f x ∂∑ k : Fin n → Fin M, volume.restrict (tileSet L k)) - _| < _
  rw [integral_finsetSum_measure (fun k _ => hi k),total,← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun k _ => bound k))) ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow]
  unfold η
  rw [div_pow]
  field_simp <;> linarith [pow_pos hL n]

def lattice (V : E n → ℝ) (L a : ℝ) (M : ℕ) (d b : Bool) (h : ℝ) :=
  (2 * π * h)^n * ((∑ k : Fin n → Fin M,
    (cubeModes n d b (π*h/(L/M)) (tag V L d k) a).ncard : ℕ) : ℝ)

lemma latticeLimit (hn : 1 ≤ n) {L : ℝ} (hL : 0 < L) (V : E n → ℝ)
    (a : ℝ) (hM : 0 < M) (d b : Bool) :
    Tendsto (lattice V L a M d b) (𝓝[>] 0) (𝓝 (total V L a M d)) := by
  unfold lattice total density
  simp only [Nat.cast_sum,Finset.mul_sum,← mul_assoc]
  exact tendsto_finsetSum _ fun k _ =>
    orthantCount n hn (L/M) (by positivity) a (tag V L d k) d b

end Weyl
open Weyl Bracketing TorusEmbedding

theorem weyl : Expected.weyl := by
  intro n hn L hL V hc hp a phase b
  have ep : phase = ∫ x in cell L n, density n a (V x) := by
    unfold phase
    simp_rw [fiber hn]
    rfl
  rw [ep]
  let I := ∫ x in cell L n, density n a (V x)
  let F := fun h : ℝ => if hh : 0 < h then
    (2 * π * h)^n * (num b (torus hn L h hL hh V hc hp) a : ℝ) else 0
  change Tendsto F (𝓝[>] 0) (𝓝 I)
  have bounds (M : ℕ) (hM : 0 < M) :
      ∀ᶠ h in 𝓝[>] (0 : ℝ), lattice V L a M true b h ≤ F h ∧
        F h ≤ lattice V L a M false b h := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    have br := (bracketing hn L h hL hh V hc hp).2.2 M hM a
    have H : (∑ k, num b (cube hn L h hL hh M hM k true (tag V L true k)) a) ≤
        num b (torus hn L h hL hh V hc hp) a ∧
        num b (torus hn L h hL hh V hc hp) a ≤
          ∑ k, num b (cube hn L h hL hh M hM k false (tag V L false k)) a := by
      cases b
      · exact br.1
      · exact br.2
    simp only [cubeCount] at H
    unfold F lattice
    rw [dite_eq_left hh]
    exact ⟨mul_le_mul_of_nonneg_left (Nat.cast_le.mpr H.1) (by positivity),
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr H.2) (by positivity)⟩
  apply tendsto_order.mpr
  constructor
  · intro z hz
    obtain ⟨M,hM,ha⟩ := approx hL hc a (I-z) (sub_pos.mpr hz)
    have hl : z < total V L a M true := by
      have h : |I - total V L a M true| < I-z := ha true
      linarith [(abs_lt.mp h).2]
    filter_upwards [bounds M hM,(latticeLimit hn hL V a hM true b).eventually
      (Ioi_mem_nhds hl)] with h h1 h2
    exact lt_of_lt_of_le h2 h1.1
  · intro z hz
    obtain ⟨M,hM,ha⟩ := approx hL hc a (z-I) (sub_pos.mpr hz)
    have hl : total V L a M false < z := by
      have h : |I - total V L a M false| < z-I := ha false
      linarith [(abs_lt.mp h).1]
    filter_upwards [bounds M hM,(latticeLimit hn hL V a hM false b).eventually
      (Iio_mem_nhds hl)] with h h1 h2
    exact lt_of_le_of_lt h1.2 h2

end JointExpansions.AN19.Spectral
