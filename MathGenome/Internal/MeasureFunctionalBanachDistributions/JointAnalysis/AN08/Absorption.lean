import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Absorption
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C0WeakstarDense
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Data.Nat.Pairing

noncomputable section
open scoped ENNReal Topology
open ExpandedFA.P1 ExpandedFA.P1.C01SequenceSpaces Filter
universe u
namespace JointAnalysis.AN08.Absorption
variable {𝕜 : Type u} [RCLike 𝕜] {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private theorem assemble [CompleteSpace E]
    {F G : Type u} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (R : ℕ → E →L[𝕜] G) (extR : ∀ x y, (∀ i, R i x = R i y) → x = y)
    (A : ℕ → F →L[𝕜] G) (h : ∀ x, ∃ y, ∀ i, R i y = A i x) :
    ∃ T : F →L[𝕜] E, ∀ x i, R i (T x) = A i x := by
  choose f hf using h
  let L : F →ₗ[𝕜] E :=
    { toFun := f
      map_add' := by intro x y; apply extR; intro i; simp [hf]
      map_smul' := by intro c x; apply extR; intro i; simp [hf] }
  have hc : Continuous L := by
    apply L.continuous_of_seq_closed_graph
    intro v x y hx hy
    apply extR
    intro i
    change R i y = R i (f x)
    rw [hf]
    apply tendsto_nhds_unique _ (((A i).continuous.tendsto x).comp hx)
    have ht := ((R i).continuous.tendsto y).comp hy
    simpa only [Function.comp_def, show ∀ z, L z = f z from fun _ => rfl, hf] using ht
  exact ⟨⟨L, hc⟩, hf⟩

private theorem shift [CompleteSpace E]
    (R : ℕ → E →L[𝕜] E) (extR : ∀ x y, (∀ i, R i x = R i y) → x = y)
    (good : (ℕ → E) → Prop)
    (rows : ∀ x, good (fun i => R i x))
    (pack : ∀ f, good f → ∃ x, ∀ i, R i x = f i)
    (add : ∀ f g, good f → good g → good (fun i => f i + g i))
    (act : ∀ (T : E →L[𝕜] E) f, good f → good (fun i => T (f i)))
    (tail : ∀ f, good (fun i => f (i+1)) ↔ good f)
    (Z : Submodule 𝕜 E) (hz : Z.ClosedComplemented) :
    Nonempty ((E × Z) ≃L[𝕜] E) := by
  let : CompleteSpace Z := hz.isClosed.completeSpace_coe
  obtain ⟨P,hP⟩ := hz
  let D := Z.subtypeL.comp P
  let Q := ContinuousLinearMap.id 𝕜 E - D
  have hd (z : Z) : D z = z := by change (P z : E) = z; rw [hP]
  have dd (x : E) : D (D x) = D x := hd (P x)
  have dq (x : E) : D (Q x) = 0 := by change D (x - D x) = 0; rw [map_sub,dd,sub_self]
  have qd (x : E) : Q (D x) = 0 := sub_eq_zero.mpr (dd x).symm
  have qq (x : E) : Q (Q x) = Q x := by change Q x - D (Q x) = _; rw [dq,sub_zero]
  have split (x : E) : Q x + D x = x := sub_add_cancel _ _
  let B : ℕ → (E × Z) →L[𝕜] E
    | 0 => Z.subtypeL.comp (ContinuousLinearMap.snd 𝕜 E Z)
    | n+1 => D.comp ((R n).comp (ContinuousLinearMap.fst 𝕜 E Z))
  let A := fun i => (Q.comp ((R i).comp (ContinuousLinearMap.fst 𝕜 E Z))) + B i
  have ha (x : E × Z) : ∃ y, ∀ i, R i y = A i x := by
    apply pack (fun i => A i x)
    exact add _ (fun i => B i x) (act Q _ (rows x.1)) ((tail _).mp (act D _ (rows x.1)))
  obtain ⟨T,hT⟩ := assemble R extR A ha
  have h0 (x : E × Z) : R 0 (T x) = Q (R 0 x.1) + x.2.val := hT x 0
  have hs (x : E × Z) (i : ℕ) : R (i+1) (T x) = Q (R (i+1) x.1) + D (R i x.1) :=
    hT x (i+1)
  have hq (x : E × Z) (i : ℕ) : Q (R i (T x)) = Q (R i x.1) := by
    cases i with
    | zero =>
      have e : Q x.2.val = 0 := sub_eq_zero.mpr (hd x.2).symm
      rw [h0,map_add,qq,e,add_zero]
    | succ i => rw [hs,map_add,qq,qd,add_zero]
  have recover (x : E × Z) (i : ℕ) :
      Q (R i (T x)) + D (R (i+1) (T x)) = R i x.1 := by
    rw [hq,hs,map_add,dq,dd,zero_add,split]
  have inj : Function.Injective T := by
    intro x y h
    have e : x.1 = y.1 := by
      apply extR
      intro i
      rw [← recover x, ← recover y,h]
    refine Prod.ext e (Subtype.ext ?_)
    have eq := congrArg (R 0) h
    rw [h0,h0,e] at eq
    exact add_left_cancel eq
  have sur : Function.Surjective T := by
    intro y
    obtain ⟨x,hx⟩ := pack _ (add _ _ (act Q _ (rows y)) (act D _ ((tail _).mpr (rows y))))
    refine ⟨(x,P (R 0 y)), extR _ _ ?_⟩
    intro i
    cases i with
    | zero =>
      rw [h0]
      change Q (R 0 x) + D (R 0 y) = _
      rw [hx,map_add,qq,qd,add_zero,split]
    | succ n =>
      rw [hs]
      change Q (R (n+1) x) + D (R n x) = _
      rw [hx,hx,map_add Q,qq,qd,add_zero,map_add D,dq,dd,zero_add,split]
  exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr sur)⟩

private theorem paired [CompleteSpace E]
    (C : ℕ → E →L[𝕜] 𝕜) (extC : ∀ x y, (∀ i, C i x = C i y) → x = y)
    (good : (ℕ → E) → Prop)
    (row : ∀ i x, ∃ y, ∀ j, C j y = C (Nat.pair i j) x)
    (flat : ∀ f, good f ↔ ∃ x, ∀ i j, C j (f i) = C (Nat.pair i j) x)
    (add : ∀ f g, good f → good g → good (fun i => f i + g i))
    (act : ∀ (T : E →L[𝕜] E) f, good f → good (fun i => T (f i)))
    (tail : ∀ f, good (fun i => f (i+1)) ↔ good f)
    (Z : Submodule 𝕜 E) (hz : Z.ClosedComplemented) :
    Nonempty ((E × Z) ≃L[𝕜] E) := by
  choose R hR using fun i => assemble C extC (fun j => C (Nat.pair i j)) (row i)
  refine shift R ?_ good (fun x => (flat _).mpr ⟨x,fun i => hR i x⟩) ?_ add act tail Z hz
  · intro x y h
    apply extC
    intro k
    obtain ⟨⟨i,j⟩,rfl⟩ := Nat.pairEquiv.surjective k
    change C (Nat.pair i j) x = C (Nat.pair i j) y
    rw [← hR, ← hR, h]
  · intro f hf
    obtain ⟨x,hx⟩ := (flat f).mp hf
    exact ⟨x,fun i => extC _ _ (fun j => (hR i x j).trans (hx i j).symm)⟩

theorem absorbLp : Spec.absorbLp.{u} := by
  intro K _ p _ hp Z hz
  have pos := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  let C := lp.evalCLM K (fun _ : ℕ => K) p
  have iffPair (x : ℕ → K) : Memℓp x p ↔
      (∀ i, Summable (fun j => ‖x (Nat.pair i j)‖ ^ p.toReal)) ∧
      Summable (fun i => ∑' j, ‖x (Nat.pair i j)‖ ^ p.toReal) := by
    rw [memℓp_gen_iff pos, ← Nat.pairEquiv.summable_iff]
    exact summable_prod_of_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  refine paired C (fun x y h => lp.ext (funext h)) (fun f => Memℓp f p)
    ?_ ?_ (fun _ _ h g => h.add g) ?_ ?_ Z hz
  · intro i x
    exact ⟨⟨fun j => x (Nat.pair i j), memℓp_gen (((iffPair x).mp (lp.memℓp x)).1 i)⟩,
      fun j => rfl⟩
  · intro f
    rw [memℓp_gen_iff pos]
    simp only [lp.norm_rpow_eq_tsum pos]
    constructor
    · intro h
      let x := fun n => f (Nat.unpair n).1 (Nat.unpair n).2
      have hx : Memℓp x p := by
        apply (iffPair x).mpr
        simp only [x,Nat.unpair_pair]
        exact ⟨fun i => (lp.memℓp (f i)).summable pos,h⟩
      refine ⟨⟨x,hx⟩,fun i j => ?_⟩
      change f i j = x (Nat.pair i j)
      simp [x]
    · rintro ⟨x,hx⟩
      change ∀ i j, f i j = x (Nat.pair i j) at hx
      simp only [hx]
      exact ((iffPair x).mp (lp.memℓp x)).2
  · intro T f hf
    have hm := (memℓp_norm_iff.mpr hf).const_mul ‖T‖
    apply hm.mono'
    intro i
    simpa [Real.norm_eq_abs,abs_of_nonneg] using T.le_opNorm (f i)
  · intro f
    rw [memℓp_gen_iff pos,memℓp_gen_iff pos]
    exact summable_nat_add_iff (f := fun i => ‖f i‖ ^ p.toReal) 1

private theorem flattenNull (f : ℕ → SequenceC0 𝕜) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => (f (Nat.unpair n).1).val (Nat.unpair n).2) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hf ε hε)
  have early : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Set.Iio N, (Nat.unpair n).1 = i →
      dist ((f i).val (Nat.unpair n).2) 0 < ε := by
    apply (eventually_all_finite (Set.finite_Iio N)).mpr
    intro i _
    have hi : Tendsto (fun j => (f i).val j) atTop (𝓝 0) := (f i).property
    obtain ⟨M,hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hi ε hε)
    filter_upwards [eventually_ge_atTop (Nat.pair i M)] with n hn he
    apply hM
    by_contra! h
    have lt := Nat.pair_lt_pair_right i h
    rw [← he, Nat.pair_unpair] at lt
    rw [← he] at hn
    exact (not_lt.mpr hn) lt
  filter_upwards [early] with n hn
  by_cases h : (Nat.unpair n).1 < N
  · exact hn _ h rfl
  · rw [dist_zero_right]
    have ht := hN _ (le_of_not_gt h)
    rw [dist_zero_right] at ht
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (f (Nat.unpair n).1).val _).trans_lt ht

private theorem nullAdd (f g : ℕ → E) (hf : Tendsto f atTop (𝓝 0))
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto (fun i => f i + g i) atTop (𝓝 0) := by
  simpa only [zero_add] using hf.add hg

private theorem nullMap (T : E →L[𝕜] E) (f : ℕ → E) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun i => T (f i)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,map_zero] using (T.continuous.tendsto 0).comp hf

theorem absorbC0 : Spec.absorbC0.{u} := by
  intro K _ Z hz
  let : CompleteSpace (SequenceC0 K) :=
    (C0WeakstarDense.isClosed_sequenceC0 K).completeSpace_coe
  let C := fun i => (lp.evalCLM K (fun _ : ℕ => K) ∞ i).comp (sequenceC0Submodule K).subtypeL
  have make (x : ℕ → K) (hx : Tendsto x atTop (𝓝 0)) :
      ∃ y : SequenceC0 K, ∀ j, C j y = x j :=
    ⟨⟨⟨x,memℓp_infty hx.norm.bddAbove_range⟩,hx⟩,fun _ => rfl⟩
  refine paired C (fun x y h => Subtype.ext (lp.ext (funext h)))
    (fun f => Tendsto f atTop (𝓝 0)) ?_ ?_ ?_ ?_ ?_ Z hz
  · intro i x
    apply make (fun j => x.val (Nat.pair i j))
    have hx : Tendsto (fun j => x.val j) atTop (𝓝 0) := x.property
    exact hx.comp (tendsto_atTop_mono (Nat.right_le_pair i) tendsto_id)
  · intro f
    constructor
    · intro hf
      obtain ⟨x,hx⟩ := make _ (flattenNull f hf)
      refine ⟨x,fun i j => ?_⟩
      rw [hx,Nat.unpair_pair]
      rfl
    · rintro ⟨x,hx⟩
      change ∀ i j, (f i).val j = x.val (Nat.pair i j) at hx
      have ht : Tendsto (fun j => x.val j) atTop (𝓝 0) := x.property
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε))
      filter_upwards [eventually_ge_atTop N] with i hi
      rw [dist_zero_right]
      change ‖(f i).val‖ < ε
      refine lt_of_le_of_lt (lp.norm_le_of_forall_le (half_pos hε).le ?_) (half_lt_self hε)
      intro j
      rw [hx]
      simpa only [dist_zero_right] using (hN _ (hi.trans (Nat.left_le_pair i j))).le
  · exact nullAdd
  · exact nullMap
  · intro f
    exact tendsto_add_atTop_iff_nat 1

end JointAnalysis.AN08.Absorption
