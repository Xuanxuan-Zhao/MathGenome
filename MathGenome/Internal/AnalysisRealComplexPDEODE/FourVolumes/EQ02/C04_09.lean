import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C04_09
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.JetReduction
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C04_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C04_03
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.PolynomialForcing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
noncomputable section
open D13Unified Polynomial Set
open scoped Matrix Matrix.Norms.Operator
namespace FourVolumes.EQ02.C04_09
variable {K : Type} [RCLike K] {n : ℕ} {I : TimeInterval} {q : ℝ → Fin (n+1) → K}
open Ch07.VariationConstants
set_option maxHeartbeats 800000

theorem normalize : normalizeSpec := by
  intro K _ n I a g q hi ha hn hq hg p
  refine ⟨continuousOn_pi.mpr fun i => (continuousOn_pi.mp hq i).div ha hn,
    hg.div ha hn, fun y => ?_⟩
  have eq (t : ℝ) (ht : t ∈ I.carrier) (z : Fin (n+1) → K) (d : K) :
      d = (g/a) t - p t ⬝ᵥ z ↔ a t * d + q t ⬝ᵥ z = g t := by
    have hp : p t = (a t)⁻¹ • q t := by ext; simp [p, div_eq_mul_inv, mul_comm]
    rw [hp, smul_dotProduct, smul_eq_mul, Pi.div_apply, div_eq_inv_mul, ← mul_sub,
      eq_inv_mul_iff_mul_eq₀ (hn t ht), eq_sub_iff_add_eq]
  exact ⟨fun h => ⟨h.2.2.1, fun t ht => (eq t ht _ _).mp (h.2.2.2 t ht)⟩,
    fun h => ⟨⟨I.ordConnected,hi⟩, fun _ _ => trivial, h.1,
      fun t ht => (eq t ht _ _).mpr (h.2 t ht)⟩⟩

private lemma matrix_field (q : ℝ → Fin (n+1) → K) (g : ℝ → K) (t : ℝ)
    (z : Fin (n+1) → K) :
    A q t *ᵥ z + Pi.single (Fin.last n) (g t) =
    Jet.field (fun u v => g u - q u ⬝ᵥ v) t z := by
  funext i
  by_cases hi : i = Fin.last n
  · subst i
    simp [A, Matrix.mulVec, Jet.field, dotProduct, sub_eq_add_neg, add_comm]
  have lt : i.val + 1 < n+1 := by
    have : i.val ≠ n := fun e => hi (Fin.ext e)
    omega
  let j : Fin (n+1) := ⟨i.val+1,lt⟩
  have h (k : Fin (n+1)) : k.val = i.val+1 ↔ k = j := by change k.val = j.val ↔ _; exact Fin.ext_iff.symm
  simp [A, Matrix.mulVec, dotProduct, hi, h, Jet.field, lt, Pi.single_apply, j]

private lemma contA (hq : ContinuousOn q I.carrier) : ContinuousOn (A q) I.carrier := by
  let F : (Fin (n+1) → K) → Matrix (Fin (n+1)) (Fin (n+1)) K :=
    fun z => A (fun _ => z) 0
  have hf : Continuous F := by
    apply continuous_matrix
    intro i j
    by_cases h : i = Fin.last n
    · simp only [F,A,Matrix.of_apply,ite_eq_left h]
      exact (continuous_apply j).neg
    · simp only [F,A,Matrix.of_apply,ite_eq_right h]
      exact continuous_const
  exact hf.comp_continuousOn hq

theorem system : systemSpec := by
  intro K _ n I q g hi hq hg b
  have ha := contA hq
  have hb : ContinuousOn b I.carrier := by
    apply continuousOn_pi.mpr
    intro i
    by_cases h : i = Fin.last n <;> simp [b,h,hg,continuousOn_const]
  let G := fun t z => g t - q t ⬝ᵥ z
  have rev (Y) (h : LinearSolution I (A q) b Y) :
      ClassicalSolution univ (Jet.field G) I.carrier Y := by
    refine ⟨⟨I.ordConnected,hi⟩,fun _ _ => trivial,h.1.continuousOn,?_,?_⟩
    · exact ((continuousOn_mulVec ha h.1.continuousOn).add hb).congr
        (fun t _ => (matrix_field q g t (Y t)).symm)
    · intro t ht
      rw [show Jet.field G t (Y t) = _ from (matrix_field q g t (Y t)).symm]
      exact h.2 t ht
  refine ⟨⟨hi,ha,hb⟩,fun y => ⟨?_,fun h => (Jet.recover (rev _ h) (fun _ _ => rfl)).1⟩,
    fun Y h => Jet.recover (rev _ h) (fun _ _ => rfl)⟩
  intro hy
  let Y := Jet.jet n I.carrier y
  have hc : ContinuousOn Y I.carrier :=
    continuousOn_pi.mpr fun i => (hy.2.2.1 i.val (Nat.le_of_lt_succ i.isLt)).continuousOn
  have hd (t) (ht : t ∈ I.carrier) : HasDerivWithinAt Y (A q t *ᵥ Y t + b t) I.carrier t := by
    unfold b
    rw [matrix_field]
    apply hasDerivWithinAt_pi.mpr
    intro i
    have d : HasDerivWithinAt (Jet.D I.carrier y i.val) (Jet.D I.carrier y (i.val+1) t)
        I.carrier t := (hy.2.2.1 i.val (Nat.le_of_lt_succ i.isLt) t ht).hasDerivWithinAt
    change HasDerivWithinAt (Jet.D I.carrier y i.val) (Jet.field G t (Y t) i) I.carrier t
    unfold Jet.field
    split
    · exact d
    · have e : i.val = n := by omega
      rw [e] at d ⊢
      rw [hy.2.2.2 t ht] at d
      exact d
  exact ⟨Ch07.LinearSystemExistence.regularity ((continuousOn_mulVec ha hc).add hb) hd,hd⟩

private lemma hom (hi : I.carrier.Nontrivial) (hq : ContinuousOn q I.carrier) :
    (∀ y, Sol I q 0 y ↔ HomogeneousSolution I (A q) (Jet.jet n I.carrier y)) ∧
    ∀ Y, HomogeneousSolution I (A q) Y → Sol I q 0 (Jet.first Y) ∧
      EqOn (Jet.jet n I.carrier (Jet.first Y)) Y I.carrier := by
  simpa [HomogeneousSolution, show (fun _ : ℝ => (0 : Fin (n+1) → K)) = 0 from rfl]
    using (system I q 0 hi hq continuousOn_const).2

theorem wronskian : wronskianSpec := by
  intro K _ n I q hi hq y hy W t ht
  let M := fun r => Matrix.of fun i j => Jet.jet n I.carrier (y j) r i
  have ha := contA hq
  have e : EqOn M (fun r => evolution I (A q) r t * M t) I.carrier := by
    intro r hr
    ext i j
    exact congrFun (((C04_02.transport I (A q) hi ha t ht).2.2.2 r hr).1 _
      (((hom hi hq).1 _).mp (hy j))) i
  have hd := (Ch07.EvolutionMatrix.hasDerivWithinAt_U_mul I (A q) t ht ha (M t) t ht).congr_of_mem e ht
  change HasDerivWithinAt M (A q t * (evolution I (A q) t t * M t)) I.carrier t at hd
  rw [← show M t = evolution I (A q) t t * M t from e ht] at hd
  have tr : (A q t).trace = -q t (Fin.last n) := by
    simp [Matrix.trace, Matrix.diag, A]
  rw [← tr]
  exact Ch07.Liouville.determinant_derivative hd

theorem kernel : kernelSpec := by
  intro K _ n I q g hi hq hg
  have ha := contA hq
  have huv (r) (hr : r ∈ I.carrier) := C04_02.transport I (A q) hi ha r hr
  have unique (r) (hr : r ∈ I.carrier) (y) (hy : impulse I q r y) (t) (ht : t ∈ I.carrier) :
      y t = evolution I (A q) t r 0 (Fin.last n) := by
    have e := ((huv r hr).2.2.2 t ht).1 _ (((hom hi hq).1 _).mp hy.1)
    rw [hy.2, Matrix.mulVec_single_one] at e
    exact congrFun e 0
  constructor
  · intro r hr
    have h := (huv r hr).2.2.1 (Pi.single (Fin.last n) 1)
    simp only [Matrix.mulVec_single_one] at h
    have recov := (hom hi hq).2 _ h.1
    exact ⟨⟨recov.1, (recov.2 hr).trans h.2.2⟩,unique r hr⟩
  intro s hs φ hφ y
  let b : ℝ → Fin (n+1) → K := fun t => Pi.single (Fin.last n) (g t)
  let V := fun t r => evolution I (A q) t r *ᵥ b r
  let Y := fun t => evolution I (A q) t s *ᵥ 0 + ∫ r in s..t, V t r
  obtain ⟨data,lift,_⟩ := system I q g hi hq hg
  obtain ⟨hY,hu⟩ := C04_04.variation I (A q) b s 0 data hs
  have sol : LinearSolution I (A q) b Y := hY.1
  have e : EqOn y (Jet.first Y) I.carrier := by
    intro t ht
    have hc : ContinuousOn (fun r => evolution I (A q) t r) I.carrier :=
      fun r hr => ((huv r hr).2.2.2 t ht).2.2.2.2.2.continuousWithinAt
    have hv : ContinuousOn (V t) I.carrier := continuousOn_mulVec hc data.2.2
    have hint : IntervalIntegrable (V t) MeasureTheory.volume s t := (hv.mono (I.ordConnected.uIcc_subset hs ht)).intervalIntegrable
    let F := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => K) 0
    simp only [Jet.first,Y, Matrix.mulVec_zero,zero_add]
    change _ = F (∫ r in s..t, V t r)
    rw [← F.intervalIntegral_comp_comm hint]
    apply intervalIntegral.integral_congr
    intro r hr
    have hr' := I.ordConnected.uIcc_subset hs ht hr
    change φ r t * g r = (evolution I (A q) t r *ᵥ Pi.single (Fin.last n) (g r)) 0
    rw [unique r hr' _ (hφ r hr') t ht]
    rw [Matrix.mulVec_single]
    rfl
  let G := fun t z => g t - q t ⬝ᵥ z
  have cl : ClassicalSolution univ (Jet.field G) I.carrier Y := by
    refine ⟨⟨I.ordConnected,hi⟩,fun _ _ => trivial,sol.1.continuousOn,?_,?_⟩
    · exact ((continuousOn_mulVec ha sol.1.continuousOn).add data.2.2).congr
        (fun t _ => (matrix_field q g t (Y t)).symm)
    · intro t ht
      rw [show Jet.field G t (Y t) = _ from (matrix_field q g t (Y t)).symm]
      exact sol.2 t ht
  obtain ⟨hy,ej⟩ := Jet.recover cl e
  refine ⟨hy,(ej hs).trans hY.2.2,fun x hx h0 t ht => ?_⟩
  exact (congrFun ((hu _ ⟨(lift x).mp hx,hs,h0⟩).1 ht) 0).trans (e ht).symm

private lemma ud (hi : I.carrier.Nontrivial) : UniqueDiffOn ℝ I.carrier := by
  have hc := convex_iff_ordConnected.mpr I.ordConnected
  exact uniqueDiffOn_convex hc (hc.nontrivial_iff_nonempty_interior.mp hi)

open Resonance
open scoped ContDiff

private lemma polyFacts (q : Fin (n+1) → ℂ) :
    (L q).Monic ∧ (L q).natDegree = n+1 := by
  refine ⟨monic_X_pow_add (degree_sum_fin_lt q),?_⟩
  unfold L
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt q

private lemma fromSmooth (hi : I.carrier.Nontrivial) (q : Fin (n+1) → ℂ)
    (f : smooth) (g : ℝ → ℂ) (he : (aeval D (L q) f).val = g) :
    Sol I (fun _ => q) g f.val := by
  let F := fun k : ℕ => (D^k) f
  have der (k : ℕ) (t : ℝ) : HasDerivAt (F k).val ((F (k+1)).val t) t := by
    have hc : ContDiff ℝ ∞ (F k).val := (F k).property
    have e : F (k+1) = D (F k) := by simp [F,pow_succ']
    rw [e]
    exact (hc.differentiable (by simp) t).hasDerivAt
  have eq (k : ℕ) : EqOn (Jet.D I.carrier f.val k) (F k).val I.carrier := by
    induction k with
    | zero => intro t _; simp [Jet.D,F]
    | succ k ih =>
      intro t ht
      exact ((der k t).hasDerivWithinAt.congr_of_mem ih ht).derivWithin (ud hi t ht)
  refine ⟨⟨I.ordConnected,hi⟩,fun _ _ => trivial,fun k _ t ht =>
    ((der k t).hasDerivWithinAt.congr_of_mem (eq k) ht).differentiableWithinAt,fun t ht => ?_⟩
  rw [eq _ ht, eq_sub_iff_add_eq, ← he]
  unfold L
  rw [map_add,map_pow,aeval_X,map_sum,LinearMap.add_apply,LinearMap.sum_apply]
  change _ + _ = _ + (smooth.subtype (∑ i, aeval D (C (q i) * X^i.val) f)) t
  rw [map_sum,Finset.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,aeval_C,map_pow,aeval_X,Module.End.mul_apply]
  change q i * Jet.D I.carrier f.val i.val t = q i * (F i.val).val t
  rw [eq _ ht]

theorem particular : particularSpec := by
  intro n I q hi z P
  obtain ⟨hm,hd⟩ := polyFacts q
  obtain ⟨Q,f,hQ,ef,hf⟩ := forcing (L q) hm (by omega) z P
  exact ⟨Q,hQ,ef ▸ fromSmooth hi q f _ hf⟩

private lemma count (q : Fin (n+1) → ℂ) : Fintype.card (Index (L q)) = n+1 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, ← Polynomial.count_roots]
  rw [Finset.sum_coe_sort (f := fun z => (L q).roots.count z),Multiset.toFinset_sum_count_eq,
    ← (IsAlgClosed.splits (L q)).natDegree_eq_card_roots]
  exact (polyFacts q).2

theorem basis : basisSpec := by
  intro n I q hi
  obtain ⟨hm,hd⟩ := polyFacts q
  have hp : 1 ≤ (L q).natDegree := by omega
  let y := fun i : Index (L q) => mode i.1.val (X ^ i.2.val)
  have sol (i : Index (L q)) : Sol I (fun _ => q) 0 (y i) := by
    obtain ⟨f,ef,hf⟩ := homogeneous (L q) hm hp i.1.val i.2.val i.2.isLt
    rw [show y i = f.val from ef.symm]
    exact fromSmooth hi q f _ (by rw [hf]; rfl)
  let H := homogeneousSpace I (A (fun _ => q))
  let v : Index (L q) → H := fun i => ⟨fun t => Jet.jet n I.carrier (y i) t,
    _, ((hom (q := fun _ => q) hi continuousOn_const).1 _).mp (sol i),fun _ => rfl⟩
  let F : H →ₗ[ℂ] (I.carrier → ℂ) :=
    { toFun := fun x t => x.val t 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc := convex_iff_ordConnected.mpr I.ordConnected
  have lin : LinearIndependent ℂ v := LinearIndependent.of_comp F
    (independence (L q) hm hp I.carrier (hc.nontrivial_iff_nonempty_interior.mp hi))
  obtain ⟨s,hs⟩ := I.nonempty
  obtain ⟨e,_⟩ := C04_01.evaluationEquiv I (A (fun _ => q)) ⟨s,hs⟩ hi (contA continuousOn_const)
  let : FiniteDimensional ℂ H := e.symm.finiteDimensional
  have card : Fintype.card (Index (L q)) = Module.finrank ℂ H := by
    rw [count,show Module.finrank ℂ H = _ from e.finrank_eq]
    simp
  refine ⟨count q,basisOfLinearIndependentOfCardEqFinrank' v lin card,fun i =>
    ⟨sol i,fun t => ?_⟩⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

private lemma osc (hi : I.carrier.Nontrivial) {r : ℝ} (hr : r ∈ I.carrier)
    (w : K) (y v : ℝ → K) (h0 : y r = 0) (h1 : v r = 1)
    (dy : ∀ t, HasDerivAt y (v t) t) (dv : ∀ t, HasDerivAt v (-(w^2 * y t)) t) :
    impulse I (fun _ => ![w^2,0]) r y := by
  have eq : EqOn (Jet.D I.carrier y 1) v I.carrier :=
    fun t ht => (dy t).hasDerivWithinAt.derivWithin (ud hi t ht)
  have dd (t) (ht : t ∈ I.carrier) :=
    (dv t).hasDerivWithinAt.congr_of_mem eq ht
  refine ⟨⟨⟨I.ordConnected, hi⟩, fun _ _ => trivial, ?_, ?_⟩,?_⟩
  · intro k hk t ht
    interval_cases k
    · exact (dy t).differentiableAt.differentiableWithinAt
    · exact (dd t ht).differentiableWithinAt
  · intro t ht
    change derivWithin (Jet.D I.carrier y 1) I.carrier t = _
    rw [(dd t ht).derivWithin (ud hi t ht)]
    simp [dotProduct, Fin.sum_univ_two, Jet.jet, Jet.D]
  · funext i
    fin_cases i
    · simpa [Jet.jet,Jet.D] using h0
    · change Jet.D I.carrier y 1 r = _
      rw [eq hr,h1]
      simp

theorem oscillator : oscillatorSpec := by
  intro I hi r hr
  constructor
  · intro w
    by_cases h : w = 0
    · subst w
      simp only [ite_true]
      exact osc hi hr 0 _ (fun _ => 1) (sub_self _) rfl
        (fun t => (hasDerivAt_id' t).sub_const r)
        (fun t => by simpa using hasDerivAt_const t (1 : ℝ))
    simp only [ite_eq_right h]
    refine osc hi hr w _ (fun t => Real.cos (w*(t-r))) (by simp) (by simp) ?_ ?_
    · intro t
      simpa [h] using ((((hasDerivAt_id' t).sub_const r).const_mul w).sin.div_const w)
    · intro t
      convert! (((hasDerivAt_id' t).sub_const r).const_mul w).cos using 1
      field_simp
      <;> ring
  · intro w
    by_cases h : w = 0
    · subst w
      simp only [ite_true]
      exact osc hi hr 0 _ (fun _ => 1) (by simp) rfl
        (fun t => by simpa using ((hasDerivAt_id' t).sub_const r).ofReal_comp)
        (fun t => by simpa using hasDerivAt_const t (1 : ℂ))
    simp only [ite_eq_right h]
    refine osc hi hr w _ (fun t => Complex.cos (w*↑(t-r))) (by simp) (by simp) ?_ ?_
    · intro t
      have d := ((hasDerivAt_id' (↑(t-r) : ℂ)).const_mul w).csin.comp_ofReal
      simpa [h,Function.comp_def] using (d.scomp t ((hasDerivAt_id' t).sub_const r)).div_const w
    · intro t
      have d := ((hasDerivAt_id' (↑(t-r) : ℂ)).const_mul w).ccos.comp_ofReal
      convert! d.scomp t ((hasDerivAt_id' t).sub_const r) using 1
      simp
      <;> field_simp
      <;> ring

private lemma realPartSol (q : Fin (n+1) → ℝ) {g y : ℝ → ℂ}
    (h : Sol I (fun _ i => (q i : ℂ)) g y) :
    Sol I (fun _ => q) (fun t => (g t).re) (fun t => (y t).re) := by
  let u := fun t => (y t).re
  have step (k : ℕ) (hk : k ≤ n)
      (e : EqOn (Jet.D I.carrier u k) (fun t => (Jet.D I.carrier y k t).re) I.carrier)
      (t : ℝ) (ht : t ∈ I.carrier) :
      HasDerivWithinAt (Jet.D I.carrier u k) (Jet.D I.carrier y (k+1) t).re I.carrier t := by
    have d := (h.2.2.1 k hk t ht).hasDerivWithinAt
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t d).congr_of_mem e ht
  have eq (k : ℕ) (hk : k ≤ n+1) :
      EqOn (Jet.D I.carrier u k) (fun t => (Jet.D I.carrier y k t).re) I.carrier := by
    induction k with
    | zero => intro t _; rfl
    | succ k ih =>
      intro t ht
      exact (step k (by omega) (ih (by omega)) t ht).derivWithin (ud h.1.2 t ht)
  refine ⟨h.1,fun _ _ => trivial,fun k hk t ht =>
    (step k hk (eq k (by omega)) t ht).differentiableWithinAt, ?_⟩
  intro t ht
  rw [eq _ le_rfl ht]
  simp only [h.2.2.2 t ht, Complex.sub_re]
  simp only [dotProduct, Jet.jet, Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [eq i.val i.isLt.le ht]
  simp [Complex.mul_re]

private lemma realPolynomial (Q : ℂ[X]) :
    ∃ R : ℝ[X], R.degree ≤ Q.degree ∧ ∀ t : ℝ, R.eval t = (Q.eval (t : ℂ)).re := by
  refine ⟨∑ i ∈ Q.support, C (Q.coeff i).re * X^i, ?_, ?_⟩
  · refine (degree_sum_le _ _).trans (Finset.sup_le fun i hi => ?_)
    exact (degree_C_mul_X_pow_le i _).trans (le_degree_of_ne_zero (mem_support_iff.mp hi))
  · intro t
    rw [eval_finsetSum, eval_eq_sum (p := Q), Polynomial.sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [← Complex.ofReal_pow, Complex.mul_re]

theorem particularReal : particularRealSpec := by
  intro n I q hi z P
  have mult : (LReal q).rootMultiplicity z = (L (fun i => (q i : ℂ))).rootMultiplicity (z : ℂ) := by
    rw [eq_rootMultiplicity_map (f := Complex.ofRealHom) Complex.ofReal_injective]
    simp [LReal, L, Polynomial.map_sum]
  obtain ⟨Q,hQ,hs⟩ := particular I (fun i => (q i : ℂ)) hi z (P.map Complex.ofRealHom)
  obtain ⟨R,hR,ev⟩ := realPolynomial Q
  refine ⟨R,hR.trans (hQ.trans degree_map_le),?_⟩
  have he (t : ℝ) : (P.map Complex.ofRealHom).eval (t : ℂ) = ↑(P.eval t) := by
    rw [eval_map]
    exact eval₂_at_apply Complex.ofRealHom t
  simpa only [mode, wave, he, mult, ev, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using realPartSol q hs

end FourVolumes.EQ02.C04_09
