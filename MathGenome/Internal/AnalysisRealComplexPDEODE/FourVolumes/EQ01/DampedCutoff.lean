import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DampedCutoff
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DampedData
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Primitive
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DampedScalar
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Module

noncomputable section
open ExpandedFA.Unbounded RealNonnegativeSpectralCalculus Set NormedSpace MeasureTheory Filter
open scoped NNReal Topology Matrix.Norms.Operator
namespace FourVolumes.EQ01.DampedCutoff
open DampedData
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (C : Calculus (H := H)) (N : ℝ≥0)

private def chi (N : ℝ≥0) := (Iic N).indicator (fun _ => (1:ℝ))

private lemma bchi : IsBoundedMeasurable (chi N) := by
  refine ⟨measurable_const.indicator measurableSet_Iic, 1, fun s => ?_⟩
  by_cases h : s ≤ N <;> simp [chi, h]

private lemma bc : IsBoundedMeasurable ((Iic N).indicator coordinate) := by
  refine ⟨(show Measurable coordinate from measurable_subtype_coe).indicator measurableSet_Iic,
    N, fun s => ?_⟩
  by_cases h : s ≤ N <;> simp [coordinate, h]

private lemma br : IsBoundedMeasurable ((Iic N).indicator root) := by
  refine ⟨(show Measurable root from measurable_subtype_coe.sqrt).indicator measurableSet_Iic,
    Real.sqrt N, fun s => ?_⟩
  by_cases h : s ≤ N <;> simp [root, h, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_nonneg]

private lemma graph_cut (f : ℝ≥0 → ℝ) (hf : Measurable f)
    (hb : IsBoundedMeasurable ((Iic N).indicator f)) (z : H) :
    (P C N z, C.bounded ((Iic N).indicator f) z) ∈ (C.integral f).graph := by
  have eq : f * chi N = (Iic N).indicator f := by
    ext s
    by_cases h : s ≤ N <;> simp [chi,h]
  have d := C.product_domain f _ hf (bchi N).1
  have l := C.product_le f _ hf (bchi N).1
  rw [eq, C.bounded_agrees _ hb, C.bounded_agrees _ (bchi N)] at d l
  unfold chi at d l
  rw [C.bounded_indicator _ measurableSet_Iic] at d l
  let A := OperatorDomainsSpec.productValue (C.integral f) ((P C N).toLinearMap.toPMap ⊤)
  have hz : z ∈ A.domain := by
    unfold A P
    rw [d]
    exact ⟨Submodule.mem_top, Submodule.mem_top⟩
  have e := LinearPMap.le_graph_of_le l (A.mem_graph ⟨z,hz⟩)
  have e' := ((C.bounded ((Iic N).indicator f)).toLinearMap.toPMap ⊤).mem_graph
    ⟨z, Submodule.mem_top⟩
  have ee : A ⟨z,hz⟩ = C.bounded ((Iic N).indicator f) z :=
    LinearPMap.mem_graph_snd_inj _ e e' rfl
  rw [← ee]
  exact (C.integral f).mem_graph ⟨P C N z, hz.choose_spec⟩

theorem graphs : Expected.graphs := by
  intro H _ _ _ C N z
  exact ⟨graph_cut C N coordinate measurable_subtype_coe (bc N) z,
    graph_cut C N root measurable_subtype_coe.sqrt (br N) z⟩

lemma P_eq : P C N = C.bounded (chi N) :=
  (C.bounded_indicator _ measurableSet_Iic).symm

lemma pp (z : H) : P C N (P C N z) = P C N z := by
  change (C.E (Iic N) * C.E (Iic N)) z = _
  rw [C.E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  rfl

lemma bp (z : H) : B C N (P C N z) = B C N z := by
  rw [P_eq]
  change (B C N * C.bounded (chi N)) z = _
  unfold B
  rw [← C.bounded_mul _ _ (bc N) (bchi N)]
  congr 2
  ext s
  by_cases h : s ≤ N <;> simp [chi,h]

lemma symmetric (f : ℝ≥0 → ℝ) (hf : IsBoundedMeasurable f) (x y : H) :
    inner ℝ (C.bounded f x) y = inner ℝ x (C.bounded f y) := by
  simpa only [C.bounded_adjoint f hf] using
    ContinuousLinearMap.adjoint_inner_left (C.bounded f) y x

lemma grad_cut (u : V C) : P C N (gradient C u) = R C N (inclusion C u) := by
  obtain ⟨x,hx,hy⟩ := graph_coordinates C u
  rw [← hx, ← hy, P_eq]
  apply (squareRoot C).mem_graph_snd_inj
    (C.bounded_commutes root _ measurable_subtype_coe.sqrt (bchi N) x)
    (graphs C N x).2
  exact congrArg (fun L : H →L[ℝ] H => L x) (P_eq C N).symm

lemma rr (z : H) : R C N (R C N z) = B C N z := by
  change (R C N * R C N) z = _
  unfold R B
  rw [← C.bounded_mul _ _ (br N) (br N)]
  congr 2
  ext s
  by_cases h : s ≤ N <;> simp [root, coordinate,h,Real.mul_self_sqrt]

lemma form_cut (u : V C) (z : H) :
    inner ℝ (gradient C u) (R C N z) = inner ℝ (B C N (inclusion C u)) z := by
  rw [← rr, ← grad_cut, P_eq, R, symmetric C _ (br N), symmetric C _ (bchi N)]
  suffices C.bounded (chi N) (R C N z) = R C N z by simpa only [R] using congrArg (inner ℝ (gradient C u)) this.symm
  change (C.bounded (chi N) * R C N) z = _
  unfold R
  rw [← C.bounded_mul _ _ (bchi N) (br N)]
  congr 2
  ext s
  by_cases h : s ≤ N <;> simp [chi,h]

lemma cross (M : ℝ≥0) (x y : H) (hy : P C M y = y) :
    inner ℝ (R C N x) (R C M y) = inner ℝ y (B C N x) := by
  let u : V C := ⟨WithLp.toLp 1 (P C N x, R C N x), (graphs C N x).2⟩
  have e : inner ℝ (R C N x) (R C M y) = inner ℝ (B C M (P C N x)) y :=
    form_cut C M u y
  rw [e, real_inner_comm]
  have eq : B C M * P C N = P C M * B C N := by
    unfold B
    rw [P_eq, P_eq, ← C.bounded_mul _ _ (bc M) (bchi N),
      ← C.bounded_mul _ _ (bchi M) (bc N)]
    congr 1
    ext s
    by_cases h : s ≤ N <;> by_cases k : s ≤ M <;> simp [chi,h,k]
  change inner ℝ y ((B C M * P C N) x) = _
  rw [eq, mul_apply_eq_comp, P_eq, ← symmetric C _ (bchi M), ← P_eq, hy]

omit [CompleteSpace H] in
private lemma diss {ε : ℝ} (he : 0 < ε) (v g a d : ℝ → H)
    (hv : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt v ((-ε⁻¹) • (v t + a t)) (Ici 0) t)
    (hg : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt g (d t) (Ici 0) t)
    (hi : ∀ t ∈ Ici (0:ℝ), inner ℝ (g t) (d t) = inner ℝ (v t) (a t)) :
    AntitoneOn (fun t => ε * ‖v t‖^2 + ‖g t‖^2) (Ici (0:ℝ)) := by
  have hd (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      HasDerivWithinAt (fun t => ε * ‖v t‖^2 + ‖g t‖^2) (-2 * ‖v t‖^2) (Ici 0) t := by
    convert ((hv t ht).norm_sq.const_mul ε).add (hg t ht).norm_sq using 1
    rw [hi t ht, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableWithinAt.mono interior_subset) ?_
  intro t ht
  rw [((hd t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

private lemma derivs {ε : ℝ} {x y : H} {w : ℝ → H × H} (h : Classical C N ε x y w)
    (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
    HasDerivWithinAt (fun s => (w s).2) ((-ε⁻¹) • ((w t).2 + B C N (w t).1)) (Ici 0) t ∧
    HasDerivWithinAt (fun s => R C N (w s).1) (R C N (w t).2) (Ici 0) t :=
  ⟨(ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t (h.2 t ht).2.2,
   ((R C N).comp (ContinuousLinearMap.fst ℝ H H)).hasFDerivAt.comp_hasDerivWithinAt t
     (h.2 t ht).2.2⟩

theorem decay : Expected.decay := by
  intro H _ _ _ C N M ε he x y a b w q hw hq
  constructor
  · exact diss he.1 (fun t => (w t).2) (fun t => R C N (w t).1)
      (fun t => B C N (w t).1) (fun t => R C N (w t).2)
      (fun t ht => (derivs C N hw t ht).1) (fun t ht => (derivs C N hw t ht).2)
      (fun t ht => cross C N N _ _ (hw.2 t ht).2.1)
  · refine diss he.1 (fun t => (w t).2 - (q t).2)
      (fun t => R C N (w t).1 - R C M (q t).1)
      (fun t => B C N (w t).1 - B C M (q t).1)
      (fun t => R C N (w t).2 - R C M (q t).2) ?_ ?_ ?_
    · intro t ht
      convert (derivs C N hw t ht).1.sub (derivs C M hq t ht).1 using 1
      module
    · exact fun t ht => (derivs C N hw t ht).2.sub (derivs C M hq t ht).2
    · intro t ht
      simp only [inner_sub_left, inner_sub_right, cross C _ N _ _ (hw.2 t ht).2.1,
        cross C _ M _ _ (hq.2 t ht).2.1]
      ring

private lemma regular {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f g : ℝ → X} (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (h : ∀ T, Time.HasTimeDeriv T f g) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt f (g t) (Ici 0) t := by
  let G := fun r : ℝ => g (max 0 r)
  have hc : Continuous G := hg.comp_continuous (continuous_const.max continuous_id)
    (fun r => le_max_left (0:ℝ) r)
  have eq (s : ℝ) (hs : 0 ≤ s) : f s = f 0 + ∫ r in (0:ℝ)..s, G r := by
    let T : {r : ℝ // 0 < r} := ⟨s+1, by linarith⟩
    have sub : Icc 0 T.val ⊆ Ici 0 := fun _ hx => hx.1
    obtain ⟨c,_,_,_,hu⟩ := primitiveRepresentative T f g
      (((hf.mono sub).integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self)
      (((hg.mono sub).integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self) (h T)
    have hu' := hu f (hf.mono sub) EventuallyEq.rfl
    have e0 : f 0 = c := by simpa using hu' (show (0:ℝ) ∈ Icc 0 T.val from ⟨le_rfl,T.property.le⟩)
    rw [e0, hu' (show s ∈ Icc 0 T.val from ⟨hs, le_add_of_nonneg_right zero_le_one⟩)]
    apply congrArg (c + ·)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    intro r hr
    simp [G, max_eq_right hr.1]
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurable.stronglyMeasurableAtFilter) hc.continuousAt).const_add (f 0)
  rw [show g t = G t by simp [G, max_eq_right ht]]
  exact hd.hasDerivWithinAt.congr eq (eq t ht)

def liftP : H →L[ℝ] V C :=
  let L : H →ₗ[ℝ] V C :=
    { toFun := fun z => ⟨WithLp.toLp 1 (P C N z, R C N z), (graphs C N z).2⟩
      map_add' := by intro a b; apply Subtype.ext; simp; rfl
      map_smul' := by intro a b; apply Subtype.ext; simp; rfl }
  L.mkContinuous (‖P C N‖ + ‖R C N‖) fun z => by
    rw [graph_norm, add_mul]
    exact add_le_add ((P C N).le_opNorm z) ((R C N).le_opNorm z)

private def test : (V C →L[ℝ] ℝ) →L[ℝ] H :=
  (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ H (V C) ℝ).flip (liftP C N))

private lemma test_pivot (z : H) : test C N (pivot C z) = P C N z := by
  apply ext_inner_right ℝ
  intro a
  unfold test
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, InnerProductSpace.toDual_symm_apply]
  change inner ℝ z (P C N a) = inner ℝ (P C N z) a
  rw [P_eq, symmetric C _ (bchi N)]

private lemma test_form (u : V C) : test C N (form C u) = B C N (inclusion C u) := by
  apply ext_inner_right ℝ
  intro a
  unfold test
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, InnerProductSpace.toDual_symm_apply]
  exact form_cut C N u a

theorem project : Expected.project := by
  intro H _ _ _ C N ε x y u v h
  refine ⟨by simp only [h.2.2.2.2.1, h.2.2.2.2.2.1], fun t ht => ⟨pp C N _, pp C N _, ?_⟩⟩
  have d := regular ((pivot C).continuous.comp_continuousOn h.2.2.1)
    (continuous_acceleration C h) h.2.2.2.2.2.2 t ht
  have dv := (test C N).hasFDerivAt.comp_hasDerivWithinAt t d
  simp only [Function.comp_def, DampedData.Expected.accelerationValue,
    map_smul, map_add, test_pivot, test_form] at dv
  have du := (P C N).hasFDerivAt.comp_hasDerivWithinAt t (h.2.2.2.1 t ht)
  rw [← bp C N (inclusion C (u t))] at dv
  exact du.prodMk dv

attribute [local instance] endTop

private lemma unique (ε : ℝ) (x y : H) {w : ℝ → H × H}
    (h0 : w 0 = (P C N x, P C N y))
    (h : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt w (block C N ε (w t)) (Ici 0) t) :
    EqOn w (orbit C N ε x y) (Ici 0) := by
  let L := block C N ε
  have hd (t : ℝ) : HasDerivAt (orbit C N ε x y) (L (orbit C N ε x y t)) t := by
    have e := hasDerivAt_exp_smul_const' L t
    have d := e.clm_apply (hasDerivAt_const t (P C N x, P C N y))
    rw [map_zero, add_zero] at d
    exact d
  intro t ht
  have ini : dist (w 0) (orbit C N ε x y 0) ≤ 0 := by simp [orbit,h0]
  have e := dist_le_of_trajectories_ODE (v := fun _ => L) (a := 0) (b := t)
    (fun _ => L.lipschitzWith) (fun s hs => (h s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (h s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) ini t ⟨ht,le_rfl⟩
  simpa using e

local instance compactCut : CompactSpace (Iic N) := by
  rw [← Icc_bot]
  infer_instance

private abbrev FunN (N : ℝ≥0) := ContinuousMap (Iic N) ℝ

private def clamp (s : ℝ≥0) : Iic N := ⟨min s N, min_le_right s N⟩

private def symbol (f : FunN N) : ℝ≥0 → ℝ := (Iic N).indicator (fun s => f (clamp N s))

private lemma sym_bound (f : FunN N) (s : ℝ≥0) : |symbol N f s| ≤ ‖f‖ := by
  by_cases h : s ∈ Iic N
  · rw [symbol, indicator_of_mem h, ← Real.norm_eq_abs]
    exact f.norm_coe_le_norm _
  · rw [symbol, indicator_of_notMem h, abs_zero]
    exact norm_nonneg _

private lemma bs (f : FunN N) : IsBoundedMeasurable (symbol N f) := by
  have h : Continuous (clamp N) := by unfold clamp; fun_prop
  exact ⟨(f.continuous.comp h).measurable.indicator measurableSet_Iic, ‖f‖, sym_bound N f⟩

private def op : FunN N →L[ℝ] H →L[ℝ] H :=
  let L : FunN N →ₗ[ℝ] H →L[ℝ] H :=
    { toFun := fun f => C.bounded (symbol N f)
      map_add' := by
        intro f g
        rw [← C.bounded_add _ _ (bs N f) (bs N g)]
        congr 1
        ext s
        by_cases h : s ≤ N <;> simp [symbol,h]
      map_smul' := by
        intro a f
        simp only [RingHom.id_apply]
        rw [← C.bounded_smul a _ (bs N f)]
        congr 1
        ext s
        by_cases h : s ≤ N <;> simp [symbol,h] }
  L.mkContinuous 1 fun f => by
    rw [one_mul]
    exact C.bounded_bound _ _ (bs N f) (norm_nonneg _) (sym_bound N f)

private lemma op_one : op C N 1 = P C N := by
  rw [P_eq]
  rfl

private lemma op_proj (f : FunN N) (x : H) : P C N (op C N f x) = op C N f x := by
  rw [P_eq]
  change (C.bounded (chi N) * C.bounded (symbol N f)) x = C.bounded (symbol N f) x
  rw [← C.bounded_mul _ _ (bchi N) (bs N f)]
  congr 2
  ext s
  by_cases h : s ≤ N <;> simp [symbol, chi,h]

private def freq : FunN N := ⟨fun s => (s.val : ℝ), by fun_prop⟩

private lemma op_freq (f : FunN N) : op C N (freq N * f) = B C N * op C N f := by
  change C.bounded (symbol N (freq N * f)) = B C N * C.bounded (symbol N f)
  unfold B
  rw [← C.bounded_mul _ _ (bc N) (bs N f)]
  congr 1
  ext s
  by_cases h : s ≤ N <;> simp [symbol, coordinate, freq, clamp, h]

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
private abbrev Alg (N : ℝ≥0) := ContinuousMap (Iic N) Mat

private def gen (ε : ℝ) : Alg N :=
  ⟨fun s => ε⁻¹ • dampedGenerator (ε * (s.val : ℝ)), by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [dampedGenerator] <;> fun_prop⟩

private def entry (i j : Fin 2) : Alg N →L[ℝ] FunN N :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.compLeftContinuous ℝ (Iic N)

private lemma continuous_exp {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (g : ContinuousMap (Iic N) A) (s : Iic N) :
    exp g s = exp (g s) := by
  let ev : ContinuousMap (Iic N) A →+* A := (Pi.evalRingHom (fun _ : Iic N => A) s).comp
    ContinuousMap.coeFnRingHom
  have hc : Continuous ev := continuous_eval_const s
  refine map_exp_of_mem_ball (𝕂 := ℝ) ev hc g ?_
  rw [expSeries_radius_eq_top]
  exact edist_lt_top _ _

private lemma continuous_deriv {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (g : ContinuousMap (Iic N) A) (t : ℝ) :
    HasDerivAt (fun r : ℝ => exp (r • g)) (g * exp (t • g)) t :=
  hasDerivAt_exp_smul_const' g t

private lemma exp_eval (ε t : ℝ) (s : Iic N) :
    exp (t • gen N ε) s = exp ((t/ε) • dampedGenerator (ε * (s.val : ℝ))) := by
  refine (continuous_exp N (A := Mat) (t • gen N ε) s).trans ?_
  change exp (t • ε⁻¹ • dampedGenerator _) = _
  rw [smul_smul,div_eq_mul_inv]

private def col (ε : ℝ) (j : Fin 2) (x : H) : Alg N →L[ℝ] H × H :=
  let L := (ContinuousLinearMap.apply ℝ H x).comp (op C N)
  (L.comp (entry N 0 j)).prod (ε⁻¹ • L.comp (entry N 1 j))

private lemma col_apply (ε : ℝ) (j : Fin 2) (x : H) (A : Alg N) :
    col C N ε j x A =
      (op C N (entry N 0 j A) x, ε⁻¹ • op C N (entry N 1 j A) x) := rfl

private lemma entry_apply (i j : Fin 2) (A : Alg N) (s : Iic N) :
    entry N i j A s = A s i j := rfl

private lemma col_mul (ε : ℝ) (he : ε ≠ 0) (j : Fin 2) (x : H) (A : Alg N) :
    col C N ε j x (gen N ε * A) = block C N ε (col C N ε j x A) := by
  have e0 : entry N 0 j (gen N ε * A) = ε⁻¹ • entry N 1 j A := by
    ext s
    simp [entry_apply,gen,Matrix.mul_apply,Fin.sum_univ_two,dampedGenerator]
  have e1 : entry N 1 j (gen N ε * A) =
      (-1:ℝ) • (ε⁻¹ • entry N 1 j A + freq N * entry N 0 j A) := by
    ext s
    simp [entry_apply,gen,Matrix.mul_apply,Fin.sum_univ_two,dampedGenerator,freq]
    field_simp
    ring
  rw [col_apply,col_apply,e0,e1,map_smul,map_smul,map_add,map_smul,op_freq]
  simp [block, mul_apply_eq_comp, neg_smul]

private def combine (ε : ℝ) (x y : H) : Alg N →L[ℝ] H × H :=
  col C N ε 0 x + ε • col C N ε 1 y

private lemma combine_init (ε : ℝ) (he : ε ≠ 0) (x y : H) :
    combine C N ε x y 1 = (P C N x, P C N y) := by
  have e (i j : Fin 2) : entry N i j 1 = if i = j then 1 else 0 := by
    ext s
    by_cases h : i = j <;> simp [entry_apply, h]
  simp [combine, col_apply, e, op_one, Prod.smul_mk, smul_inv_smul₀ he]

private lemma combine_mul (ε : ℝ) (he : ε ≠ 0) (x y : H) (A : Alg N) :
    combine C N ε x y (gen N ε * A) = block C N ε (combine C N ε x y A) := by
  simp [combine, col_mul C N ε he]

private lemma combine_proj (ε : ℝ) (x y : H) (A : Alg N) :
    P C N (combine C N ε x y A).1 = (combine C N ε x y A).1 ∧
    P C N (combine C N ε x y A).2 = (combine C N ε x y A).2 := by
  simp [combine, col_apply, op_proj]

private lemma symbol_entry (ε t : ℝ) (j : Fin 2) :
    symbol N (entry N 0 j (exp (t • gen N ε))) =
    (Iic N).indicator (fun s => exp ((t/ε) • dampedGenerator (ε * (s : ℝ))) 0 j) := by
  ext s
  by_cases h : s ≤ N <;> simp [symbol,h,entry_apply,exp_eval,clamp]

theorem solve : Expected.solve := by
  intro H _ _ _ C N ε he x y
  let L := combine C N ε x y
  let w := fun t : ℝ => L (exp (t • gen N ε))
  have hw0 : w 0 = (P C N x, P C N y) := by
    simp [w,L,combine_init C N ε he.1.ne']
  have hw (t : ℝ) (_ht : t ∈ Ici (0:ℝ)) :
      HasDerivWithinAt w (block C N ε (w t)) (Ici 0) t := by
    have d := continuous_deriv N (A := Mat) (gen N ε) t
    have e := L.hasFDerivAt.comp_hasDerivAt t d
    have m : L (gen N ε * exp (t • gen N ε)) = block C N ε (w t) :=
      combine_mul C N ε he.1.ne' x y _
    rw [← m]
    exact e.hasDerivWithinAt
  have eq := unique C N ε x y hw0 hw
  refine ⟨⟨(eq (show (0:ℝ) ∈ Ici 0 from le_refl (0:ℝ))).symm.trans hw0, ?_⟩,
    fun q hq => unique C N ε x y hq.1 (fun t ht => (hq.2 t ht).2.2), ?_⟩
  · intro t ht
    rw [← eq ht]
    obtain ⟨p,q⟩ := combine_proj C N ε x y (exp (t • gen N ε))
    exact ⟨p,q,(hw t ht).congr (fun s hs => (eq hs).symm) (eq ht).symm⟩
  · intro t ht
    rw [← eq ht]
    change C.bounded (symbol N (entry N 0 0 (exp (t • gen N ε)))) x +
      ε • C.bounded (symbol N (entry N 0 1 (exp (t • gen N ε)))) y = _
    rw [symbol_entry,symbol_entry]
    simp [dampedF₀,dampedF₁,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

end FourVolumes.EQ01.DampedCutoff
