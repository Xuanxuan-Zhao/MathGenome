import MathGenome.Internal.FourierSobolev.P102.U3.Gaussian
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Fourier.L1FourierUniqueness
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.InnerProductSpace.ProdL2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Oscillator
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Module

noncomputable section
open MeasureTheory LineDeriv
namespace IndexGeometry.GEO12.Support
open Vertical
variable {r : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (e : OrthonormalBasis (Fin r) ℝ V)

private abbrev ket (s : Finset (Fin r)) := EuclideanSpace.single s (1 : ℂ)

private lemma expandFiber (x : Fiber r) : ∑ s, x s • ket s = x := by
  ext t
  simp [ket, EuclideanSpace.single, Pi.single_apply]

private lemma single_eq (s : Finset (Fin r)) (z : ℂ) :
    EuclideanSpace.single s z = z • ket s := by
  ext t
  by_cases h : s = t <;> simp [ket, EuclideanSpace.single, h, Ne.symm]

private lemma eps_ket (i : Fin r) (s : Finset (Fin r)) :
    epsilon i (ket s) = if i ∈ s then 0 else sign i s • ket (insert i s) := by
  rw [epsilon, sum_apply, Finset.sum_eq_single s]
  · split <;> simp [ket, EuclideanSpace.single, *, ← single_eq]
  · intro t _ h
    split <;> simp [ket, EuclideanSpace.single, h]
  · simp

private lemma iota_ket (i : Fin r) (s : Finset (Fin r)) :
    iota i (ket s) = if i ∈ s then sign i s • ket (s.erase i) else 0 := by
  rw [iota, sum_apply, Finset.sum_eq_single s]
  · split <;> simp [ket, EuclideanSpace.single, *, ← single_eq]
  · intro t _ h
    split <;> simp [ket, EuclideanSpace.single, h]
  · simp

private lemma grade_ket (s : Finset (Fin r)) :
    grading r (ket s) = (-1 : ℂ)^s.card • ket s := by
  rw [grading, sum_apply, Finset.sum_eq_single s]
  · rw [← single_eq]
    simp [ket, EuclideanSpace.single]
  · intro t _ h
    simp [ket, EuclideanSpace.single, h]
  · simp

omit [InnerProductSpace ℝ V] in
theorem ground_even (x : V) : grading r (ground r x) = ground r x := by
  unfold ground
  rw [single_eq, map_smul, grade_ket]
  simp

theorem ground_invariant (g : V ≃ₗᵢ[ℝ] V) (x : V) : ground r (g x) = ground r x := by
  simp [ground]

theorem oscillatorRankzero : Specs.IndexGeometry.GEO12.Vertical.rankZero := by
  intro V _ _ e _ _ _
  have hx (x : V) : x = 0 := by simpa using (e.sum_repr x).symm
  let : Subsingleton V := ⟨fun x y => (hx x).trans (hx y).symm⟩
  have hf (x : Fiber 0) : x ∅ • ket ∅ = x := by
    ext t
    have ht : t = ∅ := Subsingleton.elim _ _
    simp [ht, ket, EuclideanSpace.single]
  refine ⟨hx, ?_, ?_, ?_⟩
  · intro x
    conv_lhs => rw [← hf x]
    rw [map_smul, grade_ket]
    simpa using hf x
  · have hz (f : SchwartzMap V (Fiber 0)) : (oscillator e f).toLp 2 volume = 0 := by
      change SchwartzMap.toLpCLM ℝ (Fiber 0) 2 volume (oscillator e f) = 0
      rw [show oscillator e f = 0 by simp [oscillator], map_zero]
    apply Set.Subset.antisymm
    · apply closure_minimal _ (isClosed_eq continuous_snd continuous_const)
      rintro _ ⟨f,rfl⟩
      exact hz f
    · rintro ⟨x,y⟩ (h : y = 0)
      subst y
      have hd := SchwartzMap.denseRange_toLpCLM (F := Fiber 0) (μ := (volume : Measure V))
        (p := 2) (by simp) x
      have hc : Continuous (fun z : Hilbert V 0 => (z, (0 : Hilbert V 0))) :=
        continuous_id.prodMk continuous_const
      apply closure_mono _ (image_closure_subset_closure_image hc ⟨x,hd,rfl⟩)
      rintro _ ⟨_,⟨f,rfl⟩,rfl⟩
      exact ⟨f,Prod.ext rfl (hz f)⟩
  · let : CompactSpace V := ⟨by
      rw [show (Set.univ : Set V) = {0} by ext x; simp [hx x]]
      exact isCompact_singleton⟩
    let w : Hilbert V 0 := Lp.const 2 volume (ket ∅)
    have hw : ⇑w =ᵐ[volume] Function.const V (ket ∅) := Lp.coeFn_const _ _ _
    have hn : w ≠ 0 := by
      intro h
      rw [h] at hw
      obtain ⟨x,hx'⟩ := ((Lp.coeFn_zero _ _ _).symm.trans hw).exists
      have he : (0 : Fiber 0) = ket ∅ := hx'
      simpa [ket, EuclideanSpace.single] using congrArg (fun z : Fiber 0 => z ∅) he
    apply (finrank_eq_one_iff_of_nonzero' w hn).2
    intro u
    refine ⟨u 0 ∅, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_smul (u 0 ∅) w, hw] with x h k
    rw [h, Pi.smul_apply, k, hx x]
    exact hf _

private def gen (a : ℂ) (i : Fin r) : Op r := epsilon i + a • iota i
private def flipSet (i : Fin r) (s : Finset (Fin r)) :=
  if i ∈ s then s.erase i else insert i s

private lemma mem_flip (i j : Fin r) (s : Finset (Fin r)) :
    i ∈ flipSet j s ↔ if i = j then i ∉ s else i ∈ s := by
  by_cases h : i = j
  · subst i; by_cases k : j ∈ s <;> simp [flipSet,k]
  · by_cases k : j ∈ s <;> simp [flipSet,k,h]

private lemma flip_comm (i j : Fin r) (s : Finset (Fin r)) :
    flipSet i (flipSet j s) = flipSet j (flipSet i s) := by
  ext t
  by_cases h : t = i <;> by_cases k : t = j <;> simp [mem_flip,h,k] <;> split <;> simp

private lemma sign_flip (i j : Fin r) (s : Finset (Fin r)) :
    sign i (flipSet j s) = if j < i then -sign i s else sign i s := by
  by_cases hj : j ∈ s
  · have he := Finset.insert_erase hj
    have hs : sign i s = sign i (insert j (s.erase j)) := by rw [he]
    have ins (t : Finset (Fin r)) (ht : j ∉ t) : sign i (insert j t) = if j < i then -sign i t else sign i t := by
      by_cases h : j < i <;> simp [sign,Finset.filter_insert,h,ht,Finset.card_insert_of_notMem,pow_succ]
    simp only [flipSet,ite_eq_left hj]
    conv_rhs => rw [hs, ins _ (Finset.notMem_erase _ _)]
    split <;> simp
  · by_cases h : j < i <;> simp [flipSet,hj,sign,Finset.filter_insert,h,Finset.card_insert_of_notMem,pow_succ]

private lemma gen_ket (a : ℂ) (i : Fin r) (s : Finset (Fin r)) :
    gen a i (ket s) = ((if i ∈ s then a else 1) * sign i s) • ket (flipSet i s) := by
  by_cases h : i ∈ s <;> simp [gen,eps_ket,iota_ket,flipSet,h,smul_smul]

private lemma gen_cross (a b : ℂ) {i j : Fin r} (h : i ≠ j) (x : Fiber r) :
    gen a i (gen b j x) + gen b j (gen a i x) = 0 := by
  rw [← expandFiber x]
  simp only [map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add]
  apply Finset.sum_eq_zero
  intro s _
  suffices gen a i (gen b j (ket s)) + gen b j (gen a i (ket s)) = 0 by rw [this,smul_zero]
  simp only [gen_ket, map_smul, smul_smul, sign_flip, mem_flip, ite_eq_right h, ite_eq_right h.symm,
    flip_comm i j, ← add_smul]
  refine Eq.trans ?_ (zero_smul ℂ (ket (flipSet j (flipSet i s))))
  congr 1
  rcases lt_or_gt_of_ne h with k|k <;> simp only [ite_eq_left k,ite_eq_right (not_lt_of_ge k.le)] <;> ring

private lemma sign_sq (i : Fin r) (s : Finset (Fin r)) : sign i s * sign i s = 1 := by
  simp [sign, ← mul_pow]

private lemma gen_same (a b : ℂ) (i : Fin r) (x : Fiber r) :
    gen a i (gen b i x) = a • x + (b-a) • epsilon i (iota i x) := by
  rw [← expandFiber x]
  simp only [map_sum, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [smul_comm a, smul_comm (b-a), ← smul_add]
  congr 1
  have hs := sign_flip i i s
  by_cases h : i ∈ s
  · simp [flipSet,h] at hs
    simp [gen,eps_ket,iota_ket,h,hs,Finset.insert_erase h,smul_smul, mul_assoc, sign_sq]
    module
  · simp [flipSet,h] at hs
    simp [gen,eps_ket,iota_ket,h,hs,Finset.erase_insert h,smul_smul,mul_left_comm, sign_sq]

private abbrev Test (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (r : ℕ) :=
  SchwartzMap V (Fiber r)

private def term (i : Fin r) (f : Test V r) : Test V r :=
  SchwartzMap.postcompCLM (gen (-1) i) (∂_{e i} f) +
  SchwartzMap.postcompCLM (gen 1 i) (position e i f)

private lemma osc_terms (f : Test V r) : oscillator e f = ∑ i, term e i f := by
  have hm (i : Fin r) : gen (-1) i = c i := by
    unfold gen c
    apply ContinuousLinearMap.ext
    intro x
    simp only [add_apply,neg_apply,smul_apply,neg_smul,one_smul,sub_eq_add_neg]
  have hp (i : Fin r) : gen 1 i = cHat i := by simp [gen,cHat]
  simp only [oscillator,term,hm,hp]

private lemma term_apply (i : Fin r) (f : Test V r) (x : V) :
    term e i f x = gen (-1) i (∂_{e i} f x) + gen 1 i (coordinate e i x • f x) := rfl

private lemma dd (i j : Fin r) (f : Test V r) (x : V) :
    ∂_{e i} (∂_{e j} f) x = ∂_{e j} (∂_{e i} f) x := by
  have hd := ((f.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num) x
  have H (v w : V) : ∂_{v} (∂_{w} f) x = fderiv ℝ (fderiv ℝ f) x v w := by
    have k := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    exact (congrArg (fun L : V →L[ℝ] Fiber r => L v) k.fderiv).trans (by simp)
  rw [H,H]
  exact (f.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp) _ _

private lemma dterm (i j : Fin r) (f : Test V r) (x : V) :
    ∂_{e i} (term e j f) x =
    gen (-1) j (∂_{e i} (∂_{e j} f) x) +
    gen 1 j (coordinate e j x • ∂_{e i} f x + if i = j then f x else 0) := by
  have h := (((gen (-1) j).restrictScalars ℝ).hasFDerivAt.comp x
    (∂_{e j} f).differentiableAt.hasFDerivAt).add
    (((gen 1 j).restrictScalars ℝ).hasFDerivAt.comp x
      ((coordinate e j).hasFDerivAt.smul f.differentiableAt.hasFDerivAt))
  have k : coordinate e j (e i) = if i = j then 1 else 0 := by
    change e.repr (e i) j = _
    simp [EuclideanSpace.single,eq_comm]
  refine (congrArg (fun L : V →L[ℝ] Fiber r => L (e i)) h.fderiv).trans ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,k]
  split <;> simp only [one_smul,zero_smul] <;> rfl

private lemma term_sum (i : Fin r) (g : Fin r → Test V r) :
    term e i (∑ j, g j) = ∑ j, term e i (g j) := by
  have h : ∂_{e i} (∑ j, g j) = ∑ j, ∂_{e i} (g j) :=
    map_sum (lineDerivOpCLM ℝ (Test V r) (e i)) _ _
  simp only [term,position,h,map_sum,Finset.sum_add_distrib]

private lemma greal (a : ℂ) (i : Fin r) (t : ℝ) (x : Fiber r) :
    t • gen a i x = gen a i (t • x) := ((gen a i).restrictScalars ℝ).map_smul t x |>.symm

private lemma cross_term {i j : Fin r} (h : i ≠ j) (f : Test V r) :
    term e i (term e j f) + term e j (term e i f) = 0 := by
  apply SchwartzMap.ext
  intro x
  simp only [add_apply, zero_apply,term_apply,dterm,ite_eq_right h,ite_eq_right h.symm,
    add_zero,map_add,smul_add,greal,dd e j i,smul_comm (coordinate e j x) (coordinate e i x)]
  have H (a b : ℂ) (z : Fiber r) :
      gen a i (gen b j z) = -gen b j (gen a i z) := eq_neg_of_add_eq_zero_left (gen_cross _ _ h _)
  simp only [H]
  abel

private lemma diag_term (i : Fin r) (f : Test V r) (x : V) :
    term e i (term e i f) x = (position e i (position e i f) x - ∂_{e i} (∂_{e i} f) x) +
      (2 : ℕ) • epsilon i (iota i (f x)) - f x := by
  simp only [term_apply,dterm,ite_true,map_add,smul_add,greal,gen_same]
  change _ = (coordinate e i x • coordinate e i x • f x - _) + _ - _
  simp only [neg_smul,one_smul,sub_self,zero_smul,add_zero,two_smul]
  module

private lemma sum_diag {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Fin r → Fin r → E) (h : ∀ i j, i ≠ j → g i j + g j i = 0) :
    ∑ i, ∑ j, g i j = ∑ i, g i i := by
  apply smul_right_injective E (show (2 : ℝ) ≠ 0 by norm_num)
  simp only [two_smul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
  · intro j _ hj; exact h i j hj.symm
  · simp

theorem oscillatorSquare : Specs.IndexGeometry.GEO12.Vertical.square := by
  intro r V _ _ e f
  simp only [osc_terms,term_sum]
  apply SchwartzMap.ext
  intro x
  simp only [sum_apply]
  rw [sum_diag (fun i j => term e i (term e j f) x) (fun i j h =>
    congrArg (fun g : Test V r => g x) (cross_term e h f))]
  simp only [hamiltonian, sum_apply,diag_term,add_apply,sub_apply,smul_apply,
    SchwartzMap.postcompCLM_apply,numberOp,ContinuousLinearMap.comp_apply,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,Finset.smul_sum]

open scoped InnerProductSpace ComplexConjugate
private lemma eps_adj (i : Fin r) (x y : Fiber r) :
    ⟪epsilon i x,y⟫_ℂ = ⟪x,iota i y⟫_ℂ := by
  rw [← expandFiber x, ← expandFiber y]
  simp only [map_sum,map_smul,sum_inner, inner_sum,inner_smul_left,inner_smul_right]
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  rw [eps_ket,iota_ket]
  have hs (u : Finset (Fin r)) : conj (sign i u) = sign i u := by simp [sign]
  have orth (u v : Finset (Fin r)) : ⟪ket u, ket v⟫_ℂ = if u = v then 1 else 0 := by
    rw [ket, EuclideanSpace.inner_single_left]
    simp [ket,EuclideanSpace.single]
  by_cases a : i ∈ s
  · have b : s ≠ t.erase i := by rintro rfl; simp at a
    split_ifs <;> simp [inner_smul_right,orth,b]
  · by_cases b : i ∈ t
    · have k : insert i s = t ↔ s = t.erase i := by
        constructor
        · rintro rfl; simp [a]
        · rintro rfl; exact Finset.insert_erase b
      simp only [ite_eq_right a,ite_eq_left b,inner_smul_left,inner_smul_right,orth,k,hs]
      split
      · subst s
        have h := sign_flip i i t
        simp [flipSet,b] at h
        rw [h]
      · simp
    · have k : insert i s ≠ t := by rintro rfl; simp at b
      simp [a,b,inner_smul_left,orth,k]

private lemma gen_adj (i : Fin r) (x y : Fiber r) :
    ⟪gen (-1) i x,y⟫_ℂ = -⟪x,gen (-1) i y⟫_ℂ ∧
    ⟪gen 1 i x,y⟫_ℂ = ⟪x,gen 1 i y⟫_ℂ := by
  have h : ⟪iota i x,y⟫_ℂ = ⟪x,epsilon i y⟫_ℂ := by
    simpa using (congrArg (starRingEnd ℂ) (eps_adj i y x)).symm
  simp only [gen,add_apply,smul_apply,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,h,eps_adj]
  simp [add_comm]

private def innerRealBilin (r : ℕ) : Fiber r →L[ℝ] Fiber r →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (innerSL ℂ x).restrictScalars ℝ
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp [inner_smul_left_eq_star_smul] }

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
private lemma term_symm (i : Fin r) (f g : Test V r) :
    ⟪(term e i f).toLp 2 volume,g.toLp 2 volume⟫_ℂ =
    ⟪f.toLp 2 volume,(term e i g).toLp 2 volume⟫_ℂ := by
  let L := (innerRealBilin r).comp ((gen (-1) i).restrictScalars ℝ)
  have H := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left
    (μ := volume) f g L (e i)
  have ht (u v : Test V r) : (u+v).toLp 2 volume = u.toLp 2 volume + v.toLp 2 volume :=
    map_add (SchwartzMap.toLpCLM ℝ (Fiber r) 2 volume) u v
  simp only [term,ht,inner_add_left,inner_add_right,SchwartzMap.inner_toL2_toL2_eq,
    SchwartzMap.postcompCLM_apply]
  congr 1
  · rw [← neg_neg (∫ x, ⟪gen (-1) i (∂_{e i} f x),g x⟫_ℂ ∂volume)]
    change -( -∫ x, L (∂_{e i} f x) (g x) ∂volume) = _
    rw [← H, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    exact neg_eq_iff_eq_neg.mpr (gen_adj i (f x) (∂_{e i} g x)).1
  · apply integral_congr_ae
    filter_upwards with x
    change ⟪gen 1 i (coordinate e i x • f x),g x⟫_ℂ =
      ⟪f x,gen 1 i (coordinate e i x • g x)⟫_ℂ
    rw [← greal,← greal,inner_smul_left_eq_star_smul,inner_smul_right_eq_smul,(gen_adj _ _ _).2,starRingEnd_apply,star_trivial]

theorem oscillator_symmetric (f g : Test V r) :
    ⟪(oscillator e f).toLp 2 volume,g.toLp 2 volume⟫_ℂ =
    ⟪f.toLp 2 volume,(oscillator e g).toLp 2 volume⟫_ℂ := by
  have hs (u : Fin r → Test V r) :
      (∑ i, u i).toLp 2 volume = ∑ i, (u i).toLp 2 volume :=
    map_sum (SchwartzMap.toLpCLM ℝ (Fiber r) 2 volume) _ _
  rw [osc_terms,osc_terms,hs,hs,sum_inner,inner_sum]
  exact Finset.sum_congr rfl fun i _ => term_symm e i _ _

theorem Bosc_symmetric {x y u v : Hilbert V r} (h : (x,y) ∈ Bosc e) (k : (u,v) ∈ Bosc e) :
    ⟪v,x⟫_ℂ = ⟪u,y⟫_ℂ := by
  have hc : IsClosed {p : Hilbert V r × Hilbert V r | ⟪p.2,x⟫_ℂ = ⟪p.1,y⟫_ℂ} :=
    isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
  refine closure_minimal ?_ hc k
  rintro _ ⟨f,rfl⟩
  have hd : IsClosed {p : Hilbert V r × Hilbert V r |
      ⟪(oscillator e f).toLp 2 volume,p.1⟫_ℂ = ⟪f.toLp 2 volume,p.2⟫_ℂ} :=
    isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
  refine closure_minimal ?_ hd h
  rintro _ ⟨g,rfl⟩
  exact oscillator_symmetric e f g

theorem Bosc_dense : Dense (Prod.fst '' Bosc e) := by
  intro x
  refine closure_mono ?_ (SchwartzMap.denseRange_toLpCLM (F := Fiber r)
    (μ := (volume : Measure V)) (p := 2) (by simp) x)
  rintro _ ⟨f,rfl⟩
  exact ⟨_,subset_closure (show (_,_) ∈ coreGraph e from ⟨f,rfl⟩),rfl⟩

theorem square_symmetric {x y u v : Hilbert V r}
    (h : (x,y) ∈ squareGraph e) (k : (u,v) ∈ squareGraph e) :
    ⟪v,x⟫_ℂ = ⟪u,y⟫_ℂ := by
  obtain ⟨a,p,q⟩ := h
  obtain ⟨b,s,t⟩ := k
  exact (Bosc_symmetric e p t).trans (Bosc_symmetric e q s)

theorem total_levels {x : Hilbert V r}
    (hd : Dense (↑(Submodule.span ℂ (⋃ n, level e n)) : Set (Hilbert V r)))
    (h : ∀ n, ∀ u ∈ level e n, ⟪u,x⟫_ℂ = 0) : x = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have hc : IsClosed {z : Hilbert V r | ⟪z,x⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  refine closure_minimal ?_ hc (hd x)
  intro y hy
  change ⟪y,x⟫_ℂ = 0
  induction hy using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hu
    exact h n u hn
  | zero => simp
  | add u v _ _ hu hv => rw [inner_add_left,hu,hv,add_zero]
  | smul c u _ hu => rw [inner_smul_left,hu,mul_zero]

theorem gap_of_total_levels
    (hd : Dense (↑(Submodule.span ℂ (⋃ n, level e n)) : Set (Hilbert V r))) : Gap e := by
  intro x a hx ha hxg
  by_contra h
  apply hx
  apply total_levels e hd
  intro n u hu
  have he := square_symmetric e hxg (show (u,(2*n : ℕ) • u) ∈ squareGraph e from hu)
  rw [← Nat.cast_smul_eq_nsmul ℂ,inner_smul_left,inner_smul_right] at he
  simp only [Nat.cast_mul,Nat.cast_ofNat,map_mul,map_ofNat,map_natCast] at he
  by_contra hn
  have heq := (mul_right_cancel₀ hn he).symm
  exact h ⟨n, Nat.pos_of_ne_zero (by intro k; subst n; simp [ha] at heq), heq⟩

private def oscLinear : Test V r →ₗ[ℂ] Test V r where
  toFun := oscillator e
  map_add' f g := by
    rw [osc_terms,osc_terms,osc_terms,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [term,position,map_add,lineDerivOp_add]
    abel
  map_smul' z f := by
    rw [osc_terms,osc_terms,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply SchwartzMap.ext
    intro x
    simp only [term_apply,lineDerivOp_smul,smul_apply,RingHom.id_apply,map_smul,
      smul_comm (coordinate e i x) z,smul_add]

/-- Orthogonal decomposition in the Hilbert direct sum gives a residual pair
perpendicular to the core graph. Testing this pair on individual energy levels
will force both residuals to vanish. -/
private lemma graph_projection {H D : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup D] [Module ℂ D] (J A : D →ₗ[ℂ] H) (x y : H) :
    ∃ a b : H, (a,b) ∈ closure (Set.range fun f => (J f,A f)) ∧
      ∀ f, ⟪J f,x-a⟫_ℂ + ⟪A f,y-b⟫_ℂ = 0 := by
  let L : D →ₗ[ℂ] WithLp 2 (H × H) :=
    { toFun := fun f => WithLp.toLp 2 (J f,A f)
      map_add' := by intros; simp [map_add]; rfl
      map_smul' := by intros; simp [map_smul]; rfl }
  let K := (LinearMap.range L).topologicalClosure
  let p := WithLp.toLp 2 (x,y)
  let q := K.starProjection p
  refine ⟨q.ofLp.1,q.ofLp.2,?_,?_⟩
  · have hq : q ∈ closure (LinearMap.range L : Set (WithLp 2 (H × H))) :=
      K.starProjection_apply_mem p
    refine closure_mono ?_ (image_closure_subset_closure_image
      (WithLp.prod_continuous_ofLp 2 H H) ⟨q,hq,rfl⟩)
    rintro _ ⟨_,⟨f,rfl⟩,rfl⟩
    exact ⟨f,rfl⟩
  · intro f
    have h : L f ∈ K := subset_closure (show L f ∈ LinearMap.range L from ⟨f,rfl⟩)
    exact K.inner_right_of_mem_orthogonal h (Submodule.sub_starProjection_mem_orthogonal p)

theorem core_mem (f : Test V r) :
    (f.toLp 2 volume,(oscillator e f).toLp 2 volume) ∈ Bosc e :=
  subset_closure (show (_,_) ∈ coreGraph e from ⟨f,rfl⟩)

theorem Bosc_unique {x y z : Hilbert V r} (hy : (x,y) ∈ Bosc e) (hz : (x,z) ∈ Bosc e) :
    y = z := by
  suffices y-z = 0 from sub_eq_zero.mp this
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have hc : IsClosed {w : Hilbert V r | ⟪w,y-z⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  refine closure_minimal ?_ hc (Bosc_dense e (y-z))
  rintro _ ⟨⟨u,v⟩,h,rfl⟩
  change ⟪u,y-z⟫_ℂ = 0
  rw [inner_sub_right,← Bosc_symmetric e hy h,← Bosc_symmetric e hz h,sub_self]

theorem selfAdjoint_of_blocks (hb : Blocks e) : SelfAdjointGraph e := by
  refine ⟨Bosc_dense e, fun x y => ⟨fun h u v k => Bosc_symmetric e h k, ?_⟩⟩
  intro h
  let J := (SchwartzMap.toLpCLM ℂ (Fiber r) 2 (volume : Measure V)).toLinearMap
  obtain ⟨a,b,ha,hp⟩ := graph_projection J (J.comp (oscLinear e)) x y
  change (a,b) ∈ Bosc e at ha
  have hadj (u v : Hilbert V r) (k : (u,v) ∈ Bosc e) :
      ⟪v,x-a⟫_ℂ = ⟪u,y-b⟫_ℂ := by
    rw [inner_sub_right,inner_sub_right,h u v k,Bosc_symmetric e ha k]
  have hx : x-a = 0 := by
    apply total_levels e hb.1
    intro n u hu
    obtain ⟨f,hf,_⟩ := (hb.2 n).2 u hu
    obtain ⟨v,hv,hw⟩ := hu
    have hf' := core_mem e f
    rw [hf] at hf'
    have he := hp f
    change ⟪f.toLp 2 volume,x-a⟫_ℂ + ⟪(oscillator e f).toLp 2 volume,y-b⟫_ℂ = 0 at he
    rw [hf,Bosc_unique e hf' hv,← hadj v _ hw,← Nat.cast_smul_eq_nsmul ℂ,inner_smul_left] at he
    simp only [map_natCast,← one_add_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast (show 1 + 2*n ≠ 0 by omega))
  have hy : y-b = 0 := by
    apply total_levels e hb.1
    intro n u hu
    obtain ⟨v,hv,_⟩ := hu
    rw [← hadj u v hv,hx,inner_zero_right]
  rwa [sub_eq_zero.mp hx,sub_eq_zero.mp hy]

theorem square_closed : IsClosed (squareGraph e) := by
  apply IsSeqClosed.isClosed
  intro p z hp hz
  choose v hv hw using hp
  have hc : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq ε hε
    refine ⟨N,fun m hm n hn => ?_⟩
    have H : ⟪v m - v n,v m - v n⟫_ℂ =
        ⟪(p m).1 - (p n).1,(p m).2 - (p n).2⟫_ℂ := by
      simp only [inner_sub_left,inner_sub_right]
      rw [Bosc_symmetric e (hw m) (hv m),Bosc_symmetric e (hw n) (hv m),
        Bosc_symmetric e (hw m) (hv n),Bosc_symmetric e (hw n) (hv n)]
    have h := hN m hm n hn
    rw [Prod.dist_eq,max_lt_iff,dist_eq_norm,dist_eq_norm] at h
    have hlt := lt_of_le_of_lt (norm_inner_le_norm (𝕜 := ℂ)
      ((p m).1 - (p n).1) ((p m).2 - (p n).2))
      (mul_lt_mul_of_nonneg_of_pos h.1 h.2.le (norm_nonneg _) hε)
    rw [← H,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hlt
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rwa [pow_two ε])
  obtain ⟨w,hw'⟩ := cauchySeq_tendsto_of_complete hc
  have hcl : IsClosed (Bosc e) := isClosed_closure
  exact ⟨w,hcl.mem_of_tendsto ((continuous_fst.tendsto z |>.comp hz).prodMk_nhds hw') (Filter.Eventually.of_forall hv),
    hcl.mem_of_tendsto (hw'.prodMk_nhds (continuous_snd.tendsto z |>.comp hz)) (Filter.Eventually.of_forall hw)⟩

theorem squareClosure_of_blocks (hb : Blocks e) : SquareClosure e := by
  let J := (SchwartzMap.toLpCLM ℂ (Fiber r) 2 (volume : Measure V)).toLinearMap
  let A := J.comp ((oscLinear e).comp (oscLinear e))
  have H (f : Test V r) : A f = (hamiltonian e f).toLp 2 volume := by
    rw [← oscillatorSquare e f]
    rfl
  have sub : closure (Set.range fun f => (J f,A f)) ⊆ squareGraph e := by
    apply closure_minimal _ (square_closed e)
    rintro _ ⟨f,rfl⟩
    exact ⟨_,core_mem e f,core_mem e (oscillator e f)⟩
  unfold SquareClosure
  simp_rw [← H]
  apply Set.Subset.antisymm _ sub
  rintro ⟨x,y⟩ h
  obtain ⟨a,b,ha,hp⟩ := graph_projection J A x y
  have hadj (u v : Hilbert V r) (k : (u,v) ∈ squareGraph e) :
      ⟪v,x-a⟫_ℂ = ⟪u,y-b⟫_ℂ := by
    rw [inner_sub_right,inner_sub_right,square_symmetric e h k,square_symmetric e (sub ha) k]
  have heq (n : ℕ) (u : Hilbert V r) (hu : u ∈ level e n) :
      (2*n : ℕ) • ⟪u,x-a⟫_ℂ = ⟪u,y-b⟫_ℂ := by
    rw [← hadj u _ hu,← Nat.cast_smul_eq_nsmul ℂ,← Nat.cast_smul_eq_nsmul ℂ,
      inner_smul_left,map_natCast,smul_eq_mul]
  have hx : x-a = 0 := by
    apply total_levels e hb.1
    intro n u hu
    obtain ⟨f,hf,_⟩ := (hb.2 n).2 u hu
    change J f = u at hf
    have hf' : (J f,A f) ∈ squareGraph e := sub (subset_closure ⟨f,rfl⟩)
    rw [hf] at hf'
    obtain ⟨v,hv,hw⟩ := hf'
    obtain ⟨w,hw',hk⟩ := (show (u,(2*n : ℕ) • u) ∈ squareGraph e from hu)
    rw [Bosc_unique e hw' hv] at hk
    have he := hp f
    change (v,A f) ∈ Bosc e at hw
    change (v,(2*n : ℕ) • u) ∈ Bosc e at hk
    rw [hf,Bosc_unique e hw hk,← Nat.cast_smul_eq_nsmul ℂ,
      inner_smul_left,map_natCast,← heq n u hu,← Nat.cast_smul_eq_nsmul ℂ,smul_eq_mul,
      ← mul_assoc,← one_add_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (by
      exact_mod_cast (show 1 + (2*n)*(2*n) ≠ 0 by omega))
  have hy : y-b = 0 := by
    apply total_levels e hb.1
    intro n u hu
    rw [← heq n u hu,hx,inner_zero_right,smul_zero]
  rw [sub_eq_zero.mp hx,sub_eq_zero.mp hy]
  exact ha


/-- Eigenvectors from distinct integer levels of the actual closed square are orthogonal. -/
theorem levels_orthogonal {m n : ℕ} (hmn : m ≠ n) {u v : Hilbert V r}
    (hu : u ∈ level e m) (hv : v ∈ level e n) : ⟪u,v⟫_ℂ = 0 := by
  have h := square_symmetric e (show (v,(2*n : ℕ) • v) ∈ squareGraph e from hv)
    (show (u,(2*m : ℕ) • u) ∈ squareGraph e from hu)
  rw [← Nat.cast_smul_eq_nsmul ℂ,← Nat.cast_smul_eq_nsmul ℂ,inner_smul_left,
    inner_smul_right,map_natCast] at h
  by_contra k
  have h' : 2*m = 2*n := by exact_mod_cast mul_right_cancel₀ k h
  omega

theorem level_zero_iff (x : Hilbert V r) : x ∈ level e 0 ↔ (x,0) ∈ Bosc e := by
  change (∃ y, (x,y) ∈ Bosc e ∧ (y,(2*0 : ℕ) • x) ∈ Bosc e) ↔ _
  simp only [mul_zero,zero_smul]
  constructor
  · rintro ⟨y,h,k⟩
    have hy := Bosc_symmetric e k h
    rw [inner_zero_right,inner_self_eq_zero] at hy
    rwa [hy] at h
  · intro h
    refine ⟨0,h,?_⟩
    have hz := core_mem e 0
    change ((SchwartzMap.toLpCLM ℂ (Fiber r) 2 volume) 0,
      (SchwartzMap.toLpCLM ℂ (Fiber r) 2 volume) (oscLinear e 0)) ∈ Bosc e at hz
    simpa only [map_zero] using hz

private lemma core_level (n : ℕ) (f : Test V r)
    (hf : hamiltonian e f = (2*n : ℕ) • f) :
    f.toLp 2 volume ∈ level e n ∧ (oscillator e f).toLp 2 volume ∈ level e n := by
  let J := SchwartzMap.toLpCLM ℂ (Fiber r) 2 (volume : Measure V)
  have H (g : Test V r) (hg : oscLinear e (oscLinear e g) = (2*n : ℕ) • g) :
      g.toLp 2 volume ∈ level e n := by
    refine ⟨_,core_mem e g,?_⟩
    change (J (oscLinear e g), (2*n : ℕ) • J g) ∈ Bosc e
    rw [← map_nsmul,← hg]
    exact core_mem e _
  rw [← oscillatorSquare e f] at hf
  change oscLinear e (oscLinear e f) = (2*n : ℕ) • f at hf
  exact ⟨H _ hf,H (oscLinear e f) (by rw [hf,map_nsmul])⟩

/-- A complete family of finite subspaces of Schwartz eigenvectors exhausts
the eigenspaces of the closed square, even before essential self-adjointness. -/
theorem spectral_of_modes (F : ℕ → Submodule ℂ (Hilbert V r))
    (fin : ∀ n, FiniteDimensional ℂ (F n))
    (eig : ∀ n, ∀ u ∈ F n, ∃ f : SchwartzMap V (Fiber r),
      f.toLp 2 volume = u ∧ hamiltonian e f = (2*n : ℕ) • f)
    (total : Dense (↑(⨆ n, F n) : Set (Hilbert V r)))
    (base : ∃ w : Hilbert V r, w ≠ 0 ∧ (⇑w =ᵐ[volume] ground r) ∧
      F 0 = Submodule.span ℂ {w}) :
    Blocks e ∧ SelfAdjointGraph e ∧ SquareClosure e ∧ Gap e ∧ GaussianKernel e := by
  have sub (n : ℕ) : (F n : Set _) ⊆ level e n := by
    intro u hu
    obtain ⟨f,rfl,hf⟩ := eig n u hu
    exact (core_level e n f hf).1
  have hd : Dense (↑(Submodule.span ℂ (⋃ n, level e n)) : Set (Hilbert V r)) := by
    apply total.mono
    change (⨆ n, F n) ≤ _
    apply iSup_le
    exact fun n u hu => Submodule.subset_span (Set.mem_iUnion.mpr ⟨n,sub n hu⟩)
  have back (n : ℕ) : level e n ⊆ (F n : Set _) := by
    intro u hu
    let := fin n
    let p := (F n).starProjection u
    have hp : p ∈ F n := (F n).starProjection_apply_mem u
    suffices u-p = 0 by rwa [sub_eq_zero.mp this]
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have hc : IsClosed {z : Hilbert V r | ⟪z,u-p⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    refine closure_minimal ?_ hc (total (u-p))
    intro z hz
    change ⟪z,u-p⟫_ℂ = 0
    rw [← inner_conj_symm]
    suffices ⟪u-p,z⟫_ℂ = 0 by simp [this]
    change z ∈ LinearMap.ker (innerSL ℂ (u-p)).toLinearMap
    refine (show (⨆ m, F m) ≤ LinearMap.ker (innerSL ℂ (u-p)).toLinearMap from
      iSup_le fun m v hv => ?_) hz
    change ⟪u-p,v⟫_ℂ = 0
    by_cases h : n = m
    · subst m
      exact (F n).inner_left_of_mem_orthogonal hv
        (Submodule.sub_starProjection_mem_orthogonal u)
    rw [inner_sub_left,levels_orthogonal e h hu (sub m hv),
      levels_orthogonal e h (sub n hp) (sub m hv),sub_self]
  have hb : Blocks e := by
    refine ⟨hd,fun n => ⟨?_,?_⟩⟩
    · let := fin n
      exact Submodule.finiteDimensional_of_le (Submodule.span_le.mpr (back n))
    · intro u hu
      obtain ⟨f,rfl,hf⟩ := eig n u (back n hu)
      exact ⟨f,rfl,(core_level e n f hf).2⟩
  refine ⟨hb,selfAdjoint_of_blocks e hb,squareClosure_of_blocks e hb,
    gap_of_total_levels e hd,ground_even,ground_invariant,?_⟩
  obtain ⟨w,hw,hg,hF⟩ := base
  refine ⟨w,hw,hg,fun x => ?_⟩
  rw [← level_zero_iff,show level e 0 = (F 0 : Set _) from Set.Subset.antisymm (back 0) (sub 0),
    hF,SetLike.mem_coe,Submodule.mem_span_singleton]
  simp [eq_comm]
end IndexGeometry.GEO12.Support

/- Creation and annihilation on the vector-valued Schwartz space. -/
open scoped InnerProductSpace ComplexConjugate
namespace IndexGeometry.GEO12.Support
open Vertical
open private realGaussianSchwartz from MathGenome.Internal.FourierSobolev.P102.U3.Gaussian
variable {r : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (e : OrthonormalBasis (Fin r) ℝ V)

private def Xop (i : Fin r) : Module.End ℂ (Test V r) where
  toFun := position e i
  map_add' := by intros; simp only [position,map_add]
  map_smul' z f := by
    apply SchwartzMap.ext
    intro x
    exact smul_comm (coordinate e i x) z (f x)

private def Dop (i : Fin r) : Module.End ℂ (Test V r) :=
  (lineDerivOpCLM ℂ (Test V r) (e i)).toLinearMap

private def create (i : Fin r) := Xop e i - Dop e i
private def lower (i : Fin r) := Xop e i + Dop e i

private lemma DX (i j : Fin r) (f : Test V r) :
    Dop e i (Xop e j f) = Xop e j (Dop e i f) + if i = j then f else 0 := by
  apply SchwartzMap.ext
  intro x
  have h := (coordinate e j).hasFDerivAt.smul (f.hasFDerivAt x)
  have k : coordinate e j (e i) = if i = j then 1 else 0 := by
    change e.repr (e i) j = _
    simp [EuclideanSpace.single,eq_comm]
  refine (congrArg (fun L : V →L[ℝ] Fiber r => L (e i)) h.fderiv).trans ?_
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,k]
  split <;> simp only [one_smul,zero_smul,zero_apply] <;> rfl

private lemma XX (i j : Fin r) (f : Test V r) :
    Xop e i (Xop e j f) = Xop e j (Xop e i f) := by
  apply SchwartzMap.ext
  intro x
  exact smul_comm (coordinate e i x) (coordinate e j x) (f x)

private lemma CC (i j : Fin r) (f : Test V r) :
    create e i (create e j f) = create e j (create e i f) := by
  have hh : Dop e i (Dop e j f) = Dop e j (Dop e i f) := SchwartzMap.ext (dd e i j f)
  simp only [create,LinearMap.sub_apply,map_sub,DX,hh,XX e i j]
  by_cases h : i = j
  · subst i; abel
  · simp only [ite_eq_right h,ite_eq_right (Ne.symm h),add_zero]; abel

private lemma AC (i j : Fin r) (f : Test V r) :
    lower e i (create e j f) = create e j (lower e i f) + if i = j then (2 : ℕ) • f else 0 := by
  have hh : Dop e i (Dop e j f) = Dop e j (Dop e i f) := SchwartzMap.ext (dd e i j f)
  simp only [create,lower,LinearMap.sub_apply,LinearMap.add_apply,map_sub,map_add,DX,hh,XX e i j]
  by_cases h : i = j
  · subst i; simp only [ite_true,two_smul]; abel
  · simp only [ite_eq_right h,ite_eq_right (Ne.symm h),add_zero]; abel

private def degOp : Module.End ℂ (Test V r) :=
  (SchwartzMap.postcompCLM (numberOp r)).toLinearMap

private lemma deg_create (i : Fin r) (f : Test V r) :
    degOp (create e i f) = create e i (degOp f) := by
  have hD : Dop e i (degOp f) = degOp (Dop e i f) := by
    apply SchwartzMap.ext
    intro x
    have h := ((numberOp r).restrictScalars ℝ).hasFDerivAt.comp x (f.hasFDerivAt x)
    exact congrArg (fun L : V →L[ℝ] Fiber r => L (e i)) h.fderiv
  have hX : Xop e i (degOp f) = degOp (Xop e i f) := by
    apply SchwartzMap.ext
    intro x
    exact (((numberOp r).restrictScalars ℝ).map_smul (coordinate e i x) (f x)).symm
  simp only [create,LinearMap.sub_apply,map_sub,hD,hX]

private def energy : Module.End ℂ (Test V r) :=
  (∑ i, (create e i).comp (lower e i)) + 2 • degOp

private lemma energy_apply (f : Test V r) :
    energy e f = (∑ i, create e i (lower e i f)) + 2 • degOp f := by
  simp [energy,LinearMap.sum_apply]

private lemma energy_eq (f : Test V r) : energy e f = hamiltonian e f := by
  have h (i : Fin r) : create e i (lower e i f) =
      (position e i (position e i f) - ∂_{e i} (∂_{e i} f)) - f := by
    change _ = (Xop e i (Xop e i f) - Dop e i (Dop e i f)) - f
    simp only [create,lower,LinearMap.sub_apply,LinearMap.add_apply,map_add,DX,ite_true]
    abel
  rw [energy_apply]
  simp_rw [h]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,sub_add_eq_add_sub]
  rfl

private lemma energy_raise (n : ℕ) (f : Test V r) (hf : energy e f = (2*n : ℕ) • f)
    (j : Fin r) : energy e (create e j f) = (2*(n+1) : ℕ) • create e j f := by
  have h (i : Fin r) : create e i (lower e i (create e j f)) =
      create e j (create e i (lower e i f)) + if i = j then (2 : ℕ) • create e j f else 0 := by
    rw [AC,map_add,CC e i j]
    split <;> simp [*]
  rw [energy_apply]
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),← map_sum,
    deg_create,add_right_comm,← map_nsmul,← map_add,← energy_apply,hf,map_nsmul,
    Nat.mul_succ, add_smul]

private def vacuum (s : Finset (Fin r)) : Test V r :=
  SchwartzMap.postcompCLM ((ContinuousLinearMap.id ℝ ℝ).smulRight (ket s))
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e.repr.toContinuousLinearEquiv
      (realGaussianSchwartz r (b := 1/2) (by norm_num)))

private lemma vacuum_apply (s : Finset (Fin r)) (x : V) :
    vacuum e s x = Real.exp (-(1/2) * ‖x‖^2) • ket s := by
  change Real.exp (-(1/2) * ‖e.repr x‖^2) • ket s = _
  rw [e.repr.norm_map]

private lemma lower_vacuum (i : Fin r) (s : Finset (Fin r)) : lower e i (vacuum e s) = 0 := by
  apply SchwartzMap.ext
  intro x
  have h := ((((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.const_mul (-(1/2 : ℝ))).exp).smul
    (hasFDerivAt_const (ket s) x))
  change coordinate e i x • vacuum e s x + fderiv ℝ (vacuum e s) x (e i) = 0
  rw [show ⇑(vacuum e s) = (fun x : V => Real.exp (-(1/2 : ℝ) * ‖id x‖^2)) • (fun _ : V => ket s) from funext (vacuum_apply e s),h.fderiv]
  have hc : coordinate e i x = ⟪x,e i⟫_ℝ := by
    change e.repr x i = _
    rw [e.repr_apply_apply,real_inner_comm]
  simp [hc,smul_smul]
  module

private lemma number_ket (s : Finset (Fin r)) :
    numberOp r (ket s) = s.card • ket s := by
  have h (i : Fin r) : epsilon i (iota i (ket s)) = if i ∈ s then ket s else 0 := by
    by_cases hi : i ∈ s
    · have hh := sign_flip i i s
      simp [flipSet,hi] at hh
      simp [iota_ket,hi,eps_ket,hh,smul_smul,sign_sq,Finset.insert_erase hi]
    · simp [iota_ket,hi]
  simp only [numberOp,sum_apply,ContinuousLinearMap.comp_apply,h,← Finset.sum_filter]
  simp

private lemma energy_vacuum (s : Finset (Fin r)) :
    energy e (vacuum e s) = (2*s.card : ℕ) • vacuum e s := by
  have h : degOp (vacuum e s) = s.card • vacuum e s := by
    apply SchwartzMap.ext
    intro x
    change numberOp r (vacuum e s x) = s.card • vacuum e s x
    rw [vacuum_apply]
    change ((numberOp r).restrictScalars ℝ) (_ • ket s) = _
    rw [map_smul]
    change _ • numberOp r (ket s) = _
    rw [number_ket,smul_comm]
  simp [energy_apply,lower_vacuum,h,mul_smul]

/-- At total energy 2n start with the Gaussian in degree n and add the
images of the preceding level under each creation operator. -/
private def modes : ℕ → Set (Test V r)
  | 0 => {vacuum e ∅}
  | n+1 => (vacuum e '' {s | s.card = n+1}) ∪ ⋃ i, create e i '' modes n

private lemma finite_modes (n : ℕ) : (modes e n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton _
  | succ n ih =>
    rw [modes]
    exact ((Set.toFinite _).image _).union (Set.finite_iUnion fun _ => ih.image _)

private lemma energy_modes (n : ℕ) (f : Test V r) (hf : f ∈ modes e n) :
    energy e f = (2*n : ℕ) • f := by
  induction n generalizing f with
  | zero =>
    rw [modes,Set.mem_singleton_iff] at hf
    subst f
    exact energy_vacuum e ∅
  | succ n ih =>
    rw [modes] at hf
    rcases hf with ⟨s,hs,rfl⟩|h
    · rw [← show s.card = n+1 from hs]
      exact energy_vacuum _ _
    · obtain ⟨i,g,hg,rfl⟩ := Set.mem_iUnion.mp h
      exact energy_raise e n g (ih _ hg) i

private def pool := Submodule.span ℂ (⋃ n, modes e n)

private lemma in_pool {n : ℕ} {f : Test V r} (h : f ∈ modes e n) : f ∈ pool e :=
  Submodule.subset_span (Set.mem_iUnion.mpr ⟨n,h⟩)

private lemma vac_in_pool (s : Finset (Fin r)) : vacuum e s ∈ pool e := by
  apply in_pool e (n := s.card)
  cases h : s.card with
  | zero => rw [Finset.card_eq_zero.mp h,modes]; exact Set.mem_singleton _
  | succ n => rw [modes]; exact Or.inl ⟨s,h,rfl⟩

private lemma create_pool (i : Fin r) {f : Test V r} (hf : f ∈ pool e) :
    create e i f ∈ pool e := by
  refine (show pool e ≤ (pool e).comap (create e i) from Submodule.span_le.mpr ?_) hf
  intro g hg
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hg
  apply in_pool e (n := n+1)
  rw [modes]
  exact Or.inr (Set.mem_iUnion.mpr ⟨i,g,hn,rfl⟩)

private lemma lower_pool (i : Fin r) {f : Test V r} (hf : f ∈ pool e) :
    lower e i f ∈ pool e := by
  refine (show pool e ≤ (pool e).comap (lower e i) from Submodule.span_le.mpr ?_) hf
  intro g hg
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hg
  change lower e i g ∈ pool e
  clear hg
  induction n generalizing g with
  | zero =>
    rw [modes,Set.mem_singleton_iff] at hn
    rw [hn,lower_vacuum]; exact Submodule.zero_mem _
  | succ n ih =>
    rw [modes] at hn
    rcases hn with ⟨s,_,rfl⟩|h
    · rw [lower_vacuum]; exact Submodule.zero_mem _
    obtain ⟨j,u,hu,rfl⟩ := Set.mem_iUnion.mp h
    rw [AC]
    apply Submodule.add_mem _ (create_pool e j (ih hu))
    split
    · exact (pool e).toAddSubmonoid.nsmul_mem (in_pool e hu) _
    · exact Submodule.zero_mem _

private lemma X_pool (i : Fin r) {f : Test V r} (hf : f ∈ pool e) :
    Xop e i f ∈ pool e := by
  have h := (pool e).smul_mem (1/2 : ℂ) ((pool e).add_mem (lower_pool e i hf) (create_pool e i hf))
  simp only [lower,create,LinearMap.add_apply,LinearMap.sub_apply] at h
  rwa [show (1/2 : ℂ) • (Xop e i f + Dop e i f + (Xop e i f - Dop e i f)) = Xop e i f by module] at h

private lemma power_pool (p : V) (s : Finset (Fin r)) (n : ℕ) :
    ∃ f ∈ pool e, ∀ x : V, f x = (⟪x,p⟫_ℝ ^ n * Real.exp (-(1/2) * ‖x‖^2)) • ket s := by
  induction n with
  | zero => exact ⟨_,vac_in_pool e s,fun x => by simp [vacuum_apply]⟩
  | succ n ih =>
    obtain ⟨f,hf,h⟩ := ih
    refine ⟨∑ i, (e.repr p i : ℂ) • Xop e i f,
      (pool e).sum_mem fun i _ => (pool e).smul_mem _ (X_pool e i hf),fun x => ?_⟩
    have hsum : ∑ i, e.repr p i * coordinate e i x = ⟪x,p⟫_ℝ := by
      conv_rhs => rw [← e.sum_repr p,inner_sum]
      apply Finset.sum_congr rfl
      intro i _
      change e.repr p i * e.repr x i = _
      rw [real_inner_smul_right,e.repr_apply_apply x,real_inner_comm (e i)]
    simp only [sum_apply,smul_apply,Complex.coe_smul]
    have k (i : Fin r) : Xop e i f x = coordinate e i x • f x := rfl
    simp only [k,smul_smul,← Finset.sum_smul,hsum]
    rw [h,smul_smul]
    congr 1
    ring

/- Density via Fourier uniqueness for the Gaussian-weighted components. -/
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

include e in
private lemma uniqueness_V (g : V → ℂ) (hg : Integrable g)
    (h : ∀ p : V, (∫ x, Complex.exp (-Complex.I * (⟪x,p⟫_ℝ : ℂ)) * g x) = 0) :
    g =ᵐ[volume] 0 := by
  have ha := ExpandedFA.Fourier.Uniqueness.angular_uniqueness r (g ∘ e.repr.symm)
    (e.repr.symm.measurePreserving.integrable_comp_of_integrable hg)
  have ht : g ∘ e.repr.symm =ᵐ[volume] 0 := by
    apply ha
    intro p
    have hm := e.repr.symm.measurePreserving.integral_comp
      e.repr.symm.toHomeomorph.measurableEmbedding
      (fun x => Complex.exp (-Complex.I * (⟪x,e.repr.symm p⟫_ℝ : ℂ)) * g x)
    simp only [e.repr.symm.inner_map_map] at hm
    exact hm.trans (h _)
  filter_upwards [e.repr.measurePreserving.quasiMeasurePreserving.ae ht] with x hx
  simpa using hx

include e in
/-- Absolute exponential moments justify integrating the angular Fourier
series term by term. Each coefficient vanishes by polynomial orthogonality. -/
private lemma moments_unique (g : V → ℂ) (hg : Integrable g)
    (hb : ∀ p : V, Integrable (fun x => Real.exp |⟪x,p⟫_ℝ| * ‖g x‖))
    (h : ∀ (p : V) (n : ℕ), (∫ x, (⟪x,p⟫_ℝ : ℂ)^n * g x) = 0) :
    g =ᵐ[volume] 0 := by
  apply uniqueness_V e g hg
  intro p
  let z (x : V) := -Complex.I * (⟪x,p⟫_ℝ : ℂ)
  let F (n : ℕ) (x : V) := (z x)^n / n.factorial * g x
  let b (n : ℕ) (x : V) := |⟪x,p⟫_ℝ|^n / (n.factorial : ℝ) * ‖g x‖
  have bs (x : V) : HasSum (fun n => b n x) (Real.exp |⟪x,p⟫_ℝ| * ‖g x‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp |⟪x,p⟫_ℝ|).mul_right ‖g x‖
  have hs : HasSum (fun n => ∫ x, F n x) (∫ x, Complex.exp (z x) * g x) := by
    apply hasSum_integral_of_dominated_convergence (F := F) (f := fun x => Complex.exp (z x) * g x) b
    · intro n
      exact (show Continuous (fun x => z x ^ n / (n.factorial : ℂ)) by unfold z; fun_prop).aestronglyMeasurable.mul hg.1
    · intro n
      filter_upwards with x
      simp [F,b,z,norm_pow]
    · exact Filter.Eventually.of_forall fun x => (bs x).summable
    · simp_rw [fun x => (bs x).tsum_eq]
      exact hb p
    · filter_upwards with x
      rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp (z x)).mul_right (g x)
  have hz (n : ℕ) : (∫ x, F n x) = 0 := by
    have k (x : V) : F n x = ((-Complex.I)^n / n.factorial) * ((⟪x,p⟫_ℝ : ℂ)^n * g x) := by
      simp only [F,z,mul_pow]; ring
    simp_rw [k]
    rw [integral_const_mul,h,mul_zero]
  simp_rw [hz] at hs
  exact hs.unique hasSum_zero

private def weighted (u : Hilbert V r) (s : Finset (Fin r)) (x : V) : ℂ :=
  Real.exp (-(1/2) * ‖x‖^2) * ⟪ket s,u x⟫_ℂ

private lemma weighted_meas (u : Hilbert V r) (s : Finset (Fin r)) :
    AEStronglyMeasurable (weighted u s) volume := by
  exact (show Continuous (fun x : V => (Real.exp (-(1/2) * ‖x‖^2) : ℂ)) by
      fun_prop).aestronglyMeasurable.mul
    (aestronglyMeasurable_const.inner (𝕜 := ℂ) (Lp.stronglyMeasurable u).aestronglyMeasurable)

include e in

private lemma weighted_exp (u : Hilbert V r) (s : Finset (Fin r)) (p : V) :
    Integrable (fun x => Real.exp |⟪x,p⟫_ℝ| * ‖weighted u s x‖) := by
  let g : SchwartzMap V ℝ := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    e.repr.toContinuousLinearEquiv (realGaussianSchwartz r (b := 1/4) (by norm_num))
  have hg (x : V) : g x = Real.exp (-(1/4) * ‖x‖^2) := by
    change Real.exp (-(1/4) * ‖e.repr x‖^2) = _
    rw [e.repr.norm_map]
  have hi := ((g.memLp 2 volume).integrable_mul (Lp.memLp u).norm).const_mul
    (Real.exp (‖p‖^2) * ‖ket s‖)
  apply hi.mono'
  · exact (show Continuous (fun x : V => Real.exp |⟪x,p⟫_ℝ|) by
        fun_prop).aestronglyMeasurable.mul (weighted_meas u s).norm
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity),Pi.mul_apply,hg,weighted,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hk : Real.exp |⟪x,p⟫_ℝ| * Real.exp (-(1/2) * ‖x‖^2) ≤
      Real.exp (‖p‖^2) * Real.exp (-(1/4) * ‖x‖^2) := by
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    nlinarith [abs_real_inner_le_norm x p, sq_nonneg (‖x‖ / 2 - ‖p‖)]
  rw [← mul_assoc]
  apply (mul_le_mul hk (norm_inner_le_norm (𝕜 := ℂ) (ket s) (u x))
    (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

include e in
private lemma weighted_integrable (u : Hilbert V r) (s : Finset (Fin r)) :
    Integrable (weighted u s) := by
  apply (weighted_exp e u s 0).mono' (weighted_meas u s)
  filter_upwards with x
  simp

include e in
private lemma pool_total (u : Hilbert V r)
    (h : ∀ f ∈ pool e, ⟪f.toLp 2 volume,u⟫_ℂ = 0) : u = 0 := by
  have hz (s : Finset (Fin r)) : weighted u s =ᵐ[volume] 0 := by
    apply moments_unique e _ (weighted_integrable e u s) (weighted_exp e u s)
    intro p n
    obtain ⟨f,hf,k⟩ := power_pool e p s n
    refine Eq.trans ?_ (h f hf)
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [f.coeFn_toLp 2 volume] with x hx
    rw [hx,k,inner_smul_left_eq_star_smul,weighted]
    simp [Complex.real_smul,mul_assoc]
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hz,Lp.coeFn_zero (Fiber r) 2 (volume : Measure V)] with x hx h0
  rw [h0]
  ext s
  have k := hx s
  change weighted u s x = 0 at k
  rw [weighted,ket,EuclideanSpace.inner_single_left,map_one,one_mul] at k
  exact (mul_eq_zero.mp k).resolve_left (by exact_mod_cast (Real.exp_pos _).ne')

private def hermiteSpace (n : ℕ) : Submodule ℂ (Hilbert V r) :=
  Submodule.span ℂ ((fun f : Test V r => f.toLp 2 volume) '' modes e n)

private lemma hermite_total :
    Dense (↑(⨆ n, hermiteSpace e n) : Set (Hilbert V r)) := by
  let K := (⨆ n, hermiteSpace e n).topologicalClosure
  have ht : K = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro u hu
    apply pool_total e u
    intro f hf
    apply K.inner_right_of_mem_orthogonal _ hu
    let J := (SchwartzMap.toLpCLM ℂ (Fiber r) 2 (volume : Measure V)).toLinearMap
    refine (show pool e ≤ K.comap J from Submodule.span_le.mpr ?_) hf
    intro g hg
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hg
    change J g ∈ K
    apply Submodule.le_topologicalClosure
    exact (le_iSup (hermiteSpace e) n) (Submodule.subset_span ⟨g,hn,rfl⟩)
  intro x
  change x ∈ K
  rw [ht]
  trivial

private lemma hermite_eig (n : ℕ) (u : Hilbert V r) (hu : u ∈ hermiteSpace e n) :
    ∃ f : SchwartzMap V (Fiber r),
      f.toLp 2 volume = u ∧ hamiltonian e f = (2*n : ℕ) • f := by
  let J := (SchwartzMap.toLpCLM ℂ (Fiber r) 2 (volume : Measure V)).toLinearMap
  let K := LinearMap.ker (energy e - (2*n : ℕ) • LinearMap.id)
  have sub : hermiteSpace e n ≤ K.map J := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    refine ⟨g,?_,rfl⟩
    exact sub_eq_zero.mpr (energy_modes e n g hg)
  obtain ⟨f,hf,rfl⟩ := sub hu
  exact ⟨f,rfl,(energy_eq e f).symm.trans (sub_eq_zero.mp hf)⟩

private lemma hermite_base : ∃ w : Hilbert V r, w ≠ 0 ∧ (⇑w =ᵐ[volume] ground r) ∧
    hermiteSpace e 0 = Submodule.span ℂ {w} := by
  let w := (vacuum e ∅).toLp 2 volume
  have hw : ⇑w =ᵐ[volume] ground r := by
    filter_upwards [(vacuum e ∅).coeFn_toLp 2 volume] with x hx
    rw [hx,vacuum_apply,ground,single_eq,Complex.coe_smul]
    congr 2
    ring
  refine ⟨w,?_,hw,?_⟩
  · intro hz
    rw [show w = 0 from hz] at hw
    obtain ⟨x,hx⟩ := ((Lp.coeFn_zero _ _ _).symm.trans hw).exists
    have h := congrArg (fun v : Fiber r => v ∅) (show (0 : Fiber r) = ground r x from hx)
    simp [ground,EuclideanSpace.single] at h
    exact Complex.exp_ne_zero _ h.symm
  · simp [hermiteSpace,modes,w]

theorem oscillatorSpectral : Specs.IndexGeometry.GEO12.Vertical.spectral := by
  intro r V _ _ e _ _ _
  apply spectral_of_modes e (hermiteSpace e) _ (hermite_eig e) (hermite_total e) (hermite_base e)
  intro n
  exact FiniteDimensional.span_of_finite ℂ ((finite_modes e n).image _)
end IndexGeometry.GEO12.Support
