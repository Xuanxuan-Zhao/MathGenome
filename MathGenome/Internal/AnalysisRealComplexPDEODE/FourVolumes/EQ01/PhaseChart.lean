import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.PhaseChart
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Symbols

noncomputable section
namespace FourVolumes.EQ01.PhaseChart
open Spatial.Spec Symbols.Spec
open P102.U4 (partialWord coordinateVector)
open Filter Topology Polynomial
variable {n m N M : ℕ} {x : Space n}
local notation "W" => partialWord
local notation "e" => coordinateVector _
local notation "D" => fderiv ℝ

private theorem wd {f : Space n → ℂ} (l : List (Fin n))
    (hf : ContDiffAt ℝ (↑(m + l.length)) f x) :
    ContDiffAt ℝ m (W f l) x := by
  induction l generalizing m with
  | nil => exact hf
  | cons i l ih =>
    have h := ih (m := m+1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf)
    exact (h.fderiv_right (m := m) (by simp)).clm_apply contDiffAt_const

private theorem wc {f g : Space n → ℂ} (l : List (Fin n)) (h : f =ᶠ[𝓝 x] g) :
    W f l x = W g l x := by
  induction l generalizing x with
  | nil => exact h.eq_of_nhds
  | cons i l ih =>
    have hh : W f l =ᶠ[𝓝 x] W g l := h.eventuallyEq_nhds.mono fun _ hy => ih hy
    simp only [partialWord, hh.fderiv_eq]

private theorem wa (l : List (Fin n)) (i : Fin n) (f : Space n → ℂ) :
    W f (l ++ [i]) = W (fun z => D f z (e i)) l := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.cons_append, partialWord, ih]

private theorem ws {ι : Type} [Fintype ι] (s : Finset ι) (l : List (Fin n))
    (f : ι → Space n → ℂ) (h : ∀ j, ContDiffAt ℝ l.length (f j) x) :
    W (fun z => ∑ j ∈ s, f j z) l x = ∑ j ∈ s, W (f j) l x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have he : W (fun z => ∑ j ∈ s, f j z) l =ᶠ[𝓝 x] fun z => ∑ j ∈ s, W (f j) l z := by
      classical
      filter_upwards [eventually_all.mpr (fun j => (h j).eventually (by simp))] with y hy
      exact ih fun j => (hy j).of_le (by simp)
    have hd (j) : DifferentiableAt ℝ (W (f j) l) x :=
      (wd (m := 1) l (by simpa [Nat.add_comm] using h j)).differentiableAt (by simp)
    simp only [partialWord, he.fderiv_eq,
      (HasFDerivAt.fun_sum (u := s) (fun j _ => (hd j).hasFDerivAt)).fderiv,
      sum_apply]

private theorem wl (l : List (Fin n)) (f g : Space n → ℂ) (b : ℂ)
    (hf : ContDiffAt ℝ l.length f x) (hg : ContDiffAt ℝ l.length g x) :
    W (fun z => f z + b * g z) l x = W f l x + b * W g l x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have he : W (fun z => f z + b * g z) l =ᶠ[𝓝 x] fun z => W f l z + b * W g l z := by
      filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hy hz
      exact ih (hy.of_le (by simp)) (hz.of_le (by simp))
    have df := (wd (m := 1) l (f := f) (x := x) (by simpa [Nat.add_comm] using hf)).differentiableAt (by simp)
    have dg := (wd (m := 1) l (f := g) (x := x) (by simpa [Nat.add_comm] using hg)).differentiableAt (by simp)
    simp only [partialWord, he.fderiv_eq, fderiv_fun_add df (dg.const_mul b),
      fderiv_const_mul dg, add_apply, smul_apply, smul_eq_mul]

private def wave (φ : Space n → ℝ) (t : ℂ) (z : Space n) :=
  Complex.exp (Complex.I * t * φ z)

private theorem smoothWave {φ : Space n → ℝ} (h : ContDiffAt ℝ m φ x) (t : ℂ) :
    ContDiffAt ℝ m (wave φ t) x :=
  (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x h)).cexp

private theorem dw {φ : Space n → ℝ} {a : Space n → ℂ}
    (h : DifferentiableAt ℝ φ x) (ha : DifferentiableAt ℝ a x) (t : ℂ) (i : Fin n) :
    D (fun z => a z * wave φ t z) x (e i) =
    D a x (e i) * wave φ t x + t * ((Complex.I * (D φ x (e i) : ℂ) * a x) * wave φ t x) := by
  have hh := ((Complex.ofRealCLM.hasFDerivAt.comp x h.hasFDerivAt).const_mul (Complex.I * t)).cexp
  erw [fderiv_fun_mul ha hh.differentiableAt, hh.fderiv]
  simp [wave, ContinuousLinearMap.comp_apply]
  ring

private theorem fp (l : List (Fin n)) (i : Fin n) (ξ : Space n) :
    frequencyPower (↑(l ++ [i]) : Multiset _) ξ =
    frequencyPower (↑l) ξ * (Complex.I * (ξ i : ℂ)) := by
  rw [← Multiset.coe_add, Multiset.coe_singleton]
  simp only [frequencyPower, Multiset.count_add, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i] <;> simp_all

private theorem phaseWord (l : List (Fin n)) (φ : Space n → ℝ) (a : Space n → ℂ)
    (h : ContDiffAt ℝ l.length φ x) (ha : ContDiffAt ℝ l.length a x) :
    ∃ p : ℂ[X], p.natDegree ≤ l.length ∧
      p.coeff l.length = frequencyPower (↑l) (gradient φ x) * a x ∧
      ∀ t, p.eval t = (wave φ t x)⁻¹ * W (fun z => a z * wave φ t z) l x := by
  induction l using List.reverseRec generalizing a with
  | nil =>
    refine ⟨C (a x), by simp, by simp [frequencyPower], fun t => ?_⟩
    simp [partialWord, mul_left_comm, wave]
  | append_singleton l i ih =>
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at h ha ⊢
    let b := fun z => D a z (e i)
    let c := fun z => Complex.I * (D φ z (e i) : ℂ) * a z
    have hb : ContDiffAt ℝ l.length b x :=
      (ha.fderiv_right (m := l.length) le_rfl).clm_apply contDiffAt_const
    have hc : ContDiffAt ℝ l.length c x :=
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x
        ((h.fderiv_right (m := l.length) le_rfl).clm_apply contDiffAt_const))).mul
          (ha.of_le (by simp))
    have h' : ContDiffAt ℝ l.length φ x := h.of_le (by simp)
    obtain ⟨p,hp,_,ep⟩ := ih b h' hb
    obtain ⟨q,hq,cq,eq⟩ := ih c h' hc
    refine ⟨p + q * X, natDegree_add_le_of_degree_le (by omega)
      (natDegree_mul_le.trans (by simp; omega)), ?_, fun t => ?_⟩
    · rw [coeff_add, coeff_mul_X, natDegree_le_iff_coeff_eq_zero.mp hp _ (by omega),
        zero_add, cq, fp]
      change _ * (Complex.I * (gradient φ x i : ℂ) * a x) = _
      ring
    · have he : (fun z => D (fun y => a y * wave φ t y) z (e i)) =ᶠ[𝓝 x]
          fun z => b z * wave φ t z + t * (c z * wave φ t z) := by
        filter_upwards [h.eventually (by simp), ha.eventually (by simp)] with z hz haz
        exact dw (hz.differentiableAt (by simp)) (haz.differentiableAt (by simp)) t i
      rw [eval_add, eval_mul, eval_X, ep, eq, wa, wc l he,
        wl l _ _ t (hb.mul (smoothWave h' t)) (hc.mul (smoothWave h' t))]
      ring

private theorem len (r : Index n m) : (r.2.val.sort (· ≤ ·)).length = r.1.val := by
  rw [Multiset.length_sort, r.2.property]

theorem phase : Spec.Phase := by
  intro n N M m A x φ a h ha i
  have H (r : Index n m) (j : Fin N) : ∃ p : ℂ[X], p.natDegree ≤ r.1.val ∧
      p.coeff r.1.val = frequencyPower r.2.val (gradient φ x) * a x j ∧
      ∀ t, p.eval t = (wave φ t x)⁻¹ *
        multiPartial (fun z => a z j * wave φ t z) r.2.val x := by
    have hl : ((r.2.val.sort (· ≤ ·)).length : WithTop ℕ∞) ≤ m := by
      rw [len r]; exact_mod_cast Nat.le_of_lt_succ r.1.isLt
    simpa only [len r, Multiset.sort_eq, multiPartial, P201.multiPartial, P201Specs.multiPartial, P102.U4.multiPartial] using
      phaseWord (r.2.val.sort (· ≤ ·)) φ (fun z => a z j) (h.of_le hl) ((ha j).of_le hl)
  choose p hp using H
  refine ⟨∑ r, ∑ j, C (A x r i j) * p r j, ?_, ?_, fun t => ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    simp only [finsetSum_coeff, coeff_C_mul]
    apply Finset.sum_eq_zero
    intro r _
    apply Finset.sum_eq_zero
    intro j _
    rw [natDegree_le_iff_coeff_eq_zero.mp (hp r j).1 k
      (lt_of_le_of_lt (Nat.le_of_lt_succ r.1.isLt) hk), mul_zero]
  · simp only [principalSymbol, degreeSymbol, Matrix.sum_mulVec, Finset.sum_apply,
      finsetSum_coeff, coeff_C_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs with hr
    · simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
      apply Finset.sum_congr rfl
      intro j _
      have hc := (hp r j).2.1
      rw [show (p r j).coeff m = (p r j).coeff r.1.val from congrArg _ hr.symm]
      have cc (v : ℂ) : complexify v = v := by apply Complex.ext <;> simp [complexify]
      rw [hc, cc]
      ring
    · rw [Matrix.zero_mulVec, Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro j _
      rw [natDegree_le_iff_coeff_eq_zero.mp (hp r j).1 m
          (lt_of_le_of_ne (Nat.le_of_lt_succ r.1.isLt) hr), mul_zero]
  · simp only [eval_finsetSum, eval_mul, eval_C, action, Finset.sum_apply, Matrix.mulVec,
      dotProduct, Finset.mul_sum, jet, Complex.exp_neg]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
    rw [(hp r j).2.2]
    unfold wave
    ring

private theorem permW {f : Space n → ℂ} {l r : List (Fin n)} (hp : l.Perm r)
    (hf : ContDiffAt ℝ l.length f x) : W f l x = W f r x := by
  induction hp generalizing x with
  | nil => rfl
  | cons i h ih =>
    have he : W f _ =ᶠ[𝓝 x] W f _ :=
      (hf.eventually (by simp)).mono fun y hy => ih (hy.of_le (by simp))
    simp only [partialWord, he.fderiv_eq]
  | swap i j l =>
    have hg : ContDiffAt ℝ 2 (W f l) x := by
      have hh := wd (x := x) (f := f) (m := 2) l (by
        simpa [Nat.add_comm 2, Nat.add_assoc] using hf)
      simpa using hh
    have hd := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    simp only [partialWord]
    rw [fderiv_clm_apply hd (differentiableAt_const (e i)),
      fderiv_clm_apply hd (differentiableAt_const (e j))]
    simpa only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply] using hg.isSymmSndFDerivAt (by simp) (e j) (e i)
  | trans h _ ih ih' => exact (ih hf).trans (ih' (h.length_eq ▸ hf))

private abbrev FieldFn (n N : ℕ) := Space n → Fin N → ℂ
private def nice (m : ℕ) (y : Space n) (u : FieldFn n N) :=
  ∀ j, ContDiffAt ℝ m (fun z => u z j) y

private def Rep (m : ℕ) (y : Space n) (F : FieldFn n N → ℂ) :=
  ∃ b : Index n m → Fin N → ℂ, ∀ u, nice m y u →
    F u = ∑ r, ∑ j, b r j * jet m u y r j

variable {y : Space n} {F G : FieldFn n N → ℂ}

private theorem Rep.congr (h : Rep m y F) (he : ∀ u, nice m y u → G u = F u) :
    Rep m y G := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b, fun u hu => (he u hu).trans (hb u hu)⟩

private theorem Rep.mul (a : ℂ) (h : Rep m y F) : Rep m y (fun u => a * F u) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨fun r j => a * b r j, fun u hu => by simp only [hb u hu, Finset.mul_sum, mul_assoc]⟩

private theorem Rep.add (h : Rep m y F) (k : Rep m y G) : Rep m y (fun u => F u + G u) := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc⟩ := k
  exact ⟨fun r j => b r j + c r j, fun u hu => by
    simp only [hb u hu, hc u hu, add_mul, Finset.sum_add_distrib]⟩

private theorem repSum {ι : Type} [Fintype ι] {f : ι → FieldFn n N → ℂ}
    (h : ∀ i, Rep m y (f i)) : Rep m y (fun u => ∑ i, f i u) := by
  unfold Rep at *
  choose b hb using h
  refine ⟨fun r j => ∑ i, b i r j, fun u hu => ?_⟩
  simp only [fun i => hb i u hu, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem repWord (r : List (Fin n)) (hr : r.length ≤ m) (j : Fin N) :
    Rep m y (fun u : FieldFn n N => W (fun z => u z j) r y) := by
  classical
  let a : Index n m := ⟨⟨r.length, Nat.lt_succ_of_le hr⟩, ⟨↑r, rfl⟩⟩
  refine ⟨fun b k => if b = a then (if k = j then 1 else 0) else 0, fun u hu => ?_⟩
  simp [ite_mul, Finset.sum_ite_irrel]
  exact permW (l := r) (r := (↑r : Multiset _).sort (· ≤ ·))
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _).symm) ((hu j).of_le (by exact_mod_cast hr))

private theorem decomp (L : Space n →L[ℝ] ℂ) (v : Space n) :
    L v = ∑ k, (v k : ℂ) * L (e k) := by
  have hv : ∑ k, v k • coordinateVector n k = v := by
    simpa only [EuclideanSpace.basisFun_repr, coordinateVector] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  conv => lhs; rw [← hv, map_sum]
  simp [Complex.real_smul]

variable {κ : Space n → Space n}

private theorem productChain (a g : Space n → ℂ) (i : Fin n)
    (ha : DifferentiableAt ℝ a x) (hg : DifferentiableAt ℝ g (κ x))
    (hk : DifferentiableAt ℝ κ x) :
    D (fun z => a z * g (κ z)) x (e i) =
    D a x (e i) * g (κ x) +
      ∑ k, (a x * (D κ x (e i) k : ℂ)) * D g (κ x) (e k) := by
  erw [fderiv_fun_mul ha (hg.comp x hk), fderiv_comp x hg hk]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    Function.comp_apply, decomp (D g (κ x)) (D κ x (e i)), Finset.mul_sum, mul_assoc]
  rw [add_comm, mul_comm (g (κ x))]

private theorem chainWord (hk : ContDiffAt ℝ m κ x) (j : Fin N)
    (l r : List (Fin n)) (hl : l.length + r.length ≤ m)
    (a : Space n → ℂ) (ha : ContDiffAt ℝ l.length a x) :
    Rep m (κ x) (fun u : FieldFn n N =>
      W (fun z => a z * W (fun y => u y j) r (κ z)) l x) := by
  induction l using List.reverseRec generalizing a r with
  | nil => exact (repWord r (by simpa using hl) j).mul (a x)
  | append_singleton l i ih =>
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at ha hl
    let b := fun z => D a z (e i)
    let c := fun (k : Fin n) z => a z * (D κ z (e i) k : ℂ)
    have hkl : ContDiffAt ℝ (l.length : WithTop ℕ∞) κ x :=
      hk.of_le (by exact_mod_cast (show l.length ≤ m by omega))
    have hk1 : (l.length : WithTop ℕ∞) + 1 ≤ m := by exact_mod_cast (show l.length+1 ≤ m by omega)
    have hb : ContDiffAt ℝ l.length b x :=
      (ha.fderiv_right (m := l.length) le_rfl).clm_apply contDiffAt_const
    have hc (k) : ContDiffAt ℝ l.length (c k) x :=
      (ha.of_le (by simp)).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x
        ((EuclideanSpace.proj k : Space n →L[ℝ] ℝ).contDiff.contDiffAt.comp x
          ((hk.fderiv_right hk1).clm_apply contDiffAt_const)))
    apply ((ih r (by omega) b hb).add (repSum (fun k =>
      ih (k :: r) (by simp; omega) (c k) (hc k)))).congr
    intro u hu
    let g := W (fun y => u y j) r
    have hg : ContDiffAt ℝ (↑(l.length + 1)) g (κ x) :=
      wd r ((hu j).of_le (by exact_mod_cast hl))
    have hg' : ContDiffAt ℝ l.length g (κ x) := hg.of_le (by simp)
    have hh (k : Fin n) : ContDiffAt ℝ l.length (fun z => c k z * D g (κ z) (e k)) x :=
      (hc k).mul (((hg.fderiv_right (m := l.length) (by simp)).clm_apply
        contDiffAt_const).comp x hkl)
    have he : (fun z => D (fun y => a y * g (κ y)) z (e i)) =ᶠ[𝓝 x]
        fun z => b z * g (κ z) + ∑ k, c k z * D g (κ z) (e k) := by
      filter_upwards [ha.eventually (by simp), hk.eventually (by simp),
        hk.continuousAt.eventually (hg.eventually (by simp))] with z haz hkz hgz
      exact productChain a g i (haz.differentiableAt (by simp))
        (hgz.differentiableAt (by simp)) (hkz.differentiableAt (by exact_mod_cast (show m ≠ 0 by omega)))
    rw [wa]
    refine (wc l he).trans ?_
    have hw := wl l (fun z => b z * g (κ z)) (fun z => ∑ k, c k z * D g (κ z) (e k)) 1
      (hb.mul (hg'.comp x hkl)) (ContDiffAt.sum (fun k _ => hh k))
    simp only [one_mul] at hw
    rw [hw, ws Finset.univ l (fun k z => c k z * D g (κ z) (e k)) hh]
    rfl

private theorem actionRep (A : Coefficients ℂ n N M m)
    (S : Space n → Matrix (Fin N) (Fin N) ℂ) (T : Matrix (Fin M) (Fin M) ℂ)
    (hk : ContDiffAt ℝ m κ x) (hs : ∀ i j, ContDiffAt ℝ m (fun z => S z i j) x)
    (i : Fin M) :
    Rep m (κ x) (fun u : FieldFn n N =>
      T.mulVec (action A (fun z => (S z).mulVec (u (κ z))) x) i) := by
  have H (a : Index n m) (k : Fin N) :
      Rep m (κ x) (fun u : FieldFn n N =>
        multiPartial (fun z => (S z).mulVec (u (κ z)) k) a.2.val x) := by
    let l := a.2.val.sort (· ≤ ·)
    have hl : l.length ≤ m := (len a).le.trans (Nat.le_of_lt_succ a.1.isLt)
    apply (repSum (fun j => chainWord hk j l [] hl (fun z => S z k j)
      ((hs k j).of_le (by exact_mod_cast hl)))).congr
    intro u hu
    exact ws Finset.univ l (fun j z => S z k j * u (κ z) j)
      fun j => ((hs k j).mul ((hu j).comp x hk)).of_le (by exact_mod_cast hl)
  simp only [action, Matrix.mulVec, dotProduct, Finset.sum_apply]
  exact repSum fun q => Rep.mul (T i q) (repSum fun a =>
    repSum fun k => Rep.mul (A x a q k) (H a k))

private def lin (η : Space n) : Space n →L[ℝ] ℝ :=
  ∑ k, η k • (EuclideanSpace.proj k : Space n →L[ℝ] ℝ)

private theorem lin_apply (η v : Space n) : lin η v = ∑ k, η k * v k := by
  simp only [lin, sum_apply, smul_apply, smul_eq_mul]
  rfl

private theorem gradLin (η y : Space n) : gradient (lin η) y = η := by
  apply PiLp.ext
  intro j
  change D (lin η) y (e j) = η j
  rw [(lin η).hasFDerivAt.fderiv, lin_apply]
  simp [coordinateVector]

private theorem gradComp (η : Space n) (hk : DifferentiableAt ℝ κ x) :
    gradient (lin η ∘ κ) x = Spec.pull κ x η := by
  apply PiLp.ext
  intro j
  change D (lin η ∘ κ) x (e j) = _
  rw [fderiv_comp x (lin η).differentiableAt hk, (lin η).hasFDerivAt.fderiv,
    ContinuousLinearMap.comp_apply, lin_apply]
  rfl


private theorem symbolComp (A : Coefficients ℂ n N M m) (η : Space n)
    (hk : ContDiffAt ℝ m κ x) :
    principalSymbol A x (gradient (lin η ∘ κ) x) = principalSymbol A x (Spec.pull κ x η) := by
  by_cases hm : m = 0
  · unfold principalSymbol degreeSymbol
    apply Finset.sum_congr rfl
    intro r hr
    have hz := Multiset.card_eq_zero.mp (r.2.property.trans
      ((Finset.mem_filter.mp hr).2.trans hm))
    change r.2.val = (0 : Multiset (Fin n)) at hz
    rw [hz]
    simp [frequencyPower]
  rw [gradComp η (hk.differentiableAt (by exact_mod_cast hm))]

private theorem phaseOutput (A : Coefficients ℂ n N M m) (T : Matrix (Fin M) (Fin M) ℂ)
    (φ : Space n → ℝ) (a : FieldFn n N)
    (h : ContDiffAt ℝ m φ x) (ha : nice m x a) (i : Fin M) :
    ∃ p : ℂ[X],
      p.coeff m = (T * principalSymbol A x (gradient φ x)).mulVec (a x) i ∧
      ∀ t, p.eval t = (wave φ t x)⁻¹ *
        T.mulVec (action A (fun z j => a z j * wave φ t z) x) i := by
  choose p hp using phase A x φ a h ha
  refine ⟨∑ j, C (T i j) * p j, ?_, fun t => ?_⟩
  · rw [← Matrix.mulVec_mulVec]
    simp only [finsetSum_coeff, coeff_C_mul, fun j => (hp j).2.1, Matrix.mulVec, dotProduct]
  · simp only [eval_finsetSum, eval_mul, eval_C, fun j => (hp j).2.2, Complex.exp_neg,
      Matrix.mulVec, dotProduct, Finset.mul_sum, wave]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

private theorem chartSymbol (A B : Coefficients ℂ n N M m)
    (S : Space n → Matrix (Fin N) (Fin N) ℂ) (T : Matrix (Fin M) (Fin M) ℂ)
    (hk : ContDiffAt ℝ m κ x) (hs : ∀ i j, ContDiffAt ℝ m (fun z => S z i j) x)
    (he : ∀ u, nice m (κ x) u → action B u (κ x) =
      T.mulVec (action A (fun z => (S z).mulVec (u (κ z))) x)) (η : Space n) :
    principalSymbol B (κ x) η = T * principalSymbol A x (Spec.pull κ x η) * S x := by
  suffices H : ∀ v : Fin N → ℂ, ∀ i,
      (principalSymbol B (κ x) η).mulVec v i =
        (T * principalSymbol A x (Spec.pull κ x η)).mulVec ((S x).mulVec v) i by
    apply Matrix.ext_of_mulVec_single
    intro k
    rw [← Matrix.mulVec_mulVec]
    exact funext (H _)
  intro v i
  let a := fun z => (S z).mulVec v
  have ha : nice m x a := fun k =>
    ContDiffAt.sum (s := Finset.univ) fun j _ => (hs k j).mul (contDiffAt_const (c := v j))
  have hl : ContDiffAt ℝ m (lin η) (κ x) := (lin η).contDiff.contDiffAt
  obtain ⟨p,_,cp,ep⟩ := phase B (κ x) (lin η) (fun _ => v) hl (fun _ => contDiffAt_const) i
  obtain ⟨q,cq,eq⟩ := phaseOutput A T (lin η ∘ κ) a (hl.comp x hk) ha i
  have hpq : p = q := by
    apply Polynomial.funext
    intro t
    let u := fun z j => v j * wave (lin η) t z
    have hu : nice m (κ x) u := fun j => contDiffAt_const.mul (smoothWave hl t)
    have hu' : (fun z => (S z).mulVec (u (κ z))) =
        fun z j => a z j * wave (lin η ∘ κ) t z := by
      funext z j
      simp only [a, u, wave, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc, Function.comp_apply]
    rw [ep, eq, Complex.exp_neg]
    change (wave (lin η) t (κ x))⁻¹ * action B u (κ x) i = _
    rw [he u hu, hu']
    rfl
  rw [gradLin, hpq] at cp
  rw [symbolComp A η hk] at cq
  exact cp.symm.trans cq

theorem chart : Spec.Chart := by
  classical
  intro n N M m A κ S T
  have ex (x : Space n) : ∃ b : Index n m → Matrix (Fin M) (Fin N) ℂ,
      ContDiffAt ℝ m κ x → (∀ i j, ContDiffAt ℝ m (fun z => S z i j) x) →
      ∀ u, nice m (κ x) u → action (fun _ => b) u (κ x) =
        (T x).mulVec (action A (fun z => (S z).mulVec (u (κ z))) x) := by
    by_cases hk : ContDiffAt ℝ m κ x
    · by_cases hs : ∀ i j, ContDiffAt ℝ m (fun z => S z i j) x
      · have hr := actionRep A S (T x) hk hs
        unfold Rep at hr
        choose b hb using hr
        refine ⟨fun r => Matrix.of (fun i j => b i r j), fun _ _ u hu => ?_⟩
        funext i
        simp only [action, Finset.sum_apply]
        exact (hb i u hu).symm
      exact ⟨0, fun _ h => (hs h).elim⟩
    exact ⟨0, fun h => (hk h).elim⟩
  choose B hB using ex
  exact ⟨B, fun x hk hs => ⟨hB x hk hs,
    chartSymbol A (fun _ => B x) S (T x) hk hs (hB x hk hs)⟩⟩

/-- A single operator in new coordinates. A local inverse suffices since
only the identity at each point of the chart is used. -/
theorem chartInverse (A : Coefficients ℂ n N M m) (κ ι : Space n → Space n)
    (S : Space n → Matrix (Fin N) (Fin N) ℂ) (T : Space n → Matrix (Fin M) (Fin M) ℂ) :
    ∃ B : Coefficients ℂ n N M m, ∀ x, ι (κ x) = x → ContDiffAt ℝ m κ x →
      (∀ i j, ContDiffAt ℝ m (fun z => S z i j) x) →
      (∀ u : Space n → Fin N → ℂ, (∀ j, ContDiffAt ℝ m (fun z => u z j) (κ x)) →
        action B u (κ x) =
          (T x).mulVec (action A (fun z => (S z).mulVec (u (κ z))) x)) ∧
      ∀ η, principalSymbol B (κ x) η =
        T x * principalSymbol A x (Spec.pull κ x η) * S x := by
  obtain ⟨C', h⟩ := chart A κ S T
  refine ⟨C' ∘ ι, fun x hx hk hs => ?_⟩
  simpa only [action, principalSymbol, degreeSymbol, Function.comp_apply, hx] using h x hk hs

end FourVolumes.EQ01.PhaseChart
