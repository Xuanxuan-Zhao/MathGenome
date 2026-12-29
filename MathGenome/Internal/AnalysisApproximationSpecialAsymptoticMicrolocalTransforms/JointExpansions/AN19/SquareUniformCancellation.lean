import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SquareUniformCancellation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactComposition

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SquareHamiltonExpansion
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.SquareUniformCancellation
open Bookkeeping CompactComposition CommutatorSquare Commutator RealPrincipal.Geometry
open private addBd negBd congrBd zeroBd monoBd smMix word len from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02

variable {n : ℕ} {K U : Set (E n)} {m l g : ℝ} {P R : ℝ → Sym n}

private lemma rp (ξ : E n) : 0 < rho ξ := by unfold rho; positivity

-- Smoothness on U and common finite seminorm bounds on K ∩ U.
private structure Est (K U : Set (E n)) (m : ℝ) (P : ℝ → Sym n) : Prop where
  op : IsOpen U
  sm : ∀ ε ∈ Icc (0:ℝ) 1, ContDiffOn ℝ ∞ (P ε) (U ×ˢ univ)
  bd : ∀ N, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ z : Phase n,
    z.1 ∈ K → z.1 ∈ U → Bound N C m (P ε) z

private lemma globalEst (h : Bounds m g P) : Est univ univ m P := by
  refine ⟨isOpen_univ,fun ε he => (h.1 ε he).2.1,fun N => ?_⟩
  choose A ha hb using h.2.1
  let t := indices n (N+1) ×ˢ indices n (N+1)
  let f := fun p : MI n × MI n => A p.1 p.2
  refine ⟨∑ p ∈ t, f p, Finset.sum_nonneg (fun _ _ => ha _ _),?_⟩
  intro ε he z _ _ α β hd
  refine (hb α β ε he z).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (rp _).le _))
  exact Finset.single_le_sum (f := f) (fun _ _ => ha _ _)
    (show (α,β) ∈ t from Finset.mem_product.mpr
      ⟨index_mem.mpr (by dsimp; omega),index_mem.mpr (by dsimp; omega)⟩)

private lemma fixed {p : Sym n} (h : UniformSymbol univ m p) :
    Est univ univ m (fun _ => p) := by
  refine ⟨h.1,fun _ _ => h.2.1,fun N => ?_⟩
  obtain ⟨C,hC,b⟩ := C01_02.finite_bounds h.2.2 N
  exact ⟨C,hC,fun _ _ z hz _ => b _ hz z.2⟩

private lemma localEst {p : Sym n} (hk : IsCompact K) (hu : K ⊆ U) (h : IsSymbol U m p) :
    Est K U m (fun _ => p) := by
  refine ⟨h.1,fun _ _ => h.2.1,fun N => ?_⟩
  obtain ⟨C,hC,b⟩ := C01_02.finite_bounds (h.2.2 K hu hk) N
  exact ⟨C,hC,fun _ _ z hz _ => b _ hz z.2⟩

private lemma Est.restrict (h : Est univ univ m P) (ho : IsOpen U) : Est K U m P := by
  refine ⟨ho,fun ε he => (h.sm ε he).mono (prod_mono (subset_univ _) Subset.rfl),fun N => ?_⟩
  obtain ⟨C,hC,b⟩ := h.bd N
  exact ⟨C,hC,fun ε he z _ _ => b ε he z trivial trivial⟩

private lemma Est.add (h : Est K U m P) (k : Est K U m R) :
    Est K U m (fun ε => P ε + R ε) := by
  refine ⟨h.op,fun ε he => (h.sm ε he).add (k.sm ε he),fun N => ?_⟩
  obtain ⟨A,ha,a⟩ := h.bd N
  obtain ⟨B,hb,b⟩ := k.bd N
  exact ⟨A+B,add_nonneg ha hb,fun ε he z hz hu => addBd (h.op.prod isOpen_univ)
    ⟨hu,trivial⟩ (h.sm ε he) (k.sm ε he) (a ε he z hz hu) (b ε he z hz hu)⟩

private lemma Est.sub (h : Est K U m P) (k : Est K U m R) :
    Est K U m (fun ε => P ε - R ε) := by
  simp only [sub_eq_add_neg]
  apply h.add
  refine ⟨k.op,fun ε he => (k.sm ε he).neg,fun N => ?_⟩
  obtain ⟨B,hb,b⟩ := k.bd N
  exact ⟨B,hb,fun ε he z hz hu => negBd (b ε he z hz hu)⟩

private lemma Est.mul (h : Est K U m P) (k : Est K U l R) :
    Est K U (m+l) (fun ε => P ε * R ε) := by
  refine ⟨h.op,fun ε he => (h.sm ε he).mul (k.sm ε he),fun N => ?_⟩
  obtain ⟨A,ha,a⟩ := h.bd N
  obtain ⟨B,hb,b⟩ := k.bd N
  obtain ⟨C,hc,c⟩ := C01_02.product_bounds N A B ha hb
  exact ⟨C,hc,fun ε he z hz hu => c h.op hu (h.sm ε he) (k.sm ε he)
    (a ε he z hz hu) (b ε he z hz hu)⟩

private lemma Est.diff (h : Est K U m P) (α β : MI n) :
    Est K U (m-degree β) (fun ε => mixed α β (P ε)) := by
  refine ⟨h.op,fun ε he => smMix (h.op.prod isOpen_univ) (h.sm ε he) _ _,fun N => ?_⟩
  obtain ⟨A,ha,a⟩ := h.bd (N + degree α + degree β)
  exact ⟨A,ha,fun ε he z hz hu => C01_02.derivative_bounds h.op hu
    (h.sm ε he) α β N (a ε he z hz hu)⟩

private lemma Est.up (h : Est K U m P) (e : m ≤ l) : Est K U l P := by
  refine ⟨h.op,h.sm,fun N => ?_⟩
  obtain ⟨A,ha,a⟩ := h.bd N
  refine ⟨A,ha,fun ε he z hz hu α β hd => (a ε he z hz hu α β hd).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ ha
  apply Real.rpow_le_rpow_of_exponent_le _ (by linarith)
  unfold rho
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖z.2‖])

private lemma Est.scale (h : Est K U m P) (c : ℂ) :
    Est K U m (fun ε z => c * P ε z) := by
  have hc : Est K U 0 (fun _ _ => c) := by
    refine ⟨h.op,fun _ _ => contDiffOn_const,fun N =>
      ⟨‖c‖,norm_nonneg _,fun _ _ z _ _ α β _ => ?_⟩⟩
    change ‖partials (word α β) (fun _ => c) z‖ ≤ _
    cases hw : word α β with
    | nil =>
      have hd := len α β
      rw [hw,List.length_nil] at hd
      simp [partials,show degree β = 0 by omega]
    | cons v ds =>
      have e : ∃ b : ℂ, partials ds (fun _ : Phase n => c) = fun _ => b := by
        clear hw
        induction ds with
        | nil => exact ⟨c,rfl⟩
        | cons w ws ih =>
          obtain ⟨b,hb⟩ := ih
          refine ⟨0,?_⟩
          funext x
          change fderiv ℝ (partials ws (fun _ => c)) x w = 0
          rw [hb]; simp
      obtain ⟨b,hb⟩ := e
      change ‖fderiv ℝ (partials ds (fun _ => c)) z v‖ ≤ _
      rw [hb]
      simp only [fderiv_const_apply,zero_apply,norm_zero]
      exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (rp _).le _)
  have b := hc.mul h
  rw [zero_add] at b
  exact b

private lemma Est.sum {F : Fin n → ℝ → Sym n} (ho : IsOpen U)
    (h : ∀ i, Est K U m (F i)) (s : Finset (Fin n)) :
    Est K U m (fun ε => ∑ i ∈ s, F i ε) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨ho,fun _ _ => contDiffOn_const,fun _ => ⟨0,le_rfl,fun _ _ _ _ _ => zeroBd⟩⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private def T (p r : Sym n) : Sym n := fun z =>
  ∑ i, fderiv ℝ p z (Y i) * fderiv ℝ r z (X i)

private lemma baseAxis (i : Fin n) (p : Sym n) (z : Phase n) :
    mixed (unitMI i) 0 p z = fderiv ℝ p z (X i) := by
  have h : X i ∈ word (unitMI i) 0 := by
    apply List.mem_append_left
    apply List.mem_map_of_mem (f := fun v => (v,(0 : E n)))
    exact List.mem_flatMap.mpr ⟨i,by simp,by simp [unitMI]⟩
  obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp ((len (unitMI i) 0).trans
    (by simp [degree,unitMI,Pi.single_apply]))
  rw [hv,List.mem_singleton] at h
  change partials (word (unitMI i) 0) p z = _
  rw [hv,h]
  rfl

private lemma Est.cross (h : Est K U m P) (k : Est K U l R) {d : ℝ}
    (e : m-1+l = d) : Est K U d (fun ε => T (P ε) (R ε)) := by
  let F := fun i : Fin n => fun ε : ℝ => mixed 0 (unitMI i) (P ε) * mixed (unitMI i) 0 (R ε)
  have b (i : Fin n) : Est K U d (F i) := by
    simpa only [unitDeg,Nat.cast_one,show degree (0 : MI n) = 0 by simp [degree],
      Nat.cast_zero,sub_zero,e] using (h.diff 0 (unitMI i)).mul (k.diff (unitMI i) 0)
  have eq : (fun ε => T (P ε) (R ε)) = fun ε => ∑ i, F i ε := by
    funext ε z
    simp only [Finset.sum_apply,F,Pi.mul_apply,freqAxis,baseAxis,T]
    rfl
  rw [eq]
  exact Est.sum h.op b _

private lemma Est.da (h : Est K U m P) {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 1)
    {z : Phase n} (hz : z.1 ∈ U) : DifferentiableAt ℝ (P ε) z :=
  ((h.sm ε he).contDiffAt ((h.op.prod isOpen_univ).mem_nhds ⟨hz,trivial⟩)).differentiableAt (by simp)

private lemma Est.semi (h : Est univ univ m P) (α β : MI n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ z : Phase n,
      ‖mixed α β (P ε) z‖ ≤ C * rho z.2 ^ (m - degree β) := by
  obtain ⟨A,ha,a⟩ := h.bd (degree α + degree β)
  exact ⟨A,ha,fun ε he z => a ε he z trivial trivial α β le_rfl⟩

private lemma Est.uniform (h : Est univ univ m P) {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 1) :
    UniformSymbol univ m (P ε) := by
  refine ⟨h.op,h.sm ε he,fun α β => ?_⟩
  obtain ⟨A,ha,a⟩ := h.semi α β
  exact ⟨A,ha,fun x _ ξ => a ε he (x,ξ)⟩

-- Transfer high-frequency estimates by equality of germs. On the remaining ball
-- the crude estimate costs at most 1 + L² after lowering the order by two.
private lemma improve (hk : IsCompact K) (hu : K ⊆ U)
    (h : Est univ univ (m+1) P) (k : Est K U (m-1) R)
    (hb : ∀ ε ∈ Icc (0:ℝ) 1, Base K (P ε)) (L : ℝ)
    (eq : ∀ ε ∈ Icc (0:ℝ) 1, ∀ z : Phase n, z.1 ∈ U → L < ‖z.2‖ → R ε z = P ε z) :
    Est univ univ (m-1) P := by
  refine ⟨h.op,h.sm,fun N => ?_⟩
  obtain ⟨A,ha,a⟩ := h.bd N
  obtain ⟨B,hb',b⟩ := k.bd N
  let C := A * (1 + L^2)
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨max C B,le_max_of_le_left hc,fun ε he z hz _ => ?_⟩
  by_cases hx : z.1 ∈ K
  · by_cases hl : L < ‖z.2‖
    · apply monoBd (congrBd (b ε he z hx (hu hx)) ?_) le_rfl (le_max_right C B)
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (k.op.mem_nhds (hu hx)),
        continuous_snd.norm.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hl)] with w hw hw'
      exact eq ε he w hw hw'
    · apply monoBd (A := C) _ le_rfl (le_max_left _ _)
      intro α β hd
      refine (a ε he z trivial trivial α β hd).trans ?_
      rw [show m+1-degree β = 2+(m-1-degree β) by ring,Real.rpow_add (rp _),
        Real.rpow_two,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (rp _).le _)
      apply mul_le_mul_of_nonneg_left _ ha
      unfold rho
      rw [Real.sq_sqrt (by positivity)]
      exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt hl) 2) _
  · intro α β _
    rw [(hb ε he).mixed_zero hk.isClosed hx z.2 α β,norm_zero]
    exact mul_nonneg (le_max_of_le_left hc) (Real.rpow_nonneg (rp _).le _)

private def D (s r : Sym n) : Sym n := fun z => -Complex.I * (s z - r z)

private def raw (s r p f : Sym n) : Sym n :=
  D s r * p - T s p + T p r - f

-- Subtract the leading expression -H_Q a + C a from raw. Each summand
-- contains a lower-order symbol or a derivative of one.
private def err (s r Q C p a : Sym n) : Sym n :=
  (D s r - C) * p + C * (p-a) - T (s-Q) p + T p (r-Q) - T Q (p-a) + T (p-a) Q

private lemma raw_eq (ex : SquareHamiltonExpansion.Expected.expansion_two)
    (s r p f : Sym n) (z : Phase n) :
    raw s r p f z = -Complex.I * (expansion s p 2 z - expansion p r 2 z) - f z := by
  rw [ex,ex]
  simp only [raw,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,D,T]
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma raw_base (ex : SquareHamiltonExpansion.Expected.expansion_two)
    (hk : IsCompact K) {p f : Sym n} (hp : Base K p) (hf : Base K f) (s r : Sym n) :
    Base K (raw s r p f) := by
  intro x hx ξ
  rw [raw_eq ex]
  simp [expansion,hp.mixed_zero hk.isClosed hx,hf x hx]

private lemma raw_est {s r : Sym n} (hs : UniformSymbol univ 1 s)
    (hr : UniformSymbol univ 1 r) (hp : Est univ univ m P) (hf : Est univ univ m R) :
    Est univ univ (m+1) (fun ε => raw s r (P ε) (R ε)) := by
  have d := (((fixed hs).sub (fixed hr)).scale (-Complex.I)).mul hp
  rw [add_comm (1:ℝ)] at d
  exact ((d.sub (((fixed hs).cross hp (d := m) (by ring)).up (by linarith))).add
    ((hp.cross (fixed hr) (d := m) (by ring)).up (by linarith))).sub (hf.up (by linarith))

private lemma err_est {s r Q C : Sym n}
    (hq : Est K U 1 (fun _ => Q)) (hr : Est K U 0 (fun _ => r-Q))
    (hc : Est K U 0 (fun _ => C)) (hd : Est K U (-1) (fun _ => D s r - C))
    (hp : Est K U m P) (ha : Est K U (m-1) (fun ε => P ε - R ε)) :
    Est K U (m-1) (fun ε => err s r Q C (P ε) (R ε)) := by
  have hs : Est K U 0 (fun _ => s-Q) := by
    have e : s-Q = (fun z => Complex.I * (D s r - C + C) z) + (r-Q) := by
      funext z
      simp only [Pi.add_apply,Pi.sub_apply,D]
      ring_nf
      simp [Complex.I_sq]
    rw [e]
    exact ((((hd.up (by norm_num : (-1:ℝ) ≤ 0)).add hc).scale Complex.I).add hr)
  have b := hd.mul hp
  rw [show -1+m = m-1 by ring] at b
  have a := hc.mul ha
  rw [zero_add] at a
  exact ((((b.add a).sub (hs.cross hp (by ring))).add (hp.cross hr (by ring))).sub
    (hq.cross ha (by ring))).add (ha.cross hq (by ring))

private lemma left_sub {p q : Sym n} {z : Phase n} (hp : DifferentiableAt ℝ p z)
    (hq : DifferentiableAt ℝ q z) (r : Sym n) :
    T (p-q) r z = T p r z - T q r z := by
  simp only [T,fderiv_sub hp hq,sub_apply,sub_mul,Finset.sum_sub_distrib]

private lemma right_sub {p q : Sym n} {z : Phase n} (hp : DifferentiableAt ℝ p z)
    (hq : DifferentiableAt ℝ q z) (r : Sym n) :
    T r (p-q) z = T r p z - T r q z := by
  simp only [T,fderiv_sub hp hq,sub_apply,mul_sub,Finset.sum_sub_distrib]

private lemma cancel {s r Q C p a f : Sym n} {z : Phase n}
    (hs : DifferentiableAt ℝ s z) (hr : DifferentiableAt ℝ r z)
    (hq : DifferentiableAt ℝ Q z) (hp : DifferentiableAt ℝ p z) (ha : DifferentiableAt ℝ a z)
    (hf : f z = -hamilton Q a z + C z * a z) :
    err s r Q C p a z = raw s r p f z := by
  have e : hamilton Q a z = T Q a z - T a Q z := by
    unfold hamilton T
    rw [Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  simp only [err,raw,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,left_sub hs hq,
    right_sub hr hq,right_sub hp ha,left_sub hp ha,hf,e]
  ring

-- Run once for the entire family and again for each constant family at fixed ε.
private lemma estimate (ex : SquareHamiltonExpansion.Expected.expansion_two)
    {s r Q C : Sym n} {A F : ℝ → Sym n}
    (hk : IsCompact K) (hu : K ⊆ U) (hr : UniformSymbol univ 1 r)
    (hs : UniformSymbol univ 1 s) (hq : IsSymbol U 1 Q) (hrq : IsSymbol U 0 (r-Q))
    (hc : IsSymbol U 0 C) (hd : IsSymbol U (-1) (D s r - C))
    (hp : Est univ univ m P) (ha : Est univ univ m A) (hf : Est univ univ m F)
    (hpa : Est univ univ (m-1) (fun ε => P ε - A ε))
    (hb : ∀ ε ∈ Icc (0:ℝ) 1, Base K (P ε) ∧ Base K (A ε) ∧ Base K (F ε))
    (L : ℝ) (heq : ∀ ε ∈ Icc (0:ℝ) 1, ∀ z : Phase n, z.1 ∈ U → L < ‖z.2‖ →
      F ε z = -hamilton Q (A ε) z + C z * A ε z) :
    Est univ univ (m-1) (fun ε => raw s r (P ε) (F ε)) := by
  have q := localEst hk hu hq
  have b := err_est q (localEst hk hu hrq) (localEst hk hu hc) (localEst hk hu hd)
    (hp.restrict q.op) (R := A) (hpa.restrict q.op)
  refine improve hk hu (raw_est hs hr hp hf) b
    (fun ε h => raw_base ex hk (hb ε h).1 (hb ε h).2.2 s r) L ?_
  intro ε he z hz hl
  exact cancel ((fixed hs).da he trivial) ((fixed hr).da he trivial) (q.da he hz)
    (hp.da he trivial) (ha.da he trivial) (heq ε he z hz hl)

private lemma high_eq (ham : SquareHamiltonExpansion.Expected.hamilton_real)
    {q c a f : Phase n → ℝ} {χ : E n → ℂ} {z : Phase n}
    (hq : DifferentiableAt ℝ q z) (ha : DifferentiableAt ℝ (fun w => (a w : ℂ)) z)
    (hχ : ∀ᶠ w : Phase n in 𝓝 z, χ w.2 = 1)
    (hf : f z = -hamiltonAction q a z + c z * a z) :
    (f z : ℂ) = -hamilton (fun w => χ w.2 * q w) (fun w => (a w : ℂ)) z +
      (c z : ℂ) * a z := by
  have had : DifferentiableAt ℝ a z := by
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
      Complex.reCLM.differentiableAt.comp z ha
  have e : (fun w : Phase n => χ w.2 * (q w : ℂ)) =ᶠ[𝓝 z] fun w => (q w : ℂ) := by
    filter_upwards [hχ] with w hw
    simp [hw]
  rw [hf,Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_mul,← ham hq had]
  unfold hamilton
  rw [e.fderiv_eq]

theorem finite_remainder_conditional :
    SquareHamiltonExpansion.Expected.expansion_two →
    SquareHamiltonExpansion.Expected.hamilton_real → Expected.finite_remainder := by
  intro ex ham n m g K O r s q c χ a f P hk hu hr hs hχ hq hrq hc hd dq hp ha hf hpa hb heq
  let Q : Sym n := fun z => χ z.2 * q z
  let C : Sym n := fun z => c z
  let A : ℝ → Sym n := fun ε z => a ε z
  let F : ℝ → Sym n := fun ε z => f ε z
  change IsSymbol (O : Set _) 1 Q at hq
  change IsSymbol (O : Set _) 0 (r-Q) at hrq
  change IsSymbol (O : Set _) 0 C at hc
  change IsSymbol (O : Set _) (-1) (D s r - C) at hd
  change Bounds m g A at ha
  change Bounds m g F at hf
  change Bounds (m-1) g (fun ε => P ε - A ε) at hpa
  obtain ⟨L,hl⟩ := hχ.2.2
  have eq (ε : ℝ) (he : ε ∈ Icc (0:ℝ) 1) (z : Phase n) (hz : z.1 ∈ O)
      (hz' : max L 2 < ‖z.2‖) :
      F ε z = -hamilton Q (A ε) z + C z * A ε z := by
    obtain ⟨hL,h2⟩ := max_lt_iff.mp hz'
    have hn : z.2 ≠ 0 := norm_pos_iff.mp (by linarith)
    refine high_eq ham (dq z hz hn) ((globalEst ha).da he trivial) ?_ (heq ε he z hz h2.le)
    filter_upwards [continuous_snd.norm.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds hL)] with w hw
    exact hl _ hw
  have e : (fun ε z => -Complex.I *
      (expansion s (P ε) 2 z - expansion (P ε) r 2 z) - (f ε z : ℂ)) =
      fun ε => raw s r (P ε) (F ε) := by
    funext ε z
    exact (raw_eq ex s r (P ε) (F ε) z).symm
  rw [e]
  have b := estimate ex hk hu hr hs hq hrq hc hd (globalEst hp) (globalEst ha)
    (globalEst hf) (globalEst hpa) hb (max L 2) eq
  refine ⟨fun _ he => b.uniform he,b.semi,?_⟩
  intro ε he
  have he' : ε ∈ Icc (0:ℝ) 1 := ⟨he.1.le,he.2⟩
  have d := fixed (hpa.2.2 ε he)
  rw [show m-1-g = m-g-1 by ring] at d ⊢
  have t := estimate ex hk hu hr hs hq hrq hc hd (fixed (hp.2.2 ε he))
    (fixed (ha.2.2 ε he)) (fixed (hf.2.2 ε he)) d (fun _ _ => hb ε he')
    (max L 2) (fun _ _ => eq ε he')
  exact t.uniform he'

end JointExpansions.AN19.SquareUniformCancellation

theorem _root_.«JointExpansions».«AN19».«SquareUniformCancellation».«finite_remainder» : _root_.«JointExpansions».«AN19».«SquareUniformCancellation».«Expected».«finite_remainder» :=
  @_root_.«JointExpansions».«AN19».«SquareUniformCancellation».«finite_remainder_conditional» (@_root_.«JointExpansions».«AN19».«SquareHamiltonExpansion».«expansion_two») (@_root_.«JointExpansions».«AN19».«SquareHamiltonExpansion».«hamilton_real»)
