import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.MultiplySlab
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.AddSlab
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.HoloLimits
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.NoncommRing

noncomputable section
open Filter Set
open scoped Ring Matrix.Norms.Operator Topology NNReal
namespace FourVolumes.AN05.Slab
variable {n p : ℕ}
local notation "M" => Mat p p

private lemma entries {F : Space n → M} {V : Set (Space n)} :
    DifferentiableOn ℂ F V ↔ ∀ i j, DifferentiableOn ℂ (fun x => F x i j) V := by
  let e : (Fin p → Fin p → ℂ) ≃L[ℂ] M := (Matrix.ofLinearEquiv ℂ).toContinuousLinearEquiv
  constructor
  · intro h i
    exact differentiableOn_pi.mp (differentiableOn_pi.mp
      (e.symm.differentiable.comp_differentiableOn h) i)
  · intro h
    have d : DifferentiableOn ℂ (e.symm ∘ F) V :=
      differentiableOn_pi.mpr fun i => differentiableOn_pi.mpr (h i)
    exact e.differentiable.comp_differentiableOn d

private lemma entry_le (A : M) (i j : Fin p) : ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def, ← coe_nnnorm, NNReal.coe_le_coe]
  exact (Finset.single_le_sum (f := fun k => ‖A i k‖₊) (fun _ _ => zero_le)
    (Finset.mem_univ j)).trans (Finset.le_sup (f := fun l => ∑ k, ‖A l k‖₊)
      (Finset.mem_univ i))

private lemma op_le {A : M} {s : ℝ} (hs : 0 ≤ s) (h : ∀ i j, ‖A i j‖ ≤ s) :
    ‖A‖ ≤ p * s := by
  rw [Matrix.linfty_opNorm_def]
  let t : ℝ≥0 := ⟨p * s, by positivity⟩
  change _ ≤ (t : ℝ)
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i _
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  simpa [t] using! Finset.sum_le_sum (s := Finset.univ) (fun j _ => h i j)

variable [Nonempty (Fin p)]

private lemma nearUnit {A : M} (h : ‖A - 1‖ ≤ 1/2) : IsUnit A ∧ ‖A⁻¹ʳ‖ ≤ 2 := by
  have u : IsUnit A := by
    have l : ‖1 - A‖ < 1 := by rw [norm_sub_rev]; linarith
    simpa [Units.val_oneSub] using (Units.oneSub (1 - A) l).isUnit
  refine ⟨u, ?_⟩
  have b := (norm_mul_le (A - 1) A⁻¹ʳ).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [sub_mul, Ring.mul_inverse_cancel _ u, one_mul, norm_sub_rev] at b
  have c := norm_sub_norm_le A⁻¹ʳ 1
  rw [norm_one] at c
  linarith

private lemma inverse_dist {A B : M} (a : ‖A - 1‖ ≤ 1/2) (b : ‖B - 1‖ ≤ 1/2) :
    dist A⁻¹ʳ B⁻¹ʳ ≤ 4 * dist A B := by
  obtain ⟨ua, ha⟩ := nearUnit a
  obtain ⟨ub, hb⟩ := nearUnit b
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev A B,
    show A⁻¹ʳ - B⁻¹ʳ = A⁻¹ʳ * (B - A) * B⁻¹ʳ by
      rw [mul_sub, sub_mul, Ring.inverse_mul_cancel _ ua, one_mul,
        mul_assoc, Ring.mul_inverse_cancel _ ub, mul_one]]
  calc
    _ ≤ 2 * ‖B - A‖ * 2 := by grw [norm_mul_le, norm_mul_le, ha, hb]
    _ = _ := by ring

omit [Nonempty (Fin p)] in
private lemma diffLimit {V : Set (Space n)} (hv : IsOpen V)
    {F : ℕ → Space n → M} {B : Space n → M}
    (d : ∀ k, DifferentiableOn ℂ (F k) V) (h : TendstoUniformlyOn F B atTop V) :
    DifferentiableOn ℂ B V := by
  apply entries.mpr
  intro i j
  let e : Space n ≃L[ℂ] Cn (n+1) := Fin.consEquivL ℂ (fun _ : Fin (n+1) => ℂ)
  apply (inCoordinates hv _).mpr
  refine (holomorphicLimit (p := (atTop : Filter ℕ)) (f := (fun x => B x i j) ∘ e.symm) (hv.preimage e.symm.continuous)
    (F := fun k => (fun x => F k x i j) ∘ e.symm)
    (fun k => (inCoordinates hv _).mp (entries.mp (d k) i j)) ?_).1
  intro K _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with k hk x _
  have hx := hk (e.symm x.val) x.property
  rw [dist_eq_norm] at hx ⊢
  exact lt_of_le_of_lt (entry_le (B (e.symm x.val) - F k (e.symm x.val)) i j) hx

private def rate (k : ℕ) : ℝ := (1/2 : ℝ)^k
private lemma rp (k : ℕ) : 0 < rate k := by unfold rate; positivity
private lemma rs (k : ℕ) : rate (k+1) = rate k / 2 := by
  unfold rate
  rw [pow_succ]; ring

private def Good (V : Set (Space n)) (k : ℕ) (F : Space n → M) :=
  DifferentiableOn ℂ F V ∧ ∀ x ∈ V, ‖F x - 1‖ ≤ (1 - rate k) / 2

private lemma goodLimit {V : Set (Space n)} (hv : IsOpen V)
    {F : ℕ → Space n → M} (g : ∀ k, Good V k (F k))
    (step : ∀ k, ∀ x ∈ V, dist (F k x) (F (k+1) x) ≤ rate k / 4) :
    ∃ B, InvertibleHolo B V ∧ TendstoUniformlyOn F B atTop V ∧
      TendstoUniformlyOn (fun k x => (F k x)⁻¹ʳ) (fun x => (B x)⁻¹ʳ) atTop V := by
  let B := fun x => limUnder atTop (fun k => F k x)
  have h : TendstoUniformlyOn F B atTop V := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)
    filter_upwards [ht.eventually (gt_mem_nhds he)] with k hk x hx
    have hd : ∀ m, dist (F m x) (F (m+1) x) ≤ 1/4 * (1/2:ℝ)^m := by
      intro m
      exact (step m x hx).trans (by unfold rate; linarith)
    have hb : Tendsto (fun m => F m x) atTop (𝓝 (B x)) :=
      (cauchySeq_of_le_geometric _ _ (by norm_num) hd).tendsto_limUnder
    rw [dist_comm]
    have l := dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) hd hb k
    change (1/2:ℝ)^k < ε at hk
    exact l.trans_lt (by rw [show (1:ℝ)/4 * (1/2:ℝ)^k / (1 - 1/2) = (1/2:ℝ)^k / 2 by ring]; exact (div_lt_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by linarith only [he,hk]))
  have a (k) (x) (hx : x ∈ V) : ‖F k x - 1‖ ≤ 1/2 :=
    ((g k).2 x hx).trans (by linarith [rp k])
  have b (x) (hx : x ∈ V) : ‖B x - 1‖ ≤ 1/2 :=
    le_of_tendsto ((h.tendsto_at hx).sub tendsto_const_nhds).norm
      (Eventually.of_forall fun k => a k x hx)
  have u := fun x hx => (nearUnit (b x hx)).1
  have d := diffLimit hv (fun k => (g k).1) h
  refine ⟨B, ⟨u, fun i j => ⟨entries.mp d i j, entries.mp (d.inverse u) i j⟩⟩, h, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε/4) (by positivity)] with k hk x hx
  exact (inverse_dist (b x hx) (a k x hx)).trans_lt (by linarith [hk x hx])

private lemma updateGood {V : Set (Space n)} {k : ℕ} {B L P : Space n → M}
    (g : Good V k B) (d : DifferentiableOn ℂ P V)
    (h : ∀ x ∈ V, ‖L x‖ ≤ rate k / 8)
    (eq : ∀ x, P x = B x * (1 + L x) ∨ P x = (1 + L x) * B x) :
    Good V (k+1) P ∧ ∀ x ∈ V, dist (B x) (P x) ≤ rate k / 4 := by
  have a (x) (hx : x ∈ V) : dist (B x) (P x) ≤ rate k / 4 := by
    have b : ‖B x‖ ≤ 2 := by
      have t := norm_sub_norm_le (B x) 1
      rw [norm_one] at t
      linarith [(g.2 x hx), rp k]
    rw [dist_comm, dist_eq_norm]
    rcases eq x with e|e
    · rw [e, mul_add, mul_one, add_sub_cancel_left]
      exact (norm_mul_le _ _).trans ((mul_le_mul b (h x hx) (norm_nonneg _) (by norm_num)).trans
        (by linarith))
    · rw [e, add_mul, one_mul, add_sub_cancel_left]
      exact (norm_mul_le _ _).trans ((mul_le_mul (h x hx) b (norm_nonneg _) (by have := rp k; positivity)).trans
        (by linarith))
  refine ⟨⟨d, fun x hx => ?_⟩, a⟩
  rw [← dist_eq_norm, rs]
  have t := g.2 x hx
  rw [← dist_eq_norm] at t
  linarith [dist_triangle (P x) (B x) 1, dist_comm (B x) (P x), a x hx]

private structure Stage (X Y W : Set (Space n)) (A : Space n → M) (δ : ℝ) (k : ℕ) where
  B : Space n → M
  C : Space n → M
  E : Space n → M
  gb : Good X k B
  gc : Good Y k C
  err : BoundedHolo E W (δ * rate k)
  eq : ∀ x ∈ W, A x = B x * (1 + E x) * C x

private lemma radii (K : ℝ) (hK : 0 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ K * δ ≤ 1/8 ∧ 4 * (K * δ)^2 ≤ δ / 2 := by
  let δ := 1 / (8 * (K+1)^2)
  have d : 0 < δ := by unfold δ; positivity
  have e : 8 * (K+1)^2 * δ = 1 := by unfold δ; field_simp
  have h : K^2 * δ ≤ 1/8 := by nlinarith [mul_nonneg hK d.le]
  refine ⟨δ, d, ?_, ?_⟩
  · nlinarith [mul_nonneg hK d.le, mul_nonneg (sq_nonneg K) d.le]
  · nlinarith [mul_le_mul_of_nonneg_right h d.le]

private lemma residual (L R : M) {s : ℝ} (hs : s ≤ 1/2)
    (hl : ‖L‖ ≤ s) (hr : ‖R‖ ≤ s) :
    let T := -((1 + L)⁻¹ʳ * L * R * (1 + R)⁻¹ʳ)
    (1 + L) * (1 + T) * (1 + R) = 1 + (L + R) ∧ ‖T‖ ≤ 4*s^2 := by
  obtain ⟨ul, al⟩ := nearUnit (A := 1 + L) (by simpa using hl.trans hs)
  obtain ⟨ur, ar⟩ := nearUnit (A := 1 + R) (by simpa using hr.trans hs)
  dsimp only
  constructor
  · rw [mul_add (1 + L), mul_one, mul_neg, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      Ring.mul_inverse_cancel _ ul, one_mul, add_mul, neg_mul, mul_assoc (L * R),
      Ring.inverse_mul_cancel _ ur, mul_one]
    noncomm_ring
  · rw [norm_neg]
    have h := (norm_nonneg L).trans hl
    calc
      _ ≤ 2 * s * s * 2 := by grw [norm_mul_le, norm_mul_le, norm_mul_le, al, ar, hl, hr]
      _ = _ := by ring

variable {X Y W : Set (Space n)} {A : Space n → Mat p p} {δ c : ℝ}

private lemma advance (wx : W ⊆ X) (wy : W ⊆ Y)
    (split : ∀ E : Space n → M, ∀ t : ℝ, 0 ≤ t → BoundedHolo E W t →
      ∃ L R : Space n → M, BoundedHolo L X (c*t) ∧ BoundedHolo R Y (c*t) ∧
        ∀ x ∈ W, E x = L x + R x)
    (hc : 0 < c) (hd : 0 < δ) (small : p*c*δ ≤ 1/8) (quad : 4*(p*c*δ)^2 ≤ δ/2)
    (k : ℕ) (z : Stage X Y W A δ k) :
    ∃ w : Stage X Y W A δ (k+1),
      (∀ x ∈ X, dist (z.B x) (w.B x) ≤ rate k / 4) ∧
      (∀ x ∈ Y, dist (z.C x) (w.C x) ≤ rate k / 4) := by
  have rk := rp k
  have rk' : rate k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨L,R,l,r,e⟩ := split z.E (δ * rate k) (by positivity) z.err
  let s := p*c*δ * rate k
  have hs : s ≤ rate k / 8 := by
    unfold s
    linarith [mul_le_mul_of_nonneg_right small rk.le]
  have hs' : s ≤ 1/2 := by linarith
  have sq : 4*s^2 ≤ δ * rate (k+1) := by
    rw [rs]
    unfold s
    calc
      _ = 4*(p*c*δ)^2 * rate k ^ 2 := by ring
      _ ≤ δ/2 * rate k := mul_le_mul quad (by nlinarith) (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have side {V : Set (Space n)} {F : Space n → M}
      (h : BoundedHolo F V (c*(δ*rate k))) :
      (∀ x ∈ V, ‖F x‖ ≤ s) ∧ DifferentiableOn ℂ (fun x => 1 + F x) V ∧
        DifferentiableOn ℂ (fun x => (1 + F x)⁻¹ʳ) V := by
    have b (x) (hx : x ∈ V) : ‖F x‖ ≤ s :=
      (op_le (s := c * (δ * rate k)) (by positivity) (fun i j => (h i j).2 x hx)).trans (by unfold s; exact le_of_eq (by ring))
    have d : DifferentiableOn ℂ (fun x => 1 + F x) V :=
      (differentiableOn_const (c := (1 : M))).add ((entries (F := F)).mpr fun i j => (h i j).1)
    exact ⟨b,d,d.inverse fun x hx => (nearUnit (A := 1 + F x)
      (by simpa using (b x hx).trans hs')).1⟩
  obtain ⟨bl,dl,il⟩ := side l
  obtain ⟨br,dr,ir⟩ := side r
  let P := fun x => z.B x * (1 + L x)
  let Q := fun x => (1 + R x) * z.C x
  let T := fun x => -((1 + L x)⁻¹ʳ * L x * R x * (1 + R x)⁻¹ʳ)
  obtain ⟨gp,bp⟩ := updateGood (P := P) (L := L) z.gb (z.gb.1.mul dl)
    (fun x hx => (bl x hx).trans hs) (fun _ => Or.inl rfl)
  obtain ⟨gq,bq⟩ := updateGood (P := Q) (L := R) z.gc (dr.mul z.gc.1)
    (fun x hx => (br x hx).trans hs) (fun _ => Or.inr rfl)
  have dt : DifferentiableOn ℂ T W :=
    ((((il.mono wx).mul (((entries (F := L)).mpr fun i j => (l i j).1).mono wx)).mul
      (((entries (F := R)).mpr fun i j => (r i j).1).mono wy)).mul (ir.mono wy)).neg
  have res := fun x (hx : x ∈ W) => residual _ _ hs' (bl x (wx hx)) (br x (wy hx))
  refine ⟨⟨P,Q,T,gp,gq,fun i j => ⟨entries.mp dt i j, fun x hx =>
    (entry_le (T x) i j).trans ((res x hx).2.trans sq)⟩, ?_⟩,bp,bq⟩
  intro x hx
  rw [z.eq x hx, e x hx, ← (res x hx).1]
  simp only [P,Q,T,mul_assoc]

private lemma finish (vx : IsOpen X) (vy : IsOpen Y) (wx : W ⊆ X) (wy : W ⊆ Y)
    (z : ∀ k, Stage X Y W A δ k)
    (step : ∀ k, (∀ x ∈ X, dist ((z k).B x) ((z (k+1)).B x) ≤ rate k / 4) ∧
      (∀ x ∈ Y, dist ((z k).C x) ((z (k+1)).C x) ≤ rate k / 4)) :
    ∃ B C : Space n → M, InvertibleHolo B X ∧ InvertibleHolo C Y ∧
      ∀ x ∈ W, A x = B x * C x := by
  obtain ⟨B,hb,tb,_⟩ := goodLimit vx (F := fun k => (z k).B)
    (fun k => (z k).gb) (fun k => (step k).1)
  obtain ⟨C,hc,tc,_⟩ := goodLimit vy (F := fun k => (z k).C)
    (fun k => (z k).gc) (fun k => (step k).2)
  refine ⟨B,C,hb,hc,fun x hx => ?_⟩
  have te : Tendsto (fun k => (z k).E x) atTop (𝓝 0) := by
    have tr : Tendsto rate atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    apply squeeze_zero_norm (a := fun k => p * (δ * rate k))
    · intro k
      obtain ⟨i⟩ := ‹Nonempty (Fin p)›
      have H := fun i j => ((z k).err i j).2 x hx
      exact op_le ((norm_nonneg _).trans (H i i)) H
    · simpa using (tr.const_mul δ).const_mul (p : ℝ)
  have t := ((tb.tendsto_at (wx hx)).mul (te.const_add (1 : M))).mul (tc.tendsto_at (wy hx))
  have ta : Tendsto (fun k => (z k).B x * (1 + (z k).E x) * (z k).C x) atTop (𝓝 (A x)) :=
    tendsto_const_nhds.congr (fun k => (z k).eq x hx)
  simpa using tendsto_nhds_unique ta t

theorem multiplicativeSplitting : MultiplicativeSplitting := by
  intro n D U a b ho hb hc hu hab p
  obtain ⟨c,hc',split⟩ := splitting D U a b ho hb hc hu hab
  obtain ⟨δ,hd,small,quad⟩ := radii (p*c) (by positivity)
  refine ⟨δ,hd,?_⟩
  intro E he
  let X := left D b ×ˢ U
  let Y := right D a ×ˢ U
  let W := (left D b ∩ right D a) ×ˢ U
  have vx : IsOpen X := (ho.inter (isOpen_lt Complex.continuous_re continuous_const)).prod hu
  have vy : IsOpen Y := (ho.inter (isOpen_lt continuous_const Complex.continuous_re)).prod hu
  have wx : W ⊆ X := fun _ h => ⟨h.1.1,h.2⟩
  have wy : W ⊆ Y := fun _ h => ⟨h.1.2,h.2⟩
  cases isEmpty_or_nonempty (Fin p) with
  | inl h =>
    have hi (V : Set (Space n)) : InvertibleHolo (fun _ => (1 : Mat p p)) V :=
      ⟨fun _ _ => isUnit_one, fun i => isEmptyElim i⟩
    exact ⟨_,_,hi X,hi Y,fun x _ => Matrix.ext fun i => isEmptyElim i⟩
  | inr h =>
    let A := fun x => 1 + E x
    have init (V : Set (Space n)) : Good V 0 (fun _ => (1 : Mat p p)) :=
      ⟨differentiableOn_const _,fun _ _ => by simp [rate]⟩
    let z₀ : Stage X Y W A δ 0 :=
      ⟨_,_,E,init X,init Y,by simpa [rate] using he,fun x _ => by simp [A]⟩
    have nextStep := advance (A := A) wx wy split hc' hd small quad
    let z : ∀ k, Stage X Y W A δ k :=
      Nat.rec (motive := fun k => Stage X Y W A δ k) z₀
        (fun k v => (nextStep k v).choose)
    exact finish vx vy wx wy z (fun k => (nextStep k (z k)).choose_spec)

end FourVolumes.AN05.Slab
