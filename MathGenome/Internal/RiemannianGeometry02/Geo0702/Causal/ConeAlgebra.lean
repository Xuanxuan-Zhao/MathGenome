import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.ConeAlgebra
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false

namespace Geo0702.Causal.ConeAlgebra

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.TangentBundleData
open _root_.P202.MetricData (tangentStructure)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.ConeAlgebra
open Set Topology
open scoped RealInnerProductSpace

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {g : LorentzMetric S}

private theorem lorentzCoordinates (g : LorentzMetric S) (p : M) :
    ∃ e : TangentSpace S p ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (n - 1))),
      ∀ x y, g.toPseudoMetric.form p x y =
        -(e x).1 * (e y).1 + ⟪(e x).2, (e y).2⟫ := by
  classical
  cases n with
  | zero => have := g.dimension; omega
  | succ m =>
    obtain ⟨b, hb⟩ := g.signature.2 p
    let c := g.toPseudoMetric.form p
    let e₁ := LinearEquiv.piCongrLeft ℝ (fun _ : Option (Fin m) => ℝ) (finSuccEquiv m)
    let e₂ := LinearEquiv.piOptionEquivProd ℝ (M := fun _ : Option (Fin m) => ℝ)
    let e₃ := LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
    let e := b.equivFun.trans (e₁.trans (e₂.trans e₃))
    refine ⟨e, ?_⟩
    intro x y
    have h₁ (z : TangentSpace S p) : (e z).1 = b.repr z 0 := rfl
    have h₂ (z : TangentSpace S p) (i : Fin m) : (e z).2 i = b.repr z i.succ := rfl
    change c x y = _
    calc
      c x y = ∑ i, b.repr x i * (b.repr y i * c (b i) (b i)) := by
        calc
          c x y = c (∑ i, b.repr x i • b i) (∑ j, b.repr y j • b j) := by
            rw [b.sum_repr, b.sum_repr]
          _ = _ := by
            simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [Finset.sum_eq_single i]
            · ring
            · intro j _ hij
              simp [c, hb, hij]
            · simp
      _ = _ := by
        rw [Fin.sum_univ_succ, h₁, h₁, PiLp.inner_apply]
        have hs (i : Fin m) : ¬i.succ.val < 1 := by simp [Fin.val_succ]
        simp only [c, hb, h₂, RCLike.inner_apply, starRingEnd_apply, star_trivial, Fin.val_zero,
          Nat.zero_lt_one, hs, ↓reduceIte, mul_one, mul_neg, neg_mul]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def openCone : Set (ℝ × E) := {v | ‖v.2‖ < v.1}
private def closedCone : Set (ℝ × E) := {v | ‖v.2‖ ≤ v.1}

private theorem convex_openCone : Convex ℝ (openCone : Set (ℝ × E)) := by
  intro x hx y hy a b ha hb hab
  change ‖x.2‖ < x.1 at hx
  change ‖y.2‖ < y.1 at hy
  change ‖a • x.2 + b • y.2‖ < a * x.1 + b * y.1
  calc
    ‖a • x.2 + b • y.2‖ ≤ a * ‖x.2‖ + b * ‖y.2‖ := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] using
        norm_add_le (a • x.2) (b • y.2)
    _ < _ := by
      rcases ha.eq_or_lt with rfl | ha
      · have h : b = 1 := by linarith
        simpa [h] using hy
      · linarith [mul_lt_mul_of_pos_left hx ha, mul_le_mul_of_nonneg_left hy.le hb]

omit [InnerProductSpace ℝ E] in
private theorem closure_openCone : closure (openCone : Set (ℝ × E)) = closedCone := by
  have hc : IsClosed (closedCone : Set (ℝ × E)) :=
    isClosed_le continuous_snd.norm continuous_fst
  refine subset_antisymm (closure_minimal (fun x (h : ‖x.2‖ < x.1) => show ‖x.2‖ ≤ x.1 from h.le) hc) ?_
  intro x hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  refine ⟨(x.1 + ε / 2, x.2), ?_, ?_⟩
  · change ‖x.2‖ ≤ x.1 at hx
    change ‖x.2‖ < x.1 + ε / 2
    linarith
  · rw [Prod.dist_eq]
    simp [abs_of_pos hε, half_lt_self hε, hε]

private noncomputable def coordinateHomeomorph (p : M)
    (e : TangentSpace S p ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :
    @Homeomorph (TangentSpace S p) (ℝ × EuclideanSpace ℝ (Fin (n - 1)))
      (fiberTopology S p) inferInstance := by
  let cover := S.smoothStructure.property.1.1 p
  let k := Classical.choose cover
  let hk := Classical.choose_spec cover
  let d := (tangentStructure S).fiberCoordinates.equiv k hk.1 p hk.2
  letI : TopologicalSpace (TangentSpace S p) := fiberTopology S p
  have hd : IsInducing d := ⟨rfl⟩
  let f := d.toEquiv.toHomeomorphOfIsInducing hd
  exact f.trans (d.symm.trans e).toContinuousLinearEquiv.toHomeomorph

private theorem timelike_iff (p : M)
    (e : TangentSpace S p ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (he : ∀ x y, g.toPseudoMetric.form p x y =
        -(e x).1 * (e y).1 + ⟪(e x).2, (e y).2⟫) (v : TangentSpace S p) :
    IsTimelike g.toPseudoMetric v ↔ ‖(e v).2‖ < (e v).1 ∨ ‖(e v).2‖ < -(e v).1 := by
  have hv := he v v
  rw [real_inner_self_eq_norm_sq] at hv
  constructor
  · intro h
    have hq := h.2
    by_contra! hc
    rcases le_total 0 (e v).1 with hp | hp
    · nlinarith [mul_nonneg (sub_nonneg.mpr hc.1) (add_nonneg (norm_nonneg (e v).2) hp)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hc.2)
        (add_nonneg (norm_nonneg (e v).2) (neg_nonneg.mpr hp))]
  · intro h
    have hq : g.toPseudoMetric.form p v v < 0 := by
      rcases h with h | h
      · nlinarith [mul_pos (sub_pos.mpr h)
          (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (norm_nonneg _) h) (norm_nonneg (e v).2))]
      · nlinarith [mul_pos (sub_pos.mpr h)
          (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (norm_nonneg _) h) (norm_nonneg (e v).2))]
    exact ⟨fun h0 => by simp [h0] at hq, hq⟩

theorem adaptedCoordinates : AdaptedCoordinatesType.{u} := by
  intro n M _ S g o p
  obtain ⟨w, hw, hcomponent⟩ := o.component p
  obtain ⟨e₀, he₀⟩ := lorentzCoordinates g p
  obtain ⟨e, he, hwpos⟩ : ∃ e : TangentSpace S p ≃ₗ[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin (n - 1))),
      (∀ x y, g.toPseudoMetric.form p x y =
        -(e x).1 * (e y).1 + ⟪(e x).2, (e y).2⟫) ∧ ‖(e w).2‖ < (e w).1 := by
    rcases (timelike_iff p e₀ he₀ w).1 hw with h | h
    · exact ⟨e₀, he₀, h⟩
    · refine ⟨e₀.trans (LinearEquiv.neg ℝ), ?_, ?_⟩
      · simpa [inner_neg_left, inner_neg_right] using he₀
      · simpa using h
  let : TopologicalSpace (TangentSpace S p) := fiberTopology S p
  let f := coordinateHomeomorph p e
  have hf (v : TangentSpace S p) : f v = e v := by
    simp [f, coordinateHomeomorph]
  have hF : o.future p = f ⁻¹' openCone := by
    rw [hcomponent]
    apply subset_antisymm
    · intro v hv
      have hsign (v : TangentSpace S p)
          (hv : v ∈ connectedComponentIn {z | IsTimelike g.toPseudoMetric z} w) :=
        (timelike_iff p e he v).1 (connectedComponentIn_subset {z | IsTimelike g.toPseudoMetric z} w hv)
      have hne : ∀ z ∈ connectedComponentIn {z | IsTimelike g.toPseudoMetric z} w,
          (f z).1 ≠ 0 := by
        intro z hz
        rw [hf]
        rcases hsign z hz with hz | hz <;> linarith [norm_nonneg (e z).2]
      have hpos : 0 < (f v).1 :=
        isPreconnected_connectedComponentIn.lt_of_ne
          (continuous_fst.comp f.continuous).continuousOn hne
          ⟨w, mem_connectedComponentIn hw, by
            change 0 < (f w).1
            rw [hf]
            exact (norm_nonneg _).trans_lt hwpos⟩ hv
      rw [hf] at hpos
      change ‖(f v).2‖ < (f v).1
      rw [hf]
      rcases hsign v hv with h | h
      · exact h
      · linarith [norm_nonneg (e v).2]
    · apply (convex_openCone.isPreconnected.preimage_of_isOpenMap f.injective
          f.isOpenMap (by simp [f.surjective.range_eq])).subset_connectedComponentIn
      · change ‖(f w).2‖ < (f w).1
        rwa [hf]
      · intro z hz
        change ‖(f z).2‖ < (f z).1 at hz
        rw [hf] at hz
        exact (timelike_iff p e he z).2 (Or.inl hz)
  let fneg := f.trans (Homeomorph.neg _)
  have hfneg (v : TangentSpace S p) : fneg v = -(e v) := by
    change -(f v) = _
    rw [hf]
  have hP : o.past p = fneg ⁻¹' openCone := by
    ext v
    change -v ∈ o.future p ↔ ‖(fneg v).2‖ < (fneg v).1
    rw [hF, hfneg]
    change ‖(f (-v)).2‖ < (f (-v)).1 ↔ _
    rw [hf]
    have hm : e (-v) = -(e v) := map_neg e v
    rw [hm]
  have hFC : o.closedFuture p = f ⁻¹' closedCone := by
    change closure (o.future p) = _
    rw [hF, ← f.preimage_closure, closure_openCone]
  have hPC : closure (o.past p) = fneg ⁻¹' closedCone := by
    rw [hP, ← fneg.preimage_closure, closure_openCone]
  refine ⟨e, he, ?_, ?_, ?_, ?_⟩
  · rw [hF]
    intro v
    change ‖(f v).2‖ < (f v).1 ↔ _
    rw [hf]
  · rw [hP]
    intro v
    change ‖(fneg v).2‖ < (fneg v).1 ↔ _
    rw [hfneg]
    simp only [Prod.snd_neg, Prod.fst_neg, norm_neg]
    constructor <;> intro h <;> linarith
  · rw [hFC]
    intro v
    change ‖(f v).2‖ ≤ (f v).1 ↔ _
    rw [hf]
  · change ∀ v, v ∈ closure (o.past p) ↔ _
    rw [hPC]
    intro v
    change ‖(fneg v).2‖ ≤ (fneg v).1 ↔ _
    rw [hfneg]
    simp only [Prod.snd_neg, Prod.fst_neg, norm_neg]
    constructor <;> intro h <;> linarith


private theorem convex_closedCone : Convex ℝ (closedCone : Set (ℝ × E)) :=
  (closure_openCone (E := E)) ▸ (convex_openCone (E := E)).closure

omit [InnerProductSpace ℝ E] in
private theorem add_mem_openCone {x y : ℝ × E} (hx : x ∈ openCone) (hy : y ∈ closedCone) :
    x + y ∈ openCone := by
  change ‖x.2‖ < x.1 at hx
  change ‖y.2‖ ≤ y.1 at hy
  change ‖x.2 + y.2‖ < x.1 + y.1
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hx hy)

theorem coneConvexity : ConeConvexityType.{u} := by
  intro n M _ S g o p
  obtain ⟨e, _, hF, hP, hCF, hCP⟩ := adaptedCoordinates o p
  let en := e.trans (LinearEquiv.neg ℝ)
  have hf : o.future p = e ⁻¹' openCone := Set.ext hF
  have hcf : o.closedFuture p = e ⁻¹' closedCone := Set.ext hCF
  have hp : o.past p = en ⁻¹' openCone := by
    ext z; rw [hP]
    change _ ↔ ‖-(e z).2‖ < -(e z).1
    rw [norm_neg]
    constructor <;> intro h <;> linarith
  have hcp : @closure _ (fiberTopology S p) (o.past p) = en ⁻¹' closedCone := by
    ext z; rw [hCP]
    change _ ↔ ‖-(e z).2‖ ≤ -(e z).1
    rw [norm_neg]
    constructor <;> intro h <;> linarith
  rw [hcp, hf, hcf, hp]
  refine ⟨convex_closedCone.linear_preimage e.toLinearMap,
    convex_closedCone.linear_preimage en.toLinearMap, ?_, ?_⟩
  · intro x hx y hy
    change e (x + y) ∈ openCone
    rw [map_add]
    exact add_mem_openCone hx hy
  · intro x hx y hy
    change en (x + y) ∈ openCone
    rw [map_add]
    exact add_mem_openCone hx hy

private theorem reverseBound {a b A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : A ≤ a) (hb : B ≤ b) (hC : C ≤ A * B) :
    Real.sqrt (a ^ 2 - A ^ 2) * Real.sqrt (b ^ 2 - B ^ 2) ≤ a * b - C ∧
    (a * b - C = Real.sqrt (a ^ 2 - A ^ 2) * Real.sqrt (b ^ 2 - B ^ 2) →
      C = A * B ∧ a * B = b * A) := by
  have hQA : 0 ≤ a ^ 2 - A ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (add_nonneg (hA.trans ha) hA)]
  have hQB : 0 ≤ b ^ 2 - B ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (add_nonneg (hB.trans hb) hB)]
  have hm : 0 ≤ a * b - A * B :=
    sub_nonneg.mpr (mul_le_mul ha hb hB (hA.trans ha))
  let L := Real.sqrt (a ^ 2 - A ^ 2) * Real.sqrt (b ^ 2 - B ^ 2)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLs : L ^ 2 = (a ^ 2 - A ^ 2) * (b ^ 2 - B ^ 2) := by
    dsimp [L]
    rw [mul_pow, Real.sq_sqrt hQA, Real.sq_sqrt hQB]
  have hdiff : (a * b - A * B) ^ 2 - L ^ 2 = (a * B - b * A) ^ 2 := by
    rw [hLs]
    ring
  have hle : L ≤ a * b - A * B := by nlinarith [sq_nonneg (a * B - b * A)]
  change L ≤ _ ∧ (_ = L → _)
  refine ⟨hle.trans (by linarith), fun h => ⟨by linarith, ?_⟩⟩
  have hmid : a * b - A * B = L := by linarith
  rw [hmid, sub_self, eq_comm, sq_eq_zero_iff, sub_eq_zero] at hdiff
  exact hdiff

omit [InnerProductSpace ℝ E] in
private theorem time_pos {x : ℝ × E} (hx : ‖x.2‖ ≤ x.1) (hn : x ≠ 0) : 0 < x.1 := by
  refine lt_of_le_of_ne ((norm_nonneg _).trans hx) ?_
  intro h
  apply hn
  have hz : ‖x.2‖ = 0 := le_antisymm (h ▸ hx) (norm_nonneg _)
  exact Prod.ext h.symm (norm_eq_zero.mp hz)

private theorem neg_lorentz_pair (a b c : ℝ) : -(-a * b + c) = a * b - c := by ring

theorem reverseCauchySchwarz : ReverseCauchySchwarzType.{u} := by
  intro n M _ S g o p x y hx hy
  obtain ⟨e, he, _, _, hc, _⟩ := adaptedCoordinates o p
  rw [he x x, he y y, he x y, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp only [neg_lorentz_pair, ← sq]
  exact (reverseBound (norm_nonneg (e x).2) (norm_nonneg (e y).2)
    ((hc x).1 hx) ((hc y).1 hy) (real_inner_le_norm _ _)).1

theorem reverseCauchySchwarzEquality :
    ReverseCauchySchwarzEqualityType.{u} := by
  intro n M _ S g o p x y hx hy hn hm
  obtain ⟨e, he, _, _, hc, _⟩ := adaptedCoordinates o p
  have hx' := (hc x).1 hx
  have hy' := (hc y).1 hy
  have ha := time_pos hx' (by simpa using hn)
  have hb := time_pos hy' (by simpa using hm)
  constructor
  · intro h
    rw [he x x, he y y, he x y, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    simp only [neg_lorentz_pair, ← sq] at h
    obtain ⟨hdot, hratio⟩ := (reverseBound (norm_nonneg _) (norm_nonneg _) hx' hy'
      (real_inner_le_norm _ _)).2 h
    let r := (e y).1 / (e x).1
    have hr : 0 < r := div_pos hb ha
    have ht : r * (e x).1 = (e y).1 := div_mul_cancel₀ _ ha.ne'
    have hnorm : ‖(e y).2‖ = r * ‖(e x).2‖ := by
      dsimp [r]
      rw [div_mul_eq_mul_div, eq_div_iff ha.ne']
      linarith
    refine ⟨r, hr, e.injective ?_⟩
    rw [map_smul]
    refine Prod.ext ht.symm ?_
    by_cases hzero : (e x).2 = 0
    · have hyzero : (e y).2 = 0 := norm_eq_zero.mp (by simp [hnorm, hzero])
      simp [hzero, hyzero]
    · have hv := inner_eq_norm_mul_iff_real.mp hdot
      apply smul_right_injective _ (norm_ne_zero_iff.mpr hzero)
      calc
        ‖(e x).2‖ • (e y).2 = ‖(e y).2‖ • (e x).2 := hv.symm
        _ = ‖(e x).2‖ • (r • (e x).2) := by rw [hnorm, smul_smul, mul_comm r]
  · rintro ⟨r, hr, rfl⟩
    have hq : 0 ≤ -g.toPseudoMetric.form p x x := by
      rw [he x x, real_inner_self_eq_norm_sq]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx') (add_nonneg ha.le (norm_nonneg (e x).2))]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [show -(r * (r * g.toPseudoMetric.form p x x)) =
      r ^ 2 * (-g.toPseudoMetric.form p x x) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    nlinarith [Real.mul_self_sqrt hq, congrArg (r * ·) (Real.mul_self_sqrt hq)]

omit [InnerProductSpace ℝ E] in
private theorem causal_split {v : ℝ × E} (h : ‖v.2‖ ^ 2 ≤ v.1 ^ 2) :
    ‖v.2‖ ≤ v.1 ∨ ‖v.2‖ ≤ -v.1 := by
  by_contra! hn
  rcases le_total 0 v.1 with hv | hv
  · nlinarith [mul_pos (sub_pos.mpr hn.1) (by linarith : 0 < ‖v.2‖ + v.1)]
  · nlinarith [mul_pos (sub_pos.mpr hn.2) (by linarith : 0 < ‖v.2‖ + -v.1)]

private theorem pairing_neg {x y : ℝ × E} (hx : ‖x.2‖ < x.1)
    (hy : ‖y.2‖ ≤ y.1) (hy₀ : y ≠ 0) :
    -x.1 * y.1 + ⟪x.2, y.2⟫ < 0 := by
  have hpos := time_pos hy hy₀
  have haux := mul_le_mul_of_nonneg_left hy (norm_nonneg x.2)
  have hlt := mul_lt_mul_of_pos_right hx hpos
  linarith [real_inner_le_norm x.2 y.2]

theorem timeDirectionSign : TimeDirectionSignType.{u} := by
  intro n M _ S g o p t v ht hv
  obtain ⟨e, he, hf, _, hc, hp⟩ := adaptedCoordinates o p
  have ht' := (hf t).1 ht
  have hv' : ‖(e v).2‖ ^ 2 ≤ (e v).1 ^ 2 := by
    rw [he v v, real_inner_self_eq_norm_sq] at hv
    linarith
  by_cases hn : v = 0
  · subst v
    simp [hc, hp, TimeOrientation.futureCausal]
  have hn' : e v ≠ 0 := by simpa using hn
  have hF (h : ‖(e v).2‖ ≤ (e v).1) : g.toPseudoMetric.form p t v < 0 := by
    rw [he]
    exact pairing_neg ht' h hn'
  have hP (h : ‖(e v).2‖ ≤ -(e v).1) : 0 < g.toPseudoMetric.form p t v := by
    have hh := pairing_neg (x := e t) (y := -(e v)) ht'
      (by simpa using h) (neg_ne_zero.mpr hn')
    simp only [Prod.fst_neg, Prod.snd_neg, inner_neg_right] at hh
    rw [he]
    linarith
  simp only [TimeOrientation.futureCausal, mem_sdiff, mem_singleton_iff, hn, not_false_eq_true,
    and_true, hc, hp]
  rcases causal_split hv' with h | h
  · have := hF h
    have hnP : ¬ (e v).1 ≤ -‖(e v).2‖ := fun hh => (hP (by linarith)).not_gt this
    simp [h, this.le, this, hnP, this.not_ge, this.not_gt]
  · have := hP h
    have hnF : ¬ ‖(e v).2‖ ≤ (e v).1 := fun hh => (hF hh).not_gt this
    have hp' : (e v).1 ≤ -‖(e v).2‖ := by linarith
    simp [hnF, hp', this, this.le, this.not_ge, this.not_gt]

theorem timelikeOrthogonalPositive :
    TimelikeOrthogonalPositiveType.{u} := by
  intro n M _ S g p t v ht hn htv
  obtain ⟨e, he⟩ := lorentzCoordinates g p
  by_contra! h
  have hv : ‖(e v).2‖ ^ 2 ≤ (e v).1 ^ 2 := by
    rw [he v v, real_inner_self_eq_norm_sq] at h
    linarith
  have hnv : e v ≠ 0 := by simpa using hn
  rw [he] at htv
  rcases (timelike_iff p e he t).1 ht with hT | hT <;>
    rcases causal_split hv with hV | hV
  · exact (pairing_neg hT hV hnv).ne htv
  · have h := pairing_neg (x := e t) (y := -(e v)) hT (by simpa using hV)
      (neg_ne_zero.mpr hnv)
    simp only [Prod.fst_neg, Prod.snd_neg, inner_neg_right] at h
    linarith
  · have h := pairing_neg (x := -(e t)) (y := e v) (by simpa using hT) hV hnv
    simp only [Prod.fst_neg, Prod.snd_neg, inner_neg_left] at h
    linarith
  · have h := pairing_neg (x := -(e t)) (y := -(e v)) (by simpa using hT)
      (by simpa using hV) (neg_ne_zero.mpr hnv)
    simp only [Prod.fst_neg, Prod.snd_neg, inner_neg_left, inner_neg_right] at h
    linarith

end Geo0702.Causal.ConeAlgebra
