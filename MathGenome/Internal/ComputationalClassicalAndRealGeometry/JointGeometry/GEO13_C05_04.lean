import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C05_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C05_04
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13_C05_04

open Set Filter Topology FirstOrder

set_option linter.unusedSectionVars false
open Specs.JointGeometry.GEO13_OMin
open Specs.JointGeometry.GEO13_C05_03 (cylinder HasCompatibleCharts)
open Specs.JointGeometry.GEO13_C05_04
open Specs.JointGeometry.GEO13_Definability (graph)
open private dCongr dPull dAnd dEx dFiniteAll dScalarSection dLe dLt
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private stable_right Stable from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MonotoneInterval
open private dPolynomialEq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FaceLimits
open private mem_graph_iff continuous_join from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C05_03

noncomputable section
universe u v w
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
  {E : Expansion.{u,v,w} F} {n k : ℕ}

private local instance : TopologicalSpace F := Preorder.topology F
private local instance : OrderTopology F := ⟨rfl⟩

private theorem radius_nonneg (a x : Fin n → F) : 0 ≤ radius a x :=
  (JointGeometry.GEO13.euclideanLength_spec _).1

private theorem radius_sq (a x : Fin n → F) : radius a x ^ 2 = ∑ j, (x j - a j) ^ 2 :=
  (JointGeometry.GEO13.euclideanLength_spec _).2

private theorem abs_coord_le_radius (a x : Fin n → F) (j : Fin n) :
    |x j - a j| ≤ radius a x := by
  have h := Finset.single_le_sum (f := fun i => (x i - a i) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  rw [← radius_sq, ← sq_abs] at h
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (radius_nonneg _ _) (by decide : 2 ≠ 0)).mp h

private theorem radius_eq_zero (a x : Fin n → F) : radius a x = 0 ↔ x = a := by
  constructor
  · intro h
    funext j
    have hj := abs_coord_le_radius a x j
    rw [h, abs_le] at hj
    simpa using sub_eq_zero.mp (le_antisymm hj.2 (by simpa using hj.1))
  · intro h
    subst x
    have h := radius_sq a a
    simp at h
    exact h

private theorem continuous_radius (a : Fin n → F) : Continuous (radius a) := by
  have h : Continuous (fun x : Fin n → F => ∑ j, (x j - a j) ^ 2) := by fun_prop
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases hn : b < 0
    · exact Filter.Eventually.of_forall (fun y => hn.trans_le (radius_nonneg a y))
    · have hs : b ^ 2 < ∑ j, (x j - a j) ^ 2 := by
        rw [← radius_sq]
        exact pow_lt_pow_left₀ hb (le_of_not_gt hn) (by decide)
      filter_upwards [((isOpen_lt continuous_const h).mem_nhds hs :
        {y : Fin n → F | b ^ 2 < ∑ j, (y j - a j) ^ 2} ∈ 𝓝 x)] with y hy
      exact (pow_lt_pow_iff_left₀ (le_of_not_gt hn) (radius_nonneg _ _)
        (by decide : 2 ≠ 0)).mp (by simpa only [radius_sq] using hy)
  · intro b hb
    have hn := (radius_nonneg a x).trans hb.le
    have hs : (∑ j, (x j - a j) ^ 2) < b ^ 2 := by
      rw [← radius_sq]
      exact pow_lt_pow_left₀ hb (radius_nonneg _ _) (by decide)
    filter_upwards [((isOpen_lt h continuous_const).mem_nhds hs :
      {y : Fin n → F | (∑ j, (y j - a j) ^ 2) < b ^ 2} ∈ 𝓝 x)] with y hy
    exact (pow_lt_pow_iff_left₀ (radius_nonneg _ _) hn
      (by decide : 2 ≠ 0)).mp (by simpa only [radius_sq] using hy)

private theorem radius_scale (a x : Fin n → F) {t : F} (ht : 0 ≤ t) :
    radius a (radialScale a t x) = t * radius a x := by
  apply (sq_eq_sq₀ (radius_nonneg _ _) (mul_nonneg ht (radius_nonneg _ _))).mp
  
  rw [radius_sq, mul_pow, radius_sq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [radialScale, mul_pow]

omit [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem scale_scale (a x : Fin n → F) (s t : F) :
    radialScale a s (radialScale a t x) = radialScale a (s * t) x := by
  funext j
  simp [radialScale, mul_assoc]

omit [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem scale_one (a x : Fin n → F) : radialScale a 1 x = x := by
  funext j
  simp [radialScale]

private abbrev base (r : F) : Fin 1 → F := fun _ => r

private theorem base_radius_cont (a : Fin n → F) :
    Continuous (fun x => base (radius a x)) :=
  continuous_pi (fun _ => continuous_radius a)

private theorem definable_radius (a : Fin n → F) {ι : Type*}
    (j : Fin 1 → ι) (q : Fin n → ι) :
    Definable E {z : ι → F | z ∘ j = base (radius a (z ∘ q))} := by
  let p : MvPolynomial ι F :=
    MvPolynomial.X (j 0) ^ 2 - ∑ i, (MvPolynomial.X (q i) - MvPolynomial.C (a i)) ^ 2
  apply dCongr (dAnd (dScalarSection (dLe (.inr 0 : ι ⊕ Fin 1) (.inl (j 0))) 0)
    (dPolynomialEq p))
  intro z
  change z ∘ j = base (radius a (z ∘ q)) ↔ 0 ≤ z (j 0) ∧ MvPolynomial.eval z p = 0
  have he : (z ∘ j = base (radius a (z ∘ q))) ↔ z (j 0) = radius a (z ∘ q) := by
    constructor
    · exact fun h => congrFun h 0
    · intro h
      funext i
      rw [Subsingleton.elim i 0]
      exact h
  rw [he]
  simp only [p, map_sub, map_pow, MvPolynomial.eval_X, map_sum, MvPolynomial.eval_C,
    sub_eq_zero]
  have hsq := radius_sq a (z ∘ q)
  simp only [Function.comp_apply] at hsq
  rw [← hsq]
  constructor
  · intro he
    rw [he]
    exact ⟨radius_nonneg _ _, rfl⟩
  · rintro ⟨hn, he⟩
    exact (sq_eq_sq₀ hn (radius_nonneg _ _)).mp he

private theorem definable_sphere (a : Fin n → F) (r : F) :
    Definable E (sphere a r) :=
  dCongr (dScalarSection (definable_radius (E := E) a (Sum.inr : Fin 1 → Fin n ⊕ Fin 1)
    Sum.inl) r) (fun x => by
      change radius a x = r ↔ base r = base (radius a x)
      exact ⟨fun h => by rw [h], fun h => (congrFun h 0).symm⟩)

/-- One partition piece contains a right neighborhood of zero in the positive line. -/
private theorem partition_near_zero (ho : IsOMinimal E)
    {parts : Set (Set (Fin 1 → F))}
    (hp : Specs.JointGeometry.GEO13_FamilyContinuity.IsDefinablePartition E univ parts) :
    ∃ B ∈ parts, ∃ δ : F, 0 < δ ∧ ∀ r ∈ Ioo 0 δ, base r ∈ B := by
  classical
  by_contra! h
  have hc : ∀ B ∈ parts, {r : F | base r ∈ B}ᶜ ∈ 𝓝[>] (0 : F) := by
    intro B hB
    have hd : Definable₁ E {r : F | base r ∈ B} := by
      apply dCongr (hp.2.1 B hB).2.2
      intro z
      change base (z 0) ∈ B ↔ z ∈ B
      rw [show base (z 0) = z from funext fun i => congrArg z (Subsingleton.elim 0 i)]
    rcases stable_right ho hd 0 with hyes | hno
    · obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hyes
      obtain ⟨r, hr, hn⟩ := h B hB δ hδ
      exact (hn (hsub hr)).elim
    · exact hno
  have hm : (⋂ B ∈ parts, {r : F | base r ∈ B}ᶜ) ∈ 𝓝[>] (0 : F) :=
    (Filter.biInter_mem hp.1).2 hc
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hm
  obtain ⟨r, hr₀, hrδ⟩ := exists_between hδ
  obtain ⟨B, hB, _⟩ := hp.2.2 (base r) (mem_univ _)
  exact (mem_iInter₂.mp (hsub ⟨hr₀, hrδ⟩) B hB.1) hB.2


private abbrev chartTarget (a : Fin n → F) (B : Set (Fin 1 → F)) :=
  {x : (univ : Set (Fin n → F)) | base (radius a x.val) ∈ B}

section Chart
variable {a : Fin n → F} {B : Set (Fin 1 → F)} {P : Set (Fin n → F)}
  (h : cylinder B P ≃ₜ chartTarget a B)

private def chartEval (b : B) (p : P) : Fin n → F :=
  (h ⟨Sum.elim b.val p.val, b.property, p.property⟩).val.val

private def chartPoint (x : chartTarget a B) : P :=
  ⟨(h.symm x).val ∘ Sum.inr, (h.symm x).property.2⟩

private theorem chartEval_radius
    (hb : ∀ z, base (radius a (h z).val.val) = z.val ∘ Sum.inl)
    (b : B) (p : P) : base (radius a (chartEval h b p)) = b.val :=
  hb ⟨Sum.elim b.val p.val, b.property, p.property⟩

private theorem chartPoint_chartEval (b : B) (p : P) :
    chartPoint h (h ⟨Sum.elim b.val p.val, b.property, p.property⟩) = p := by
  simp [chartPoint]

private theorem chartEval_chartPoint
    (hb : ∀ z, base (radius a (h z).val.val) = z.val ∘ Sum.inl)
    (x : chartTarget a B) (b : B) (he : b.val = base (radius a x.val.val)) :
    chartEval h b (chartPoint h x) = x.val.val := by
  have eq : (h.symm x).val ∘ Sum.inl = b.val := by rw [he, ← hb, h.apply_symm_apply]
  unfold chartEval chartPoint
  have hz : (⟨Sum.elim b.val ((h.symm x).val ∘ Sum.inr), b.property, (h.symm x).property.2⟩ :
      cylinder B P) = h.symm x := by
    apply Subtype.ext
    change Sum.elim b.val ((h.symm x).val ∘ Sum.inr) = (h.symm x).val
    rw [← eq, Sum.elim_comp_inl_inr]
  rw [hz, h.apply_symm_apply]

private theorem continuous_chartEval {T : Type*} [TopologicalSpace T]
    {b : T → B} {p : T → P} (cb : Continuous b) (cp : Continuous p) :
    Continuous (fun x => chartEval h (b x) (p x)) := by
  exact continuous_subtype_val.comp (continuous_subtype_val.comp
    (h.continuous.comp ((continuous_join (continuous_subtype_val.comp cb)
      (continuous_subtype_val.comp cp)).subtype_mk _)))

private theorem continuous_chartPoint : Continuous (chartPoint h) := by
  apply Continuous.subtype_mk
  exact continuous_pi (fun j =>
    (continuous_apply (Sum.inr j)).comp (continuous_subtype_val.comp h.symm.continuous))

end Chart

private abbrev punctured (a : Fin n → F) (r : F) : Set (Fin n → F) :=
  {x | radius a x ∈ Ioc 0 r}

private theorem scale_cancel (a x : Fin n → F) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    radialScale a (s / t) (radialScale a (t / s) x) = x := by
  rw [scale_scale, show s / t * (t / s) = 1 by field_simp, scale_one]

private theorem scale_radius (a x : Fin n → F) {s t : F} (hs : 0 < s) (ht : 0 ≤ t)
    (hx : radius a x = s) : radius a (radialScale a (t / s) x) = t := by
  rw [radius_scale a x (div_nonneg ht hs.le), hx, div_mul_cancel₀ _ hs.ne']

private theorem continuous_scale {T : Type*} [TopologicalSpace T]
    (a : Fin n → F) {f : T → F} {g : T → Fin n → F}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => radialScale a (f x) (g x)) := by
  apply continuous_pi
  intro j
  exact continuous_const.add (hf.mul (((continuous_apply j).comp hg).sub continuous_const))

private theorem continuous_apex (a : Fin n → F) {r : F}
    (f : closedBall a r → Fin n → F) (hr : ∀ x, radius a (f x) = radius a x.val)
    (hc : ContinuousOn f {x | 0 < radius a x.val}) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : 0 < radius a x.val
  · exact (hc x hx).continuousAt
      ((isOpen_lt continuous_const ((continuous_radius a).comp continuous_subtype_val)).mem_nhds hx)
  · have hx₀ := le_antisymm (le_of_not_gt hx) (radius_nonneg a x.val)
    have hfx : f x = a := (radius_eq_zero a _).mp ((hr x).trans hx₀)
    rw [ContinuousAt, hfx, tendsto_pi_nhds]
    intro j
    apply tendsto_order.mpr
    constructor
    · intro b hb
      have h : radius a x.val < a j - b := by rw [hx₀]; exact sub_pos.mpr hb
      filter_upwards [(isOpen_lt ((continuous_radius a).comp continuous_subtype_val)
        continuous_const).mem_nhds h] with y hy
      have hh := (abs_le.mp (abs_coord_le_radius a (f y) j)).1
      rw [hr] at hh
      change radius a y.val < a j - b at hy
      linarith
    · intro b hb
      have h : radius a x.val < b - a j := by rw [hx₀]; exact sub_pos.mpr hb
      filter_upwards [(isOpen_lt ((continuous_radius a).comp continuous_subtype_val)
        continuous_const).mem_nhds h] with y hy
      have hh := (abs_le.mp (abs_coord_le_radius a (f y) j)).2
      rw [hr] at hh
      change radius a y.val < b - a j at hy
      linarith

private theorem cone_iff (a : Fin n → F) {r : F} (hr : 0 < r)
    (A : Set (Fin n → F)) (x : punctured a r) :
    x.val ∈ markedCone a r A ↔ radialScale a (r / radius a x.val) x.val ∈ A := by
  have hx : 0 < radius a x.val := x.property.1
  constructor
  · rintro (⟨he, _⟩ | ⟨t, ht, y, hy, he⟩)
    · exact (hx.ne' ((radius_eq_zero a _).mpr he)).elim
    · have ht' : radius a x.val = t * r := by
        rw [← he, radius_scale a y ht.1.le, (show radius a y = r from hy.1)]
      have htr : radius a x.val / r = t := by
        apply (div_eq_iff hr.ne').mpr ht'
      rw [← htr] at he
      nth_rw 2 [← he]
      rw [scale_cancel a y hr.ne' hx.ne']
      exact hy.2
  · intro h
    have hs := scale_radius a x.val hx hr.le rfl
    exact Or.inr ⟨radius a x.val / r,
      ⟨div_pos hx hr, (div_le_one hr).mpr x.property.2⟩,
      radialScale a (r / radius a x.val) x.val, ⟨hs, h⟩,
      scale_cancel a x.val hx.ne' hr.ne'⟩

private theorem continuous_extend {a : Fin n → F} {r : F}
    {f : closedBall a r → Fin n → F} {g : punctured a r → Fin n → F}
    (hg : Continuous g) (hfg : ∀ x : punctured a r, f ⟨x.val, x.property.2⟩ = g x) :
    ContinuousOn f {x | 0 < radius a x.val} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let p (x : {x : closedBall a r | 0 < radius a x.val}) : punctured a r :=
    ⟨x.val.val, x.property, x.val.property⟩
  have hp : Continuous p := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact (hg.comp hp).congr (fun x => (hfg (p x)).symm)

private theorem definable_point {ι : Type*} [Finite ι] (a : ι → F) :
    Definable E {x | x = a} := by
  have hd (i : ι) : Definable E {x | x i = a i} := by
    apply dCongr (dScalarSection (dPolynomialEq (MvPolynomial.X (.inl i : ι ⊕ Fin 1) -
      MvPolynomial.X (.inr 0))) (a i))
    intro x
    simp only [map_sub, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
  apply dCongr (dFiniteAll hd)
  intro x
  simp [funext_iff]

/-- Two points in chart fibers correspond when they share a model coordinate. -/
private theorem definable_chartTransition {a : Fin n → F}
    {B : Set (Fin 1 → F)} {P : Set (Fin n → F)} (h : cylinder B P ≃ₜ chartTarget a B)
    (hd : DefinableMap E (fun z => (h z).val.val))
    {ι : Type*} (r s : Fin 1 → ι) (x y : Fin n → ι) :
    Definable E {z : ι → F | ∃ z₀ z₁ : cylinder B P,
      z₀.val = Sum.elim (z ∘ r) (z₁.val ∘ Sum.inr) ∧
      z₁.val ∘ Sum.inl = z ∘ s ∧
      (h z₀).val.val = z ∘ x ∧ (h z₁).val.val = z ∘ y} := by
  let coord (b : Fin 1 → ι) (p : Fin n → ι) :
      (Fin 1 ⊕ Fin n) ⊕ Fin n → ι ⊕ Fin n :=
    Sum.elim (Sum.elim (Sum.inl ∘ b) Sum.inr) (Sum.inl ∘ p)
  apply dCongr (dEx (dAnd (dPull hd (coord r x)) (dPull hd (coord s y))))
  intro z
  change _ ↔ ∃ w : Fin n → F, Sum.elim z w ∘ coord r x ∈ graph (fun q => (h q).val.val) ∧
    Sum.elim z w ∘ coord s y ∈ graph (fun q => (h q).val.val)
  have eq (b : Fin 1 → ι) (p : Fin n → ι) (w : Fin n → F) :
      Sum.elim z w ∘ coord b p = Sum.elim (Sum.elim (z ∘ b) w) (z ∘ p) := by
    funext j
    rcases j with (j | j) | j <;> rfl
  simp only [eq, mem_graph_iff]
  constructor
  · rintro ⟨z₀, z₁, h₀, h₁, hx, hy⟩
    have h₂ : z₁.val = Sum.elim (z ∘ s) (z₁.val ∘ Sum.inr) := by
      rw [← h₁, Sum.elim_comp_inl_inr]
    refine ⟨z₁.val ∘ Sum.inr, ⟨h₀ ▸ z₀.property, ?_⟩, ⟨h₂ ▸ z₁.property, ?_⟩⟩
    · exact (congrArg (fun q : cylinder B P => (h q).val.val) (Subtype.ext h₀.symm)).trans hx
    · exact (congrArg (fun q : cylinder B P => (h q).val.val) (Subtype.ext h₂.symm)).trans hy
  · rintro ⟨w, ⟨h₀, hx⟩, ⟨h₁, hy⟩⟩
    exact ⟨⟨_, h₀⟩, ⟨_, h₁⟩, rfl, rfl, hx, hy⟩

private theorem chartTransition_iff {a : Fin n → F}
    {B : Set (Fin 1 → F)} {P : Set (Fin n → F)} (h : cylinder B P ≃ₜ chartTarget a B)
    (hb : ∀ z, base (radius a (h z).val.val) = z.val ∘ Sum.inl)
    (x : chartTarget a B) (b c : B) (hx : b.val = base (radius a x.val.val))
    (y : Fin n → F) :
    (∃ z₀ z₁ : cylinder B P,
      z₀.val = Sum.elim b.val (z₁.val ∘ Sum.inr) ∧ z₁.val ∘ Sum.inl = c.val ∧
      (h z₀).val.val = x.val.val ∧ (h z₁).val.val = y) ↔
      chartEval h c (chartPoint h x) = y := by
  constructor
  · rintro ⟨z₀, z₁, h₀, h₁, hz, hy⟩
    have hx' : h z₀ = x := Subtype.ext (Subtype.ext hz)
    have hc : (⟨Sum.elim c.val (chartPoint h x).val, c.property, (chartPoint h x).property⟩ : cylinder B P) = z₁ := by
      apply Subtype.ext
      have he := congrArg (fun z : cylinder B P => z.val ∘ Sum.inr) (h.symm_apply_apply z₀)
      rw [hx'] at he
      have hp : (chartPoint h x).val = z₁.val ∘ Sum.inr := by rw [chartPoint, Subtype.coe_mk, he, h₀]; rfl
      change Sum.elim c.val (chartPoint h x).val = z₁.val
      rw [hp, ← h₁, Sum.elim_comp_inl_inr]
    simpa only [chartEval, hc] using hy
  · intro hy
    exact ⟨⟨Sum.elim b.val (chartPoint h x).val, b.property, (chartPoint h x).property⟩,
      ⟨Sum.elim c.val (chartPoint h x).val, c.property, (chartPoint h x).property⟩,
      rfl, rfl, chartEval_chartPoint h hb x b hx, hy⟩

section Transport
variable {a : Fin n → F} {A : Fin k → Set (Fin n → F)} {B : Set (Fin 1 → F)}
  {P : Set (Fin n → F)} {marks : Fin k → Set (Fin n → F)}
  (h : cylinder B P ≃ₜ chartTarget a B)
  (hb : ∀ z, base (radius a (h z).val.val) = z.val ∘ Sum.inl)
  (hm : ∀ i z, z.val ∘ Sum.inr ∈ marks i ↔ (h z).val.val ∈ A i)

private def inChart (x : Fin n → F) (hx : base (radius a x) ∈ B) : chartTarget a B :=
  ⟨⟨x, mem_univ x⟩, hx⟩

include hb in
private theorem chartPoint_of_eval (b : B) (p : P) :
    chartPoint h (inChart (chartEval h b p) ((chartEval_radius h hb b p).symm ▸ b.property)) =
      p := by
  have he : inChart (chartEval h b p) ((chartEval_radius h hb b p).symm ▸ b.property) =
      h ⟨Sum.elim b.val p.val, b.property, p.property⟩ := rfl
  rw [he, chartPoint_chartEval]

include hm in
private theorem chartPoint_mark (x : chartTarget a B) (i : Fin k) :
    (chartPoint h x).val ∈ marks i ↔ x.val.val ∈ A i := by
  simpa only [chartPoint, h.apply_symm_apply] using hm i (h.symm x)

include hm in
private theorem chartEval_mark (b : B) (p : P) (i : Fin k) :
    p.val ∈ marks i ↔ chartEval h b p ∈ A i :=
  hm i ⟨Sum.elim b.val p.val, b.property, p.property⟩

include hb hm in
private theorem sphere_homeomorph (hd : DefinableMap E (fun z => (h z).val.val))
    {s t : F} (hs : base s ∈ B) (ht : base t ∈ B) :
    ∃ f : sphere a s ≃ₜ sphere a t, DefinableMap E (fun x => (f x).val) ∧
      ∀ i x, x.val ∈ A i ↔ (f x).val ∈ A i := by
  let move (s t : F) (hs : base s ∈ B) (ht : base t ∈ B) (x : sphere a s) : sphere a t :=
    ⟨chartEval h ⟨base t, ht⟩ (chartPoint h (inChart x.val (x.property.symm ▸ hs))),
      congrFun (chartEval_radius h hb _ _) 0⟩
  have hmove (s t : F) (hs : base s ∈ B) (ht : base t ∈ B) :
      Continuous (move s t hs ht) := by
    apply Continuous.subtype_mk
    apply continuous_chartEval h continuous_const
    exact (continuous_chartPoint h).comp
      ((continuous_subtype_val.subtype_mk _).subtype_mk _)
  have hcancel (s t : F) (hs : base s ∈ B) (ht : base t ∈ B) (x : sphere a s) :
      move t s ht hs (move s t hs ht x) = x := by
    apply Subtype.ext
    change chartEval h ⟨base s, hs⟩
      (chartPoint h (inChart (chartEval h ⟨base t, ht⟩
        (chartPoint h (inChart x.val _))) _)) = x.val
    rw [chartPoint_of_eval h hb]
    exact chartEval_chartPoint h hb _ _ (congrArg base x.property.symm)
  let f : sphere a s ≃ₜ sphere a t :=
    ⟨⟨move s t hs ht, move t s ht hs, hcancel s t hs ht, hcancel t s ht hs⟩,
      hmove s t hs ht, hmove t s ht hs⟩
  refine ⟨f, ?_, fun i x => (chartPoint_mark h hm (inChart x.val _) i).symm.trans
    (chartEval_mark h hm ⟨base t, ht⟩ _ i)⟩
  let I := Fin n ⊕ Fin n
  have hrel := dScalarSection (dScalarSection (definable_chartTransition h hd
    (fun j => Sum.inl (Sum.inr j) : Fin 1 → (I ⊕ Fin 1) ⊕ Fin 1)
    Sum.inr (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl ∘ Sum.inr)) t) s
  apply dCongr (dAnd (dPull (definable_sphere (E := E) a s) (Sum.inl : Fin n → I)) hrel)
  intro z
  change (z ∈ graph (fun x => (f x).val)) ↔ _
  rw [show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) from (Sum.elim_comp_inl_inr z).symm,
    mem_graph_iff]
  change (∃ hx : z ∘ Sum.inl ∈ sphere a s, (move s t hs ht ⟨_, hx⟩).val = z ∘ Sum.inr) ↔
    z ∘ Sum.inl ∈ sphere a s ∧ _
  constructor
  · rintro ⟨hx, he⟩
    refine ⟨hx, ?_⟩
    exact (chartTransition_iff h hb (inChart (z ∘ Sum.inl) (hx.symm ▸ hs))
      ⟨base s, hs⟩ ⟨base t, ht⟩ (congrArg base hx.symm) _).mpr he
  · rintro ⟨hx, hz⟩
    exact ⟨hx, (chartTransition_iff h hb (inChart (z ∘ Sum.inl) (hx.symm ▸ hs))
      ⟨base s, hs⟩ ⟨base t, ht⟩ (congrArg base hx.symm) _).mp hz⟩

end Transport

/-- The graph on the punctured ball is defined using the normalized point on the reference sphere. -/
private theorem definable_puncture {a : Fin n → F} {r : F}
    {B : Set (Fin 1 → F)} {P : Set (Fin n → F)}
    (h : cylinder B P ≃ₜ chartTarget a B) (hd : DefinableMap E (fun z => (h z).val.val)) :
    Definable E {z : Fin n ⊕ Fin n → F | ∃ (s : Fin 1 → F) (y₀ : Fin n → F),
      s = base (radius a (z ∘ Sum.inl)) ∧ s 0 ∈ Ioc 0 r ∧
      (∀ j, s 0 * (y₀ j - a j) = r * (z (Sum.inl j) - a j)) ∧
      ∃ z₀ z₁ : cylinder B P,
        z₀.val = Sum.elim (base r) (z₁.val ∘ Sum.inr) ∧ z₁.val ∘ Sum.inl = s ∧
        (h z₀).val.val = y₀ ∧ (h z₁).val.val = z ∘ Sum.inr} := by
  let I := ((Fin n ⊕ Fin n) ⊕ Fin 1) ⊕ Fin n
  let s : Fin 1 → I := Sum.inl ∘ Sum.inr
  let x : Fin n → I := Sum.inl ∘ Sum.inl ∘ Sum.inl
  let y : Fin n → I := Sum.inl ∘ Sum.inl ∘ Sum.inr
  let p : Fin n → I := Sum.inr
  have hb := dAnd (E := E) (dScalarSection (dLt (.inr 0 : I ⊕ Fin 1) (.inl (s 0))) 0)
    (dScalarSection (dLe (.inl (s 0) : I ⊕ Fin 1) (.inr 0)) r)
  have hscale := dFiniteAll (E := E) (fun j : Fin n => dPolynomialEq
    (MvPolynomial.X (s 0) * (MvPolynomial.X (p j) - MvPolynomial.C (a j)) -
      MvPolynomial.C r * (MvPolynomial.X (x j) - MvPolynomial.C (a j))))
  have htrans := dScalarSection (definable_chartTransition h hd
    (Sum.inr : Fin 1 → I ⊕ Fin 1) (Sum.inl ∘ s) (Sum.inl ∘ p) (Sum.inl ∘ y)) r
  apply dCongr (dEx (dEx (dAnd (definable_radius a s x) (dAnd hb (dAnd hscale htrans)))))
  intro z
  simp only [I, s, x, y, p, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero]
  rfl

private theorem scaled_iff {a x y : Fin n → F} {r s : F} (hs : s ≠ 0) :
    (∀ j, s * (y j - a j) = r * (x j - a j)) ↔ y = radialScale a (r / s) x := by
  have he (j : Fin n) : s * (radialScale a (r / s) x j - a j) = r * (x j - a j) := by
    simp only [radialScale, add_sub_cancel_left]
    rw [← mul_assoc, mul_comm s, div_mul_cancel₀ _ hs]
  constructor
  · intro h
    funext j
    have hj := mul_left_cancel₀ hs ((h j).trans (he j).symm)
    exact sub_left_inj.mp hj
  · rintro rfl
    exact he

section Ball
variable {a : Fin n → F} {A : Fin k → Set (Fin n → F)} {B : Set (Fin 1 → F)}
  {P : Set (Fin n → F)} {marks : Fin k → Set (Fin n → F)}
  (h : cylinder B P ≃ₜ chartTarget a B)
  (hb : ∀ z, base (radius a (h z).val.val) = z.val ∘ Sum.inl)
  (hm : ∀ i z, z.val ∘ Sum.inr ∈ marks i ↔ (h z).val.val ∈ A i)

include hb hm in
private theorem ball_homeomorph (hd : DefinableMap E (fun z => (h z).val.val))
    {r : F} (hr : 0 < r) (hB : ∀ s ∈ Ioc 0 r, base s ∈ B) :
    ∃ f : closedBall a r ≃ₜ closedBall a r,
      DefinableMap E (fun x => (f x).val) ∧
      (∀ x, radius a (f x).val = radius a x.val) ∧
      (∀ x, x.val = a → (f x).val = a) ∧
      (∀ i x, x.val ∈ markedCone a r (A i) ↔ (f x).val ∈ A i) := by
  classical
  let S := punctured a r
  let s (x : S) := radius a x.val
  let bs (x : S) : B := ⟨base (s x), hB _ x.property⟩
  let br : B := ⟨base r, hB _ ⟨hr, le_rfl⟩⟩
  let norm (x : S) := radialScale a (r / s x) x.val
  have hn (x : S) : radius a (norm x) = r := scale_radius a x.val x.property.1 hr.le rfl
  let xU (x : S) := inChart x.val (bs x).property
  let nU (x : S) := inChart (norm x) (by rw [hn]; exact br.property)
  -- Move the normalized point from the reference sphere back to the input radius.
  let f₀ (x : S) := chartEval h (bs x) (chartPoint h (nU x))
  let y₀ (x : S) := chartEval h br (chartPoint h (xU x))
  have hf₀ (x : S) : radius a (f₀ x) = s x := congrFun (chartEval_radius h hb _ _) 0
  have hy₀ (x : S) : radius a (y₀ x) = r := congrFun (chartEval_radius h hb _ _) 0
  -- Move to the reference sphere first, then dilate back to the input radius.
  let g₀ (x : S) := radialScale a (s x / r) (y₀ x)
  have hg₀ (x : S) : radius a (g₀ x) = s x := scale_radius a (y₀ x) hr x.property.1.le (hy₀ x)
  let fp (x : S) : S := ⟨f₀ x, by change radius a (f₀ x) ∈ Ioc 0 r; rw [hf₀]; exact x.property⟩
  let gp (x : S) : S := ⟨g₀ x, by change radius a (g₀ x) ∈ Ioc 0 r; rw [hg₀]; exact x.property⟩
  have efs (x : S) : bs (fp x) = bs x := Subtype.ext (congrArg base (hf₀ x))
  have egs (x : S) : bs (gp x) = bs x := Subtype.ext (congrArg base (hg₀ x))
  have hleft (x : S) : gp (fp x) = x := by
    apply Subtype.ext
    change radialScale a (radius a (f₀ x) / r)
      (chartEval h br (chartPoint h (inChart (chartEval h (bs x) (chartPoint h (nU x))) _))) = x.val
    rw [hf₀, chartPoint_of_eval h hb]
    have he : chartEval h br (chartPoint h (nU x)) = norm x :=
      chartEval_chartPoint h hb _ _ (congrArg base (hn x).symm)
    rw [he]
    exact scale_cancel a x.val x.property.1.ne' hr.ne'
  have hng (x : S) : norm (gp x) = y₀ x := by
    change radialScale a (r / radius a (g₀ x)) (radialScale a (s x / r) (y₀ x)) = y₀ x
    rw [hg₀]
    exact scale_cancel a (y₀ x) hr.ne' x.property.1.ne'
  have hright (x : S) : fp (gp x) = x := by
    apply Subtype.ext
    have he : nU (gp x) = inChart (y₀ x) (by rw [hy₀]; exact br.property) :=
      Subtype.ext (Subtype.ext (hng x))
    change chartEval h (bs (gp x)) (chartPoint h (nU (gp x))) = x.val
    rw [egs, he]
    change chartEval h (bs x)
      (chartPoint h (inChart (chartEval h br (chartPoint h (xU x))) _)) = x.val
    rw [chartPoint_of_eval h hb]
    exact chartEval_chartPoint h hb _ _ rfl
  have cs : Continuous s := (continuous_radius a).comp continuous_subtype_val
  have cbs : Continuous bs := (continuous_pi (fun _ => cs)).subtype_mk _
  have cx : Continuous xU := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have cn : Continuous norm := continuous_scale a
    (continuous_const.div cs (fun x => x.property.1.ne')) continuous_subtype_val
  have cnU : Continuous nU := (cn.subtype_mk _).subtype_mk _
  have cf₀ : Continuous f₀ :=
    continuous_chartEval h cbs ((continuous_chartPoint h).comp cnU)
  have cg₀ : Continuous g₀ := continuous_scale a (cs.div_const r)
    (continuous_chartEval h continuous_const ((continuous_chartPoint h).comp cx))
  let center : closedBall a r := ⟨a, by
    change radius a a ≤ r
    rw [(radius_eq_zero a a).mpr rfl]
    exact hr.le⟩
  let extend (p : S → S) (x : closedBall a r) : closedBall a r :=
    if hx : 0 < radius a x.val then ⟨(p ⟨x.val, hx, x.property⟩).val,
      (p ⟨x.val, hx, x.property⟩).property.2⟩ else center
  have extend_pos (p : S → S) (x : S) :
      extend p ⟨x.val, x.property.2⟩ = ⟨(p x).val, (p x).property.2⟩ := by
    simp [extend, x.property.1]
  have extend_radius (p : S → S) (hp : ∀ x, radius a (p x).val = radius a x.val)
      (x : closedBall a r) : radius a (extend p x).val = radius a x.val := by
    unfold extend
    split
    · exact hp _
    · rename_i hx
      change radius a a = radius a x.val
      rw [(radius_eq_zero a a).mpr rfl]
      exact (le_antisymm (le_of_not_gt hx) (radius_nonneg _ _)).symm
  have extend_inv (p q : S → S) (hp : ∀ x, q (p x) = x) (x : closedBall a r) :
      extend q (extend p x) = x := by
    by_cases hx : 0 < radius a x.val
    · let z : S := ⟨x.val, hx, x.property⟩
      change extend q (extend p ⟨z.val, z.property.2⟩) = x
      rw [extend_pos, extend_pos, hp]
    · have hx' := (radius_eq_zero a _).mp (le_antisymm (le_of_not_gt hx) (radius_nonneg _ _))
      have hc : x = center := Subtype.ext hx'
      subst x
      simp [extend, center, (radius_eq_zero a a).mpr rfl]
  have extend_cont (p : S → S) (hp : ∀ x, radius a (p x).val = radius a x.val)
      (hc : Continuous (fun x => (p x).val)) : Continuous (extend p) := by
    apply Continuous.subtype_mk
    apply continuous_apex a _ (extend_radius p hp)
    exact continuous_extend hc (fun x => congrArg Subtype.val (extend_pos p x))
  let f : closedBall a r ≃ₜ closedBall a r :=
    ⟨⟨extend fp, extend gp, extend_inv fp gp hleft, extend_inv gp fp hright⟩,
      extend_cont fp hf₀ cf₀, extend_cont gp hg₀ cg₀⟩
  refine ⟨f, ?_, extend_radius fp hf₀, ?_, ?_⟩
  · let := E.interpretation
    apply dCongr ((definable_point (E := E) (Sum.elim a a)).union
      (definable_puncture h hd (r := r)))
    intro z
    change (z ∈ graph (fun x => (f x).val)) ↔ _
    rw [show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) from (Sum.elim_comp_inl_inr z).symm,
      mem_graph_iff]
    let x := z ∘ Sum.inl
    let y := z ∘ Sum.inr
    change (∃ hx : x ∈ closedBall a r, (extend fp ⟨x, hx⟩).val = y) ↔
      Sum.elim x y = Sum.elim a a ∨ ∃ (b : Fin 1 → F) (w : Fin n → F),
        b = base (radius a x) ∧ b 0 ∈ Ioc 0 r ∧
        (∀ j, b 0 * (w j - a j) = r * (x j - a j)) ∧
        ∃ z₀ z₁ : cylinder B P,
          z₀.val = Sum.elim (base r) (z₁.val ∘ Sum.inr) ∧ z₁.val ∘ Sum.inl = b ∧
          (h z₀).val.val = w ∧ (h z₁).val.val = y
    constructor
    · rintro ⟨hx, hy⟩
      by_cases hp : 0 < radius a x
      · let q : S := ⟨x, hp, hx⟩
        refine Or.inr ⟨base (s q), norm q, rfl, q.property, (scaled_iff hp.ne').mpr rfl, ?_⟩
        apply (chartTransition_iff h hb (nU q) br (bs q) (congrArg base (hn q).symm) y).mpr
        have he := congrArg Subtype.val (extend_pos fp q)
        exact he.symm.trans hy
      · have he := (radius_eq_zero a x).mp (le_antisymm (le_of_not_gt hp) (radius_nonneg _ _))
        have he' : a = y := by simpa [extend, hp, center] using hy
        exact Or.inl (congrArg₂ Sum.elim he he'.symm)
    · rintro (he | ⟨b, w, rfl, hq, hw, ht⟩)
      · have hx : x = a := congrArg (fun z => z ∘ Sum.inl) he
        have hy : y = a := congrArg (fun z => z ∘ Sum.inr) he
        have hxB : x ∈ closedBall a r := hx.symm ▸ center.property
        refine ⟨hxB, ?_⟩
        rw [show (⟨x, hxB⟩ : closedBall a r) = center from Subtype.ext hx]
        simpa [extend, center, (radius_eq_zero a a).mpr rfl] using hy.symm
      · let q : S := ⟨x, hq⟩
        have hw' : w = norm q := (scaled_iff hq.1.ne').mp hw
        subst w
        refine ⟨q.property.2, ?_⟩
        rw [extend_pos fp q]
        exact (chartTransition_iff h hb (nU q) br (bs q) (congrArg base (hn q).symm) y).mp ht
  · intro x hx
    exact (radius_eq_zero a _).mp ((extend_radius fp hf₀ x).trans ((radius_eq_zero a _).mpr hx))
  · intro i x
    by_cases hx : 0 < radius a x.val
    · let q : S := ⟨x.val, hx, x.property⟩
      change q.val ∈ markedCone a r (A i) ↔ (extend fp ⟨q.val, q.property.2⟩).val ∈ A i
      rw [extend_pos fp q]
      exact (cone_iff a hr (A i) q).trans
        ((chartPoint_mark h hm (nU q) i).symm.trans (chartEval_mark h hm (bs q) _ i))
    · have hx' := (radius_eq_zero a _).mp (le_antisymm (le_of_not_gt hx) (radius_nonneg _ _))
      change x.val ∈ markedCone a r (A i) ↔ (extend fp x).val ∈ A i
      rw [show x = center from Subtype.ext hx']
      have he : radius a a = 0 := (radius_eq_zero a a).mpr rfl
      simp only [extend, center, he, lt_irrefl, ↓reduceDIte, markedCone, mem_ofPred_eq,
        true_and]
      exact ⟨fun hcone => hcone.elim id (by
        rintro ⟨t, ht, y, hy, hya⟩
        have hpos : 0 < radius a (radialScale a t y) := by
          rw [radius_scale a y ht.1.le, (show radius a y = r from hy.1)]
          exact mul_pos ht.1 hr
        exact (hpos.ne' ((radius_eq_zero a _).mpr hya)).elim), Or.inl⟩

end Ball

theorem radial_conical : radialConicalStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E ho n k a A hA
  let f (x : (univ : Set (Fin n → F))) := base (radius a x.val)
  have hf : DefinableMap E f := by
    apply dCongr (definable_radius (E := E) a (Sum.inr : Fin 1 → Fin n ⊕ Fin 1) Sum.inl)
    intro z
    constructor
    · rintro ⟨x, hx, hy⟩
      simpa [hx] using hy
    · intro hz
      exact ⟨⟨z ∘ Sum.inl, mem_univ _⟩, rfl, hz⟩
  have hU {ι : Type} : Definable E (univ : Set (ι → F)) := by
    let := E.interpretation
    exact Set.definable_univ
  obtain ⟨parts, hp, hcharts⟩ := JointGeometry.GEO13_C05_03.compatible_hardt_map E ho
    univ univ f A hU hU hf (fun _ => mem_univ _) (fun i => ⟨hA i, subset_univ _⟩)
    ((base_radius_cont a).comp continuous_subtype_val)
  obtain ⟨B, hB, δ, hδ, hI⟩ := partition_near_zero ho hp
  obtain ⟨r, hr, hrδ⟩ := exists_between hδ
  have hrB (s : F) (hs : s ∈ Ioc 0 r) : base s ∈ B := hI s ⟨hs.1, hs.2.trans_lt hrδ⟩
  obtain ⟨P, marks, _, _, h, hd, hb, hm⟩ := hcharts B hB
  refine ⟨r, hr, ball_homeomorph h hb hm hd hr hrB, ?_⟩
  intro s t hs hs' ht ht'
  exact sphere_homeomorph h hb hm hd (hrB s ⟨hs, hs'⟩) (hrB t ⟨ht, ht'⟩)

theorem semialgebraic_radial_conical : semialgebraicRadialConicalStatement.{u} := by
  intro F _ _ _ _ n k a A hA
  open JointGeometry.GEO13_Pure in
  obtain ⟨r, hr, ⟨h, hd, hh, hc, hm⟩, hs⟩ := radial_conical (pureExpansion F) (pureIsOMinimal F)
    a A (fun i => (definableIffSemialgebraic _).mpr (hA i))
  refine ⟨r, hr, ⟨h, (JointGeometry.GEO13_Pure.definableMapIffSemialgebraicMap _).mp hd,
    hh, hc, hm⟩, ?_⟩
  intro s t hs₀ hs₁ ht₀ ht₁
  obtain ⟨g, hg, hg'⟩ := hs s t hs₀ hs₁ ht₀ ht₁
  exact ⟨g, (JointGeometry.GEO13_Pure.definableMapIffSemialgebraicMap _).mp hg, hg'⟩

end
end JointGeometry.GEO13_C05_04
