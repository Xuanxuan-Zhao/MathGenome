import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTMeshLaws
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_01
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory
noncomputable section
namespace A056.OT
namespace Mesh

private lemma push {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (γ : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : Measurable f) (hg : Measurable g) :
    (γ.map f).map g = γ.map (g ∘ f) :=
  ProbabilityMeasure.toMeasure_injective (Measure.map_map hg hf)

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
  [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}
  {I : Type}

private lemma cost (γ : ProbabilityMeasure (I → X)) (i j : I) (μ ν : Pp X p hp)
    (hi : γ.map (fun x => x i) = μ.law) (hj : γ.map (fun x => x j) = ν.law) :
    Integrable (fun x => dist (x i) (x j) ^ p) γ.toMeasure ∧
    Wp μ ν ^ p ≤ (∫ x, dist (x i) (x j) ^ p ∂γ.toMeasure) ∧
    (IsPowerOptimal μ ν (γ.map (fun x => (x i,x j))) ↔
      (∫ x, dist (x i) (x j) ^ p ∂γ.toMeasure) = Wp μ ν ^ p) := by
  let f : (I → X) → X × X := fun x => (x i,x j)
  have hf : Measurable f := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have h : γ.map f ∈ couplings μ.law ν.law :=
    ⟨(push γ hf measurable_fst).trans hi, (push γ hf measurable_snd).trans hj⟩
  have hm := couplingMoment hp μ.2 ν.2 h
  rw [ProbabilityMeasure.toMeasure_map] at hm
  have e := planCost_power (μ := μ) (ν := ν) h
  rw [ProbabilityMeasure.toMeasure_map, MeasureTheory.integral_map hf.aemeasurable
    hm.aestronglyMeasurable] at e
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable).mp hm, ?_, ?_⟩
  · apply EReal.coe_le_coe_iff.mp
    rw [wp_rpow, ← show planCost (powerCost p) (γ.map f) =
      ((∫ x, dist (x i) (x j) ^ p ∂γ.toMeasure) : ℝ) from e]
    exact iInf₂_le _ h
  · constructor
    · intro ho
      apply EReal.coe_injective
      rw [wp_rpow, ← ho.2]
      exact e.symm
    · intro he
      exact ⟨h, e.trans ((congrArg Real.toEReal he).trans (wp_rpow μ ν))⟩

private lemma point {a b u v w : ℝ} (h : 1 < p) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : w ≤ u + v) :
    w ^ p ≤ a * (u ^ p / a ^ p) + b * (v ^ p / b ^ p) ∧
    (w ^ p = a * (u ^ p / a ^ p) + b * (v ^ p / b ^ p) →
      w = u + v ∧ u = a * w) := by
  rw [← Real.div_rpow hu ha.le, ← Real.div_rpow hv hb.le]
  have eu : a * (u / a) = u := by field_simp
  have ev : b * (v / b) = v := by field_simp
  have U : u / a ∈ Set.Ici (0 : ℝ) := div_nonneg hu ha.le
  have V : v / b ∈ Set.Ici (0 : ℝ) := div_nonneg hv hb.le
  have c := strictConvexOn_rpow h
  have l := c.convexOn.2 U V ha.le hb.le hab
  simp only [smul_eq_mul, eu, ev] at l
  have r := Real.rpow_le_rpow hw ht (zero_le_one.trans h.le)
  refine ⟨r.trans l, fun he => ?_⟩
  have eq : w = u + v := le_antisymm ht
    ((Real.rpow_le_rpow_iff (add_nonneg hu hv) hw (zero_lt_one.trans h)).mp (l.trans he.ge))
  have same : u / a = v / b := by
    by_contra ne
    have lt := c.2 U V ne ha hb hab
    simp only [smul_eq_mul, eu, ev] at lt
    exact (r.trans_lt lt).ne he
  refine ⟨eq, ?_⟩
  have ew : w = u / a := by
    calc
      w = a * (u / a) + b * (v / b) := by rw [eu, ev, eq]
      _ = u / a := by rw [← same, ← add_mul, hab, one_mul]
  rw [ew, eu]

variable {S : Finset unitInterval} {μ : unitInterval → Pp X p hp}

private lemma triple (h : 1 < p)
    (geo : ∀ s t : unitInterval, Wp (μ s) (μ t) =
      |(s : ℝ) - (t : ℝ)| * Wp (μ 0) (μ 1))
    (γ : ProbabilityMeasure (↥S → X)) (i j k : ↥S)
    (hi : γ.map (fun x => x i) = (μ i.val).law)
    (hj : γ.map (fun x => x j) = (μ j.val).law)
    (hk : γ.map (fun x => x k) = (μ k.val).law)
    (ij : i < j) (jk : j < k)
    (u : IsPowerOptimal (μ i.val) (μ j.val) (γ.map (fun x => (x i,x j))))
    (v : IsPowerOptimal (μ j.val) (μ k.val) (γ.map (fun x => (x j,x k)))) :
    IsPowerOptimal (μ i.val) (μ k.val) (γ.map (fun x => (x i,x k))) ∧
    ∀ᵐ x ∂γ.toMeasure, dist (x i) (x k) = dist (x i) (x j) + dist (x j) (x k) ∧
      dist (x i) (x j) = ((j.val : ℝ) - i.val) / ((k.val : ℝ) - i.val) *
        dist (x i) (x k) := by
  let a := ((j.val : ℝ) - i.val) / ((k.val : ℝ) - i.val)
  let b := ((k.val : ℝ) - j.val) / ((k.val : ℝ) - i.val)
  have ij' : (i.val : ℝ) < j.val := ij
  have jk' : (j.val : ℝ) < k.val := jk
  have ik' := ij'.trans jk'
  have d := sub_pos.mpr ik'
  have ha : 0 < a := div_pos (sub_pos.mpr ij') d
  have hb : 0 < b := div_pos (sub_pos.mpr jk') d
  have hab : a + b = 1 := by
    unfold a b
    rw [← add_div, div_eq_iff d.ne']
    ring
  let L := Wp (μ i.val) (μ k.val)
  have hl : 0 ≤ L := wp_nonneg _ _
  have ea : Wp (μ i.val) (μ j.val) = a * L := by
    unfold a L
    rw [geo i.val j.val, geo i.val k.val, abs_sub_comm, abs_of_pos (sub_pos.mpr ij'),
      abs_sub_comm, abs_of_pos d, ← mul_assoc, div_mul_cancel₀ _ d.ne']
  have eb : Wp (μ j.val) (μ k.val) = b * L := by
    unfold b L
    rw [geo j.val k.val, geo i.val k.val, abs_sub_comm, abs_of_pos (sub_pos.mpr jk'),
      abs_sub_comm, abs_of_pos d, ← mul_assoc, div_mul_cancel₀ _ d.ne']
  obtain ⟨iu,_,ou⟩ := cost γ i j (μ i.val) (μ j.val) hi hj
  obtain ⟨iv,_,ov⟩ := cost γ j k (μ j.val) (μ k.val) hj hk
  obtain ⟨iw,low,ow⟩ := cost γ i k (μ i.val) (μ k.val) hi hk
  let G := fun x : ↥S → X => a * (dist (x i) (x j) ^ p / a ^ p) +
      b * (dist (x j) (x k) ^ p / b ^ p)
  have g₁ := (iu.div_const (a ^ p)).const_mul a
  have g₂ := (iv.div_const (b ^ p)).const_mul b
  have eg : (∫ x, G x ∂γ.toMeasure) = L ^ p := by
    unfold G
    rw [MeasureTheory.integral_add g₁ g₂, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, integral_div,
      integral_div, ou.mp u, ov.mp v, ea, eb, Real.mul_rpow ha.le hl, Real.mul_rpow hb.le hl,
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ha p).ne',
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hb p).ne', ← add_mul, hab, one_mul]
  have bound (x : ↥S → X) := point h ha hb hab dist_nonneg dist_nonneg dist_nonneg
    (dist_triangle (x i) (x j) (x k))
  have le : (fun x => dist (x i) (x k) ^ p) ≤ᵐ[γ.toMeasure] G :=
    Filter.Eventually.of_forall fun x => (bound x).1
  have ig : Integrable G γ.toMeasure := g₁.add g₂
  have eq := le_antisymm (MeasureTheory.integral_mono_ae iw ig le) (eg.le.trans low)
  refine ⟨ow.mpr (eq.trans eg), ?_⟩
  filter_upwards [(integral_eq_iff_of_ae_le iw ig le).mp eq] with x hx
  exact (bound x).2 hx

private lemma push_id {A : Type*} [MeasurableSpace A] (γ : ProbabilityMeasure A) :
    γ.map id = γ :=
  ProbabilityMeasure.toMeasure_injective Measure.map_id

private lemma extendLaw (γ : ProbabilityMeasure (↥S → X)) (m a : ↥S) (ne : m ≠ a)
    (hm : γ.map (fun x => x m) = (μ m.val).law) :
    ∃ δ : ProbabilityMeasure (↥S → X),
      (∀ i, i ≠ a → δ.map (fun x => x i) = γ.map (fun x => x i)) ∧
      (∀ i j, i ≠ a → j ≠ a → δ.map (fun x => (x i,x j)) = γ.map (fun x => (x i,x j))) ∧
      δ.map (fun x => x a) = (μ a.val).law ∧
      IsPowerOptimal (μ m.val) (μ a.val) (δ.map (fun x => (x m,x a))) := by
  let f := fun x : ↥S → X => (x,x m)
  have hf : Measurable f := measurable_id.prodMk (measurable_pi_apply m)
  have hc : γ.map f ∈ couplings γ (μ m.val).law :=
    ⟨(push γ hf measurable_fst).trans (push_id γ), (push γ hf measurable_snd).trans hm⟩
  obtain ⟨q,hq⟩ := exists_powerOptimal (μ m.val) (μ a.val)
  obtain ⟨ρ,e,r,_⟩ := exists_glued_triple hc hq.1
  let g := fun t : (↥S → X) × X × X => (t.1,t.2.1)
  have hg : Measurable g := measurable_fst.prodMk measurable_snd.fst
  change ρ.map g = γ.map f at e
  let F := fun t : (↥S → X) × X × X => fun i : ↥S =>
    if i = a then t.2.2 else if i = m then t.2.1 else t.1 i
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro i
    by_cases l : i = a
    · simp only [F,l,ite_true]; exact measurable_snd.snd
    by_cases k : i = m
    · simp only [F,ite_eq_right l,ite_eq_left k]; exact measurable_snd.fst
    simp only [F,ite_eq_right l,ite_eq_right k]
    exact (measurable_pi_apply i).comp measurable_fst
  let H := fun i : ↥S => fun t : (↥S → X) × X => if i = m then t.2 else t.1 i
  have mh (i) : Measurable (H i) := by
    by_cases k : i = m
    · simp only [H,ite_eq_left k]; exact measurable_snd
    simp only [H,ite_eq_right k]
    exact (measurable_pi_apply i).comp measurable_fst
  have old (i) (l : i ≠ a) : (fun x => x i) ∘ F = H i ∘ g := by
    funext t
    simp only [Function.comp_apply,F,ite_eq_right l,H,g]
  have orig (i) (x) : H i (f x) = x i := by
    by_cases k : i = m <;> simp [H,f,k]
  refine ⟨ρ.map F, ?_, ?_, ?_, ?_⟩
  · intro i l
    rw [push ρ hF (measurable_pi_apply i), old i l, ← push ρ hg (mh i), e, push γ hf (mh i)]
    exact congrArg γ.map (funext (orig i))
  · intro i j l k
    have z : (fun x => (x i,x j)) ∘ F = (fun t => (H i t,H j t)) ∘ g := by
      funext t
      exact Prod.ext (congrFun (old i l) t) (congrFun (old j k) t)
    rw [push ρ hF ((measurable_pi_apply i).prodMk (measurable_pi_apply j)), z,
      ← push ρ hg ((mh i).prodMk (mh j)), e, push γ hf ((mh i).prodMk (mh j))]
    exact congrArg γ.map (funext fun x => Prod.ext (orig i x) (orig j x))
  · rw [push ρ hF (measurable_pi_apply a)]
    have z := hq.1.2
    rw [← r, push ρ measurable_snd measurable_snd] at z
    simpa only [Function.comp_def,F,ite_true] using z
  · rw [push ρ hF ((measurable_pi_apply m).prodMk (measurable_pi_apply a))]
    have z : (fun x => (x m,x a)) ∘ F = Prod.snd := by
      funext t
      simp [Function.comp,F,ne]
    rw [z,r]
    exact hq

private lemma constantMarginal (ν : ProbabilityMeasure X) (i : ↥S) :
    (ν.map (fun y => fun _ : ↥S => y)).map (fun x => x i) = ν :=
  (push ν (Measurable.of_eval fun _ => measurable_id) (measurable_pi_apply i)).trans
    (push_id ν)

private lemma finiteLaw (h : 1 < p)
    (geo : ∀ s t : unitInterval, Wp (μ s) (μ t) =
      |(s : ℝ) - (t : ℝ)| * Wp (μ 0) (μ 1))
    (T : Finset ↥S) :
    ∃ γ : ProbabilityMeasure (↥S → X),
      (∀ i ∈ T, γ.map (fun x => x i) = (μ i.val).law) ∧
      ∀ i ∈ T, ∀ j ∈ T, i < j →
        IsPowerOptimal (μ i.val) (μ j.val) (γ.map (fun x => (x i,x j))) := by
  induction T using Finset.induction_on_max with
  | empty =>
    exact ⟨(μ 0).law.map (fun y => fun _ : ↥S => y), by simp, by simp⟩
  | insert a T lt ih =>
    by_cases hn : T.Nonempty
    · obtain ⟨γ,marg,opt⟩ := ih
      let m := T.max' hn
      have hm : m ∈ T := T.max'_mem hn
      obtain ⟨δ,old,pair,newer,adj⟩ := extendLaw (μ := μ) γ m a (lt m hm).ne (marg m hm)
      have keep (i) (hi : i ∈ T) := (old i (lt i hi).ne).trans (marg i hi)
      have keepPair (i) (hi : i ∈ T) (j) (hj : j ∈ T) (ij : i < j) :
          IsPowerOptimal (μ i.val) (μ j.val) (δ.map (fun x => (x i,x j))) := by
        rw [pair i j (lt i hi).ne (lt j hj).ne]
        exact opt i hi j hj ij
      refine ⟨δ, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact newer
        exact keep i hi
      intro i hi j hj ij
      rcases Finset.mem_insert.mp hi with rfl | hiT
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (lt_irrefl _ ij).elim
        exact (ij.asymm (lt j hj)).elim
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rcases (show i ≤ m from Finset.le_max' T i hiT).eq_or_lt with rfl | im
        · exact adj
        exact (triple h geo δ i m j (keep i hiT) (keep m hm) newer im (lt m hm)
          (keepPair i hiT m hm im) adj).1
      exact keepPair i hiT j hj ij
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      refine ⟨(μ a.val).law.map (fun y => fun _ : ↥S => y), ?_, by simp⟩
      intro i hi
      simp at hi
      subst i
      exact constantMarginal _ _

private lemma simultaneous (h : 1 < p)
    (geo : ∀ s t : unitInterval, Wp (μ s) (μ t) =
      |(s : ℝ) - (t : ℝ)| * Wp (μ 0) (μ 1))
    (γ : ProbabilityMeasure (↥S → X))
    (marg : ∀ i : ↥S, γ.map (fun x => x i) = (μ i.val).law)
    (opt : ∀ i j : ↥S, i < j →
      IsPowerOptimal (μ i.val) (μ j.val) (γ.map (fun x => (x i,x j))))
    (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) :
    ∀ᵐ x ∂γ.toMeasure, ∀ i j : ↥S, dist (x i) (x j) =
        |(i.val : ℝ) - (j.val : ℝ)| * dist (x ⟨0,h₀⟩) (x ⟨1,h₁⟩) := by
  let o : ↥S := ⟨0,h₀⟩
  let e : ↥S := ⟨1,h₁⟩
  have left (i : ↥S) : o ≤ i := i.val.property.1
  have right (i : ↥S) : i ≤ e := i.val.property.2
  have radial : ∀ᵐ x ∂γ.toMeasure, ∀ i : ↥S,
      dist (x o) (x i) = (i.val : ℝ) * dist (x o) (x e) := by
    apply ae_all_iff.mpr
    intro i
    rcases (left i).eq_or_lt with rfl | oi
    · simp [o]
    rcases (right i).eq_or_lt with rfl | ie
    · simp [e]
    filter_upwards [(triple h geo γ o i e (marg o) (marg i) (marg e) oi ie
      (opt o i oi) (opt i e ie)).2] with x hx
    simpa [o,e] using hx.2
  have ordered (i j : ↥S) (ij : i < j) :
      ∀ᵐ x ∂γ.toMeasure, dist (x i) (x j) =
        |(i.val : ℝ) - (j.val : ℝ)| * dist (x o) (x e) := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (show (i.val : ℝ) < j.val from ij))]
    rcases (left i).eq_or_lt with eq | oi
    · subst i
      filter_upwards [radial] with x hx
      simpa [o] using hx j
    filter_upwards [radial, (triple h geo γ o i j (marg o) (marg i) (marg j)
      oi ij (opt o i oi) (opt i j ij)).2] with x hx ht
    rw [sub_mul, ← hx j, ← hx i, ht.1, add_sub_cancel_left]
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  rcases lt_trichotomy i j with ij | rfl | ji
  · exact ordered i j ij
  · simp
  · filter_upwards [ordered j i ji] with x hx
    rw [dist_comm, abs_sub_comm]
    exact hx

end Mesh

open Mesh in
theorem meshLaws : Spec.meshLaws := by
  intro X _ _ _ _ _ _ p hp h μ geo S h₀ h₁
  by_cases zero : Wp (μ 0) (μ 1) = 0
  · have same (t : unitInterval) : μ t = μ 0 :=
      (wp_eq_zero_iff _ _).mp (by rw [geo t 0, zero, mul_zero])
    let f : X → (↥S → X) := fun y _ => y
    let γ := (μ 0).law.map f
    have marg (i : ↥S) : γ.map (fun x => x i) = (μ i.val).law := by
      rw [same i.val]
      exact constantMarginal _ _
    have const : ∀ᵐ x ∂γ.toMeasure, ∀ i j : ↥S, x i = x j := by
      have mf : Measurable f := Measurable.of_eval fun _ => measurable_id
      refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
      change ∀ᵐ x ∂(μ 0).law.toMeasure.map f, x i = x j
      exact (ae_map_iff mf.aemeasurable (measurableSet_eq_fun
        (measurable_pi_apply i) (measurable_pi_apply j))).mpr
          (Filter.Eventually.of_forall fun _ => rfl)
    refine ⟨γ,marg,?_,?_⟩
    · apply (cost γ ⟨0,h₀⟩ ⟨1,h₁⟩ (μ 0) (μ 1) (marg _) (marg _)).2.2.mpr
      rw [zero, Real.zero_rpow (zero_lt_one.trans h).ne']
      apply integral_eq_zero_of_ae
      filter_upwards [const] with x hx
      simp [hx ⟨0,h₀⟩ ⟨1,h₁⟩, Real.zero_rpow (zero_lt_one.trans h).ne']
    filter_upwards [const] with x hx
    intro i j
    rw [hx i j, hx ⟨0,h₀⟩ ⟨1,h₁⟩, dist_self, dist_self, mul_zero]
  obtain ⟨γ,marg,opt⟩ := finiteLaw (S := S) h geo Finset.univ
  simp only [Finset.mem_univ, forall_const] at marg opt
  exact ⟨γ,marg,opt ⟨0,h₀⟩ ⟨1,h₁⟩ (show (0 : ℝ) < 1 from zero_lt_one),
    simultaneous h geo γ marg opt h₀ h₁⟩

end A056.OT
