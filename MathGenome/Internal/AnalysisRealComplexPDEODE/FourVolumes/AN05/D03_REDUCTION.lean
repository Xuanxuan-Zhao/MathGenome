import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D03_REDUCTION
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CountableRatios
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ShellSeparation
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CountableRatios
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ShellSeparation
noncomputable section
open CategoryTheory TopologicalSpace Topology Set TopCat.Presheaf
universe u
namespace FourVolumes.AN05
namespace Reduction
variable {X : TopCat.{u}} (A : ComplexSpace X) {k n : ℕ}
set_option backward.isDefEq.respectTransparency.types false

def Evaluates (x : X) (v : Scalars A.ring ⊤ →+* ℂ) : Prop :=
  (∀ c, v (A.scalar ⊤ c) = c) ∧
  ∀ s, v s = 0 ↔ VanishesAt A (U := ⊤) s ⟨x, by simp⟩

lemma chartEval (e : AnalyticChart A.toLocalComplexSheaf n) (x : e.domain) :
    ∃ v, Evaluates A x.val v ∧ ∀ s g,
      germ A.ring.obj ⊤ x.val (by simp) s = e.proj x g → v s = germValue _ g := by
  obtain ⟨w,_,hw,hc,hz,_⟩ := (SpaceCharts.chartAlgebra e x).2
  refine ⟨w.comp (germ A.ring.obj ⊤ x.val (by simp)).hom, ⟨?_,fun s => hz _⟩,?_⟩
  · intro c
    change w (germ A.ring.obj ⊤ x.val _ (A.scalar ⊤ c)) = c
    rw [← germ_res_apply A.ring.obj (homOfLE (show e.domain ≤ ⊤ from le_top)) x.val x.property,
      A.natural]
    exact hc c
  · intro s g h
    exact (congrArg w h).trans (hw g)

lemma existsEval (x : X) : ∃ v, Evaluates A x v := by
  obtain ⟨m,e,h⟩ := A.cover x
  obtain ⟨v,hv,_⟩ := chartEval A e ⟨x,h⟩
  exact ⟨v,hv⟩

def ev (x : X) := (existsEval A x).choose

lemma evSpec (x : X) : Evaluates A x (ev A x) := (existsEval A x).choose_spec

lemma value_iff {x : X} {v} (hv : Evaluates A x v) (s : Scalars A.ring ⊤) (c : ℂ) :
    VanishesAt A (U := ⊤) (s - A.scalar ⊤ c) ⟨x, by simp⟩ ↔ v s = c := by
  rw [← hv.2, map_sub, hv.1, sub_eq_zero]


lemma continuous_ev (s : Scalars A.ring ⊤) : Continuous fun x => ev A x s := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨m,e,h⟩ := A.cover x
  obtain ⟨V,f,hf,W,i,_,hx,hs⟩ := SpaceCharts.sectionExtension e ⟨x,h⟩ ⊤ (by simp) s
  suffices hW : ContinuousOn (fun y => ev A y s) W from
    hW.continuousAt (W.isOpen.mem_nhds hx)
  rw [continuousOn_iff_continuous_domRestrict]
  let j : W → e.domain := fun y => ⟨y.val,i y.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have he : (W : Set X).domRestrict (fun y => ev A y s) = f ∘ e.coord ∘ j := by
    funext y
    obtain ⟨hy,eq⟩ := hs y
    obtain ⟨v,hv,hg⟩ := chartEval A e (j y)
    apply (value_iff A (evSpec A y.val) s _).mp
    apply (value_iff A hv s _).mpr
    exact hg s _ eq
  rw [he]
  exact (powerDifferentiable hf).continuousOn.comp_continuous
    (e.embedding.continuous.comp hj) (fun y => (hs y).choose)

include A in
lemma chartNeighborhood {S : Set X} (hS : IsCompact S) :
    ∃ V : Set X, IsOpen V ∧ S ⊆ V ∧ SecondCountableTopology V := by
  choose m e h using A.cover
  let U : X → Set X := fun x => (e x).domain
  obtain ⟨t,ht⟩ := hS.elim_finite_subcover U (fun x => (e x).domain.isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x,h x⟩)
  let V := ⋃ x : t, U x
  refine ⟨V,isOpen_iUnion fun x => (e x).domain.isOpen,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,hy'⟩ := mem_iUnion₂.mp (ht hy)
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hy'⟩
  · let D : t → Set V := fun x => Subtype.val ⁻¹' U x
    have : ∀ x, SecondCountableTopology (D x) := by
      intro x
      have : SecondCountableTopology (U x) := (e x).embedding.secondCountableTopology
      let j : D x → U x := fun y => ⟨y.val.val,y.property⟩
      have hj : IsEmbedding j := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
        (show IsEmbedding ((Subtype.val : V → X) ∘ (Subtype.val : D x → V)) from
          IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
      exact hj.secondCountableTopology
    apply secondCountableTopology_of_countable_cover (U := D)
      (fun x => (e x).domain.isOpen.preimage continuous_subtype_val)
    apply eq_univ_of_forall
    intro y
    obtain ⟨x,hx⟩ := mem_iUnion.mp y.property
    exact mem_iUnion.mpr ⟨x,hx⟩

def values (f : Fin k → Scalars A.ring ⊤) (x : X) : Fin k → ℂ := fun i => ev A x (f i)

lemma values_cont (f : Fin k → Scalars A.ring ⊤) : Continuous (values A f) :=
  continuous_pi fun i => continuous_ev A (f i)

lemma values_eq {f : Fin k → Scalars A.ring ⊤} {x : X} {v : Fin k → ℂ}
    (h : HasTupleValue A f x v) : values A f x = v :=
  funext fun i => (value_iff A (evSpec A x) _ _).mp (h i)

lemma hasValues (f : Fin k → Scalars A.ring ⊤) (x : X) :
    HasTupleValue A f x (values A f x) :=
  fun _ => (value_iff A (evSpec A x) _ _).mpr rfl

lemma frameNorm {P : Set X} {f : Fin k → Scalars A.ring ⊤} (hf : IsFrame A P f) :
    (∀ x ∈ P, ‖values A f x‖ < 1) ∧ (∀ x ∈ frontier P, ‖values A f x‖ = 1) := by
  constructor
  · intro x hx
    obtain ⟨v,h,e⟩ := hf.2.2.1 x hx
    rwa [values_eq A h]
  · intro x hx
    obtain ⟨v,h,e⟩ := hf.2.2.2 x hx
    rwa [values_eq A h]

lemma pad {P : Set X} {f : Fin k → Scalars A.ring ⊤} (hf : IsFrame A P f)
    (h : k ≤ n) : ∃ s : Fin n → Scalars A.ring ⊤, IsFrame A P s := by
  induction h with
  | refl => exact ⟨f,hf⟩
  | @step m _ ih =>
    obtain ⟨s,hs⟩ := ih
    let t : Fin (m+1) → Scalars A.ring ⊤ := Fin.cons 0 s
    have eq (x : X) : ‖values A t x‖ = ‖values A s x‖ := by
      apply le_antisymm
      · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        intro i
        cases i using Fin.cases with
        | zero => simp [values,t]
        | succ j => simpa [values,t] using norm_le_pi_norm (values A s x) j
      · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        intro i
        simpa [values,t] using norm_le_pi_norm (values A t x) i.succ
    refine ⟨t,hs.1,hs.2.1,fun x hx => ⟨_,hasValues A t x,?_⟩,
      fun x hx => ⟨_,hasValues A t x,?_⟩⟩
    · rw [eq]
      exact (frameNorm A hs).1 x hx
    · rw [eq]
      exact (frameNorm A hs).2 x hx

def perturb (f : Fin (k+1) → Scalars A.ring ⊤) (h : Fin k → Polynomial ℂ)
    (d : ℝ) : Fin (k+1) → Scalars A.ring ⊤ :=
  Fin.cons (f 0) (fun i => (f i.succ + f 0 * (h i).eval₂ (A.scalar ⊤) (f 0)) *
    A.scalar ⊤ (d : ℂ)⁻¹)

lemma perturb_zero (f : Fin (k+1) → Scalars A.ring ⊤) (h : Fin k → Polynomial ℂ)
    (d : ℝ) (x : X) : values A (perturb A f h d) x 0 = values A f x 0 := by
  simp [values,perturb]

lemma perturb_succ (f : Fin (k+1) → Scalars A.ring ⊤) (h : Fin k → Polynomial ℂ)
    (d : ℝ) (x : X) (i : Fin k) :
    values A (perturb A f h d) x i.succ =
    (values A f x i.succ + values A f x 0 * (h i).eval (values A f x 0)) / (d : ℂ) := by
  have he : (ev A x).comp (A.scalar ⊤) = RingHom.id ℂ :=
    RingHom.ext (evSpec A x).1
  simp only [values,perturb,Fin.cons_succ,map_mul,map_add,Polynomial.hom_eval₂,he,
    (evSpec A x).1,div_eq_mul_inv]
  rfl

lemma small_mul {a b : ℂ} {η : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < η) : ‖a*b‖ < η := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ha) hb

lemma div_small (a : ℂ) {d : ℝ} (hd : 0 < d) :
    ‖a / (d : ℂ)‖ < 1 ↔ ‖a‖ < d := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,div_lt_iff₀ hd,one_mul]

/-- Normalize the perturbed entries by one minus a third of the gap on K.
The shell conclusion supplies the boundary equality for the shortened frame. -/
lemma shorten (ratios : Expected.countableRatios.{u}) (shell : Expected.shellSeparation.{u})
    (hn : 1 ≤ n) (hdim : DimensionLE A n) (hk : n ≤ k)
    {K P : Set X} (hne : K.Nonempty) (hc : IsCompact K) (hp : K ⊆ P)
    {f : Fin (k+1) → Scalars A.ring ⊤} (hf : IsFrame A P f) :
    ∃ (Q : Set X) (s : Fin k → Scalars A.ring ⊤),
      K ⊆ Q ∧ closure Q ⊆ P ∧ IsFrame A Q s := by
  obtain ⟨V,ho,hV,hcV⟩ := chartNeighborhood A hf.2.1
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn hne (values_cont A f).norm.continuousOn
  obtain ⟨hi,hb⟩ := frameNorm A hf
  let η := (1 - ‖values A f z‖) / 3
  have hη : 0 < η := by unfold η; linarith [hi z (hp hz)]
  let d := 1 - η
  have hd : 0 < d := by unfold d η; linarith [norm_nonneg (values A f z)]
  obtain ⟨v,h,hv,hs,hw⟩ := ratios A hn hk hdim f hf ho hV hcV η hη
  have ve : v = values A f := funext fun x => (values_eq A (hv x)).symm
  subst v
  let s := perturb A f h d
  let g := values A s
  have hK : ∀ x ∈ K, ‖g x‖ < 1 := by
    intro x hx
    have h1 := (pi_norm_lt_iff zero_lt_one).mp (hi x (hp hx)) 0
    apply (pi_norm_lt_iff zero_lt_one).mpr
    intro i
    cases i using Fin.cases with
    | zero => unfold g s; rwa [perturb_zero]
    | succ j =>
      unfold g s
      rw [perturb_succ,div_small _ hd]
      apply lt_of_le_of_lt (norm_add_le _ _)
      have h2 := small_mul h1.le (hs j x (subset_closure (hp hx)))
      have h3 : ‖values A f x‖ ≤ ‖values A f z‖ := hm hx
      have h4 := norm_le_pi_norm (values A f x) j.succ
      unfold d
      unfold η at h2 ⊢
      linarith [hi z (hp hz)]
  have hP : ∀ x ∈ frontier P, 1 ≤ ‖g x‖ := by
    intro x hx
    by_contra! hlt
    apply (hb x hx).not_lt
    have h1 := (pi_norm_lt_iff zero_lt_one).mp hlt
    unfold g s at h1
    apply (pi_norm_lt_iff zero_lt_one).mpr
    intro i
    cases i using Fin.cases with
    | zero => simpa only [perturb_zero] using h1 0
    | succ j =>
      have h2 := h1 j.succ
      rw [perturb_succ,div_small _ hd] at h2
      have h3 := small_mul ((norm_le_pi_norm (values A f x) 0).trans (hb x hx).le)
        (hs j x (frontier_subset_closure hx))
      have h4 := norm_sub_le (values A f x j.succ + values A f x 0 *
        (h j).eval (values A f x 0)) (values A f x 0 * (h j).eval (values A f x 0))
      rw [add_sub_cancel_right] at h4
      unfold d at h2
      linarith
  have count : ∀ w : Fin k → ℂ, Set.Countable ((fun x => g x 0) ''
      {x ∈ closure P | g x 0 ≠ 0 ∧ ∀ i : Fin k, g x i.succ / g x 0 = w i}) := by
    intro w
    apply (hw (fun i => w i * (d : ℂ))).mono
    rintro _ ⟨x,⟨hx,h0,he⟩,rfl⟩
    unfold g s at h0 he ⊢
    simp only [perturb_zero,perturb_succ] at h0 he ⊢
    refine ⟨x,⟨hV hx,h0,fun i => ?_⟩,rfl⟩
    rw [← he i]
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  obtain ⟨r,c,b,_,_,_,_,_,H⟩ := shell A s g (values_cont A s) (hasValues A s)
    K P hne hc hp hf.1 hf.2.1 hK hP count
  obtain ⟨N,hN,hsub,hcl,hfr⟩ := H.exists
  exact ⟨_,_,hN,hcl,hfr⟩

lemma iterateReduction (ratios : Expected.countableRatios.{u})
    (shell : Expected.shellSeparation.{u}) (hn : 1 ≤ n) (hdim : DimensionLE A n)
    {K P : Set X} (hne : K.Nonempty) (hc : IsCompact K) (hp : K ⊆ P)
    (hk : n+1 ≤ k) {f : Fin k → Scalars A.ring ⊤} (hf : IsFrame A P f) :
    ∃ (Q : Set X) (s : Fin n → Scalars A.ring ⊤),
      K ⊆ Q ∧ closure Q ⊆ P ∧ IsFrame A Q s := by
  induction hk generalizing P with
  | refl => exact shorten A ratios shell hn hdim le_rfl hne hc hp hf
  | @step m hm ih =>
    obtain ⟨Q,t,hQ,hcl,ht⟩ := shorten A ratios shell hn hdim
      (Nat.le_of_succ_le hm) hne hc hp hf
    obtain ⟨R,s,hR,hr,hs⟩ := ih hQ ht
    exact ⟨R,s,hR,hr.trans (subset_closure.trans hcl),hs⟩

end Reduction

theorem polyhedralReduction_conditional (ratios : Expected.countableRatios.{u})
    (shell : Expected.shellSeparation.{u}) : Expected.polyhedralReduction.{u} := by
  intro X A n hn hdim K P hc hp hP
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅,fun _ => 0,by simp,by simp,isOpen_empty,by simp,by simp,by simp⟩
  obtain ⟨k,f,hf⟩ := hP
  rcases le_total (n+1) k with hk | hk
  · exact Reduction.iterateReduction A ratios shell hn hdim hne hc hp hk hf
  -- Padding through n+1 lets the final shortening also shrink the open set.
  · obtain ⟨t,ht⟩ := Reduction.pad A hf hk
    exact Reduction.shorten A ratios shell hn hdim le_rfl hne hc hp ht

end FourVolumes.AN05

universe v8_closure_db64aed6193de3a6_u0
theorem _root_.«FourVolumes».«AN05».«polyhedralReduction» : _root_.«FourVolumes».«AN05».«Expected».«polyhedralReduction».{v8_closure_db64aed6193de3a6_u0} :=
  @_root_.«FourVolumes».«AN05».«polyhedralReduction_conditional».{v8_closure_db64aed6193de3a6_u0} (@_root_.«FourVolumes».«AN05».«countableRatios».{v8_closure_db64aed6193de3a6_u0}) (@_root_.«FourVolumes».«AN05».«shellSeparation».{v8_closure_db64aed6193de3a6_u0})
