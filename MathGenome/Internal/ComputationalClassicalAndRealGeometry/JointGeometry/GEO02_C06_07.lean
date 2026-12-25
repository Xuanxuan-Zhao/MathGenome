import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_07
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_07_Matching
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.LocallyConstant.Basic

open Set Filter Metric Polynomial Topology

namespace JointGeometry

open RootSectionSpecs

open private continuous_eval_family exists_small_root_radius
  from MathGenome.Internal.RepresentationTheoryDeepening.RepTheorySurvey.Geometric.RealPolynomialRootSections

private theorem continuous_coeff_prod {A ι : Type*} [TopologicalSpace A]
    (p : ι → A → Polynomial ℝ) (s : Finset ι)
    (hc : ∀ i n, Continuous fun x => (p i x).coeff n) :
    ∀ n, Continuous fun x => (s.prod fun i => p i x).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n
    simpa only [Finset.prod_empty] using
      (continuous_const : Continuous fun _ : A => (1 : Polynomial ℝ).coeff n)
  | @insert i s hi ih =>
    intro n
    simp only [Finset.prod_insert hi, coeff_mul]
    exact continuous_finsetSum _ fun k _ => (hc i k.1).mul (ih k.2)

private theorem enumerate_real_roots {A : Type*} [TopologicalSpace A] [ConnectedSpace A]
    (P : A → Polynomial ℝ) (d : ℕ)
    (hn : ∀ x, P x ≠ 0) (hd : ∀ x, (P x).natDegree = d)
    (hc : ∀ n, Continuous fun x => (P x).coeff n)
    (hcount : ∀ x y, ((P x).rootSet ℂ).ncard = ((P y).rootSet ℂ).ncard) :
    ∃ m : ℕ, ∃ r : Fin m → A → ℝ,
      (∀ j, Continuous (r j)) ∧ (∀ x, StrictMono fun j => r j x) ∧
      ∀ x, Set.range (fun j => r j x) = (P x).rootSet ℝ := by
  classical
  let count (x : A) := Fintype.card ((P x).rootSet ℝ)
  have hlocal : IsLocallyConstant count := by
    apply (IsLocallyConstant.iff_eventually_eq count).mpr
    intro x
    filter_upwards [RootMatching.orderedRealMatching P d hn hd hc x (fun y => hcount y x)
      1 (zero_lt_one : (0 : ℝ) < 1)] with y hy
    obtain ⟨e, _⟩ := hy
    exact (Fintype.card_congr e.toEquiv).symm
  let x₀ : A := Classical.choice (inferInstance : Nonempty A)
  let m := count x₀
  let e (x : A) : Fin m ≃o (P x).rootSet ℝ :=
    Fintype.orderIsoFinOfCardEq _ (hlocal.apply_eq_of_preconnectedSpace x x₀)
  let r (j : Fin m) (x : A) := (e x j : ℝ)
  refine ⟨m, r, ?_, ?_, ?_⟩
  · intro j
    apply continuous_iff_continuousAt.mpr
    intro x
    apply Metric.continuousAt_iff'.mpr
    intro ε hε
    filter_upwards [RootMatching.orderedRealMatching P d hn hd hc x
      (fun y => hcount y x) ε hε] with y hy
    obtain ⟨f, hf⟩ := hy
    have he : (e x).trans f = e y := Subsingleton.elim _ _
    have hj : f (e x j) = e y j := DFunLike.congr_fun he j
    simpa only [hj, r] using hf (e x j)
  · intro x i j hij
    exact (e x).strictMono hij
  · intro x
    ext t
    constructor
    · rintro ⟨j, rfl⟩
      exact (e x j).property
    · intro ht
      obtain ⟨j, hj⟩ := (e x).surjective ⟨t, ht⟩
      exact ⟨j, congrArg Subtype.val hj⟩

private theorem real_eval_zero_iff_mem_complex_roots {P : Polynomial ℝ}
    (hP : P ≠ 0) (t : ℝ) : P.eval t = 0 ↔ (t : ℂ) ∈ P.rootSet ℂ := by
  rw [mem_rootSet_of_ne hP]
  change P.eval t = 0 ↔ aeval (algebraMap ℝ ℂ t) P = 0
  rw [aeval_algebraMap_apply_eq_algebraMap_eval, map_eq_zero_iff _ (algebraMap ℝ ℂ).injective]

private theorem factor_incidence {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (P p : A → Polynomial ℝ) (D d : ℕ)
    (hP : ∀ x, P x ≠ 0) (hp : ∀ x, p x ≠ 0)
    (hD : ∀ x, (P x).natDegree = D) (hd : ∀ x, (p x).natDegree = d)
    (hcP : ∀ n, Continuous fun x => (P x).coeff n)
    (hcp : ∀ n, Continuous fun x => (p x).coeff n)
    (hcount : ∀ x y, ((P x).rootSet ℂ).ncard = ((P y).rootSet ℂ).ncard)
    (hsub : ∀ x, (p x).rootSet ℂ ⊆ (P x).rootSet ℂ)
    (r : A → ℝ) (hr : Continuous r) (hroot : ∀ x, r x ∈ (P x).rootSet ℝ) :
    ∀ x y, (p x).eval (r x) = 0 ↔ (p y).eval (r y) = 0 := by
  let g (x : A) := (p x).eval (r x)
  have hg : Continuous g :=
    (continuous_eval_family p (N := d) (fun x => (hd x).le) hcp).comp
      (continuous_id.prodMk hr)
  have hlocal : IsLocallyConstant (fun x => g x = 0) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    by_cases hx : g x = 0
    · obtain ⟨δ, hδ, _, hsep, him⟩ :=
        exists_small_root_radius (s := (P x).rootSet ℂ) (zero_lt_one : (0 : ℝ) < 1)
      have hdisj (z v : (P x).rootSet ℂ) (hne : z ≠ v) :
          Disjoint (ball (z : ℂ) δ) (ball (v : ℂ) δ) := by
        apply Set.disjoint_left.mpr
        intro w hwz hwv
        have htri := dist_triangle (z : ℂ) w (v : ℂ)
        rw [dist_comm (z : ℂ) w] at htri
        have hgap := hsep z v hne
        rw [mem_ball] at hwz hwv
        linarith
      have havoid (z : (P x).rootSet ℂ) (hz : (z : ℂ).im ≠ 0) (t : ℝ) :
          (t : ℂ) ∉ ball (z : ℂ) δ := by
        intro ht
        have hi := Complex.abs_im_le_norm ((t : ℂ) - (z : ℂ))
        rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, ← dist_eq_norm] at hi
        exact ((him z hz).le.trans hi).not_gt ht
      let center : (p x).rootSet ℂ :=
        ⟨r x, (real_eval_zero_iff_mem_complex_roots (hp x) _).mp hx⟩
      let z : (P x).rootSet ℂ := ⟨center, hsub x center.property⟩
      have hclose : ∀ᶠ y in 𝓝 x, dist (r y : ℂ) (r x : ℂ) < δ :=
        Metric.continuousAt_iff'.mp (Complex.continuous_ofReal.comp hr).continuousAt δ hδ
      filter_upwards [RootMatching.complexDiskMatching P D hP hD hcP x (fun y => hcount y x)
        (fun _ => δ) (fun _ => hδ) hdisj havoid,
        RootMatching.diskPersistence p d hp hd hcp x (fun _ => δ) (fun _ => hδ),
        hclose] with y hmatch hpersist hry
      obtain ⟨e, _, hunique, _⟩ := hmatch
      obtain ⟨w, hw⟩ := hpersist center
      have hrroot := hroot y
      rw [mem_rootSet_of_ne (hP y), coe_aeval_eq_eval] at hrroot
      let u : (P y).rootSet ℂ :=
        ⟨r y, (real_eval_zero_iff_mem_complex_roots (hP y) _).mp hrroot⟩
      let v : (P y).rootSet ℂ := ⟨w, hsub y w.property⟩
      have huv : u = v := (hunique z u hry).trans (hunique z v hw).symm
      have hval : (r y : ℂ) = (w : ℂ) := congrArg Subtype.val huv
      have hy : g y = 0 := (real_eval_zero_iff_mem_complex_roots (hp y) _).mpr
        (hval ▸ w.property)
      exact propext (iff_of_true hy hx)
    · have hne : ∀ᶠ y in 𝓝 x, g y ≠ 0 :=
        hg.continuousAt.eventually_ne hx
      exact hne.mono fun y hy => propext (iff_of_false hy hx)
  intro x y
  exact Iff.of_eq (hlocal.apply_eq_of_preconnectedSpace x y)

/-- The ordered real root sections of a finite continuous polynomial family,
with constant incidence of every nonzero factor along each section. -/
theorem orderedRealRootSections : RootSectionSpecs.OrderedRealRootSections.{v} := by
  classical
  intro k C hC ι _ p hc hfamily hcount
  let _ : ConnectedSpace C := isConnected_iff_connectedSpace.mp hC
  let s := activeIndices p
  let P := activeProduct p
  have hf (i : ι) (hi : i ∈ s) : ∃ d : ℕ, ∀ x, p i x ≠ 0 ∧ (p i x).natDegree = d := by
    have hactive : ∃ x, p i x ≠ 0 := (Finset.mem_filter.mp hi).2
    rcases hfamily i with hzero | hdegree
    · obtain ⟨x, hx⟩ := hactive
      exact (hx (hzero x)).elim
    · exact hdegree
  have hn (i : ι) (hi : i ∈ s) (x : C) : p i x ≠ 0 := ((hf i hi).choose_spec x).1
  have hP (x : C) : P x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => hn i hi x
  let x₀ : C := Classical.choice (inferInstance : Nonempty C)
  let D := (P x₀).natDegree
  have hD (x : C) : (P x).natDegree = D := by
    change (s.prod fun i => p i x).natDegree = (s.prod fun i => p i x₀).natDegree
    rw [natDegree_prod s _ (fun i hi => hn i hi x), natDegree_prod s _ (fun i hi => hn i hi x₀)]
    exact Finset.sum_congr rfl fun i hi =>
      (((hf i hi).choose_spec x).2).trans (((hf i hi).choose_spec x₀).2).symm
  have hcP : ∀ n, Continuous fun x => (P x).coeff n := continuous_coeff_prod p s hc
  obtain ⟨m, r, hr, hmono, hrange⟩ := enumerate_real_roots P D hP hD hcP hcount
  refine ⟨m, r, hr, hmono, hrange, ?_⟩
  intro i hi j
  obtain ⟨d, hd⟩ := hf i hi
  have hsub (x : C) : (p i x).rootSet ℂ ⊆ (P x).rootSet ℂ := by
    intro z hz
    rw [mem_rootSet_of_ne (hn i hi x)] at hz
    rw [mem_rootSet_of_ne (hP x)]
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun i => p i x) hi
    change aeval z (s.prod fun i => p i x) = 0
    rw [hq, map_mul, hz, zero_mul]
  exact factor_incidence P (p i) D d hP (hn i hi) hD (fun x => (hd x).2) hcP (hc i)
    hcount hsub (r j) (hr j) (fun x => hrange x ▸ Set.mem_range_self j)

/-- The ordered real root sections over a preconnected base, with zero
sections when the base is empty. -/
theorem orderedRealRootSectionsPreconnected :
    RootSectionSpecs.OrderedRealRootSectionsPreconnected.{v} := by
  classical
  intro k C hC ι _ p hc hfamily hcount
  by_cases hnonempty : C.Nonempty
  · exact orderedRealRootSections C ⟨hnonempty, hC⟩ p hc hfamily hcount
  · have noPoint (x : C) : False := hnonempty ⟨x.val, x.property⟩
    refine ⟨0, Fin.elim0, ?_, ?_, ?_, ?_⟩
    · exact fun j => j.elim0
    · exact fun x => (noPoint x).elim
    · exact fun x => (noPoint x).elim
    · exact fun _ _ j => j.elim0

end JointGeometry
