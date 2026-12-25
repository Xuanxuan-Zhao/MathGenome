import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_07_Matching
import MathGenome.Internal.RepresentationTheoryDeepening.RepTheorySurvey.Geometric.RealPolynomialRootSections
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.RootMatching

open Set Filter Metric Polynomial Topology
open scoped ComplexConjugate

open private continuous_eval_family eventually_exists_root_near exists_small_root_radius
  abs_re_sub_le_dist abs_im_sub_le_dist ofReal_re_of_im_zero
  from MathGenome.Internal.RepresentationTheoryDeepening.RepTheorySurvey.Geometric.RealPolynomialRootSections

universe u

private theorem root_mem_complex {p : Polynomial ℝ} (hp : p ≠ 0) {z : ℂ} :
    z ∈ p.rootSet ℂ ↔ (p.map (algebraMap ℝ ℂ)).IsRoot z := by
  rw [mem_rootSet_of_ne hp, IsRoot]
  change aeval z p = 0 ↔ (p.map (algebraMap ℝ ℂ)).eval z = 0
  rw [eval_map_algebraMap]

private theorem real_mem_complex {p : Polynomial ℝ} (hp : p ≠ 0) {t : ℝ} :
    (t : ℂ) ∈ p.rootSet ℂ ↔ t ∈ p.rootSet ℝ := by
  rw [root_mem_complex hp, mem_rootSet_of_ne hp, coe_aeval_eq_eval, IsRoot]
  change (p.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ t) = 0 ↔ _
  rw [eval_map_apply, map_eq_zero_iff _ (algebraMap ℝ ℂ).injective]

private theorem conj_mem_complex {p : Polynomial ℝ} (hp : p ≠ 0) {z : ℂ}
    (hz : z ∈ p.rootSet ℂ) : conj z ∈ p.rootSet ℂ := by
  rw [mem_rootSet_of_ne hp] at hz ⊢
  rw [← Complex.conjAe_coe, aeval_algHom_apply, hz, map_zero]

theorem diskPersistence : RootMatchingSpecs.DiskPersistence.{u} := by
  classical
  intro A _ p d hn hd hc x₀ radius hradius
  let lead (x : A) : ℂ := algebraMap ℝ ℂ (p x).leadingCoeff
  have hlead (x : A) : lead x ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℝ ℂ).injective).mpr (leadingCoeff_ne_zero.mpr (hn x))
  have hlead_cont : Continuous lead := by
    have he : lead = fun x => ((p x).coeff d : ℂ) := by
      funext x
      change ((p x).leadingCoeff : ℂ) = ((p x).coeff d : ℂ)
      rw [← hd x]
      rfl
    rw [he]
    exact Complex.continuous_ofReal.comp (hc d)
  let q (x : A) := Polynomial.C (lead x)⁻¹ * (p x).map (algebraMap ℝ ℂ)
  have hroot (x : A) (z : ℂ) : (q x).IsRoot z ↔ z ∈ (p x).rootSet ℂ := by
    rw [root_mem_complex (hn x)]
    simp [q, IsRoot, hlead x]
  have hdegree (x : A) : (q x).natDegree = d := by
    dsimp only [q]
    rw [natDegree_C_mul (inv_ne_zero (hlead x)),
      natDegree_map_of_leadingCoeff_ne_zero _ (hlead x), hd x]
  have hmonic (x : A) : (q x).Monic := by
    unfold Monic
    dsimp only [q]
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_map]
    exact inv_mul_cancel₀ (hlead x)
  have hq : Continuous (fun z : A × ℂ => (q z.1).eval z.2) := by
    apply continuous_eval_family q (N := d) (fun x => (hdegree x).le)
    intro k
    simp only [q, coeff_C_mul, coeff_map]
    exact (hlead_cont.inv₀ hlead).mul (Complex.continuous_ofReal.comp (hc k))
  refine eventually_all.mpr fun z => ?_
  have heval : Continuous (fun x => (q x).eval (z : ℂ)) :=
    hq.comp (continuous_id.prodMk continuous_const)
  filter_upwards [eventually_exists_root_near q x₀ (z : ℂ) ((hroot x₀ z).mpr z.property)
    heval.continuousAt hdegree hmonic (fun _ => IsAlgClosed.splits _) (hradius z)] with x hx
  obtain ⟨w, hw, hdw⟩ := hx
  refine ⟨⟨w, (hroot x w).mp hw⟩, ?_⟩
  change dist w (z : ℂ) < radius z
  rw [dist_comm w (z : ℂ), dist_eq_norm]
  exact hdw

theorem complexDiskMatching : RootMatchingSpecs.ComplexDiskMatching.{u} := by
  classical
  intro A _ p d hn hd hc x₀ hcount radius hradius hsep havoid
  filter_upwards [diskPersistence p d hn hd hc x₀ radius hradius] with x hx
  choose f hf using hx
  have hfinj : Function.Injective f := by
    intro z v h
    by_contra hne
    exact Set.disjoint_left.mp (hsep z v hne) (hf z) (by rw [h]; exact hf v)
  have hcard : Fintype.card ((p x₀).rootSet ℂ) = Fintype.card ((p x).rootSet ℂ) := by
    simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using (hcount x).symm
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩)
  have he (z : (p x₀).rootSet ℂ) : dist (e z : ℂ) (z : ℂ) < radius z := hf z
  have huniq (z : (p x₀).rootSet ℂ) (w : (p x).rootSet ℂ)
      (hw : dist (w : ℂ) (z : ℂ) < radius z) : w = e z := by
    obtain ⟨v, rfl⟩ := e.surjective w
    by_contra h
    exact Set.disjoint_left.mp (hsep v z (fun hv => h (congrArg e hv))) (he v) hw
  refine ⟨e, he, huniq, fun z => ⟨?_, ?_⟩⟩
  · intro hw
    by_contra hz
    have hreal := havoid z hz (e z : ℂ).re
    rw [ofReal_re_of_im_zero hw] at hreal
    exact hreal (he z)
  · intro hz
    let w : (p x).rootSet ℂ := ⟨conj (e z : ℂ), conj_mem_complex (hn x) (e z).property⟩
    have hw : dist (w : ℂ) (z : ℂ) < radius z := by
      change dist (conj (e z : ℂ)) (z : ℂ) < radius z
      rw [Complex.dist_conj_comm, Complex.conj_eq_iff_im.mpr hz]
      exact he z
    exact Complex.conj_eq_iff_im.mp (congrArg Subtype.val (huniq z w hw))

theorem orderedRealMatching : RootMatchingSpecs.OrderedRealMatching.{u} := by
  classical
  intro A _ p d hn hd hc x₀ hcount ε hε
  obtain ⟨δ, hδ, hδε, hsep, him⟩ :=
    exists_small_root_radius (s := (p x₀).rootSet ℂ) hε
  have hdisj (z v : (p x₀).rootSet ℂ) (hne : z ≠ v) :
      Disjoint (ball (z : ℂ) δ) (ball (v : ℂ) δ) := by
    apply Set.disjoint_left.mpr
    intro w hwz hwv
    have htri := dist_triangle (z : ℂ) w (v : ℂ)
    rw [dist_comm (z : ℂ) w] at htri
    have hd := hsep z v hne
    rw [mem_ball] at hwz hwv
    linarith
  have havoid (z : (p x₀).rootSet ℂ) (hz : (z : ℂ).im ≠ 0) (t : ℝ) :
      (t : ℂ) ∉ ball (z : ℂ) δ := by
    intro ht
    have hi := abs_im_sub_le_dist (t : ℂ) (z : ℂ)
    rw [Complex.ofReal_im, zero_sub, abs_neg] at hi
    exact ((him z hz).trans_le hi).not_gt ht
  filter_upwards [complexDiskMatching p d hn hd hc x₀ hcount (fun _ => δ)
    (fun _ => hδ) hdisj havoid] with x hx
  obtain ⟨e, he, _, hre⟩ := hx
  let lift (y : A) (t : (p y).rootSet ℝ) : (p y).rootSet ℂ :=
    ⟨(t : ℝ), (real_mem_complex (hn y)).mpr t.property⟩
  have hreal (t : (p x₀).rootSet ℝ) : (e (lift x₀ t) : ℂ).im = 0 :=
    (hre (lift x₀ t)).mpr (Complex.ofReal_im _)
  let g (t : (p x₀).rootSet ℝ) : (p x).rootSet ℝ :=
    ⟨(e (lift x₀ t) : ℂ).re, (real_mem_complex (hn x)).mp (by
      rw [ofReal_re_of_im_zero (hreal t)]
      exact (e (lift x₀ t)).property)⟩
  have hclose (t : (p x₀).rootSet ℝ) : |(g t : ℝ) - (t : ℝ)| < δ :=
    (abs_re_sub_le_dist (e (lift x₀ t) : ℂ) (t : ℝ)).trans_lt (he (lift x₀ t))
  have hmono : StrictMono g := by
    intro t s hts
    change (t : ℝ) < (s : ℝ) at hts
    have hne : lift x₀ t ≠ lift x₀ s :=
      fun h => hts.ne (congrArg (fun z : (p x₀).rootSet ℂ => (z : ℂ).re) h)
    have hd := hsep _ _ hne
    change 2 * δ < dist ((t : ℝ) : ℂ) ((s : ℝ) : ℂ) at hd
    rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hts)] at hd
    change (g t : ℝ) < (g s : ℝ)
    linarith [(abs_lt.mp (hclose t)).2, (abs_lt.mp (hclose s)).1]
  have hsurj : Function.Surjective g := by
    intro t
    let z := e.symm (lift x t)
    have hz : e z = lift x t := e.apply_symm_apply _
    have hzreal : (z : ℂ).im = 0 :=
      (hre z).mp (by rw [hz]; exact Complex.ofReal_im _)
    have hzval : ((z : ℂ).re : ℂ) = (z : ℂ) := ofReal_re_of_im_zero hzreal
    let r : (p x₀).rootSet ℝ := ⟨(z : ℂ).re, (real_mem_complex (hn x₀)).mp (by
      rw [hzval]; exact z.property)⟩
    have hlift : lift x₀ r = z := Subtype.ext hzval
    refine ⟨r, Subtype.ext ?_⟩
    change (e (lift x₀ r) : ℂ).re = (t : ℝ)
    rw [hlift, hz]
    exact Complex.ofReal_re _
  let iso : (p x₀).rootSet ℝ ≃o (p x).rootSet ℝ :=
    { Equiv.ofBijective g ⟨hmono.injective, hsurj⟩ with
      map_rel_iff' := fun {_ _} => hmono.le_iff_le }
  exact ⟨iso, fun t => by rw [Real.dist_eq]; exact (hclose t).trans hδε⟩

end JointGeometry.RootMatching
