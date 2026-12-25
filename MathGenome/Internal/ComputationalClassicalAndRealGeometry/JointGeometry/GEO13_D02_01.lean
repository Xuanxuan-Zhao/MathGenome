import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D02_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ArcExtension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C05_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_02
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Algebra.Polynomial.Degree.Lemmas

namespace JointGeometry.GEO13_D02_01

open Set Filter OrderedRing ComplexBranches
open Specs.JointGeometry.GEO13_D02_01 Specs.JointGeometry.GEO13_OMin
open scoped Topology

noncomputable section

def formalArcLT : FormalArcLTType := FormalArcLT
def realVanishingIdeal : RealVanishingIdealType := RealVanishingIdeal
def realPolynomialPresentation : RealPolynomialPresentationType := RealPolynomialPresentationValue

open private dCongr dPull dAnd dFiniteAll dSingleton from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private definable_openInterval from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C06_01
open private definable_scalar_coordinate from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Projections

private abbrev timeDomain (I : Set ℝ) : Set (Fin 1 → ℝ) := {x | x 0 ∈ I}

private theorem semialgebraic_remove_point {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsSemialgebraic S) (a : Fin n → ℝ) : IsSemialgebraic (S \ {a}) := by
  apply (GEO13_Pure.definableIffSemialgebraic _).mp
  have hpoint : Definable (pureExpansion ℝ) ({a} : Set (Fin n → ℝ)) := by
    apply dCongr (dFiniteAll (fun i : Fin n =>
      dPull (dSingleton (pureExpansion ℝ) (a i)) (fun _ : Fin 1 => i)))
    intro x
    change x = a ↔ ∀ i, x i ∈ ({a i} : Set ℝ)
    simp only [mem_singleton_iff]
    exact funext_iff
  exact (GEO13.definable_boolean (pureExpansion ℝ) (s := S) (t := {a})
    ((GEO13_Pure.definableIffSemialgebraic _).mpr hS) hpoint).2.2.2

private theorem interval_definable (a b : ℝ) :
    Definable (pureExpansion ℝ) (timeDomain (Ioo a b)) := by
  simpa [Specs.JointGeometry.GEO13_OMin.Definable₁, timeDomain, openInterval, Ioo] using
    definable_openInterval (pureExpansion ℝ) (a : WithBot ℝ) (b : WithTop ℝ)

private theorem standard_curve_selection {n : ℕ} {S : Set (Fin n → ℝ)}
    {a : Fin n → ℝ} (hS : IsSemialgebraic S) (ha : a ∈ closure S) :
    ∃ h : Ico (0 : ℝ) 1 → Fin n → ℝ, Continuous h ∧
      IsSemialgebraicMap
        (fun x : timeDomain (Ico (0 : ℝ) 1) => h ⟨x.val 0, x.property⟩) ∧
      h ⟨0, le_rfl, zero_lt_one⟩ = a ∧
      ∀ t : Ico (0 : ℝ) 1, 0 < t.val → h t ∈ S := by
  have ht : (inferInstance : TopologicalSpace ℝ) = Preorder.topology ℝ :=
    OrderTopology.topology_eq_generate_intervals
  have hc : (inferInstance : TopologicalSpace (Fin n → ℝ)) =
      Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ n := by
    unfold Specs.JointGeometry.GEO13_RCF.coordinateTopology
    rw [← ht]
  have ha' : a ∈ @closure _ (Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ n) S := by
    rwa [← hc]
  obtain ⟨h, hh, hg, hz, hm⟩ :=
    GEO13_C05_01.semialgebraic_curve_selection (F := ℝ) hS ha'
  refine ⟨h, ?_, hg, hz, hm⟩
  change @Continuous _ _ (TopologicalSpace.induced Subtype.val (Preorder.topology ℝ))
    (Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ n) h at hh
  rwa [← ht, ← hc] at hh

private theorem scalar_graph {n : ℕ} {I : Set ℝ} {h : ℝ → Fin n → ℝ}
    (hh : IsSemialgebraicMap (fun x : timeDomain I => h (x.val 0))) (j : Fin n) :
    IsSemialgebraicMap (fun x : timeDomain I => fun _ : Fin 1 => h (x.val 0) j) := by
  have hd := (GEO13_Pure.definableMapIffSemialgebraicMap _).mpr hh
  have hc := definable_scalar_coordinate hd (q := h) (fun _ _ => rfl) j
  apply (GEO13_Pure.definableIffSemialgebraic _).mp
  convert hc using 1
  ext z
  rw [show OrderedRing.graphOn (fun x : timeDomain I => fun _ : Fin 1 => h (x.val 0) j) =
      (fun x : Fin 1 → ℝ => Fin.snoc x (h (x 0) j)) '' timeDomain I by
    ext w
    simp only [OrderedRing.graphOn, Fin.append_right_eq_snoc, mem_range, mem_image]
    exact ⟨fun ⟨x, he⟩ => ⟨x.val, x.property, he⟩, fun ⟨x, hx, he⟩ => ⟨⟨x, hx⟩, he⟩⟩]
  change (∃ x : Fin 1 → ℝ, x 0 ∈ I ∧ Fin.snoc x (h (x 0) j) = z) ↔ _
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hz, he⟩
    refine ⟨Fin.init z, hz, ?_⟩
    change Fin.snoc (Fin.init z) (h (z 0) j) = z
    rw [he]
    exact Fin.snoc_init_self z

private theorem assemble_graph {n : ℕ} {I : Set ℝ} {g : ℝ → Fin n → ℝ}
    (hI : Definable (pureExpansion ℝ) (timeDomain I))
    (hg : ∀ i : Fin n, IsSemialgebraicMap
      (fun x : timeDomain I => fun _ : Fin 1 => g (x.val 0) i)) :
    IsSemialgebraicMap (fun x : timeDomain I => g (x.val 0)) := by
  apply (GEO13_Pure.definableMapIffSemialgebraicMap _).mp
  have hs (i : Fin n) := (GEO13_Pure.definableMapIffSemialgebraicMap _).mpr (hg i)
  let r (i : Fin n) : Fin 1 ⊕ Fin 1 → Fin 1 ⊕ Fin n :=
    Sum.elim Sum.inl (fun _ => Sum.inr i)
  have hp := dAnd (dPull hI (Sum.inl : Fin 1 → Fin 1 ⊕ Fin n))
    (dFiniteAll (fun i => dPull (hs i) (r i)))
  apply dCongr hp
  intro z
  change (∃ x : timeDomain I, z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = g (x.val 0)) ↔
    z (Sum.inl 0) ∈ I ∧ ∀ i, ∃ x : timeDomain I,
      z ∘ Sum.inl = x.val ∧ (fun _ : Fin 1 => z (Sum.inr i)) = fun _ => g (x.val 0) i
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨?_, fun i => ⟨x, hx, funext (fun _ => congrFun hy i)⟩⟩
    change (z ∘ Sum.inl) 0 ∈ I
    rw [hx]
    exact x.property
  · rintro ⟨hz, hi⟩
    refine ⟨⟨z ∘ Sum.inl, hz⟩, rfl, funext fun i => ?_⟩
    obtain ⟨x, hx, hy⟩ := hi i
    change z (Sum.inr i) = g ((z ∘ Sum.inl) 0) i
    rw [hx]
    exact congrFun hy 0

private def asEquation (p : MvPolynomial (Fin 2) ℝ) : Equation :=
  MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.renameEquiv ℝ Fin.revPerm p)

private theorem eval_asEquation (p : MvPolynomial (Fin 2) ℝ) (t w : ℝ) :
    (specialize (RingHom.id ℝ) t (asEquation p)).eval w =
      MvPolynomial.eval (Fin.snoc (fun _ : Fin 1 => t) w) p := by
  change (Polynomial.map (MvPolynomial.eval (fun _ : Fin 1 => t))
    (asEquation p)).eval w = _
  rw [asEquation, ← MvPolynomial.eval_eq_eval_mv_eval', MvPolynomial.renameEquiv_apply,
    MvPolynomial.eval_rename]
  have h : (Fin.cons (α := fun _ => ℝ) w (fun _ : Fin 1 => t)) ∘ Fin.revPerm =
      Fin.snoc (fun _ : Fin 1 => t) w := by
    funext i
    fin_cases i <;> rfl
  rw [h]

private def timePower (p : MvPolynomial (Fin 2) ℝ) (q : ℕ) :
    MvPolynomial (Fin 2) ℝ :=
  (MvPolynomial.finSuccEquiv ℝ 1).symm
    ((MvPolynomial.finSuccEquiv ℝ 1 p).comp (Polynomial.X ^ q))

private theorem timePower_ne_zero {p : MvPolynomial (Fin 2) ℝ} (hp : p ≠ 0)
    {q : ℕ} (hq : 0 < q) : timePower p q ≠ 0 := by
  let e := MvPolynomial.finSuccEquiv ℝ 1
  have hdeg : (Polynomial.X ^ q : Equation).natDegree ≠ 0 := by simpa using hq.ne'
  have hlead := Polynomial.leadingCoeff_comp (p := e p) hdeg
  simp only [Polynomial.leadingCoeff_X_pow, one_pow, mul_one] at hlead
  intro he
  have he' := congrArg e he
  change e (e.symm ((e p).comp (Polynomial.X ^ q))) = e 0 at he'
  simp only [e.apply_symm_apply, map_zero] at he'
  have hz : (e p).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (fun h => hp (e.injective (h.trans (e.map_zero).symm)))
  exact hz (by rw [← hlead, he', Polynomial.leadingCoeff_zero])

private theorem eval_timePower (p : MvPolynomial (Fin 2) ℝ) (q : ℕ) (t w : ℝ) :
    MvPolynomial.eval (Fin.snoc (fun _ : Fin 1 => t) w) (timePower p q) =
      MvPolynomial.eval (Fin.snoc (fun _ : Fin 1 => t ^ q) w) p := by
  have hc (s : ℝ) : Fin.snoc (fun _ : Fin 1 => s) w = Fin.cons (α := fun _ => ℝ) s (fun _ : Fin 1 => w) := by
    funext i
    fin_cases i <;> rfl
  rw [hc, hc, MvPolynomial.eval_eq_eval_mv_eval', MvPolynomial.eval_eq_eval_mv_eval']
  simp [timePower, Polynomial.map_comp, Polynomial.eval_comp]

private theorem extend_coordinate {n : ℕ} {h : ℝ → Fin n → ℝ}
    (hc : ContinuousOn h (Ico 0 1))
    (hs : IsSemialgebraicMap (fun x : timeDomain (Ico (0 : ℝ) 1) => h (x.val 0))) (i : Fin n) :
    ∃ (m : ℕ) (ρ : ℝ) (g : ℝ → ℝ) (P : MvPolynomial (Fin 2) ℝ),
      0 < m ∧ 0 < ρ ∧ AnalyticOnNhd ℝ g (Ioo (-ρ) ρ) ∧ P ≠ 0 ∧
      g 0 = h 0 i ∧ (∀ t ∈ Ioo 0 ρ, g t = h (t ^ m) i) ∧
      ∀ t ∈ Ioo (-ρ) ρ, MvPolynomial.eval (Fin.snoc (fun _ : Fin 1 => t ^ m) (g t)) P = 0 := by
  have hx := scalar_graph hs i
  obtain ⟨P, hP, hrel⟩ :=
    GEO13_GraphEquation.exists_polynomial_vanishing_on_graph
      (f := fun x : timeDomain (Ico (0 : ℝ) 1) => h (x.val 0) i) hx
  have hP' : asEquation P ≠ 0 := by
    unfold asEquation
    intro he
    apply hP
    exact (MvPolynomial.renameEquiv ℝ Fin.revPerm).injective
      ((MvPolynomial.finSuccEquiv ℝ 1).injective (by simpa only [map_zero] using he))
  obtain ⟨m, ρ, g, hm, hρ, _, ha, hz, he, hr⟩ :=
    JointGeometry.arcExtension 1 (fun t => h t i) (asEquation P) zero_lt_one
      ((continuous_apply i).comp_continuousOn hc) hP' (fun t ht => by
        rw [eval_asEquation]
        exact hrel ⟨fun _ => t, ⟨ht.1.le, ht.2⟩⟩)
  exact ⟨m, ρ, g, P, hm, hρ, ha, hP, hz, he, fun t ht => by
    simpa only [eval_asEquation] using hr t ht⟩

private theorem scalar_nash_of_equation {δ : ℝ} {g : ℝ → ℝ}
    (ha : AnalyticOnNhd ℝ g (Ioo (-δ) δ))
    {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0)
    (hrel : ∀ t ∈ Ioo (-δ) δ, MvPolynomial.eval (Fin.snoc (fun _ : Fin 1 => t) (g t)) P = 0) :
    IsSemialgebraicMap (fun x : timeDomain (Ioo (-δ) δ) => fun _ : Fin 1 => g (x.val 0)) := by
  apply (GEO13_D01_02.algebraicCharacterization (U := timeDomain (Ioo (-δ) δ))
    (fun x => g (x 0)) (isOpen_Ioo.preimage (continuous_apply 0))
    ((GEO13_Pure.definableIffSemialgebraic _).mp (interval_definable _ _)) ?_).mpr
  · refine ⟨P, hP, fun x hx => ?_⟩
    have hx' : (fun _ : Fin 1 => x 0) = x := funext fun j => by rw [Fin.eq_zero j]
    simpa only [hx'] using hrel (x 0) hx
  · intro x hx
    change AnalyticAt ℝ (g ∘ fun y : Fin 1 → ℝ => y 0) x
    have he : AnalyticAt ℝ (fun y : Fin 1 → ℝ => y 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).analyticAt x
    exact (ha _ hx).comp_of_eq he rfl

private theorem constant_graph {n : ℕ} (a : Fin n → ℝ) :
    IsSemialgebraicMap (fun _ : timeDomain (Ioo (-1 : ℝ) 1) => a) := by
  apply assemble_graph (interval_definable _ _) (g := fun _ => a)
  intro i
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 - MvPolynomial.C (a i)
  refine scalar_nash_of_equation (fun _ _ => analyticAt_const) (P := P) ?_ ?_
  · intro h
    have hz := congrArg (MvPolynomial.eval (fun _ => a i + 1)) h
    simp [P] at hz
  · intro t _
    simp only [P, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    change a i - a i = 0
    exact sub_self _

private theorem arc_for_accumulation_point {n : ℕ} {S : Set (Fin n → ℝ)}
    {a : Fin n → ℝ} (hS : IsSemialgebraic S) (ha : a ∈ closure (S \ {a})) :
    ∃ (δ : ℝ) (γ : ℝ → Fin n → ℝ), 0 < δ ∧ AnalyticOnNhd ℝ γ (Ioo (-δ) δ) ∧
      IsSemialgebraicMap (fun x : timeDomain (Ioo (-δ) δ) => γ (x.val 0)) ∧
      γ 0 = a ∧ ∀ t ∈ Ioo 0 δ, γ t ∈ S \ {a} := by
  classical
  obtain ⟨h, hc, hg, hz, hmem⟩ := standard_curve_selection (semialgebraic_remove_point hS a) ha
  let H : ℝ → Fin n → ℝ := fun t => if ht : t ∈ Ico 0 1 then h ⟨t, ht⟩ else a
  have H_eq (t : ℝ) (ht : t ∈ Ico 0 1) : H t = h ⟨t, ht⟩ := dite_eq_left ht
  have H_cont : ContinuousOn H (Ico 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hc.congr fun t => (H_eq t t.property).symm
  have H_graph : IsSemialgebraicMap (fun x : timeDomain (Ico (0 : ℝ) 1) => H (x.val 0)) := by
    simpa only [funext (fun x : timeDomain (Ico (0 : ℝ) 1) => H_eq (x.val 0) x.property)] using hg
  choose m ρ g P hm hρ hga hP hg0 hpos hrel using
    fun i => extend_coordinate H_cont H_graph i
  let q : ℕ := ∏ i : Fin n, m i
  have hq : 0 < q := Finset.prod_pos fun i _ => hm i
  have hdiv (i : Fin n) : m i ∣ q := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  let k (i : Fin n) := q / m i
  have hkm (i : Fin n) : k i * m i = q := Nat.div_mul_cancel (hdiv i)
  have hk (i : Fin n) : 0 < k i := by
    by_contra! h
    have hz' : k i = 0 := Nat.eq_zero_of_le_zero h
    exact hq.ne' (by simpa [hz'] using (hkm i).symm)
  have hpnear (d : ℝ) (hd : 0 < d) (l : ℕ) (hl : 0 < l) :
      ∀ᶠ t : ℝ in 𝓝 0, t ^ l ∈ Ioo (-d) d := by
    have ht : Tendsto (fun t : ℝ => t ^ l) (𝓝 0) (𝓝 0) := by
      have ht' : ContinuousAt (fun t : ℝ => t ^ l) 0 := (continuous_id.pow l).continuousAt
      simpa [ContinuousAt, zero_pow hl.ne'] using ht'
    exact ht.eventually (Ioo_mem_nhds (neg_neg_of_pos hd) hd)
  have hnear := (eventually_all.2 (fun i => hpnear (ρ i) (hρ i) (k i) (hk i))).and
    (hpnear 1 zero_lt_one q hq)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp hnear
  have hsmall' : ∀ t ∈ Ioo (-δ) δ, (∀ i, t ^ k i ∈ Ioo (-(ρ i)) (ρ i)) ∧ t ^ q ∈ Ioo (-1 : ℝ) 1 := by
    intro t ht
    exact hsmall (by simpa [Real.dist_eq, abs_lt] using ht)
  let γ (t : ℝ) (i : Fin n) := g i (t ^ k i)
  have hγ (i : Fin n) : AnalyticOnNhd ℝ (fun t => γ t i) (Ioo (-δ) δ) := by
    intro t ht
    change AnalyticAt ℝ (g i ∘ fun s : ℝ => s ^ k i) t
    have hp : AnalyticAt ℝ (fun s : ℝ => s ^ k i) t := analyticAt_id.pow (k i)
    exact (hga i _ ((hsmall' t ht).1 i)).comp_of_eq hp rfl
  refine ⟨δ, γ, hδ, AnalyticOnNhd.pi hγ, ?_, ?_, ?_⟩
  · apply assemble_graph (interval_definable _ _)
    intro i
    refine scalar_nash_of_equation (hγ i) (timePower_ne_zero (hP i) hq) ?_
    intro t ht
    rw [eval_timePower, ← hkm i, pow_mul]
    exact hrel i _ ((hsmall' t ht).1 i)
  · funext i
    simp only [γ, zero_pow (hk i).ne', hg0, H_eq 0 ⟨le_rfl, zero_lt_one⟩, hz]
  · intro t ht
    have ht' : t ∈ Ioo (-δ) δ := ⟨(neg_neg_of_pos hδ).trans ht.1, ht.2⟩
    have hqmem : t ^ q ∈ Ico (0 : ℝ) 1 := ⟨pow_nonneg ht.1.le _, (hsmall' t ht').2.2⟩
    have heq : γ t = H (t ^ q) := by
      funext i
      change g i (t ^ k i) = H (t ^ q) i
      rw [hpos i _ ⟨pow_pos ht.1 _, ((hsmall' t ht').1 i).2⟩, ← pow_mul, hkm i]
    rw [heq, H_eq _ hqmem]
    exact hmem _ (pow_pos ht.1 _)

theorem analyticNashCurveSelection : AnalyticNashCurveSelection := by
  intro n S a hS ha
  by_cases hacc : a ∈ closure (S \ {a})
  · obtain ⟨δ, γ, hd, han, hg, hzero, hmem⟩ := arc_for_accumulation_point hS hacc
    refine ⟨δ, γ, hd, han, hg, hzero, fun t ht => (hmem t ht).1, fun _ => ⟨?_, ?_⟩⟩
    · have ht : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨by positivity, by linarith⟩
      exact ⟨δ / 2, ⟨by linarith, ht.2⟩, by
        rw [hzero]
        exact (hmem _ ht).2⟩
    · exact fun t ht => (hmem t ht).2
  · have hamem : a ∈ S := by
      by_contra hn
      exact hacc ((closure_mono (show S ⊆ S \ {a} from fun x hx =>
        ⟨hx, fun hxa => hn ((mem_singleton_iff.mp hxa) ▸ hx)⟩)) ha)
    exact ⟨1, fun _ => a, zero_lt_one, fun _ _ => analyticAt_const, constant_graph a, rfl,
      fun _ _ => hamem, fun h => (hacc h).elim⟩

end

end JointGeometry.GEO13_D02_01
