import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C06_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_UnarySmooth
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Topology.Algebra.Order.UpperLower

namespace JointGeometry.GEO13

open FirstOrder Set Filter Topology MeasureTheory
open Specs.JointGeometry.GEO13_UnarySmooth

set_option linter.style.haveILetI false

universe v w

variable {E : Expansion.{0,v,w} ℝ}

open private dCongr dAnd dNot dImp dLt dSingleton dPull dFiniteAll from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private dExists dForall dEval dGraphDomain dGraphRestrict dMember infinite_has_interval
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MonotoneInterval

private abbrev Pred {ι : Type*} (E : Expansion.{0,v,w} ℝ) (P : (ι → ℝ) → Prop) :=
  Definable E {z | P z}

private abbrev Graph (E : Expansion.{0,v,w} ℝ) (s : Set ℝ) (f : ℝ → ℝ) :=
  Pred E (fun z : Fin 2 → ℝ => z 0 ∈ s ∧ f (z 0) = z 1)

private theorem dOr {ι : Type*} {P Q : (ι → ℝ) → Prop}
    (hP : Pred E P) (hQ : Pred E Q) : Pred E (fun z => P z ∨ Q z) :=
  dCongr (dNot (dAnd (dNot hP) (dNot hQ))) (fun _ =>
    (not_and_or.trans (or_congr not_not not_not)).symm)

private theorem dRingLe {ι : Type*} (l r : orderedRingLanguage.Term ι) :
    Pred E (fun z => @Language.Term.realize _ ℝ (orderedRingStructure ℝ) _ z l ≤
      @Language.Term.realize _ ℝ (orderedRingStructure ℝ) _ z r) := by
  letI := orderedRingStructure ℝ
  have h : (∅ : Set ℝ).Definable orderedRingLanguage
      {z : ι → ℝ | l.realize z ≤ r.realize z} := by
    apply Set.empty_definable_iff.mpr
    refine ⟨(Language.leSymb : orderedRingLanguage.Relations 2).formula ![l,r], ?_⟩
    ext z
    simp only [mem_ofPred_eq, Language.Formula.realize_rel]
    rfl
  letI := E.interpretation
  letI : E.inclusion.IsExpansionOn ℝ := E.preserves
  exact (h.map_expansion E.inclusion).mono (empty_subset _)

private abbrev ringNeg {ι : Type*} :=
  Language.Functions.apply₁ (L := orderedRingLanguage) (α := ι) (Sum.inl Ring.negFunc)

private abbrev ringAdd {ι : Type*} :=
  Language.Functions.apply₂ (L := orderedRingLanguage) (α := ι) (Sum.inl Ring.addFunc)

private abbrev ringMul {ι : Type*} :=
  Language.Functions.apply₂ (L := orderedRingLanguage) (α := ι) (Sum.inl Ring.mulFunc)

private abbrev ringSub {ι : Type*} (l r : orderedRingLanguage.Term ι) :=
  ringAdd l (ringNeg r)

private def slopeBound (x y fx fy m c : ℝ) : Prop :=
  (fy + -fx + -(m * (y + -x))) * (fy + -fx + -(m * (y + -x))) ≤
    (c * (y + -x)) * (c * (y + -x))

private theorem dSlopeBound {ι : Type*} (x y fx fy m c : ι) :
    Pred E (fun z => slopeBound (z x) (z y) (z fx) (z fy) (z m) (z c)) := by
  let h := ringSub (.var y) (.var x)
  let l := ringSub (ringSub (.var fy) (.var fx)) (ringMul (.var m) h)
  let r := ringMul (.var c) h
  exact dRingLe (ringMul l l) (ringMul r r)

private theorem dPos {ι : Type*} (j : ι) : Pred E (fun z => 0 < z j) := by
  let zero : orderedRingLanguage.Term ι :=
    .func (Sum.inl Ring.zeroFunc) Fin.elim0
  exact dCongr (dNot (dRingLe (.var j) zero)) (fun _ => not_le.symm)

private theorem dSlopeAt {ι : Type*} {s : Set ℝ} {f : ℝ → ℝ} (hf : Graph E s f)
    (x y m c : ι) :
    Pred E (fun z => z x ∈ s ∧ z y ∈ s ∧ slopeBound (z x) (z y) (f (z x)) (f (z y))
      (z m) (z c)) := by
  refine dEval hf x (P := fun z a =>
    z y ∈ s ∧ slopeBound (z x) (z y) a (f (z y)) (z m) (z c)) ?_
  refine dEval hf (Sum.inl y) (P := fun z b =>
    slopeBound (z (Sum.inl x)) (z (Sum.inl y)) (z (Sum.inr 0)) b
      (z (Sum.inl m)) (z (Sum.inl c))) ?_
  exact dSlopeBound (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y))
    (Sum.inl (Sum.inr 0)) (Sum.inr 0) (Sum.inl (Sum.inl m)) (Sum.inl (Sum.inl c))

private def derivativeFormula (s : Set ℝ) (f : ℝ → ℝ) (x m : ℝ) : Prop :=
  ∀ c > 0, ∃ l < x, ∃ r > x, ∀ y ∈ Ioo l r,
    x ∈ s ∧ y ∈ s ∧ slopeBound x y (f x) (f y) m c

private theorem dDerivativeFormula {s : Set ℝ} {f : ℝ → ℝ} (hf : Graph E s f) :
    Pred E (fun z : Fin 2 → ℝ => derivativeFormula s f (z 0) (z 1)) := by
  unfold derivativeFormula
  apply dForall
  apply dImp (dPos (Sum.inr 0))
  apply dExists
  apply dAnd (dLt (Sum.inr 0) (Sum.inl (Sum.inl 0)))
  apply dExists
  apply dAnd (dLt (Sum.inl (Sum.inl (Sum.inl 0))) (Sum.inr 0))
  apply dForall
  apply dImp (dAnd (dLt (Sum.inl (Sum.inl (Sum.inr 0))) (Sum.inr 0))
    (dLt (Sum.inr 0) (Sum.inl (Sum.inr 0))))
  exact dSlopeAt hf
    (Sum.inl (Sum.inl (Sum.inl (Sum.inl 0)))) (Sum.inr 0)
    (Sum.inl (Sum.inl (Sum.inl (Sum.inl 1)))) (Sum.inl (Sum.inl (Sum.inl (Sum.inr 0))))

private theorem derivativeFormula_iff {s : Set ℝ} {f : ℝ → ℝ} {x m : ℝ} :
    derivativeFormula s f x m ↔ x ∈ interior s ∧ HasDerivAt f m x := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  have bounds (c y : ℝ) (hc : 0 < c) :
      slopeBound x y (f x) (f y) m c ↔
        ‖f y - f x - (y - x) • m‖ ≤ c * ‖y - x‖ := by
    simp [slopeBound, ← pow_two, sq_le_sq, Real.norm_eq_abs, abs_mul,
      abs_of_pos hc, smul_eq_mul, sub_eq_add_neg, mul_comm m]
  constructor
  · intro h
    refine ⟨?_, fun c hc => ?_⟩
    · obtain ⟨l, hl, r, hr, h⟩ := h 1 zero_lt_one
      exact mem_interior_iff_mem_nhds.mpr
        (mem_of_superset (Ioo_mem_nhds hl hr) fun y hy => (h y hy).2.1)
    · obtain ⟨l, hl, r, hr, h⟩ := h _ hc
      exact mem_of_superset (Ioo_mem_nhds hl hr) fun y hy => (bounds _ y hc).mp (h y hy).2.2
  · rintro ⟨hx, hd⟩ c hc
    obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (inter_mem (mem_interior_iff_mem_nhds.mp hx) (hd hc))
    exact ⟨l, hl, r, hr, fun y hy =>
      ⟨interior_subset hx, (hsub hy).1, (bounds c y hc).mpr (hsub hy).2⟩⟩

private theorem dInterior {s : Set ℝ} (hs : Definable₁ E s) : Definable₁ E (interior s) := by
  change Pred E (fun z : Fin 1 → ℝ => z 0 ∈ interior s)
  refine dCongr (P := fun z : Fin 1 → ℝ =>
    ∃ l < z 0, ∃ r > z 0, ∀ y ∈ Ioo l r, y ∈ s) ?_ ?_
  · apply dExists
    apply dAnd (dLt (Sum.inr 0) (Sum.inl 0))
    apply dExists
    apply dAnd (dLt (Sum.inl (Sum.inl 0)) (Sum.inr 0))
    apply dForall
    exact dImp (dAnd (dLt (Sum.inl (Sum.inl (Sum.inr 0))) (Sum.inr 0))
      (dLt (Sum.inr 0) (Sum.inl (Sum.inr 0)))) (dMember hs (Sum.inr 0))
  · intro z
    rw [mem_interior_iff_mem_nhds, mem_nhds_iff_exists_Ioo_subset]
    exact ⟨fun ⟨l, r, ⟨hl, hr⟩, h⟩ => ⟨l, hl, r, hr, h⟩,
      fun ⟨l, hl, r, hr, h⟩ => ⟨l, r, ⟨hl, hr⟩, h⟩⟩

private theorem dDifferentiable {s : Set ℝ} {f : ℝ → ℝ} (hf : Graph E s f) :
    Definable₁ E {x ∈ interior s | DifferentiableAt ℝ f x} := by
  refine dCongr (dExists (P := fun z : Fin 1 → ℝ => derivativeFormula s f (z 0))
    (dPull (dDerivativeFormula hf) (![Sum.inl 0, Sum.inr 0] : Fin 2 → Fin 1 ⊕ Fin 1))) ?_
  intro z
  change (_ ∧ DifferentiableAt ℝ f (z 0)) ↔ ∃ m, derivativeFormula s f (z 0) m
  simp only [derivativeFormula_iff]
  exact ⟨fun ⟨hx, hd⟩ => ⟨_, hx, hd.hasDerivAt⟩,
    fun ⟨_, hx, hd⟩ => ⟨hx, hd.differentiableAt⟩⟩

private theorem dBadDerivative {s : Set ℝ} {f : ℝ → ℝ} (hf : Graph E s f) :
    Definable₁ E {x ∈ interior s | ¬ DifferentiableAt ℝ f x} :=
  by
    refine dCongr (dAnd (dInterior (dGraphDomain hf)) (dNot (dDifferentiable hf))) ?_
    intro z
    change (z 0 ∈ interior s ∧ ¬ DifferentiableAt ℝ f (z 0)) ↔
      z 0 ∈ interior s ∧ ¬ (z 0 ∈ interior s ∧ DifferentiableAt ℝ f (z 0))
    tauto

private theorem dDeriv {s : Set ℝ} {f : ℝ → ℝ} (hf : Graph E s f) :
    Graph E (interior s) (deriv f) := by
  refine dCongr (dOr (dDerivativeFormula hf)
    (dAnd (dMember (dBadDerivative hf) (0 : Fin 2)) (dPull (dSingleton E 0) (fun _ : Fin 1 => (1 : Fin 2))))) ?_
  intro z
  change (z 0 ∈ interior s ∧ deriv f (z 0) = z 1) ↔
    derivativeFormula s f (z 0) (z 1) ∨
      ((z 0 ∈ interior s ∧ ¬ DifferentiableAt ℝ f (z 0)) ∧ z 1 = 0)
  rw [derivativeFormula_iff]
  constructor
  · rintro ⟨hx, hm⟩
    by_cases hd : DifferentiableAt ℝ f (z 0)
    · exact Or.inl ⟨hx, hm ▸ hd.hasDerivAt⟩
    · exact Or.inr ⟨⟨hx, hd⟩, hm.symm.trans (deriv_zero_of_not_differentiableAt hd)⟩
  · rintro (⟨hx, hd⟩ | ⟨⟨hx, hd⟩, hm⟩)
    · exact ⟨hx, hd.deriv⟩
    · exact ⟨hx, (deriv_zero_of_not_differentiableAt hd).trans hm.symm⟩

private theorem real_monotone_partition {s : Set ℝ} {f : ℝ → ℝ}
    (ho : IsOMinimal E) (hs : OrdConnected s) (hf : Graph E s f) :
    ∃ cuts : Finset ℝ, (cuts : Set ℝ) ⊆ s ∧
      ∀ t : Set ℝ, t.Nonempty → OrdConnected t → t ⊆ s \ (cuts : Set ℝ) →
        ContinuousOn f t ∧
          ((∃ y : ℝ, ∀ x ∈ t, f x = y) ∨ StrictMonoOn f t ∨ StrictAntiOn f t) := by
  have h := monotonicity_and_one_sided_limits E ho hs hf
  have eqTopology : (inferInstance : TopologicalSpace ℝ) = Preorder.topology ℝ :=
    OrderTopology.topology_eq_generate_intervals
  obtain ⟨cuts, hsub, hparts⟩ := h.1
  refine ⟨cuts, hsub, fun t ht htc hts => ?_⟩
  obtain ⟨hc, hm⟩ := hparts t ht htc hts
  exact ⟨(congrArg (fun τ => @ContinuousOn ℝ ℝ τ τ f t) eqTopology).mpr hc, hm⟩

private theorem exists_differentiableAt_of_monotoneOn {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : MonotoneOn f (Ioo a b)) :
    ∃ x ∈ Ioo a b, DifferentiableAt ℝ f x := by
  have hvol : volume (Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
  obtain ⟨x, hx, hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol
    (hf.ae_differentiableWithinAt isOpen_Ioo.measurableSet)
  exact ⟨x, hx, hd.differentiableAt (isOpen_Ioo.mem_nhds hx)⟩

private theorem finite_badDerivative {s : Set ℝ} {f : ℝ → ℝ}
    (ho : IsOMinimal E) (hs : OrdConnected s) (hf : Graph E s f) :
    {x ∈ interior s | ¬ DifferentiableAt ℝ f x}.Finite := by
  by_contra h
  obtain ⟨a, b, hab, hbad⟩ := infinite_has_interval ho (dBadDerivative hf) h
  obtain ⟨cuts, _, hcuts⟩ := real_monotone_partition ho hs hf
  have hopen : IsOpen (Ioo a b \ (cuts : Set ℝ)) :=
    isOpen_Ioo.sdiff cuts.finite_toSet.isClosed
  have hne : (Ioo a b \ (cuts : Set ℝ)).Nonempty := by
    by_contra! hn
    exact (Set.Ioo_infinite hab) (cuts.finite_toSet.subset
      (fun x hx => by
        by_contra hxc
        have : x ∈ Ioo a b \ (cuts : Set ℝ) := ⟨hx, hxc⟩
        simp [hn] at this))
  obtain ⟨l, r, hlr, hsub⟩ := hopen.exists_Ioo_subset hne
  have hsub' : Ioo l r ⊆ s \ (cuts : Set ℝ) :=
    fun x hx => ⟨interior_subset (hbad (hsub hx).1).1, (hsub hx).2⟩
  rcases (hcuts _ (nonempty_Ioo.mpr hlr) ordConnected_Ioo hsub').2 with
    ⟨c, hc⟩ | hmono | hanti
  · obtain ⟨x, hx, hd⟩ := exists_differentiableAt_of_monotoneOn hlr
      (fun x hx y hy _ => le_of_eq ((hc x hx).trans (hc y hy).symm))
    exact (hbad (hsub hx).1).2 hd
  · obtain ⟨x, hx, hd⟩ := exists_differentiableAt_of_monotoneOn hlr hmono.monotoneOn
    exact (hbad (hsub hx).1).2 hd
  · obtain ⟨x, hx, hd⟩ := exists_differentiableAt_of_monotoneOn (f := fun x => -f x) hlr
      (fun x hx y hy hxy => neg_le_neg (hanti.antitoneOn hx hy hxy))
    exact (hbad (hsub hx).1).2 (by simpa using hd.neg)

private theorem real_openInterval_isOpen (a : WithBot ℝ) (b : WithTop ℝ) :
    IsOpen (openInterval a b) := by
  cases a <;> cases b
  · simp [Specs.JointGeometry.GEO13_OMin.openInterval]
  · simpa [Specs.JointGeometry.GEO13_OMin.openInterval, Iio] using (isOpen_Iio : IsOpen (Iio _ : Set ℝ))
  · simpa [Specs.JointGeometry.GEO13_OMin.openInterval, Ioi] using (isOpen_Ioi : IsOpen (Ioi _ : Set ℝ))
  · simpa [Specs.JointGeometry.GEO13_OMin.openInterval, Ioo] using (isOpen_Ioo : IsOpen (Ioo _ _ : Set ℝ))

private theorem finite_outside_interior {s : Set ℝ} (ho : IsOMinimal E)
    (hs : Definable₁ E s) : (s \ interior s).Finite := by
  obtain ⟨pts, intervals, he⟩ := ho s hs
  apply pts.finite_toSet.subset
  rintro x ⟨hx, hxi⟩
  rw [he, mem_union] at hx
  rcases hx with hx | hx
  · exact hx
  · obtain ⟨p, hp, hx⟩ := mem_iUnion₂.mp hx
    have hsub : openInterval p.1 p.2 ⊆ s := by
      rw [he]
      exact fun _ hy => Or.inr (mem_iUnion₂.mpr ⟨p, hp, hy⟩)
    exact (hxi (interior_maximal hsub (real_openInterval_isOpen p.1 p.2) hx)).elim

private theorem dRemoveFinset (E : Expansion.{0,v,w} ℝ) (cuts : Finset ℝ) :
    Definable₁ E ((cuts : Set ℝ)ᶜ) := by
  classical
  change Pred E (fun z : Fin 1 → ℝ => z 0 ∉ (cuts : Set ℝ))
  exact dCongr (dFiniteAll (κ := {x // x ∈ cuts}) (fun k => dNot (dSingleton E k.val)))
    (fun z => ⟨fun hz k h => hz (h.symm ▸ k.property), fun hn hz => hn ⟨z 0, hz⟩ rfl⟩)

theorem unary_smooth : unarySmoothStatement.{v,w} := by
  classical
  intro E ho s f hs hf
  let bad := {x ∈ interior s | ¬ DifferentiableAt ℝ f x}
  let hbad : bad.Finite := finite_badDerivative ho hs hf
  let hend : (s \ interior s).Finite := finite_outside_interior ho (dGraphDomain hf)
  have hd := dDeriv hf
  obtain ⟨dCuts, hdCuts, hpartition⟩ := real_monotone_partition ho hs.interior hd
  let cuts := hend.toFinset ∪ hbad.toFinset ∪ dCuts
  have hcuts (x : ℝ) : x ∈ cuts ↔ x ∈ s \ interior s ∨ x ∈ bad ∨ x ∈ dCuts := by
    simp [cuts]
  have hsub : (cuts : Set ℝ) ⊆ s := by
    intro x hx
    rcases (hcuts x).mp hx with hx | hx | hx
    · exact hx.1
    · exact interior_subset hx.1
    · exact interior_subset (hdCuts hx)
  have hdomain : s \ (cuts : Set ℝ) = interior s \ (cuts : Set ℝ) := by
    ext x
    refine ⟨fun ⟨hx, hxc⟩ => ⟨?_, hxc⟩, fun ⟨hx, hxc⟩ => ⟨interior_subset hx, hxc⟩⟩
    by_contra h
    exact hxc ((hcuts x).mpr (Or.inl ⟨hx, h⟩))
  refine ⟨cuts, hsub, ?_⟩
  rw [hdomain]
  let D := interior s \ (cuts : Set ℝ)
  have hD : IsOpen D := isOpen_interior.sdiff cuts.finite_toSet.isClosed
  have hdiff : DifferentiableOn ℝ f D := by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    by_contra h
    exact hx.2 ((hcuts x).mpr (Or.inr (Or.inl ⟨hx.1, h⟩)))
  have hcont : ContinuousOn (deriv f) D := by
    intro x hx
    obtain ⟨l, r, hxr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hD.mem_nhds hx)
    have hI : Ioo l r ⊆ interior s \ (dCuts : Set ℝ) :=
      fun y hy => ⟨(hsub hy).1, fun hy' => (hsub hy).2 ((hcuts y).mpr (Or.inr (Or.inr hy')))⟩
    exact (((hpartition _ ⟨x, hxr⟩ ordConnected_Ioo hI).1 x hxr).continuousAt
      (isOpen_Ioo.mem_nhds hxr)).continuousWithinAt
  refine ⟨hD, ?_, dGraphRestrict hd
    (dAnd (dInterior (dGraphDomain hf)) (dRemoveFinset E cuts)) sdiff_subset⟩
  have hc := (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hD).mpr
    ⟨hdiff, by simp, (contDiffOn_zero.mpr hcont)⟩
  simpa using hc

end JointGeometry.GEO13
