import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FlatRelaxation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FlatTestAction

noncomputable section
open UniformSpace Filter Topology
open scoped ENNReal
namespace A056.Flat
variable {N : ℕ} {m : ℤ}

private def below (N : ℕ) (m : ℤ) (b : ℝ≥0∞) : Set (Chain N m) :=
  {A | ∃ P : PolyhedralChain N m, embed P = A ∧ polyhedralMass P < b}

-- A strict upper bound on the infimum gives a sequence visiting this sublevel frequently.
private lemma mem_closure_below {A : Chain N m} {b : ℝ≥0∞} (h : mass A < b) :
    A ∈ closure (below N m b) := by
  obtain ⟨P, hP⟩ := iInf_lt_iff.mp h
  obtain ⟨ht, hl⟩ := iInf_lt_iff.mp hP
  apply mem_closure_iff_nhds.mpr
  intro s hs
  obtain ⟨i, hi, his⟩ := ((frequently_lt_of_liminf_lt (by isBoundedDefault) hl).and_eventually
    (ht.eventually (eventually_mem_set.mpr hs))).exists
  exact ⟨embed (P i), his, P i, rfl, hi⟩

private lemma seq_below {A : Chain N m} {b : ℝ≥0∞} (h : A ∈ closure (below N m b)) :
    ∃ P : ℕ → PolyhedralChain N m, Tendsto (fun i => embed (P i)) atTop (𝓝 A) ∧
      ∀ i, polyhedralMass (P i) < b := by
  obtain ⟨x, hx, ht⟩ := mem_closure_iff_seq_limit.mp h
  unfold below at hx
  simp only [Set.mem_ofPred_eq] at hx
  choose P he hp using hx
  exact ⟨P, by simpa only [he] using ht, hp⟩

private lemma mass_le_of_seq {A : Chain N m} {b : ℝ≥0∞} (P : ℕ → PolyhedralChain N m)
    (ht : Tendsto (fun i => embed (P i)) atTop (𝓝 A)) (hp : ∀ i, polyhedralMass (P i) ≤ b) :
    mass A ≤ b :=
  iInf_le_of_le P (iInf_le_of_le ht
    (liminf_le_of_frequently_le' (Eventually.of_forall hp).frequently))

theorem mass_lsc : LowerSemicontinuous (mass (N := N) (m := m)) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro b
  apply isClosed_of_closure_subset
  intro A hA
  change mass A ≤ b
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  have h : A ∈ closure (below N m c) := by
    apply closure_minimal _ isClosed_closure hA
    intro B hB
    exact mem_closure_below (lt_of_le_of_lt (show mass B ≤ b from hB) hc)
  obtain ⟨P, ht, hp⟩ := seq_below h
  exact mass_le_of_seq P ht fun i => (hp i).le

-- Vary the two strict upper bounds independently, including when a mass is infinite.
theorem mass_add (A B : Chain N m) : mass (A+B) ≤ mass A + mass B := by
  apply tsub_le_iff_right.mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro a ha
  apply tsub_le_iff_right.mpr
  apply tsub_le_iff_left.mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  apply tsub_le_iff_left.mpr
  obtain ⟨P, ht, hp⟩ := seq_below (mem_closure_below ha)
  obtain ⟨Q, hu, hq⟩ := seq_below (mem_closure_below hb)
  refine mass_le_of_seq (fun i => P i + Q i) ?_ fun i =>
    (IntegerFlatMetric.mass_add _ _).trans (add_le_add (hp i).le (hq i).le)
  simpa only [embed, Completion.coe_add] using ht.add hu

/-- Continuous lower bounds on the polyhedral mass persist under relaxation. -/
theorem continuous_le_mass (f : Chain N m → ℝ≥0∞) (hf : Continuous f)
    (h : ∀ P, f (embed P) ≤ polyhedralMass P) (A : Chain N m) : f A ≤ mass A := by
  refine le_iInf fun P => le_iInf fun ht => ?_
  exact (hf.continuousAt.tendsto.comp ht).liminf_eq.symm.le.trans
    (liminf_le_liminf (Eventually.of_forall fun i => h (P i)))

theorem norm_le_mass (A : Chain N m) : norm A ≤ mass A := by
  refine continuous_le_mass norm (ENNReal.continuous_ofReal.comp continuous_norm) ?_ A
  intro P
  rw [norm_embed]
  exact IntegerFlatMetric.flat_le_mass P

theorem currentMass_le_mass (A : Chain N m) : currentMass (toCurrent N m A) ≤ mass A := by
  refine iSup_le fun α => iSup_le fun hs => iSup_le fun hc => ?_
  refine continuous_le_mass (fun B => ENNReal.ofReal (pairing α B))
    (ENNReal.continuous_ofReal.comp (pairing_continuous α)) ?_ A
  intro P
  rw [pairing_embed]
  exact le_iSup_of_le α (le_iSup_of_le hs (le_iSup_of_le hc le_rfl))

@[simp] theorem mass_embed (P : PolyhedralChain N m) : mass (embed P) = polyhedralMass P := by
  refine le_antisymm (mass_le_of_seq (fun _ => P) tendsto_const_nhds (fun _ => le_rfl)) ?_
  simpa only [toCurrent_embed, polyhedralMass] using currentMass_le_mass (embed P)

theorem exists_approx (A : Chain N m) (hA : mass A < ∞) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ P : PolyhedralChain N m, norm (embed P - A) < ε ∧
      polyhedralMass P < mass A + ε ∧ mass A < polyhedralMass P + ε := by
  have h := ENNReal.lt_add_right hA.ne hε.ne'
  obtain ⟨P, ht, hp⟩ := seq_below (mem_closure_below h)
  have h₁ : ∀ᶠ i in atTop, norm (embed (P i) - A) < ε := by
    have ht' := (ENNReal.continuous_ofReal.tendsto _).comp (ht.sub_const A).norm
    rw [sub_self, norm_zero, ENNReal.ofReal_zero] at ht'
    exact ht'.eventually (gt_mem_nhds hε)
  have hl : LowerSemicontinuous (fun B : Chain N m => mass B + ε) :=
    mass_lsc.add continuous_const.lowerSemicontinuous
  obtain ⟨i, hi, hi'⟩ := (h₁.and (ht.eventually (hl A _ h))).exists
  exact ⟨P i, hi, hp i, by simpa only [mass_embed] using hi'⟩

theorem normal_of_normalMass_lt_top (A : Chain N m) (h : normalMass A < ∞) :
    IsNormalCurrent (toCurrent N m A) := by
  obtain ⟨h₁, h₂⟩ := ENNReal.add_lt_top.mp h
  refine ⟨(currentMass_le_mass A).trans_lt h₁, ?_⟩
  rw [← toCurrent_boundary]
  exact (currentMass_le_mass _).trans_lt h₂

theorem relaxation : Spec.relaxation := by
  refine ⟨metricLaws, boundaryClosed, fun N => ⟨toCurrent N, fun m =>
    ⟨fun P => ⟨toCurrent_embed P, mass_embed P⟩, fun α => pairing_continuous α,
      mass_lsc, fun A => ⟨mass_add A, exists_approx A, norm_le_mass A,
        currentMass_le_mass A, toCurrent_boundary A, normal_of_normalMass_lt_top A⟩⟩⟩⟩

end A056.Flat
