import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C01_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_01

namespace PC2D1.FND06.C01_03
open FND05.SequenceTrees TopologicalSpace PolishSpace Set
universe u v

private theorem keepClopen {X : Type u} {r t : TopologicalSpace X}
    (h : r ≤ t) {s : Set X} (hs : @IsClopen X t s) : @IsClopen X r s :=
  ⟨hs.1.mono h, hs.2.mono h⟩

private theorem simultaneous {X : Type u} [t : TopologicalSpace X] [PolishSpace X]
    (S : Set (Set X)) (hc : S.Countable) (hm : ∀ s ∈ S, @MeasurableSet X (borel X) s) :
    ∃ r : TopologicalSpace X, r ≤ t ∧ @PolishSpace X r ∧ ∀ s ∈ S, @IsClopen X r s := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have : Countable S := hc.to_subtype
  have h : ∀ s : S, IsClopenable (s : Set X) := fun s => (hm s s.2).isClopenable
  choose T leT pol closedT openT using h
  obtain ⟨r, hr, hrt, hp⟩ := exists_polishSpace_forall_le T leT pol
  exact ⟨r, hrt, hp, fun s hs => keepClopen (hr ⟨s, hs⟩)
    ⟨closedT ⟨s, hs⟩, openT ⟨s, hs⟩⟩⟩

/-- At each stage make a countable basis from the preceding stage clopen. -/
private theorem zeroRefinement (X : Type u) [t : TopologicalSpace X] [p : PolishSpace X] :
    ∃ r : TopologicalSpace X, r ≤ t ∧ @PolishSpace X r ∧ @ZeroDimensionalSpace X r := by
  let P := {q : TopologicalSpace X // @PolishSpace X q}
  have step : ∀ q : P, ∃ (B : Set (Set X)) (r : P),
      @IsTopologicalBasis X q.val B ∧ r.val ≤ q.val ∧ ∀ s ∈ B, @IsClopen X r.val s := by
    intro q
    let _ : TopologicalSpace X := q.val
    have : PolishSpace X := q.property
    let _ : MeasurableSpace X := borel X
    have : BorelSpace X := ⟨rfl⟩
    obtain ⟨B, hc, -, hb⟩ := exists_countable_basis X
    obtain ⟨r, hl, hp, h⟩ := simultaneous B hc fun s hs => (hb.isOpen hs).measurableSet
    exact ⟨B, ⟨r, hp⟩, hb, hl, h⟩
  choose B nextP basis smaller clop using step
  let a : ℕ → P := Nat.rec ⟨t, p⟩ (fun _ q => nextP q)
  let T : ℕ → TopologicalSpace X := fun n => (a n).val
  have hle (n : ℕ) : T n ≤ T 0 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (smaller (a n)).trans ih
  refine ⟨⨅ n, T n, iInf_le T 0, PolishSpace.iInf ⟨0, hle⟩ (fun n => (a n).property), ?_⟩
  have hb := IsTopologicalBasis.iInf (t := T) (T := fun n => B (a n)) (fun n => basis (a n))
  let _ : TopologicalSpace X := ⨅ n, T n
  refine ZeroDimensionalSpace.of_isTopologicalBasis ?_ hb
  rintro _ ⟨U, F, hU, rfl⟩
  exact isClopen_biInter_finset fun n hn =>
    keepClopen (iInf_le T (n+1)) (clop (a n) _ (hU n hn))

theorem refine_borel {X : Type u} [t : TopologicalSpace X] [p : PolishSpace X]
    (S : Set (Set X)) (hc : S.Countable) (hm : ∀ s ∈ S, @MeasurableSet X (borel X) s) :
    ∃ r : TopologicalSpace X, r ≤ t ∧ @PolishSpace X r ∧ @ZeroDimensionalSpace X r ∧
      @borel X r = @borel X t ∧ ∀ s ∈ S, @IsClopen X r s := by
  obtain ⟨q, hq, pq, hS⟩ := simultaneous S hc hm
  obtain ⟨r, hr, pr, zr⟩ := @zeroRefinement X q pq
  exact ⟨r, hr.trans hq, pr, zr, MeasureTheory.borel_eq_borel_of_le pr p (hr.trans hq),
    fun s hs => keepClopen hr (hS s hs)⟩

theorem refine_map {X : Type u} {Y : Type v} [t : TopologicalSpace X] [PolishSpace X]
    [q : TopologicalSpace Y] [SecondCountableTopology Y] (f : X → Y)
    (hf : @Measurable X Y (borel X) (borel Y) f) :
    ∃ r : TopologicalSpace X, r ≤ t ∧ @PolishSpace X r ∧ @ZeroDimensionalSpace X r ∧
      @borel X r = @borel X t ∧ @Continuous X Y r q f := by
  let _ : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨B, hc, -, hb⟩ := exists_countable_basis Y
  have hm : ∀ s ∈ (fun u => f ⁻¹' u) '' B, @MeasurableSet X (borel X) s := by
    rintro _ ⟨u, hu, rfl⟩
    exact hf (hb.isOpen hu).measurableSet
  obtain ⟨r, hr, pr, zr, he, hs⟩ := refine_borel _ (hc.image _) hm
  refine ⟨r, hr, pr, zr, he, ?_⟩
  let _ : TopologicalSpace X := r
  exact hb.continuous_iff.mpr fun u hu => (hs _ (mem_image_of_mem _ hu)).2

theorem irrational_singleton (x : ℝ) (_hx : Irrational x) :
    IsNowhereDense ({x} : Set ℝ) ∧
    let t : TopologicalSpace ℝ := inferInstance
    ∃ r : TopologicalSpace ℝ, r ≤ t ∧
      @PolishSpace ℝ r ∧ @ZeroDimensionalSpace ℝ r ∧ @borel ℝ r = @borel ℝ t ∧
      @IsClopen ℝ r {x} := by
  constructor
  · rw [IsNowhereDense, closure_singleton, interior_singleton]
  · have hm : ∀ s ∈ ({ {x} } : Set (Set ℝ)), @MeasurableSet ℝ (borel ℝ) s := by
      intro s hs
      rw [mem_singleton_iff.mp hs]
      exact measurableSet_singleton x
    obtain ⟨r, hr, pr, zr, he, hs⟩ := refine_borel _ (countable_singleton _) hm
    exact ⟨r, hr, pr, zr, he, hs _ rfl⟩

theorem closed_baire_bijection (X : Type u) [t : TopologicalSpace X] [PolishSpace X] :
    ∃ s : Set Baire, IsClosed s ∧ ∃ f : s → X, Continuous f ∧ Function.Bijective f := by
  obtain ⟨r, hr, pr, zr⟩ := zeroRefinement X
  obtain ⟨s, hs, ⟨e⟩⟩ := @C01_01.closed_baire_model X r pr zr
  refine ⟨s, hs, e.symm, ?_, e.symm.bijective⟩
  exact continuous_def.mpr fun u hu => continuous_def.mp e.symm.continuous u (hr u hu)

end PC2D1.FND06.C01_03
