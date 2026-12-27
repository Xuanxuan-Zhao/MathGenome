import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.BadMartingale
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.DistantTree
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.PartitionData
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D02_05

open Set MeasureTheory Filter Specs.JointAnalysis.AN08
open scoped Topology
namespace JointAnalysis.AN08
universe u v
namespace Bad
noncomputable section
open scoped Classical
abbrev D := Ico (0 : ℝ) 1
abbrev Ω := ULift.{v} D
def coord (t : Ω.{v}) : ℝ := t.down.val
def μ : Measure Ω.{v} := volume.comap coord

theorem emb : MeasurableEmbedding coord.{v} :=
  (MeasurableEmbedding.subtype_coe (show MeasurableSet D from measurableSet_Ico)).comp
    MeasurableEquiv.ulift.measurableEmbedding

theorem ran : range coord.{v} = D :=
  Set.ext fun t => ⟨by rintro ⟨s,rfl⟩; exact s.down.property,
    fun ht => ⟨ULift.up ⟨t,ht⟩, rfl⟩⟩

instance prob : IsProbabilityMeasure μ.{v} where
  measure_univ := by
    rw [μ, emb.comap_apply, image_univ, ran, D, Real.volume_Ico]
    simp

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Set X}

theorem transport (f : ℝ → X) {A : Set ℝ} (ha : A ⊆ D) :
    (∫ t in coord ⁻¹' A, f (coord t) ∂μ.{v}) = ∫ t in A, f t := by
  rw [← emb.setIntegral_map, μ, emb.map_comap, ran, Measure.restrict_restrict_of_subset ha]

abbrev Level (S : Set X) := IntervalLevel D S

def parts (p : ℕ → Level S)
    (hr : ∀ n B, B ∈ (p (n+1)).cells → ∃ A ∈ (p n).cells, B ⊆ A) :
    RefiningPartitions Ω.{v} where
  cells n := (p n).finite.toFinset.image (fun A => coord ⁻¹' A)
  measurable n A ha := by
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨a,b,_,rfl⟩ := (p n).interval B ((p n).finite.mem_toFinset.mp hB)
    exact emb.measurable measurableSet_Ico
  cover n := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨A,ha,ht⟩ := mem_sUnion.mp ((p n).cover.symm.subset
      (show coord t ∈ D from t.down.property))
    exact mem_iUnion₂.mpr ⟨_, Finset.mem_image.mpr
      ⟨A,(p n).finite.mem_toFinset.mpr ha,rfl⟩, ht⟩
  disjoint n := by
    intro A ha B hb h
    obtain ⟨A,ha₁,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨B,hb₁,rfl⟩ := Finset.mem_image.mp hb
    apply Set.disjoint_left.mpr
    intro t ht ht'
    apply h
    have he := (p n).disjoint.elim ((p n).finite.mem_toFinset.mp ha₁)
      ((p n).finite.mem_toFinset.mp hb₁)
      (fun hd => Set.disjoint_left.mp hd (show coord t ∈ A from ht) ht')
    rw [he]
  refine n B hb := by
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨C,hc,hsub⟩ := hr n A ((p _).finite.mem_toFinset.mp ha)
    exact ⟨_, Finset.mem_image.mpr ⟨C,(p n).finite.mem_toFinset.mpr hc,rfl⟩,
      preimage_mono hsub⟩

omit [NormedSpace ℝ X] in
theorem intVal (q : Level S) : IntegrableOn q.val D := by
  have eq : D = ⋃ A ∈ q.cells, A := by rw [← sUnion_eq_biUnion, q.cover]
  apply IntegrableOn.mono_set _ eq.subset
  rw [integrableOn_finite_biUnion q.finite]
  intro A ha
  obtain ⟨a,b,hab,rfl⟩ := q.interval A ha
  exact (integrableOn_const (C := q.val a) (by rw [Real.volume_Ico]; finiteness)).congr_fun
    (fun t ht => q.constant _ ha a ⟨le_rfl,hab⟩ t ht) measurableSet_Ico

/-- The unique cell containing a point of D, empty outside D. -/
def cell (q : Level S) (t : ℝ) : Set ℝ := ⋃₀ {A ∈ q.cells | t ∈ A}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem cell_eq (q : Level S) {A} (ha : A ∈ q.cells) {t} (ht : t ∈ A) :
    cell q t = A := by
  refine Subset.antisymm ?_ (subset_sUnion_of_mem ⟨ha,ht⟩)
  intro s hs
  obtain ⟨B,⟨hb,ht'⟩,hs⟩ := mem_sUnion.mp hs
  rwa [q.disjoint.elim ha hb (fun h => Set.disjoint_left.mp h ht ht')]

variable (p : ℕ → Level S)

def defect (n : ℕ) (t : ℝ) : X :=
  let A := cell (p n) t
  (volume.real A)⁻¹ • (∫ s in A, (p (n+1)).val s) - (p n).val t

/-- Cumulative mean error strictly before level n. -/
def corr (n : ℕ) (t : ℝ) := ∑ k ∈ Finset.range n, defect p k t
def val (n : ℕ) (t : ℝ) := (p n).val t - corr p n t

theorem succ (n : ℕ) (t : ℝ) :
    corr p (n+1) t = corr p n t + defect p n t := Finset.sum_range_succ _ _

variable {ε : ℝ} {η : ℕ → ℝ}
  (step : ∀ n, DistantStep ε (η n) (p n) (p (n+1)))
include step

theorem fixed (n : ℕ) {A} (ha : A ∈ (p n).cells) {s t} (hs : s ∈ A) (ht : t ∈ A) :
    corr p n s = corr p n t := by
  induction n generalizing A with
  | zero => simp [corr]
  | succ n ih =>
    obtain ⟨B,hb,h⟩ := (step n).1 A ha
    rw [succ, succ, ih hb (h hs) (h ht)]
    simp only [defect, cell_eq _ hb (h hs), cell_eq _ hb (h ht),
      (p n).constant _ hb s (h hs) t (h ht)]

theorem small (n : ℕ) {t} (ht : t ∈ D) : ‖defect p n t‖ ≤ η n := by
  obtain ⟨A,ha,ht'⟩ := mem_sUnion.mp ((p n).cover.symm.subset ht)
  simpa only [defect, cell_eq _ ha ht', dist_eq_norm] using
    ((step n).2.2 A ha t ht').le

variable [CompleteSpace X]

theorem consistent (n : ℕ) {A} (ha : A ∈ (p n).cells) :
    (∫ t in A, val p (n+1) t) = ∫ t in A, val p n t := by
  obtain ⟨a,b,hab,rfl⟩ := (p n).interval A ha
  have ha' : a ∈ Ico a b := ⟨le_rfl,hab⟩
  have sub : Ico a b ⊆ D := (subset_sUnion_of_mem ha).trans (p n).cover.subset
  have hn : volume.real (Ico a b) ≠ 0 := by
    rw [Real.volume_real_Ico_of_le hab.le]
    exact (sub_pos.mpr hab).ne'
  have h₁ : EqOn (val p (n+1)) (fun t => (p (n+1)).val t - corr p (n+1) a) (Ico a b) := by
    intro t ht
    simp only [val, succ, fixed p step n ha ht ha', defect, cell_eq _ ha ht,
      cell_eq _ ha ha', (p n).constant _ ha t ht a ha']
  have h₂ : EqOn (val p n) (fun _ => (p n).val a - corr p n a) (Ico a b) := by
    intro t ht
    rw [val, fixed p step n ha ht ha', (p n).constant _ ha t ht a ha']
  rw [setIntegral_congr_fun measurableSet_Ico h₁, setIntegral_congr_fun measurableSet_Ico h₂,
    integral_sub ((intVal (p (n+1))).mono_set sub)
      (integrableOn_const (C := corr p (n+1) a) (by rw [Real.volume_Ico]; finiteness)),
    setIntegral_const, setIntegral_const, succ]
  simp only [defect, cell_eq _ ha ha', smul_add, smul_sub, smul_inv_smul₀ hn]
  abel

omit [CompleteSpace X] in
theorem jump (he : ∀ n, η n ≤ ε / 2) (n : ℕ) {t} (ht : t ∈ D) :
    ε / 2 ≤ ‖val p (n+1) t - val p n t‖ := by
  have h := (step n).2.1 t ht
  rw [dist_eq_norm] at h
  have eq : (p (n+1)).val t - (p n).val t =
      (val p (n+1) t - val p n t) + defect p n t := by
    unfold val
    rw [succ]
    abel
  rw [eq] at h
  linarith [h.trans (norm_add_le _ _), small p step n ht, he n]

omit step in
theorem noLimit (d : PartitionMartingale μ.{v} X) (hε : 0 < ε)
    (hj : ∀ n, ε / 2 ≤ ∫ t, ‖d.u (n+1) t - d.u n t‖ ∂μ) :
    ¬ ConvergesL1 μ d.u := by
  rintro ⟨hi,g,hg,ht⟩
  have hlim := (ht.comp (tendsto_add_atTop_nat 1)).add ht
  have hle : ε / 2 ≤ (0 : ℝ) + 0 := by
    apply ge_of_tendsto hlim
    filter_upwards with n
    refine (hj n).trans ?_
    refine le_trans ?_ (integral_add ((hi (n+1)).sub hg).norm ((hi n).sub hg).norm).le
    apply integral_mono ((hi (n+1)).sub (hi n)).norm
      (((hi (n+1)).sub hg).norm.add ((hi n).sub hg).norm)
    intro t
    simpa only [Pi.add_apply, Pi.sub_apply, sub_sub_sub_cancel_right] using
      norm_sub_le (d.u (n+1) t - g t) (d.u n t - g t)
  linarith

end
end Bad

open Bad in
theorem badMartingale : badMartingaleType.{u,v} := by
  classical
  intro X _ _ _ S hn hb _ _ hnd
  have fail := mt (dentableIffBall S hn hb).mpr hnd
  push Not at fail
  obtain ⟨ε,hε,hull⟩ := fail
  let η : ℕ → ℝ := fun n => ε / 8 * (1/2 : ℝ)^n
  have pos (n) : 0 < η n := by unfold η; positivity
  have half (n) : η (n+1) = η n / 2 := by unfold η; rw [pow_succ]; ring
  have le (n) : η n ≤ ε / 2 := by
    induction n with
    | zero => simp only [η,pow_zero,mul_one]; linarith
    | succ n ih => rw [half]; linarith
  obtain ⟨p,_,step⟩ := distantTree hn hb hε hull η pos
  -- Twice the current error allowance is the remaining geometric tail.
  have bound (n) (t : ℝ) (ht : t ∈ D) : ‖corr p n t‖ + 2 * η n ≤ ε / 4 := by
    induction n with
    | zero => simp [corr,η]; linarith
    | succ n ih =>
      rw [Bad.succ,half]
      linarith [norm_add_le (corr p n t) (defect p n t), small p step n ht]
  obtain ⟨r,hr⟩ := hb.subset_closedBall (0 : X)
  let P : RefiningPartitions Ω.{v} := parts p (fun n => (step n).1)
  have rep (n) (A) (ha : A ∈ P.cells n) :
      ∃ B ∈ (p n).cells, coord ⁻¹' B = A := by
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨B,(p n).finite.mem_toFinset.mp hB,rfl⟩
  let d : PartitionMartingale μ.{v} X := {
    partitions := P
    u := fun n t => val p n (coord t)
    constant := by
      intro n A ha
      obtain ⟨B,hB,rfl⟩ := rep n A ha
      obtain ⟨a,b,hab,rfl⟩ := (p n).interval B hB
      refine ⟨val p n a, fun t ht => ?_⟩
      have ha' : a ∈ Ico a b := ⟨le_rfl,hab⟩
      unfold val
      rw [(p n).constant _ hB (coord t) ht a ha', fixed p step n hB ht ha']
    bound := |r| + ε / 4
    bound_nonneg := by positivity
    bounded := by
      intro n
      apply ae_of_all
      intro t
      have ht : coord t ∈ D := t.down.property
      have h := Metric.mem_closedBall.mp (hr ((p n).range_mem _ ht))
      rw [dist_zero_right] at h
      exact (norm_sub_le _ _).trans (add_le_add (h.trans (le_abs_self _))
        (by linarith [bound n _ ht, pos n]))
    consistent := by
      intro n A ha
      obtain ⟨B,hB,rfl⟩ := rep n A ha
      have sub : B ⊆ D := (subset_sUnion_of_mem hB).trans (p n).cover.subset
      rw [transport (val p (n+1)) sub, transport (val p n) sub]
      exact Bad.consistent p step n hB
  }
  have hj (n : ℕ) : ε / 2 ≤ ∫ t, ‖d.u (n+1) t - d.u n t‖ ∂μ := by
    have h := integral_mono (integrable_const (μ := μ.{v}) (ε / 2))
      (((d.integrable (n+1)).sub (d.integrable n)).norm)
      (fun t => jump p step le n (t := coord t) t.down.property)
    simpa only [integral_const, probReal_univ, one_smul, Pi.sub_apply] using h
  exact ⟨prob, d, noLimit d hε hj, ε, hε, hull, hj⟩

end JointAnalysis.AN08
