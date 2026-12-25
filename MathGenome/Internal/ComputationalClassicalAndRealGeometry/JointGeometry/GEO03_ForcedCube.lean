import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_D03_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Realization
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_ForcedCube

namespace JointGeometry.ForcedCube

open ForcedCubeSpec hiding configuration
open FramedArithmeticSpec (affinePoint additionProgram multiplicationProgram horizontalIdeal verticalIdeal)
open JoinProgramSpec (Program Runs)
open RealizationSpec

abbrev configuration := @ForcedCubeSpec.configuration

variable {F : Type*} [Field F]

private def Satisfies {P L : Type} {p l : Nat}
    (a : Assignment F P L) (r : ProgramRelations P L p l) : Prop :=
  (∀ x ∈ r.incidences, Incident (a.point x.1) (a.line x.2)) ∧
  (∀ x ∈ r.distinctPoints, a.point x.1 ≠ a.point x.2) ∧
  (∀ x ∈ r.distinctLines, a.line x.1 ≠ a.line x.2)

private theorem runs_iff {P L : Type} {p l p' l' : Nat}
    (program : Program p l p' l') (pm : Fin p' → P) (lm : Fin l' → L)
    (a : Assignment F P L) (ps : Fin p → Point F) (ls : Fin l → Line F) :
    let r := programRelations program pm lm
    Runs program ps ls (a.point ∘ pm) (a.line ∘ lm) ↔
      ps = a.point ∘ r.initialPoints ∧ ls = a.line ∘ r.initialLines ∧ Satisfies a r := by
  induction program with
  | done => simp [Runs, programRelations, Satisfies]
  | join i j rest ih =>
    let r := programRelations rest pm lm
    change (ps i ≠ ps j ∧ ∃ K : Line F, Incident (ps i) K ∧ Incident (ps j) K ∧
      Runs rest ps (Fin.snoc ls K) (a.point ∘ pm) (a.line ∘ lm)) ↔ _
    simp only [ih, programRelations, Satisfies, List.forall_mem_cons]
    constructor
    · rintro ⟨hne, K, hi, hj, hp, hl, hs, hd, ht⟩
      have hK := congrFun hl (Fin.last _)
      rw [Fin.snoc_last] at hK
      refine ⟨hp, funext fun k => ?_, ⟨?_, ?_, hs⟩, ⟨?_, hd⟩, ht⟩
      · simpa only [Fin.snoc_castSucc, Function.comp_apply] using congrFun hl k.castSucc
      · simpa only [hp, hK, Function.comp_apply] using hi
      · simpa only [hp, hK, Function.comp_apply] using hj
      · simpa only [hp, Function.comp_apply] using hne
    · rintro ⟨hp, hl, ⟨hi, hj, hs⟩, ⟨hne, hd⟩, ht⟩
      subst ps
      subst ls
      exact ⟨hne, _, hi, hj, rfl, Fin.snoc_init_self (a.line ∘ r.initialLines), hs, hd, ht⟩
  | meet i j rest ih =>
    let r := programRelations rest pm lm
    change (ls i ≠ ls j ∧ ∃ Q : Point F, Incident Q (ls i) ∧ Incident Q (ls j) ∧
      Runs rest (Fin.snoc ps Q) ls (a.point ∘ pm) (a.line ∘ lm)) ↔ _
    simp only [ih, programRelations, Satisfies, List.forall_mem_cons]
    constructor
    · rintro ⟨hne, Q, hi, hj, hp, hl, hs, hd, ht⟩
      have hQ := congrFun hp (Fin.last _)
      rw [Fin.snoc_last] at hQ
      refine ⟨funext fun k => ?_, hl, ⟨?_, ?_, hs⟩, hd, ?_, ht⟩
      · simpa only [Fin.snoc_castSucc, Function.comp_apply] using congrFun hp k.castSucc
      · simpa only [hl, hQ, Function.comp_apply] using hi
      · simpa only [hl, hQ, Function.comp_apply] using hj
      · simpa only [hl, Function.comp_apply] using hne
    · rintro ⟨hp, hl, ⟨hi, hj, hs⟩, hd, ⟨hne, ht⟩⟩
      subst ps
      subst ls
      exact ⟨hne, _, hi, hj, Fin.snoc_init_self (a.point ∘ r.initialPoints), rfl, hs, hd, ht⟩

open private zLine yLine incident_affine incident_horizontal incident_vertical
  chart_coordinates startPoints run_addition run_multiplication
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_D03_02

private abbrev standard : FramedArithmeticSpec.Coordinates F := LinearEquiv.refl F _
private abbrev affine (x y : F) := affinePoint standard x y
private abbrev R (F : Type*) [Field F] := Assignment F (Fin 23) (Fin 28)

private theorem included_tuple (x y z : (⊥ : Subfield F))
    (h : (![x, y, z] : Fin 3 → (⊥ : Subfield F)) ≠ 0) :
    (includeCoordinates (⊥ : Subfield F) ⟨![x, y, z], h⟩).val =
      ![(x : F), (y : F), (z : F)] := by
  funext i
  fin_cases i <;> rfl

private theorem included_point (x y z : (⊥ : Subfield F))
    (h : (![x, y, z] : Fin 3 → (⊥ : Subfield F)) ≠ 0) :
    pointOfCoordinates (includeCoordinates (⊥ : Subfield F) ⟨![x, y, z], h⟩) =
      ProjectiveSpec.projectivity standard (Projectivization.mk F _
        (included_tuple x y z h ▸ (includeCoordinates (⊥ : Subfield F) ⟨![x, y, z], h⟩).property)) := by
  rw [show ProjectiveSpec.projectivity (standard : FramedArithmeticSpec.Coordinates F) = id
    from Projectivization.map_id]
  change Projectivization.mk F _ _ = Projectivization.mk F _ _
  congr 1
  exact included_tuple x y z h

private def Anchored (r : R F) : Prop :=
  r.point 0 = affine 0 0 ∧ r.point 1 = horizontalIdeal standard ∧
  r.point 2 = verticalIdeal standard ∧ r.point 3 = affine 1 1 ∧ r.point 5 = affine 1 0

private theorem anchored_iff (r : R F) : Anchored r ↔
    ∀ q ∈ (configuration (F := F)).fixedPoints,
      r.point q.1 = pointOfCoordinates (includeCoordinates (⊥ : Subfield F) q.2) := by
  simp only [ForcedCubeSpec.configuration, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  simp only [included_point]
  rfl

private theorem valid_iff (r : R F) : IsRealization configuration r ↔
    Satisfies r additionRelations ∧ Satisfies r squareRelations ∧ Satisfies r cubeRelations ∧
      Incident (r.point 4) (r.line 1) ∧ ¬ Incident (r.point 4) (r.line 0) ∧ Anchored r := by
  simp only [anchored_iff, IsRealization, ForcedCubeSpec.configuration, Satisfies, List.forall_mem_cons,
    List.forall_mem_append, List.not_mem_nil, false_implies, implies_true, and_true]
  tauto

private theorem axes (r : R F) (h : Satisfies r additionRelations) (hf : Anchored r) :
    r.line 0 = zLine standard ∧ r.line 1 = yLine standard 0 := by
  have hi : Incident (horizontalIdeal standard) (zLine (F := F) standard) := by
    change JoinProgramSpec.Incident _ _
    simp [zLine, incident_horizontal]
  have hj : Incident (verticalIdeal standard) (zLine (F := F) standard) := by
    change JoinProgramSpec.Incident _ _
    simp [zLine, incident_vertical]
  have ho : Incident (affine (F := F) 0 0) (yLine standard 0) := by
    change JoinProgramSpec.Incident _ _
    simp [affine, yLine, incident_affine]
  have hu : Incident (horizontalIdeal standard) (yLine (F := F) standard 0) := by
    change JoinProgramSpec.Incident _ _
    simp [yLine, incident_horizontal]
  have hz := JoinProgram.join_existsUnique _ _ (h.2.1 (1, 2) (by decide))
  have hy := JoinProgram.join_existsUnique _ _ (h.2.1 (0, 1) (by decide))
  obtain ⟨Z, _, hZ⟩ := hz
  obtain ⟨Y, _, hY⟩ := hy
  refine ⟨(hZ _ ⟨h.1 (1, 0) (by decide), h.1 (2, 0) (by decide)⟩).trans ?_,
    (hY _ ⟨h.1 (0, 1) (by decide), h.1 (1, 1) (by decide)⟩).trans ?_⟩
  · exact (hZ _ ⟨hf.2.1 ▸ hi, hf.2.2.1 ▸ hj⟩).symm
  · exact (hY _ ⟨hf.1 ▸ ho, hf.2.1 ▸ hu⟩).symm

private theorem finite_axis (r : R F) (ha : Satisfies r additionRelations) (hf : Anchored r)
    (haxis : Incident (r.point 4) (r.line 1)) (hfinite : ¬ Incident (r.point 4) (r.line 0)) :
    ∃ a : F, r.point 4 = affine a 0 := by
  obtain ⟨hinf, hax⟩ := axes r ha hf
  obtain ⟨chart, hchart⟩ := chart_coordinates (standard : FramedArithmeticSpec.Coordinates F)
  rw [hinf] at hfinite
  obtain ⟨⟨x, y⟩, hxy⟩ := chart.surjective ⟨r.point 4, hfinite⟩
  have hp : affine x y = r.point 4 := (hchart x y).symm.trans (congrArg Subtype.val hxy)
  rw [hax, ← hp] at haxis
  change JoinProgramSpec.Incident _ _ at haxis
  have hy : y = 0 := by simpa [affine, yLine, incident_affine] using haxis
  exact ⟨x, hy ▸ hp.symm⟩

private theorem affine_inj {a b : F} (h : affine a 0 = affine b 0) : a = b := by
  obtain ⟨chart, hchart⟩ := chart_coordinates (standard : FramedArithmeticSpec.Coordinates F)
  have hab : chart (a, 0) = chart (b, 0) :=
    Subtype.ext ((hchart a 0).trans (h.trans (hchart b 0).symm))
  exact congrArg Prod.fst (chart.injective hab)

private theorem addition_run {r : R F} (h : Satisfies r additionRelations) (hf : Anchored r) :
    Runs additionProgram (startPoints standard 1 1) Fin.elim0
      (r.point ∘ additionPoints) (r.line ∘ additionLines) := by
  refine (runs_iff additionProgram additionPoints additionLines r _ _).2
    ⟨?_, Subsingleton.elim _ _, h⟩
  funext i
  fin_cases i
  · exact hf.1.symm
  · exact hf.2.1.symm
  · exact hf.2.2.1.symm
  · exact hf.2.2.2.1.symm
  · exact hf.2.2.2.2.symm
  · exact hf.2.2.2.2.symm

private theorem square_run {r : R F} (h : Satisfies r squareRelations) (hf : Anchored r)
    {a : F} (ha : r.point 4 = affine a 0) :
    Runs multiplicationProgram (startPoints standard a a) Fin.elim0
      (r.point ∘ squarePoints) (r.line ∘ squareLines) := by
  refine (runs_iff multiplicationProgram squarePoints squareLines r _ _).2
    ⟨?_, Subsingleton.elim _ _, h⟩
  funext i
  fin_cases i
  · exact hf.1.symm
  · exact hf.2.1.symm
  · exact hf.2.2.1.symm
  · exact hf.2.2.2.1.symm
  · exact ha.symm
  · exact ha.symm

private theorem cube_run {r : R F} (h : Satisfies r cubeRelations) (hf : Anchored r)
    {a : F} (ha : r.point 4 = affine a 0) (hs : r.point 6 = affine (a * a) 0) :
    Runs multiplicationProgram (startPoints standard (a * a) a) Fin.elim0
      (r.point ∘ cubePoints) (r.line ∘ cubeLines) := by
  refine (runs_iff multiplicationProgram cubePoints cubeLines r _ _).2
    ⟨?_, Subsingleton.elim _ _, h⟩
  funext i
  fin_cases i
  · exact hf.1.symm
  · exact hf.2.1.symm
  · exact hf.2.2.1.symm
  · exact hf.2.2.2.1.symm
  · exact hs.symm
  · exact ha.symm

theorem forces_cube : forcesCube := by
  intro F _ _ r h
  obtain ⟨hadd, hsq, hcube, haxis, hfinite, hf⟩ := (valid_iff r).1 h
  obtain ⟨a, ha⟩ := finite_axis r hadd hf haxis hfinite
  obtain ⟨_, _, had, hadOut⟩ := run_addition (F := F) standard 1 1
  obtain ⟨_, _, hmul, hmulOut⟩ := run_multiplication standard a a
  have houtAdd : r.point 7 = affine (1 + 1) 0 :=
    (congrFun (JoinProgram.runs_unique additionProgram _ _ (addition_run hadd hf) had).1
      11).trans hadOut
  have houtSquare : r.point 6 = affine (a * a) 0 :=
    (congrFun (JoinProgram.runs_unique multiplicationProgram _ _ (square_run hsq hf ha)
      hmul).1 11).trans hmulOut
  obtain ⟨_, _, hprod, hprodOut⟩ := run_multiplication standard (a * a) a
  have houtCube : r.point 7 = affine (a * a * a) 0 :=
    (congrFun (JoinProgram.runs_unique multiplicationProgram _ _
      (cube_run hcube hf ha houtSquare) hprod).1 11).trans hprodOut
  have heq := affine_inj (houtCube.symm.trans houtAdd)
  exact ⟨a, ha, by simpa [pow_succ, one_add_one_eq_two] using heq⟩

private theorem initial_points {l : Nat} (program : Program 6 0 12 l)
    (hmap : (programRelations program (id : Fin 12 → Fin 12)
      (id : Fin l → Fin l)).initialPoints = Fin.castAdd 6)
    {start : Fin 6 → Point F} {points : Fin 12 → Point F} {lines : Fin l → Line F}
    (h : Runs program start Fin.elim0 points lines) (i : Fin 6) :
    points (Fin.castAdd 6 i) = start i := by
  let a : Assignment F (Fin 12) (Fin l) := ⟨points, lines⟩
  have hh := ((runs_iff program id id a start Fin.elim0).1 h).1
  rw [hmap] at hh
  exact (congrFun hh i).symm

/-- Glue three executions along their shared point labels. Each execution
retains its own line labels and its own intermediate point labels. -/
private def assembled (a : F) (pa ps pc : Fin 12 → Point F)
    (la : Fin 10 → Line F) (ls lc : Fin 9 → Line F) : R F :=
  ⟨![affine 0 0, horizontalIdeal standard, verticalIdeal standard, affine 1 1,
      affine a 0, affine 1 0, affine (a * a) 0, affine (1 + 1) 0,
      pa 6, pa 7, pa 8, pa 9, pa 10,
      ps 6, ps 7, ps 8, ps 9, ps 10,
      pc 6, pc 7, pc 8, pc 9, pc 10],
    @Fin.addCases 10 18 (fun _ => Line F) la (@Fin.addCases 9 9 (fun _ => Line F) ls lc)⟩

theorem realization_of_root : realizationOfRoot := by
  intro F _ _ a ha
  obtain ⟨pa, la, hadd, haddOut⟩ := run_addition (F := F) standard 1 1
  obtain ⟨ps, ls, hsq, hsqOut⟩ := run_multiplication standard a a
  obtain ⟨pc, lc, hcube, hcubeOut⟩ := run_multiplication standard (a * a) a
  have hcubeOut' : pc 11 = affine (1 + 1) 0 := by
    rw [hcubeOut, one_add_one_eq_two, ← ha, pow_succ, pow_succ, pow_one]
  have hpa := initial_points additionProgram (by funext i; fin_cases i <;> rfl) hadd
  have hps := initial_points multiplicationProgram (by funext i; fin_cases i <;> rfl) hsq
  have hpc := initial_points multiplicationProgram (by funext i; fin_cases i <;> rfl) hcube
  let r := assembled a pa ps pc la ls lc
  have hpAdd : r.point ∘ additionPoints = pa := by
    funext i
    fin_cases i <;> first
      | rfl
      | exact (hpa 0).symm
      | exact (hpa 1).symm
      | exact (hpa 2).symm
      | exact (hpa 3).symm
      | exact (hpa 4).symm
      | exact (hpa 5).symm
      | exact haddOut.symm
  have hpSquare : r.point ∘ squarePoints = ps := by
    funext i
    fin_cases i <;> first
      | rfl
      | exact (hps 0).symm
      | exact (hps 1).symm
      | exact (hps 2).symm
      | exact (hps 3).symm
      | exact (hps 4).symm
      | exact (hps 5).symm
      | exact hsqOut.symm
  have hpCube : r.point ∘ cubePoints = pc := by
    funext i
    fin_cases i <;> first
      | rfl
      | exact (hpc 0).symm
      | exact (hpc 1).symm
      | exact (hpc 2).symm
      | exact (hpc 3).symm
      | exact (hpc 4).symm
      | exact (hpc 5).symm
      | exact hcubeOut'.symm
  have hlAdd : r.line ∘ additionLines = la := by
    funext i
    fin_cases i <;> rfl
  have hlSquare : r.line ∘ squareLines = ls := by
    funext i
    fin_cases i <;> rfl
  have hlCube : r.line ∘ cubeLines = lc := by
    funext i
    fin_cases i <;> rfl
  have hsAdd : Satisfies r additionRelations :=
    ((runs_iff additionProgram additionPoints additionLines r _ _).1
      (by rwa [hpAdd, hlAdd])).2.2
  have hsSquare : Satisfies r squareRelations :=
    ((runs_iff multiplicationProgram squarePoints squareLines r _ _).1
      (by rwa [hpSquare, hlSquare])).2.2
  have hsCube : Satisfies r cubeRelations :=
    ((runs_iff multiplicationProgram cubePoints cubeLines r _ _).1
      (by rwa [hpCube, hlCube])).2.2
  have hf : Anchored r := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hinf, hax⟩ := axes r hsAdd hf
  refine ⟨r, (valid_iff r).2 ⟨hsAdd, hsSquare, hsCube, ?_, ?_, hf⟩, rfl⟩
  · rw [hax]
    change JoinProgramSpec.Incident (affine a 0) (yLine standard 0)
    simp [affine, yLine, incident_affine]
  · rw [hinf]
    change ¬ JoinProgramSpec.Incident (affine a 0) (zLine standard)
    simp [affine, zLine, incident_affine]

end JointGeometry.ForcedCube
