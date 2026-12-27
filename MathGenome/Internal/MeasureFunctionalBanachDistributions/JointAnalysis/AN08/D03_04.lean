import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D03_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C06_09

noncomputable section
namespace JointAnalysis.AN08.D03_04
open AN07 NuclearQuotient TensorTrace C06_03
universe k x y

variable {𝕜 : Type k} [RCLike 𝕜] {X : Type x}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

def nuclearTrace (a : Specs.HasApproximationProperty 𝕜 X)
    (T : X →L[𝕜] X) (h : IsNuclearMap T) : 𝕜 :=
  D03_04Spec.traceValue a T h

private theorem trace_sum (a : Specs.HasApproximationProperty 𝕜 X)
    (T : X →L[𝕜] X) (h : IsNuclearMap T)
    (φ : ℕ → X →L[𝕜] 𝕜) (z : ℕ → X) (r : IsNuclearRepresentation T φ z) :
    HasSum (fun j => φ j (z j)) (nuclearTrace a T h) := by
  obtain ⟨u,hu,eu,_⟩ := lift_series T φ z r
  obtain ⟨v,hv,ev,_⟩ := lift_series T h.choose h.choose_spec.choose
    h.choose_spec.choose_spec
  have e : u = v := (C06_09.ap_iff_injective 𝕜 X).mp a
    (Subtype.ext (eu.trans ev.symm))
  subst v
  have hv' : HasSum (fun j => h.choose j (h.choose_spec.choose j)) (trace 𝕜 X u) :=
    HasSum.congr_fun ((trace 𝕜 X).hasSum hv) (fun _ => (trace_tmul 𝕜 X _ _).symm)
  have he : nuclearTrace a T h = trace 𝕜 X u := hv'.tsum_eq
  rw [he]
  exact HasSum.congr_fun ((trace 𝕜 X).hasSum hu) (fun _ => (trace_tmul 𝕜 X _ _).symm)

theorem formula (a : Specs.HasApproximationProperty 𝕜 X)
    (T : X →L[𝕜] X) (h : IsNuclearMap T) :
    ‖nuclearTrace a T h‖ ≤ nuclearNorm ⟨T,h⟩ ∧
    ∀ φ z, IsNuclearRepresentation T φ z →
      Summable (fun j => ‖φ j (z j)‖) ∧ HasSum (fun j => φ j (z j)) (nuclearTrace a T h) := by
  constructor
  · apply (isGLB_nuclearNorm ⟨T,h⟩).2
    rintro c ⟨φ,z,r,rfl⟩
    exact (trace_sum a T h φ z r).norm_le_of_bounded r.1.hasSum
      (fun j => (φ j).le_opNorm (z j))
  · intro φ z r
    exact ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => (φ j).le_opNorm (z j)) r.1, trace_sum a T h φ z r⟩

set_option maxHeartbeats 600000 in
theorem cyclic {𝕜 : Type k} [RCLike 𝕜] {X : Type x} {Y : Type y}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (a : Specs.HasApproximationProperty 𝕜 X) (b : Specs.HasApproximationProperty 𝕜 Y)
    (T : X →L[𝕜] Y) (h : IsNuclearMap T) (S : Y →L[𝕜] X) :
    ∃ p : IsNuclearMap (S.comp T), ∃ q : IsNuclearMap (T.comp S),
      nuclearTrace a (S.comp T) p = nuclearTrace b (T.comp S) q := by
  obtain ⟨φ,z,r⟩ := h
  have l : IsNuclearRepresentation (S.comp T) φ (fun j => S (z j)) :=
    by simpa only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, ContinuousLinearMap.id_apply] using (r.comp (ContinuousLinearMap.id 𝕜 X) S).1
  have m : IsNuclearRepresentation (T.comp S) (fun j => (φ j).comp S) z :=
    by simpa only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, ContinuousLinearMap.id_apply] using (r.comp S (ContinuousLinearMap.id 𝕜 Y)).1
  refine ⟨⟨_,_,l⟩, ⟨_,_,m⟩, ?_⟩
  exact (trace_sum a _ ⟨_,_,l⟩ _ _ l).unique (trace_sum b _ ⟨_,_,m⟩ _ _ m)

theorem failure (a : ¬ Specs.HasApproximationProperty 𝕜 X) :
    ∀ c ∈ ({0, 1} : Set 𝕜), ∃ φ z, IsNuclearRepresentation (0 : X →L[𝕜] X) φ z ∧
      HasSum (fun j => φ j (z j)) c := by
  intro c hc
  rcases Set.mem_insert_iff.mp hc with rfl | hc
  · refine ⟨fun _ => 0, fun _ => 0, ⟨?_, ?_⟩, ?_⟩
    · simp
    · intro x
      simp
    · simp
  · have e : c = 1 := hc
    obtain ⟨u,hu,ht⟩ := TraceWitness.exists_trace_one 𝕜 X a
    obtain ⟨φ,z,r,hs,_⟩ := near_series u 1 one_pos
    have hz : J 𝕜 X X u = 0 := congrArg Subtype.val hu
    rw [hz] at r
    refine ⟨φ,z,r,?_⟩
    rw [e, ← ht]
    exact HasSum.congr_fun ((trace 𝕜 X).hasSum hs) (fun _ => (trace_tmul 𝕜 X _ _).symm)

end JointAnalysis.AN08.D03_04
