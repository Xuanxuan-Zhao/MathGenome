import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_12
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ProgramFamily
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.EffScale

namespace PC2D1.FND06.D03_12
open FND05 Lightface SequenceTrees C05_01 C05_02 FND04.PairData FND04.Pair
open OracleBlocks OrdinalApprox
noncomputable section
universe u
variable {X : Type u} [TopologicalSpace X] {z : Base}
set_option maxHeartbeats 800000

/-- Extend the diagonal universal test to all Baire inputs. Only its values
 on packed canonical names are needed. -/
private def pack (e : ℕ) (x : Baire) : Baire := fun i => pairT e (x i)
private def domain (z : Base) : Set Baire :=
  {w | ¬ ProgramFamily.U z (fstT (w 0)) (one (fstT (w 0))) (one (fun i => sndT (w i)))}

private theorem domainPi (z : Base) : Pi11 z (reals (domain z)) := by
  have c := ((parts z 0 1 0).atIndex (C.const _ 0)).left
  have h := mapSigma (m := 0) (r := 1) (ProgramFamily.universalFamily 1 1 z).1
    (fun _ x => fun _ => fstT (x 0 0))
    (fun _ x => one (fun i => sndT (x 0 i)))
    (by simp only [num,List.ofFn_succ,List.ofFn_zero,tupleT]; exact c.pair c)
    (by
      simp only [oneReal]
      exact C.right (parts z 0 1 0))
  unfold Pi11
  exact sigmaEq h (fun _ _ => not_not.symm)

private theorem pack_mem (e : ℕ) (x : Baire) :
    pack e x ∈ domain z ↔ ¬ ProgramFamily.U z e (one e) (one x) := by
  simp [domain,pack,Machine.left,Machine.right]

private def lower (z : Base) (r : EffScale.Labels) : Lightface.Relation 1 2 :=
  fun a x => pack (a 0) (x 1) ∈ domain z ∧
    (pack (a 0) (x 0) ∉ domain z ∨
     EffScale.value r 0 (pack (a 0) (x 1)) < EffScale.value r 0 (pack (a 0) (x 0)))

private theorem lowerPi {r} (h : EffScale.Comparisons z (domain z) r) :
    Pi11 z (lower z r) := by
  obtain ⟨_,_,_,_,_,p,_⟩ := h
  have c (j : Fin 2) : RC (ctx z 1 2) (fun b => pack (b.1 0) (b.2 j)) :=
    (EffScale.numAt (k := 2) z (0 : Fin 1)).lift.pair (parts z 1 2 j)
  unfold Pi11 at p
  exact mapSigma (m := 1) (r := 2) p (fun _ _ => one 0)
    (fun a x => ![pack (a 0) (x 1), pack (a 0) (x 0)])
    (C.const _ _) (by
      apply combine
      intro i
      fin_cases i
      · exact c 1
      · exact c 0)

/-- Represent the joint output restricted to the diagonal by a program e,
 then use e itself as its number argument. -/
private theorem diagonal {Q : Lightface.Relation 1 2} (h : Pi11 z Q) :
    ∃ e, ∀ x : Baire, pack e x ∈ domain z ↔ Q (one e) ![x,x] := by
  unfold Pi11 at h
  have p : Pi11 (m := 1) (r := 1) z (fun a x => Q a ![x 0,x 0]) :=
    mapSigma (m := 1) (r := 1) h (fun a _ => a) (fun _ x => ![x 0,x 0])
      (C.input _) (by
        apply combine
        intro i
        fin_cases i <;> exact parts z 1 1 0)
  obtain ⟨e,he⟩ := ((ProgramFamily.universalFamily 1 1 z).2.2 _).2.mp p
  exact ⟨e,fun x => (pack_mem e x).trans (he (one e) (one x)).symm⟩

private theorem identify (Φ : Set X →o Set X) (G : Set X) (ρ : X → Ordinal.{1})
    (eqn : ∀ x, x ∈ G ↔ x ∈ Φ {w | w ∈ G ∧ (x ∉ G ∨ ρ w < ρ x)}) :
    G = Φ.lfp := by
  apply le_antisymm
  · intro x
    induction x using (InvImage.wf ρ wellFounded_lt).induction with
    | h x ih =>
      intro hx
      have sub : {w | w ∈ G ∧ (x ∉ G ∨ ρ w < ρ x)} ⊆ Φ.lfp :=
        fun w hw => ih w (hw.2.resolve_left (not_not.mpr hx)) hw.1
      exact Φ.map_lfp.le (Φ.monotone sub ((eqn x).mp hx))
  · apply Φ.lfp_le
    intro x hx
    by_contra hn
    apply hn
    apply (eqn x).mpr
    exact Φ.monotone (show G ⊆ {w | w ∈ G ∧ (x ∉ G ∨ ρ w < ρ x)} from
      fun _ hw => ⟨hw,Or.inl hn⟩) hx

private theorem coanalytic (D : Presented.Data X) (Φ : Set X →o Set X)
    (h : Joint z D Φ) : Presented.Pi11 z D Φ.lfp := by
  obtain ⟨_,r,_,hc,_⟩ := EffScale.scale z _ (domainPi z)
  obtain ⟨Q,hq,out⟩ := h _ (lowerPi hc)
  obtain ⟨e,he⟩ := diagonal hq
  let code := fun x => pack e (Presented.canonical D x)
  let G := {x | code x ∈ domain z}
  have eq : G = Φ.lfp := identify Φ G (fun x => EffScale.value r 0 (code x))
    (fun x => (he (Presented.canonical D x)).trans (out e x x))
  rw [← eq]
  refine ⟨fun _ x => ProgramFamily.U z e (one e) x, ?_, ?_⟩
  · exact mapSigma (m := 0) (r := 1) (ProgramFamily.analyticSection (m := 1) (r := 1) z e)
      (fun _ _ => one e) (fun _ x => x) (C.const _ _) (combine (parts z 0 1))
  intro x
  change (pack e (Presented.canonical D x) ∉ domain z) ↔ _
  rw [pack_mem,not_not]
  exact Iff.rfl

theorem inductionThroughNorm : Expected.inductionThroughNorm.{u} := by
  intro X t z D _ Φ h
  refine ⟨coanalytic D Φ h, Φ.map_lfp, fun _ => Φ.lfp_le,
    lfpApprox_zero Φ, lfpApprox_add_one Φ bot_le, ?_,
    lfpApprox_le_of_mem_fixedPoints Φ Φ.map_lfp bot_le,
    lfp_mem_range_lfpApprox Φ⟩
  intro i hi
  exact lfpApprox_of_isSuccLimit Φ hi

end
end PC2D1.FND06.D03_12
