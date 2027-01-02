import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomHomologyFrameBlocks
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGrassCW

noncomputable section
open JointTopology JointTopology.Bundles.Frames JointTopology.Bundles.Grass
namespace IndexGeometry.TOP05.ThomHomologyFrameBlocks
open ThomLevels

variable {r s n m l : ℕ}

def select {k : ℕ} (i : Fin k → Fin l) (v : ℕ → ℂ) (j : ℕ) : ℂ :=
  if h : j < k then v (i ⟨j,h⟩).val else 0

lemma select_cont {k : ℕ} (i : Fin k → Fin l) : Continuous (select i) := by
  apply continuous_pi
  intro j
  by_cases h : j < k
  · simpa only [select,dite_eq_left h] using
      (continuous_apply (A := fun _ : ℕ => ℂ) (i ⟨j,h⟩).val)
  · simp only [select,dite_eq_right h]
    exact continuous_const

private lemma realize {A : Type} [AddCommGroup A] [Module ℂ A]
    (u : A →ₗ[ℂ] (ℕ → ℂ)) (hu : Function.Injective u)
    (a : Frame ℂ r n) (ha : LinearMap.range u = LinearMap.range a.eval) :
    ∃ e : Std ℂ r ≃ₗ[ℂ] A, ∀ x, u (e x) = a.eval x := by
  refine ⟨((LinearEquiv.ofInjective a.eval a.inj).trans
    (LinearEquiv.ofEq _ _ ha.symm)).trans (LinearEquiv.ofInjective u hu).symm, ?_⟩
  intro x
  rw [LinearEquiv.trans_apply, LinearEquiv.ofInjective_symm_apply]
  rfl

private lemma projections (i : Fin (n+m) ↪ Fin l) {a : Frame ℂ r n} {b : Frame ℂ s m}
    {c : Frame ℂ (r+s) l} (h : joined i a b c) (v : Std ℂ r) (w : Std ℂ s) :
    a.eval v = select (i ∘ Fin.castAdd m) (c.eval (Fin.append v w)) ∧
    b.eval w = select (i ∘ Fin.natAdd n) (c.eval (Fin.append v w)) := by
  constructor
  · funext j
    by_cases hj : j < n
    · rw [select, dite_eq_left hj, Function.comp_apply, h v w, i.injective.extend_apply, Fin.append_left]
    · rw [select,dite_eq_right hj]
      exact Schubert.supported a v j (le_of_not_gt hj)
  · funext j
    by_cases hj : j < m
    · rw [select, dite_eq_left hj, Function.comp_apply, h v w, i.injective.extend_apply, Fin.append_right]
    · rw [select,dite_eq_right hj]
      exact Schubert.supported b w j (le_of_not_gt hj)

theorem split : splitType := by
  intro X _ U V W u v w hu hv hw cu cv cw r s N M L i frames
  have fiber (z : X) : ∃ e : U.E z ≃ₗ[ℂ] V.E z × W.E z, ∀ t,
      v z (e t).1 = select (i ∘ Fin.castAdd M) (u z t) ∧
      w z (e t).2 = select (i ∘ Fin.natAdd N) (u z t) := by
    obtain ⟨a,b,c,h,hc,ha,hb⟩ := frames z
    obtain ⟨A,hA⟩ := realize (v z) (hv z) a ha
    obtain ⟨B,hB⟩ := realize (w z) (hw z) b hb
    obtain ⟨C,hC⟩ := realize (u z) (hu z) c hc
    let f : (Std ℂ r × Std ℂ s) ≃ₗ[ℂ] U.E z := appendEquiv.trans C
    refine ⟨f.symm.trans (A.prodCongr B), ?_⟩
    intro t
    obtain ⟨⟨x,y⟩,rfl⟩ := f.surjective t
    rw [LinearEquiv.trans_apply, f.symm_apply_apply]
    change v z (A x) = select _ (u z (C (Fin.append x y))) ∧
      w z (B y) = select _ (u z (C (Fin.append x y)))
    rw [hA,hB,hC]
    exact projections i h x y
  choose e he using fiber
  have cp : Continuous U.proj := FiberBundle.continuous_proj U.F U.E
  have read : Continuous (fun z : U.Total => u z.1 z.2) :=
    (cu U.Total U.proj cp (fun z => z.2)).mp continuous_id
  refine ⟨e, (cv U.Total U.proj cp (fun z => (e z.1 z.2).1)).mpr ?_,
    (cw U.Total U.proj cp (fun z => (e z.1 z.2).2)).mpr ?_⟩
  · exact ((select_cont (i ∘ Fin.castAdd M)).comp read).congr
      (fun z => (he z.1 z.2).1.symm)
  · exact ((select_cont (i ∘ Fin.natAdd N)).comp read).congr
      (fun z => (he z.1 z.2).2.symm)

end IndexGeometry.TOP05.ThomHomologyFrameBlocks
