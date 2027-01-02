import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OpenCoreNormalTurn

noncomputable section
open scoped ContDiff
namespace IndexGeometry.TOP08.OpenCore
open CoreSpec
namespace NormalTurn

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def shear (f : V →L[ℝ] ℝ) (w : V) (s : ℝ) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V + s • f.smulRight w

private lemma smooth_shear (f : V →L[ℝ] ℝ) (w : V) :
    ContDiff ℝ ∞ (shear f w) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

private lemma inj_shear (f : V →L[ℝ] ℝ) (w : V) (h : f w = 0) (s : ℝ) :
    Function.Injective (shear f w s) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  change v + s • f v • w = 0 at hv
  have e := congrArg f hv
  simp [h] at e
  simpa [e] using hv

private def Moves (x y : V) : Prop :=
  ∃ S : ℝ → V →L[ℝ] V, ContDiff ℝ ∞ S ∧ (∀ s, Function.Injective (S s)) ∧
    (∀ v, S 0 v = v) ∧ S 1 x = y

private lemma Moves.trans {x y z : V} (h : Moves x y) (g : Moves y z) : Moves x z := by
  obtain ⟨S,hs,is,h0,h1⟩ := h
  obtain ⟨T,ht,it,g0,g1⟩ := g
  exact ⟨fun s => (T s).comp (S s), ht.clm_comp hs, fun s => (it s).comp (is s),
    fun v => by simp [h0,g0], by simp [h1,g1]⟩

private lemma move_level (f : V →L[ℝ] ℝ) (x y : V) (hx : f x ≠ 0)
    (hy : f y = f x) : Moves x y := by
  let w := (f x)⁻¹ • (y - x)
  have hw : f w = 0 := by simp [w,hy]
  refine ⟨shear f w, smooth_shear .., inj_shear _ _ hw, ?_, ?_⟩
  · simp [shear]
  · change x + (1:ℝ) • f x • w = y
    rw [one_smul, show f x • w = y - x from smul_inv_smul₀ hx _, add_sub_cancel]

variable {k : ℕ}

private lemma align_aux (r : ℝ) (z : E k) (hz : z ≠ 0) :
    Moves (r,z) ((1:ℝ)/4,(0 : E k)) := by
  obtain ⟨f,hf⟩ := SeparatingDual.exists_eq_one (R := ℝ) hz
  apply Moves.trans (y := ((1:ℝ)/4,z))
  · apply move_level (f.comp (ContinuousLinearMap.snd ℝ ℝ (E k)))
    · simpa using (show f z ≠ 0 by rw [hf]; norm_num)
    · rfl
  · apply move_level (ContinuousLinearMap.fst ℝ ℝ (E k))
    · norm_num
    · rfl

private lemma align (hk : 3 ≤ k) (x : ℝ × E k) (hx : x ≠ 0) :
    Moves x ((1:ℝ)/4,(0 : E k)) := by
  obtain ⟨r,z⟩ := x
  by_cases hz : z = 0
  · subst z
    let i : Fin k := ⟨0, by omega⟩
    let w : E k := WithLp.toLp 2 (fun _ => (1:ℝ))
    have hw : w ≠ 0 := fun h => one_ne_zero (congrArg (fun v : E k => v i) h)
    apply Moves.trans _ (align_aux r w hw)
    apply move_level (ContinuousLinearMap.fst ℝ ℝ (E k))
    · exact fun h => hx (Prod.ext h rfl)
    · rfl
  exact align_aux r z hz

private def axis (k : ℕ) : E (k+1) :=
  WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) 1 (fun _ : Fin k => (0:ℝ)))

private def liftTail (k : ℕ) : E k →ₗ[ℝ] E (k+1) where
  toFun z := WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) 0 (fun i => z i))
  map_add' x y := by
    apply PiLp.ext
    intro i
    cases i using Fin.cases <;> simp
  map_smul' c x := by
    apply PiLp.ext
    intro i
    cases i using Fin.cases <;> simp

private def dropHead (v : E (k+1)) : E k :=
  WithLp.toLp 2 (fun i : Fin k => v i.succ)

private lemma split (v : E (k+1)) :
    v = v 0 • axis k + liftTail k (dropHead v) := by
  apply PiLp.ext
  intro i
  cases i using Fin.cases <;> simp [axis, liftTail, dropHead]

private lemma diagonalize (D : E (k+1) →L[ℝ] ℝ × E k)
    (hi : Function.Injective D) (he : D (axis k) = (1/4,0)) :
    ∃ (K : E k ≃L[ℝ] E k) (f : E (k+1) →L[ℝ] ℝ),
      f (axis k) = 0 ∧ ∀ v, D (shear f (axis k) 1 v) = (v 0 / 4,K (dropHead v)) := by
  let f : E (k+1) →L[ℝ] ℝ :=
    EuclideanSpace.proj 0 - (4:ℝ) • (ContinuousLinearMap.fst ℝ ℝ (E k)).comp D
  have hf (v) : f v = v 0 - 4 * (D v).1 := rfl
  have h0 : f (axis k) = 0 := by rw [hf, he]; norm_num [axis]
  let B := D.comp (shear f (axis k) 1)
  have hB (v) : B v = (v 0 / 4,(D v).2) := by
    change D (v + (1:ℝ) • f v • axis k) = _
    rw [one_smul, map_add, map_smul, he, hf]
    apply Prod.ext
    · simp; ring
    · simp
  let T := ((LinearMap.snd ℝ ℝ (E k)).comp D.toLinearMap).comp (liftTail k)
  have ht : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hz' : (D (liftTail k z)).2 = 0 := hz
    have hb : B (liftTail k z) = B 0 := by rw [hB, hz', map_zero]; simp [liftTail]
    have h := (hi.comp (inj_shear f _ h0 1)) hb
    apply PiLp.ext
    intro i
    simpa [liftTail] using congrArg (fun v : E (k+1) => v i.succ) h
  let K := (LinearEquiv.ofBijective T ⟨ht, LinearMap.injective_iff_surjective.mp ht⟩).toContinuousLinearEquiv
  refine ⟨K,f,h0,fun v => ?_⟩
  change B v = (_, (D (liftTail k (dropHead v))).2)
  rw [hB]
  congr 1
  conv => lhs; rw [split v, map_add, map_smul, he]
  simp

private def stretch (k : ℕ) (b s : ℝ) : (ℝ × E k) →L[ℝ] (ℝ × E k) :=
  ContinuousLinearMap.id ℝ _ + (s * (b/4 - 1)) •
    (0 : (ℝ × E k) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (E k))

private lemma stretch_apply (b s : ℝ) (x : ℝ × E k) :
    stretch k b s x = (x.1, (1 + s * (b/4 - 1)) • x.2) := by
  ext <;> simp [stretch, add_smul]

private lemma stretch_inj {b s : ℝ} (hb : 0 < b) (hs : 0 ≤ s) (ht : s ≤ 1) :
    Function.Injective (stretch k b s) := by
  have hp : 0 < 1 + s * (b/4 - 1) := by
    rcases ht.eq_or_lt with rfl|hlt
    · linarith
    · nlinarith [mul_nonneg hs hb.le]
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [stretch_apply] at hx
  have hfst := congrArg Prod.fst hx
  have hsnd := congrArg Prod.snd hx
  exact Prod.ext hfst
    ((smul_eq_zero.mp (show (1 + s * (b/4 - 1)) • x.2 = 0 from
      hsnd)).resolve_left hp.ne')

end NormalTurn
open NormalTurn

/-- Align the radial axis by shears before adjusting the transverse scale. -/
theorem normal_turn : normalTurnStatement := by
  intro k hk L
  have hn : L.symm (axis k) ≠ 0 := by
    rw [map_ne_zero_iff _ L.symm.injective]
    intro h
    simpa [axis] using congrArg (fun v : E (k+1) => v 0) h
  obtain ⟨S,hS,iS,S0,S1⟩ := align hk _ hn
  let C := L.symm.toContinuousLinearMap
  obtain ⟨K,f,hf,hK⟩ := diagonalize ((S 1).comp C) ((iS 1).comp L.symm.injective) S1
  refine ⟨K,fun b hb => ?_⟩
  let P (s : ℝ) := (stretch k b s).comp ((S s).comp (C.comp (shear f (axis k) s)))
  have hst : ContDiff ℝ ∞ (stretch k b) :=
    contDiff_const.add ((contDiff_id.mul contDiff_const).smul contDiff_const)
  have hP : ContDiff ℝ ∞ P :=
    hst.clm_comp (hS.clm_comp (contDiff_const.clm_comp (smooth_shear ..)))
  let u (t : ℝ) := Real.smoothTransition (5*t-3)
  have hu : ContDiff ℝ ∞ u :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨P ∘ u, hP.comp hu, fun t => ?_, fun t ht v => ?_, fun t ht v => ?_⟩
  · exact (stretch_inj hb (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).comp
      ((iS (u t)).comp (L.symm.injective.comp (inj_shear f _ hf (u t))))
  · have he : u t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [he,P,stretch_apply,S0,shear,C]
  · have he : u t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [Function.comp_apply, he]
    change stretch k b 1 (((S 1).comp C) (shear f (axis k) 1 v)) = _
    rw [hK, stretch_apply]
    simp [dropHead]

end IndexGeometry.TOP08.OpenCore
