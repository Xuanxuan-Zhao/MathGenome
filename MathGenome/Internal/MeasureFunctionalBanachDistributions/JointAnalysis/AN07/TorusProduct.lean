import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TorusProduct
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D04_04

open ExpandedFA.PartIV.Periodic ExpandedFA.Distributions MeasureTheory
open ExpandedFA.PartIV.Periodic.FourierDecay
open scoped Topology
noncomputable section
namespace JointAnalysis.AN07.TorusProduct
open TorusProductSpec

theorem haar : TorusProductSpec.haar := by
  intro a b
  have h := (measurePreserving_piCongrLeft
    (fun _ : Fin (a+b) => AddCircle.haarAddCircle (T := (1 : ℝ)))
    (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a+b))).symm
  exact (measurePreserving_sumPiEquivProdPi
    (fun _ : Fin a ⊕ Fin b => AddCircle.haarAddCircle (T := (1 : ℝ)))).comp h

theorem chars : TorusProductSpec.chars := by
  intro a b n
  apply Subtype.ext
  funext x
  exact Fin.prod_univ_add (fun i => fourier (n i) (x i))

variable {a b : ℕ}

private def proj {d e : ℕ} (ι : Fin e → Fin d) : Domain d →L[ℝ] Domain e :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) (ι i)

private lemma disjointIdx (i : Fin a) (j : Fin b) :
    Fin.castAdd b i ≠ Fin.natAdd a j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

private lemma one (f : Smooth ℂ a) (g : Smooth ℂ b) (i : Fin (a+b)) (x : Domain (a+b)) :
    lift (jet (tensor f g) (fun _ : Fin 1 => i)) x =
    (fderiv ℝ (lift f) (proj (Fin.castAdd b) x) (proj (Fin.castAdd b) (coordinateVector i))) *
      lift g (proj (Fin.natAdd a) x) +
    lift f (proj (Fin.castAdd b) x) *
      fderiv ℝ (lift g) (proj (Fin.natAdd a) x) (proj (Fin.natAdd a) (coordinateVector i)) := by
  rw [lift_jet_one]
  let L : Domain (a+b) →L[ℝ] Domain a := proj (Fin.castAdd b)
  let R : Domain (a+b) →L[ℝ] Domain b := proj (Fin.natAdd a)
  have hf := ((contDiff_lift f).differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt
  have hg := ((contDiff_lift g).differentiable (by simp) (R x)).hasFDerivAt.comp x R.hasFDerivAt
  change fderiv ℝ ((lift f ∘ L) * (lift g ∘ R)) x _ = _
  rw [(hf.mul hg).fderiv]
  simp [L, R, mul_comm, add_comm]

private lemma leftJet (f : Smooth ℂ a) (g : Smooth ℂ b) (i : Fin a) :
    jet (tensor f g) (fun _ : Fin 1 => Fin.castAdd b i) =
      tensor (jet f (fun _ : Fin 1 => i)) g := by
  have hl : proj (Fin.castAdd b) (coordinateVector (Fin.castAdd b i)) = coordinateVector i := by
    funext j
    change coordinateVector (Fin.castAdd b i) (Fin.castAdd b j) = _
    simp [coordinateVector, Pi.single_apply]
  have hr : proj (Fin.natAdd a) (coordinateVector (Fin.castAdd b i)) = (0 : Domain b) := by
    funext j
    exact Pi.single_eq_of_ne (disjointIdx i j).symm _
  apply lift_injective
  funext x
  rw [one, hl, hr, map_zero, mul_zero, add_zero, ← lift_jet_one]
  rfl

private lemma rightJet (f : Smooth ℂ a) (g : Smooth ℂ b) (i : Fin b) :
    jet (tensor f g) (fun _ : Fin 1 => Fin.natAdd a i) =
      tensor f (jet g (fun _ : Fin 1 => i)) := by
  have hl : proj (Fin.castAdd b) (coordinateVector (Fin.natAdd a i)) = (0 : Domain a) := by
    funext j
    exact Pi.single_eq_of_ne (disjointIdx j i) _
  have hr : proj (Fin.natAdd a) (coordinateVector (Fin.natAdd a i)) = coordinateVector i := by
    funext j
    change coordinateVector (Fin.natAdd a i) (Fin.natAdd a j) = _
    simp [coordinateVector, Pi.single_apply]
  apply lift_injective
  funext x
  rw [one, hl, hr, map_zero, zero_mul, zero_add, ← lift_jet_one]
  rfl

private lemma splitJet (a b k : ℕ) (w : Fin k → Fin (a+b)) :
    ∃ (r s : ℕ) (u : Fin r → Fin a) (v : Fin s → Fin b), r+s = k ∧ Split a b w u v ∧
      ∀ (f : Smooth ℂ a) (g : Smooth ℂ b), jet (tensor f g) w = tensor (jet f u) (jet g v) := by
  induction k with
  | zero =>
    have : w = Fin.elim0 := Subsingleton.elim _ _
    subst w
    refine ⟨0, 0, _, _, rfl, .nil, ?_⟩
    intro f g
    rw [jet_zero, jet_zero, jet_zero]
  | succ k ih =>
    obtain ⟨r,s,u,v,h,hs,he⟩ := ih (Fin.tail w)
    rw [← Fin.cons_self_tail w]
    generalize w 0 = i
    revert i
    refine Fin.addCases ?_ ?_
    · intro j
      refine ⟨r+1,s,_,v,by omega,.left j hs,?_⟩
      intro f g
      rw [← jet_one_jet, he, leftJet, jet_one_jet]
    · intro j
      refine ⟨r,s+1,u,_,by omega,.right j hs,?_⟩
      intro f g
      rw [← jet_one_jet, he, rightJet, jet_one_jet]

theorem mixed : TorusProductSpec.mixed := by
  intro a b k w
  obtain ⟨r,s,u,v,h,hs,he⟩ := splitJet a b k w
  refine ⟨r,s,u,v,h,hs,?_⟩
  intro f g x
  unfold partialAt
  rw [← lift_jet, ← lift_jet, ← lift_jet, he]
  rfl

private lemma partialBound {d k m : ℕ} (h : k ≤ m) (f : Smooth ℂ d)
    (u : Fin k → Fin d) (x : Domain d) :
    ‖partialAt f u x‖ ≤ smoothPartialSeminorm ℂ d m f := by
  unfold partialAt
  rw [← lift_jet]
  exact (norm_jet_apply_le f u (quotient x)).trans (smoothPartialSeminorm_mono h f)

theorem estimate : TorusProductSpec.estimate := by
  intro a b m f g
  apply (smooth_partial_formula ℂ (a+b) m (tensor f g) _
    (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))).mpr
  intro k hk w x _
  obtain ⟨r,s,u,v,h,_,he⟩ := mixed a b k w
  change ‖partialAt (tensor f g) w x‖ ≤ _
  rw [he, norm_mul]
  exact mul_le_mul (partialBound (m := m) (by omega) f u _)
    (partialBound (m := m) (by omega) g v _) (norm_nonneg _) (apply_nonneg _ _)

private lemma tensor_sub (f f' : Smooth ℂ a) (g g' : Smooth ℂ b) :
    tensor f g - tensor f' g' = tensor (f - f') g + tensor f' (g - g') := by
  apply Subtype.ext
  funext x
  let y := (blocks a b UnitAddCircle x).1
  let z := (blocks a b UnitAddCircle x).2
  change f.val y * g.val z - f'.val y * g'.val z =
    (f.val y - f'.val y) * g.val z + f'.val y * (g.val z - g'.val z)
  ring

theorem joint : TorusProductSpec.joint := by
  intro a b
  apply continuous_iff_continuousAt.mpr
  intro p
  apply ((smooth_partial_topology ℂ (a+b)).tendsto_nhds _ _).mpr
  intro m ε hε
  let A := smoothPartialSeminorm ℂ a m
  let B := smoothPartialSeminorm ℂ b m
  have ha : Continuous A := (smooth_partial_topology ℂ a).continuous_seminorm m
  have hb : Continuous B := (smooth_partial_topology ℂ b).continuous_seminorm m
  let bound := fun q : Smooth ℂ a × Smooth ℂ b =>
    A (q.1 - p.1) * B q.2 + A p.1 * B (q.2 - p.2)
  have hc : Continuous bound :=
    ((ha.comp (continuous_fst.sub continuous_const)).mul (hb.comp continuous_snd)).add
      (continuous_const.mul (hb.comp (continuous_snd.sub continuous_const)))
  have h0 : bound p < ε := by simpa [bound] using hε
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h0)] with q hq
  rw [tensor_sub]
  exact lt_of_le_of_lt ((map_add_le_add _ _ _).trans
    (add_le_add (estimate a b m _ _) (estimate a b m _ _))) hq

end JointAnalysis.AN07.TorusProduct
