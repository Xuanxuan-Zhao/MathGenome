import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D02_08
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_07
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_05
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Topology Asymptotics
open scoped ContDiff
open Specs.AN06.Fourier (L2)
namespace JointExpansions.AN19.D02_08
open SemiLocality D02_07
open private absorbApprox negligible op from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SemiLocality
open private small recover remainder_bound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_05
open private frozenAt polyEq poly from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_07
variable {d : ℕ} {p : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
set_option maxHeartbeats 800000

private def emb (z : Phase d) : CompactPhase d := (z.1, finiteFiber z.2)

private lemma embCont : Continuous (emb (d := d)) :=
  continuous_fst.prodMk (finiteContinuous.comp continuous_snd)

private lemma embOpen : IsOpenMap (emb (d := d)) :=
  IsOpenMap.id.prodMap (show IsOpenMap (finiteFiber (d := d)) from fun _ h => finiteOpen h)

private lemma liftSupport {c : CompactPhase d → ℂ} {z : Phase d}
    (hz : z ∈ tsupport (finiteSymbol c)) : emb z ∈ tsupport c := by
  by_contra h
  exact (notMem_tsupport_iff_eventuallyEq.mpr
    (embCont.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp h))) hz

private lemma chooseTest (hf : IsCompactHamiltonFlow p Φ) (s : ℝ)
    (z : CompactPhase d) {V : Set (CompactPhase d)}
    (hv : V ∈ 𝓝 (extendPhaseMap (Φ s) z)) :
    ∃ c, IsSemiTest c ∧ (∀ᶠ w in 𝓝 z, c w = 1) ∧
      ∀ y ∈ tsupport (finiteSymbol c), emb (Φ s y) ∈ V := by
  obtain ⟨x,q⟩ := z
  cases q with
  | inl ξ =>
    have hcont : Continuous (Φ s) := hf.1.continuous.comp
      (continuous_const.prodMk continuous_id)
    have hpre : (emb ∘ Φ s) ⁻¹' V ∈ 𝓝 (x,ξ) :=
      (embCont.comp hcont).continuousAt.preimage_mem_nhds hv
    obtain ⟨χ,ψ,hp,he,hs⟩ := cutoffs _ _ (embOpen.image_mem_nhds hpre)
    refine ⟨_,(factors χ ψ hp).1,he,fun y hy => ?_⟩
    obtain ⟨w,hw,eq⟩ := hs (liftSupport hy)
    have ew : w = y := Prod.ext (congrArg (fun q : CompactPhase d => q.1) eq) (Sum.inl.inj (congrArg Prod.snd eq))
    exact ew ▸ hw
  | inr θ =>
    obtain ⟨R,hR⟩ := hf.2.2.2.2.2.1
    obtain ⟨χ,ψ,hp,he,hs,large⟩ := angularCutoffs x θ (U := V) hv
      (R := max R 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      isOpen_univ (Set.mem_univ _)
    refine ⟨_,(factors χ ψ hp).1,he,fun y hy => ?_⟩
    have hm := liftSupport hy
    have e : emb (Φ s y) = emb y :=
      hR s y.1 y.2 ((le_max_left _ _).trans_lt (large _ _ hm).1)
    exact e.symm ▸ hs hm

private lemma coefficient {u : SemiParam → L2 d} (hu : HasPolynomialL2Growth u)
    {a : Phase d → ℂ} (ha : IsSemiSymbol (fun _ => a))
    {b : CompactPhase d → ℂ} (hb : IsSemiTest b)
    (hn : IsSemiNegligible (fun h => testOp b h (u h)))
    (hs : ∀ y ∈ tsupport a, ∀ᶠ w in 𝓝 (emb y), b w = 1) :
    IsSemiNegligible (fun h => boundedWeyl h a (u h)) := by
  have err := negligible (T := op (fun _ => a) * op (fun _ => finiteSymbol b))
    (U := op (fun _ => a)) (fun _ hj => absorbApprox ha (tests b hb) (fun _ z => by
      by_cases hz : z ∈ tsupport a
      · exact Or.inr (embCont.continuousAt.eventually (hs z hz))
      · exact Or.inl (notMem_tsupport_iff_eventuallyEq.mp hz)) hj)
  exact recover (small ha hn) (D02_04.negligible_apply err hu)

private lemma partialSmall {u : SemiParam → L2 d} {b : ℕ → ℝ → Phase d → ℂ}
    (hb : ∀ j, Transport.boundedOnSlabs (b j)) (t : ℝ)
    (hn : ∀ j, IsSemiNegligible (fun h => boundedWeyl h (b j t) (u h))) (J : ℕ) :
    IsSemiNegligible (fun h => partialOp b J h t (u h)) := by
  intro K hk
  simp only [polyEq hb,poly,Finset.sum_apply,Pi.smul_apply,sum_apply,
    smul_apply]
  apply IsBigO.fun_sum
  intro j _
  refine IsBigO.trans ?_ (hn j K hk)
  apply IsBigO.of_bound 1
  refine Eventually.of_forall fun h => ?_
  rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.property.1]
  exact mul_le_mul_of_nonneg_right (pow_le_one₀ h.property.1.le h.property.2) (norm_nonneg _)

private lemma backward (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
    (hf : IsCompactHamiltonFlow p Φ) (t : ℝ) (u : SemiParam → L2 d)
    (hu : HasPolynomialL2Growth u) (z : CompactPhase d)
    (hz : z ∈ semiWavefront (fun h => U p h t (u h))) :
    extendPhaseMap (Φ (-t)) z ∈ semiWavefront u := by
  by_contra h
  obtain ⟨b,hb,he,hn⟩ := not_not.mp h
  obtain ⟨c,hc',ec,sc⟩ := chooseTest hf (-t) z
    (V := {y | ∀ᶠ w in 𝓝 y, b w = 1}) (eventually_eventually_nhds.mpr he)
  obtain ⟨a,_,ha,sa,expansion⟩ := egorov p hp hc Φ hf _ (tests c hc')
  have each (j : ℕ) : IsSemiNegligible (fun h => boundedWeyl h (a j t) (u h)) := by
    apply coefficient hu (frozenAt (ha j) t) hb hn
    intro y hy
    obtain ⟨w,hw,rfl⟩ := sa j t hy
    exact sc w hw
  apply hz
  refine ⟨c,hc',ec,?_⟩
  obtain ⟨M,hM⟩ := hu
  intro K hk
  obtain ⟨n,hn'⟩ := exists_nat_gt (K + M)
  let J := n + 1
  have hj : K + M < ((2*J : ℕ) : ℝ) := by unfold J; push_cast; linarith
  obtain ⟨C,hC,bd⟩ := expansion J (by unfold J; omega) |t|
  let A := fun h => star (U p h t) * testOp c h * U p h t
  have err := remainder_bound (T := fun h => A h - partialOp a J h t) hj hM hC
    (Eventually.of_forall fun h => (bd h t le_rfl).2)
  have main := partialSmall ha t each J K hk
  have total : IsBigO semiZero (fun h => A h (u h)) (fun h => h.val ^ K) := by
    simpa only [sub_apply,sub_add_cancel] using err.add main
  refine IsBigO.trans ?_ total
  apply IsBigO.of_bound 1
  refine Eventually.of_forall fun h => ?_
  change ‖testOp c h (U p h t (u h))‖ ≤ 1 * ‖star (U p h t) (testOp c h (U p h t (u h)))‖
  rw [one_mul,ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.star_mem (unitarity p hp hc h t))]

private lemma undoFlow (hf : IsCompactHamiltonFlow p Φ) (t : ℝ) (z : CompactPhase d) :
    extendPhaseMap (Φ t) (extendPhaseMap (Φ (-t)) z) = z := by
  obtain ⟨x,q⟩ := z
  cases q with
  | inr θ => rfl
  | inl ξ =>
    change emb (Φ t (Φ (-t) (x,ξ))) = emb (x,ξ)
    rw [← hf.2.2.2.1,add_neg_cancel,hf.2.1]

private lemma undoU (p : Phase d → ℝ) (t : ℝ) (h : SemiParam) :
    U p h (-t) * U p h t = 1 := by
  let _ : NormedAlgebra ℚ (Op d) := .restrictScalars ℚ ℂ _
  unfold U
  have inv (x : Op d) : NormedSpace.exp (-x) * NormedSpace.exp x = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl x).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  erw [neg_smul t (-(Complex.I / (h.val : ℂ)) • H p h)]
  exact inv (t • (-(Complex.I / (h.val : ℂ)) • H p h))

theorem transport : Expected.transport := by
  intro d p hp hc Φ hf t u hu
  let v := fun h => U p h t (u h)
  have hv : HasPolynomialL2Growth v := by
    obtain ⟨M,hM⟩ := hu
    refine ⟨M,IsBigO.trans ?_ hM⟩
    apply IsBigO.of_bound 1
    refine Eventually.of_forall fun h => ?_
    unfold v
    erw [one_mul,ContinuousLinearMap.norm_map_of_mem_unitary (unitarity p hp hc h t)]
    exact le_rfl
  refine ⟨hv,Set.Subset.antisymm ?_ ?_⟩
  · intro z hz
    exact ⟨_,backward hp hc hf t u hu z hz,undoFlow hf t z⟩
  rintro _ ⟨z,hz,rfl⟩
  have e : (fun h => U p h (-t) (v h)) = u := by
    funext h
    change (U p h (-t) * U p h t) (u h) = u h
    rw [undoU,one_apply_eq_self]
  have h := backward hp hc hf (-t) v hv z (by rw [e]; exact hz)
  rw [neg_neg] at h
  exact h

end JointExpansions.AN19.D02_08
