import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PairSlices
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.Tests
import MathGenome.Internal.FourierSobolev.P102.U4.ConvolutionSymmetry

noncomputable section
open Set TopologicalSpace P102.U4 P102.U4.DistributionInterchange
open scoped ContDiff
namespace JointAnalysis.AN11
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {d e : ℕ} {𝕜 : Type} [RCLike 𝕜]
  {f : Space d × Space e → 𝕜}

private theorem vertical (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Space d) (l : List (Space e)) :
    directionalWord (fun y => f (x,y)) l =
      fun y => directionalWord f (l.map (fun v => (0,v))) (x,y) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    funext y
    simp only [directionalWord, ih, List.map_cons]
    have h := (((directionalWord_contDiff hf (l.map (fun v => (0,v)))).differentiable
      (by simp)) (x,y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)
    exact congrArg (fun D : Space e →L[ℝ] 𝕜 => D v) h.fderiv

private theorem horizontal (hf : ContDiff ℝ (⊤ : ℕ∞) f) (y : Space e) (l : List (Space d)) :
    directionalWord (fun x => f (x,y)) l =
      fun x => directionalWord f (l.map (fun v => (v,0))) (x,y) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    funext x
    simp only [directionalWord, ih, List.map_cons]
    have h := (((directionalWord_contDiff hf (l.map (fun v => (v,0)))).differentiable
      (by simp)) (x,y)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
    exact congrArg (fun D : Space d →L[ℝ] 𝕜 => D v) h.fderiv

private def jets (L : Compacts (Space e)) (r : ℕ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : Space d) : FiniteJets.Jets 𝕜 L r :=
  fun a => CompactParameter.family L
    (directionalWord f ((List.ofFn a.2).map (fun i => (0, coordinateVector e i))))
    (directionalWord_contDiff hf _).continuous x

private theorem jets_smooth (L : Compacts (Space e)) (r : ℕ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (jets L r hf) :=
  contDiff_pi.mpr fun _ => CompactParameter.contDiff_family L (directionalWord_contDiff hf _)

/-- Horizontal derivatives of the jet are the jets of the corresponding slices. -/
private theorem jets_derivative (L : Compacts (Space e)) (r : ℕ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (l : List (Space d)) (x : Space d)
    (φ : FixedSupport e 𝕜 L)
    (hφ : (φ : Space e → 𝕜) = fun y =>
      directionalWord f (l.map fun v => (v,0)) (x,y)) :
    directionalWord (jets L r hf) l x = FiniteJets.jet 𝕜 L r φ := by
  funext a
  ext y
  let ev : FiniteJets.Jets 𝕜 L r →L[ℝ] 𝕜 :=
    (ContinuousMap.evalCLM ℝ y).comp (ContinuousLinearMap.proj a)
  have h := congrFun (directionalWord_postcomp (jets_smooth L r hf) ev l) x
  change directionalWord
    (fun z => directionalWord f ((List.ofFn a.2).map
      (fun i => (0, coordinateVector e i))) (z,y)) l x =
    directionalWord (jets L r hf) l x a y at h
  rw [← h, horizontal (directionalWord_contDiff hf _), ← directionalWord_append,
    FiniteJets.jet_apply, ← partialWord_ofFn φ.contDiff a.2,
    partialWord_eq_directionalWord, hφ, vertical (directionalWord_contDiff hf _),
    ← directionalWord_append]
  simp only [List.map_map, Function.comp_def]
  rw [directionalWord_perm hf List.perm_append_comm]

theorem pairSlices : Expected.pairSlices := by
  intro d e 𝕜 inst U V K L _hK hL v n C hC hv f hf hs
  obtain ⟨r, T, hT⟩ := FiniteJets.distribution_factorization 𝕜 v L hL
  let g := fun x => T (jets L r hf x)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    (T.restrictScalars ℝ).contDiff.comp (jets_smooth L r hf)
  have gs : Function.support g ⊆ K := by
    intro x hx
    by_contra h
    have hz : (⇑(0 : FixedSupport e 𝕜 L)) = fun y => f (x,y) := by
      funext y
      change 0 = f (x,y)
      exact (by_contra fun hn => h (hs (show (x,y) ∈ Function.support f from hn)).1).symm
    have hj : jets L r hf x = FiniteJets.jet 𝕜 L r 0 :=
      jets_derivative L r hf [] x 0 hz
    apply hx
    unfold g
    rw [hj, map_zero, map_zero]
  let ψ : FixedSupport d 𝕜 K := ContDiffMapSupportedIn.of_support_subset hg gs
  refine ⟨ψ, ?_⟩
  have pass : ∀ (α : MultiIndex d) (x : Space d), ∃ φ : FixedSupport e 𝕜 L,
      (∀ y, φ y = multiPartial (fun z => f (z,y)) α x) ∧
      multiPartial ψ α x = v (stageInclusion 𝕜 hL φ) := by
    intro α x
    let l := (α.sort (· ≤ ·)).map (coordinateVector d)
    let w : List (Space d × Space e) := l.map fun u => (u,0)
    have hw := directionalWord_contDiff hf w
    have hs' : tsupport f ⊆ (K : Set (Space d)) ×ˢ (L : Set (Space e)) :=
      closure_minimal hs (K.isCompact.isClosed.prod L.isCompact.isClosed)
    have hslice : Function.support (fun y => directionalWord f w (x,y)) ⊆ L := by
      intro y hy
      exact (hs' (directionalWord_tsupport_subset w
        (subset_tsupport (directionalWord f w) (a := (x,y)) hy))).2
    let φ : FixedSupport e 𝕜 L := ContDiffMapSupportedIn.of_support_subset
      (hw.comp (contDiff_const.prodMk contDiff_id)) hslice
    refine ⟨φ, ?_, ?_⟩
    · intro y
      rw [multiPartial, partialWord_eq_directionalWord, horizontal hf]
      rfl
    · rw [multiPartial, partialWord_eq_directionalWord]
      change directionalWord (fun z => T (jets L r hf z)) l x = _
      have hp := congrFun (directionalWord_postcomp (jets_smooth L r hf)
        (T.restrictScalars ℝ) l) x
      exact hp.trans ((congrArg T (jets_derivative L r hf l x φ rfl)).trans (hT φ))
  refine ⟨pass, ?_⟩
  intro m B hB hb
  apply (multiIndexSeminormFormula d 𝕜 K m ψ _ (mul_nonneg hC hB)).mpr
  intro α ha x hx
  obtain ⟨φ, hφ, he⟩ := pass α x
  rw [he]
  apply (hv φ).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply (multiIndexSeminormFormula e 𝕜 L n φ B hB).mpr
  intro β hβ y hy
  rw [show (φ : Space e → 𝕜) = _ from funext hφ]
  exact hb α ha β hβ x hx y hy


/-- The mixed supremum used in the slice estimate exists as a real number.
Taking the least *nonnegative* bound gives zero on an empty rectangle. -/
theorem mixedSupremum_exists (K : Compacts (Space d)) (L : Compacts (Space e))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m n : ℕ) :
    ∃ B, IsLeast {b : ℝ | 0 ≤ b ∧
      ∀ α : MultiIndex d, α.card ≤ m → ∀ β : MultiIndex e, β.card ≤ n →
        ∀ x ∈ K, ∀ y ∈ L,
          ‖multiPartial (fun t => multiPartial (fun z => f (z,t)) α x) β y‖ ≤ b} B := by
  let g (α : MultiIndex d) (β : MultiIndex e) (p : Space d × Space e) :=
    multiPartial (fun t => multiPartial (fun z => f (z,t)) α p.1) β p.2
  have cg (α : MultiIndex d) (β : MultiIndex e) : Continuous (g α β) := by
    let w := ((α.sort (· ≤ ·)).map (coordinateVector d)).map
      (fun v => (v, (0 : Space e)))
    let u := ((β.sort (· ≤ ·)).map (coordinateVector e)).map
      (fun v => ((0 : Space d), v))
    have eq : g α β = directionalWord (directionalWord f w) u := by
      funext p
      simp only [g, multiPartial, partialWord_eq_directionalWord, horizontal hf]
      rw [vertical (directionalWord_contDiff hf _)]
    rw [eq]
    exact (directionalWord_contDiff (directionalWord_contDiff hf _) _).continuous
  let I := FiniteJets.Word d m × FiniteJets.Word e n
  have bound (a : I) := (K.isCompact.prod L.isCompact).exists_bound_of_continuousOn
    (cg (List.ofFn a.1.2) (List.ofFn a.2.2)).continuousOn
  choose b hb using bound
  obtain ⟨M,hM⟩ := (Set.finite_range b).bddAbove
  let S := insert (0 : ℝ) {r | ∃ α : MultiIndex d, α.card ≤ m ∧
    ∃ β : MultiIndex e, β.card ≤ n ∧ ∃ x ∈ K, ∃ y ∈ L, r = ‖g α β (x,y)‖}
  have bs : BddAbove S := by
    refine ⟨max 0 M, ?_⟩
    rintro r (rfl | ⟨α, ha, β, hb', x, hx, y, hy, rfl⟩)
    · exact le_max_left _ _
    let l := α.sort (· ≤ ·)
    let k := β.sort (· ≤ ·)
    let a : I := (⟨⟨l.length, by simpa [l, Nat.lt_succ_iff] using ha⟩, l.get⟩,
      ⟨⟨k.length, by simpa [k, Nat.lt_succ_iff] using hb'⟩, k.get⟩)
    apply le_trans _ ((hM (Set.mem_range_self a)).trans (le_max_right _ _))
    simpa only [a, l, k, List.ofFn_get, Multiset.sort_eq] using hb a (x,y) ⟨hx,hy⟩
  refine ⟨sSup S, ⟨le_csSup bs (Or.inl rfl), ?_⟩, ?_⟩
  · intro α ha β hβ x hx y hy
    exact le_csSup bs (Or.inr ⟨α,ha,β,hβ,x,hx,y,hy,rfl⟩)
  · rintro b' ⟨h0,h⟩
    apply csSup_le (show S.Nonempty from ⟨0, Or.inl rfl⟩)
    rintro r (rfl | ⟨α,ha,β,hβ,x,hx,y,hy,rfl⟩)
    · exact h0
    · exact h α ha β hβ x hx y hy

end JointAnalysis.AN11
