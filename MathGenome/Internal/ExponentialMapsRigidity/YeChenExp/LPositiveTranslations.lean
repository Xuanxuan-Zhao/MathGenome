import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LPositiveTranslations
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LTimeGroup
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LReturns
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LRotationDensity

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LTimeGroup
noncomputable section

open Filter Set

namespace YeChenExp

private theorem signedOfNat_weighted_sum (U : FreeUltrafilter) (p q : ℕ → ℕ) (m n : ℕ) :
    signedOfNat U (fun k => m * p k + n * q k) =
      m • signedOfNat U p + n • signedOfNat U q := by
  change Germ.ofFun (fun k => ((m * p k + n * q k : ℕ) : ℤ)) = _
  rw [show m • signedOfNat U p = Germ.ofFun (fun k => m • (p k : ℤ)) from
    (Germ.coe_smul m _).symm,
    show n • signedOfNat U q = Germ.ofFun (fun k => n • (q k : ℤ)) from
    (Germ.coe_smul n _).symm, ← Germ.coe_add]
  exact congrArg Germ.ofFun (funext fun k => by
    simp [Pi.add_apply])

theorem positive_translations_conditional :
    Specs.YeChenExp.LTimeGroup.positiveReturnLimit_add_type →
    Specs.YeChenExp.LPositiveTranslations.positive_translations_type := by
  intro hadd c μ U r d a hdata A T _hT S P Q β _hS _hchart _hβ _hnondiscrete
    htranslation basis p q hp hq hpRep hqRep hpos hneg hirr δ
  have hA : IsOpen A :=
    (isOpen_identityConvergenceSet c U r d).connectedComponentIn
  have repeatReturn (t : SignedTime U) (ht : t ∈ positiveReturnTimes c U r A) (k : ℕ) :
      (k + 1) • t ∈ positiveReturnTimes c U r A := by
    obtain ⟨H, hH⟩ := ht
    induction k with
    | zero => simpa using (show t ∈ positiveReturnTimes c U r A from ⟨H, hH⟩)
    | succ k ih =>
      obtain ⟨K, hK⟩ := ih
      have h := (hadd hdata.1 hdata.2.1 hA hK hH).1
      rw [show (k.succ + 1) • t = (k + 1) • t + t from succ_nsmul _ _]
      exact ⟨_, h⟩
  have hdense : Dense {x : ℝ | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ x = δ m n} :=
    positiveDifferencesDense _ _ hpos (neg_pos.mpr hneg) hirr
  refine ⟨?_, hdense, ?_⟩
  · intro m n hm hn s
    let t : T := m • basis 0 + n • basis 1
    have hRep : signedOfNat U s = (t : SignedTime U) := by
      calc
        _ = m • signedOfNat U p + n • signedOfNat U q :=
          signedOfNat_weighted_sum U p q m n
        _ = (t : SignedTime U) :=
          congrArg₂ (fun x y : SignedTime U => m • x + n • y) hpRep hqRep
    have hmp : m • (basis 0 : SignedTime U) ∈ positiveReturnTimes c U r A := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      exact repeatReturn _ hp k
    have hnq : n • (basis 1 : SignedTime U) ∈ positiveReturnTimes c U r A := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact repeatReturn _ hq k
    obtain ⟨H, hH⟩ := hmp
    obtain ⟨K, hK⟩ := hnq
    have hsum : PositiveReturnLimit c U r A t (H * K) :=
      (hadd hdata.1 hdata.2.1 hA hH hK).1
    have hcanonical := (returnAutomorphism_spec.mp (Or.inl hsum)).2
    have hlimit := positiveReturnLimit_iff.mp (hRep ▸ hsum :
      PositiveReturnLimit c U r A (signedOfNat U s) (H * K))
    have hδ : β t = δ m n := by
      simp [t, δ, nsmul_eq_mul]
    refine ⟨H * K, hlimit.1, hlimit.2.1, hlimit.2.2, ?_⟩
    simpa only [hcanonical, hδ] using htranslation t
  · intro ε hε
    obtain ⟨x, ⟨m, n, hm, hn, rfl⟩, hx⟩ :=
      hdense.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hε)
    exact ⟨m, n, hm, hn, hx.1, hx.2⟩

end YeChenExp

theorem _root_.«YeChenExp».«positive_translations» : _root_.«Specs».«YeChenExp».«LPositiveTranslations».«positive_translations_type» :=
  @_root_.«YeChenExp».«positive_translations_conditional» (@_root_.«YeChenExp».«positiveReturnLimit_add»)
