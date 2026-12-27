import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C02_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.ProperConvolution
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.ConeSums

open P102.U4 ExpandedFA.Distributions
open ExpandedFA.Distributions.ProperSupportConvolution
open JointAnalysis.AN07 (coordinates)
open scoped Pointwise
namespace JointAnalysis.AN11.Conv
variable {d : ℕ} {u v w : Dist d}

private lemma recover (h : IsProperConvolution (D u) (D v) (D w)) :
    Proper u v ∧ Convolution u v w := by
  have hp := (proper_iff u v).mpr h.1
  exact ⟨hp, (convolution_iff u v w hp).mpr h⟩

theorem existsUnique (hp : Proper u v) : ∃! w, Convolution u v w := by
  obtain ⟨z,hz,hu⟩ := convolution_existence ℂ d _ _ ((proper_iff u v).mp hp)
  obtain ⟨w,rfl⟩ := D.surjective z
  refine ⟨w,(recover hz).2,fun y hy => D.injective ?_⟩
  exact hu _ ((convolution_iff u v y hp).mp hy)

private lemma supportInSum (h : IsProperConvolution (D u) (D v) (D w)) :
    relativeSupport w ⊆ relativeSupport u + relativeSupport v := by
  have hs := convolution_support ℂ d _ _ _ h
  rw [supp, supp, supp] at hs
  intro x hx
  obtain ⟨a,ha,b,hb,e⟩ := hs (show coordinates d x ∈ (coordinates d).symm ⁻¹' relativeSupport w from
    by simpa using hx)
  exact ⟨(coordinates d).symm a,ha,(coordinates d).symm b,hb,by
    change a + b = coordinates d x at e
    change (coordinates d).symm a + (coordinates d).symm b = x
    rw [← map_add, e, ContinuousLinearEquiv.symm_apply_apply]⟩

theorem pair : Expected.pair := by
  intro d u v hp
  have he := existsUnique hp
  obtain ⟨z,hz⟩ := he.exists
  have rev (w) (hw : Convolution u v w) :=
    recover (convolution_commutativity ℂ d _ _ _ ((convolution_iff u v w hp).mp hw))
  refine ⟨he,(rev z hz).1,?_⟩
  intro w hw
  have h := (convolution_iff u v w hp).mp hw
  refine ⟨(rev w hw).2,supportInSum h,?_⟩
  intro α
  obtain ⟨l,rfl⟩ := Quotient.exists_rep α
  have hd := convolution_derivatives ℂ d _ _ _ l h
  rw [transpose, transpose, transpose] at hd
  exact ⟨(recover hd.1).1,(recover hd.2).1,(recover hd.1).2,(recover hd.2).2⟩

private lemma tripleTransport (h : TripleProper u v w) :
    TripleAdditionProper (distributionSupport (D u)) (distributionSupport (D v))
      (distributionSupport (D w)) := by
  rw [supp, supp, supp]
  let e := ((block d).symm.toHomeomorph.prodCongr (coordinates d).symm.toHomeomorph).trans
    (Homeomorph.prodAssoc (Space d) (Space d) (Space d))
  intro K hK
  convert e.isCompact_preimage.mpr
    (h ((coordinates d) ⁻¹' K) ((coordinates d).toHomeomorph.isCompact_preimage.mpr hK)) using 1
  ext p
  exact and_congr and_assoc Iff.rfl

theorem assoc : Expected.assoc := by
  intro d u v w ht huv hvw
  obtain ⟨a,ha⟩ := (existsUnique huv).exists
  obtain ⟨b,hb⟩ := (existsUnique hvw).exists
  obtain ⟨z,⟨hl,hr⟩,hu⟩ := convolution_associativity ℂ d _ _ _ _ _ (tripleTransport ht)
    ((convolution_iff u v a huv).mp ha) ((convolution_iff v w b hvw).mp hb)
  obtain ⟨c,rfl⟩ := D.surjective z
  obtain ⟨pl,cl⟩ := recover hl
  obtain ⟨pr,cr⟩ := recover hr
  exact ⟨a,b,ha,hb,pl,pr,c,⟨cl,cr⟩,fun y hy => (existsUnique pl).unique hy.1 cl⟩

private lemma closedSupport (u : Dist d) : IsClosed (relativeSupport u) := by
  have h := support_closed ℂ d (D u)
  rw [supp] at h
  exact h.preimage (coordinates d).continuous

theorem compactCase : Expected.compactCase := by
  intro d u v w h
  have hu := closedSupport u
  have hv := closedSupport v
  have hw := closedSupport w
  have ht : TripleProper u v w := ConeSums.tripleCompact hu hv hw h
  have hl : Proper u v := ConeSums.pairCompact hu hv (by tauto)
  have hr : Proper v w := ConeSums.pairCompact hv hw (by tauto)
  exact ⟨ht,hl,hr,assoc u v w ht hl hr⟩

theorem coneCase : Expected.coneCase := by
  intro d u v w C hc hs ha hp h₁ h₂ h₃
  have hu := closedSupport u
  have hv := closedSupport v
  have hw := closedSupport w
  have ht : TripleProper u v w := ConeSums.tripleCone hu hv hw hc hs ha hp h₁ h₂ h₃
  have hl : Proper u v := ConeSums.pairCone hu hv hc hs ha hp h₁ h₂
  have hr : Proper v w := ConeSums.pairCone hv hw hc hs ha hp h₂ h₃
  exact ⟨ht,hl,hr,assoc u v w ht hl hr⟩

end JointAnalysis.AN11.Conv
