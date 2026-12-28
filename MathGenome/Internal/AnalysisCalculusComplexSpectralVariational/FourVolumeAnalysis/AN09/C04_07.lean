import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C04_06
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.ClosedSymmetricExtensions
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_07

noncomputable section
open ExpandedFA.Unbounded ClosedSymmetricExtensionsSpec
namespace FourVolumeAnalysis.AN09
open CayleySpec

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : Operator ℂ H H)

private theorem closed_self (h : selfAdjoint S) : S.IsClosed := by
  rw [show S = S.adjoint from h.2]
  exact adjoint_closed S h.1

private def fullParameter (L : Parameter S) : ExtensionParameter S where
  initialSpace := ⊤
  closed_initialSpace := isClosed_univ
  isometry := ((LinearIsometryEquiv.ofTop (deficiencyPlus S) (R := ℂ) ⊤ rfl).trans
    (L.trans (LinearIsometryEquiv.neg ℂ))).toLinearIsometry

private theorem full_surj (L : Parameter S) :
    Function.Surjective (fullParameter S L).isometry := by
  intro v
  refine ⟨⟨L.symm (-v), trivial⟩, ?_⟩
  change -L (L.symm (-v)) = v
  exact (congrArg Neg.neg (L.apply_symm_apply (-v))).trans (neg_neg v)

private theorem full_inj : Function.Injective (fullParameter S) := by
  intro L M he
  unfold fullParameter at he
  injection he with _ h
  apply LinearIsometryEquiv.ext
  intro u
  apply neg_injective
  exact DFunLike.congr_fun h ⟨u, trivial⟩

private theorem full_of_surj (p : ExtensionParameter S) (ht : p.initialSpace = ⊤)
    (hw : Function.Surjective p.isometry) : ∃ L, fullParameter S L = p := by
  rcases p with ⟨P, hc, W⟩
  change P = ⊤ at ht
  subst P
  let e := LinearIsometryEquiv.ofSurjective W hw
  refine ⟨((LinearIsometryEquiv.ofTop (deficiencyPlus S) (R := ℂ) ⊤ rfl).symm.trans e).trans
    (LinearIsometryEquiv.neg ℂ), ?_⟩
  unfold fullParameter
  congr 1
  apply LinearIsometry.ext
  intro u
  exact neg_neg (W u)

private theorem boundary_eq (L : Parameter S) (u : deficiencyPlus S) :
    boundary S L u = boundaryMap S (fullParameter S L) ⟨u, trivial⟩ := by
  exact sub_eq_add_neg (u : H) (L u : H)

private theorem boundary_range (L : Parameter S) :
    (boundary S L).range = (boundaryMap S (fullParameter S L)).range := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨⟨u, trivial⟩, (boundary_eq S L u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u.val, boundary_eq S L u.val⟩

theorem cayley_extensions (h : symmetric S) (hc : S.IsClosed) :
    classification S h.1 := by
  let f : Parameter S → ↥(extensions S) := fun L =>
    ⟨extensionValue S (fullParameter S L), le_closedSymmetricExtension S h _,
      (closedSymmetricExtension_selfAdjoint_iff S hc h _).mpr ⟨rfl, full_surj S L⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro L M he
      exact full_inj S (closedSymmetricExtension_injective S h (congrArg Subtype.val he))
    · rintro ⟨T, hST, hT⟩
      obtain ⟨p, hp, _⟩ := closedSymmetricExtension_classification S hc h T
        (closed_self T hT) ⟨hT.1, hT.2.le⟩ hST
      have hs : selfAdjoint (extensionValue S p) := hp.symm ▸ hT
      obtain ⟨ht, hw⟩ := (closedSymmetricExtension_selfAdjoint_iff S hc h p).mp hs
      obtain ⟨L, rfl⟩ := full_of_surj S p ht hw
      exact ⟨L, Subtype.ext hp⟩
  refine ⟨⟨Equiv.ofBijective f bij, ?_⟩,
    exists_selfAdjoint_extension_iff_deficiencyIndices_eq S hc h⟩
  intro L
  obtain ⟨hd, hj, hi⟩ := closedSymmetricExtension_direct_domain S hc h (fullParameter S L)
  rw [boundary_range]
  refine ⟨hd, hj, ?_, ?_⟩
  · intro u v he
    exact congrArg Subtype.val (hi ((boundary_eq S L u).symm.trans (he.trans (boundary_eq S L v))))
  · intro x u
    have ha := closedSymmetricExtension_action_formula S hc h (fullParameter S L) x ⟨u, trivial⟩
    change ((x : H) + (u : H) + -(L u : H),
      S x + Complex.I • (u : H) - Complex.I • -(L u : H)) ∈ _ at ha
    rw [smul_neg, sub_neg_eq_add, add_assoc (S x), ← smul_add, ← sub_eq_add_neg] at ha
    exact ha

theorem cayley_closure (h : symmetric S) (hc : S.IsClosable) :
    extensions S = extensions S.closure ∧
    classification S.closure (h.1.mono S.le_closure.1) := by
  refine ⟨?_, cayley_extensions S.closure (symmetric_closure S h).2 hc.closure_isClosed⟩
  ext T
  constructor
  · rintro ⟨hle, ht⟩
    refine ⟨LinearPMap.le_of_le_graph ?_, ht⟩
    rw [← hc.graph_closure_eq_closure_graph]
    exact closure_minimal (LinearPMap.le_graph_of_le hle) (closed_self T ht)
  · rintro ⟨hle, ht⟩
    exact ⟨S.le_closure.trans hle, ht⟩

end FourVolumeAnalysis.AN09
