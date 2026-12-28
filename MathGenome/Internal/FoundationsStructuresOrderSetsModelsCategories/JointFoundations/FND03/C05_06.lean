import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C05_06
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C05_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DimClass

open FirstOrder FirstOrder.Language Cardinal
open Specs.JointFoundations.FND03
universe u v w z r
namespace JointFoundations.FND03

variable {L : Language.{u,v}} [Countable L.Symbols] {T : L.Theory}

private lemma modelAt (hT : CompleteWithInfiniteModel_value T)
    (κ : Cardinal.{w}) (hk : ℵ₀ ≤ κ) :
    ∃ M : Theory.ModelType.{u,v,w} T, #M = κ :=
  Theory.exists_model_card_eq hT.2 κ hk
    ((lift_le_aleph0.mpr (show L.card ≤ ℵ₀ from mk_le_aleph0)).trans (aleph0_le_lift.mpr hk))

private lemma ofCategoricity (hT : CompleteWithInfiniteModel_value T)
    (κ : Cardinal.{r}) (hk : ℵ₀ < κ) (cat : CategoricalIn_value T κ) :
    UnidimensionalHyp.{u,v,w} T := by
  have ho := omegaStable_of_categorical T hT κ hk cat
  refine ⟨hT.1, mk_le_aleph0, ?_, ?_⟩
  · intro M _ _ _
    exact ho.totallyTranscendental hT M
  · intro M N _ _ _ _ _ _ e n m δ b
    exact categoricalNoPair T hT κ hk cat e δ b

theorem morleyPointed : morleyPointed_type.{u,v,w,z} := by
  intro L cnt T hT h
  constructor
  · obtain ⟨X,hX⟩ := modelAt.{u,v,w} hT ℵ₀ le_rfl
    have : Infinite X := aleph0_le_mk_iff.mp hX.ge
    exact primeMinimal h X
  intro P _ _ _ hp n δ c hc
  obtain ⟨iso,cl⟩ := dimensionClassification.{u,v,w,z} h hp hc
  refine ⟨iso, ?_⟩
  intro M _ _ _
  refine ⟨(cl M).1, ?_⟩
  intro b hb
  obtain ⟨sm,pr,sz,ext⟩ := (cl M).2 b hb
  refine ⟨sm,pr,sz,?_⟩
  intro N _ _ _ d hd κ hM hN
  obtain ⟨B,hB,eB⟩ := hM.2.2
  obtain ⟨C,hC,eC⟩ := hN.2.2
  obtain ⟨f⟩ := Cardinal.eq.mp (eB.trans eC.symm)
  obtain ⟨e,he,_⟩ := ext N d hd B C hB hC f
  exact ⟨e,he⟩

private lemma categoricalAt (hT : CompleteWithInfiniteModel_value T)
    (h : UnidimensionalHyp.{u,v,w} T) (κ : Cardinal.{w}) (hk : ℵ₀ < κ) :
    CategoricalIn_value T κ := by
  refine ⟨modelAt hT κ hk.le, ?_⟩
  intro M N hM hN
  obtain ⟨⟨P,st,inf,mod,hp,n,δ,c,hc⟩,classify⟩ := morleyPointed.{u,v,w,w} T hT h
  have cl := (classify hp hc).2
  obtain ⟨b,hb⟩ := (cl M).1
  obtain ⟨d,hd⟩ := (cl N).1
  have bm := (cl M).2 b hb
  have dn := (cl N).2 d hd
  have dimM := bm.2.2.1 (hM.symm ▸ hk : ℵ₀ < #M)
  have dimN := dn.2.2.1 (hN.symm ▸ hk : ℵ₀ < #N)
  rw [hM] at dimM
  rw [hN] at dimN
  obtain ⟨e,_⟩ := bm.2.2.2 N d hd κ dimM dimN
  exact ⟨e⟩

theorem morleyCategoricity : morleyCategoricity_type.{u,v,w,r} := by
  intro L cnt T hT
  refine ⟨⟨?_,?_⟩,⟨?_,categoricalAt hT⟩⟩
  · rintro ⟨κ,hk,cat⟩
    exact categoricalAt hT (ofCategoricity hT κ hk cat)
  · intro allCat
    refine ⟨ℵ₁,aleph0_lt_aleph_one,?_⟩
    exact categoricalAt hT (ofCategoricity hT ℵ₁ aleph0_lt_aleph_one
      (allCat ℵ₁ aleph0_lt_aleph_one)) ℵ₁ aleph0_lt_aleph_one
  · intro allCat
    exact ofCategoricity hT ℵ₁ aleph0_lt_aleph_one (allCat ℵ₁ aleph0_lt_aleph_one)

end JointFoundations.FND03
