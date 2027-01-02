import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BundleK

noncomputable section
namespace IndexGeometry.TOP05.BundleK

abbrev Pair.{u} := @BundleKSpec.Pair.{u}
abbrev emptyPair.{u} := @BundleKSpec.emptyPair.{u}
abbrev plusPair.{u} := @BundleKSpec.plusPair.{u}
abbrev Stable.{u} := @BundleKSpec.Stable.{u}
abbrev Rel.{u} := @BundleKSpec.Rel.{u}
abbrev pairSetoid.{u} := @BundleKSpec.pairSetoid.{u}
abbrev Group.{u} := @BundleKSpec.Group.{u}
abbrev mk.{u} := @BundleKSpec.mk.{u}
abbrev groupStructure.{u} := @BundleKSpec.groupStructure.{u}
abbrev virtualRank.{u} := @BundleKSpec.virtualRank.{u}
abbrev rankAt.{u} := @BundleKSpec.rankAt.{u}
abbrev ofBundle.{u} := @BundleKSpec.ofBundle.{u}
abbrev evaluation.{u} := @BundleKSpec.evaluation.{u}
abbrev reduced.{u} := @BundleKSpec.reduced.{u}
abbrev pairSpace.{u} := @BundleKSpec.pairSpace.{u}
abbrev suspended.{u} := @BundleKSpec.suspended.{u}
abbrev relative.{u} := @BundleKSpec.relative.{u}
abbrev negative.{u} := @BundleKSpec.negative.{u}
abbrev K0.{u} := @BundleKSpec.K0.{u}
abbrev KO0.{u} := @BundleKSpec.KO0.{u}
abbrev reducedKU.{u} := @BundleKSpec.reducedKU.{u}
abbrev compactification.{u} := @BundleKSpec.compactification.{u}
abbrev compactSupport.{u} := @BundleKSpec.compactSupport.{u}

variable {𝕜 : Type} [RCLike 𝕜] {X : Type*} [TopologicalSpace X]

theorem stable_eq {a b : Pair 𝕜 X} (h : Stable a b) : mk a = mk b :=
  Quotient.sound (BundleKSpec.Rel.stable h)

theorem mk_eq_sub (E F : PlaneBundle 𝕜 X) : mk (E,F) = ofBundle E - ofBundle F := by
  rw [sub_eq_add_neg]
  exact Quotient.sound (BundleKSpec.Rel.diff E F)

theorem ofBundle_sum (E F : PlaneBundle 𝕜 X) :
    ofBundle (E.sum F) = ofBundle E + ofBundle F :=
  Quotient.sound (BundleKSpec.Rel.sum E F)

theorem ofBundle_iso {E F : PlaneBundle 𝕜 X} (e : E.Iso F) : ofBundle E = ofBundle F :=
  Quotient.sound (BundleKSpec.Rel.iso e)

theorem exists_difference (x : Group 𝕜 X) :
    ∃ E F : PlaneBundle 𝕜 X, x = ofBundle E - ofBundle F := by
  obtain ⟨⟨E,F⟩⟩ := x
  exact ⟨E,F,mk_eq_sub E F⟩

section Universal
variable {G : Type*} [AddCommGroup G] (f : PlaneBundle 𝕜 X → G)
    (hi : ∀ {E F}, PlaneBundle.Iso E F → f E = f F)
    (hs : ∀ E F, f (E.sum F) = f E + f F)

private def value (a : Pair 𝕜 X) := f a.1 - f a.2

include hs in
private theorem value_plus (a b : Pair 𝕜 X) :
    value f (plusPair a b) = value f a + value f b := by
  simp only [value, plusPair, BundleKSpec.plusPair, hs]
  abel

variable (hz : f (.trivial 𝕜 X 0) = 0)

include hi hs hz in
private theorem value_rel {a b : Pair 𝕜 X} (h : Rel a b) :
    value f a = value f b := by
  have vn (p : Pair 𝕜 X) : value f p.swap = -value f p := by simp [value]
  have vz : value f (emptyPair 𝕜 X) = 0 := sub_self _
  induction h with
  | stable h =>
    obtain ⟨D, ⟨e⟩⟩ := h
    have he := hi e
    simp only [hs, add_left_inj] at he
    unfold value
    rw [sub_eq_sub_iff_add_eq_add]
    exact he
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | add _ _ i j => rw [value_plus f hs, value_plus f hs, i, j]
  | neg _ i => rw [vn, vn, i]
  | assoc => simp only [value_plus f hs, add_assoc]
  | comm => simp only [value_plus f hs, add_comm]
  | unit => rw [value_plus f hs, vz, zero_add]
  | cancel => rw [value_plus f hs, vz, vn, neg_add_cancel]
  | diff | sum =>
    rw [value_plus f hs]
    simp [value, hs, hz, sub_eq_add_neg]
  | iso e => simp only [value, hi e]

/-- Extension of an additive invariant of isomorphism classes. -/
def lift : Group 𝕜 X →+ G where
  toFun := Quotient.lift (value f) (fun _ _ h => value_rel f hi hs hz h)
  map_zero' := sub_self _
  map_add' := by
    rintro ⟨a⟩ ⟨b⟩
    exact value_plus f hs a b

include hi hs hz in
theorem universal : ∃! g : Group 𝕜 X →+ G, ∀ E, g (ofBundle E) = f E := by
  have extn (E : PlaneBundle 𝕜 X) : lift f hi hs hz (ofBundle E) = f E := by
    change f E - f (.trivial 𝕜 X 0) = f E
    rw [hz, sub_zero]
  refine ⟨lift f hi hs hz, extn, ?_⟩
  intro g hg
  apply AddMonoidHom.ext
  intro x
  obtain ⟨E,F,rfl⟩ := exists_difference x
  rw [map_sub, map_sub, hg, hg, extn, extn]

end Universal

theorem evaluation_zero_iff (x : X) (a : Group 𝕜 X) :
    evaluation 𝕜 x a = 0 ↔ rankAt 𝕜 x a = 0 := by
  change rankAt 𝕜 x a • ofBundle (.trivial 𝕜 Unit 1) = 0 ↔ _
  constructor
  · intro h
    have e := congrArg (rankAt 𝕜 ()) h
    rw [map_zsmul, map_zero] at e
    have one : rankAt 𝕜 () (ofBundle (.trivial 𝕜 Unit 1)) = 1 := by
      change (1 : ℤ) - 0 = 1
      exact sub_zero _
    simpa [one] using e
  · intro h
    rw [h, zero_smul]

theorem pairSpace_empty (X : Type*) [TopologicalSpace X] :
    pairSpace (∅ : Set X) isClosed_empty = Spaces.plus (TopCat.of X) := by
  simp [pairSpace, BundleKSpec.pairSpace]

end IndexGeometry.TOP05.BundleK
