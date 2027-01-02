import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseRectangleMaps
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseRectangleRank

noncomputable section
namespace IndexGeometry.TOP08.CollapseCap.Coefficient.RectangleRank
open ThomFamily FibreEvaluationSpec SectionModel FibreStableCone SectionDegree
open JointGeometry.Spectra.Specs Representative
open FibreSectionModel.Layer (renameUp lift_succ preCls pre_comp)
open FilteredPairing.Transport (flatten)
universe u
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {A B C D E F : Sectioned pt.{u}} {f : Maps A B} {g : Maps C D} {t : Maps E F}

/-- Both endpoints may be regrouped, with no change of coordinates. -/
private def Same (f : Maps A B) (g : Maps C D) : Prop :=
  ∃ (a : A = C) (b : B = D), renameMap a b f = g

private lemma Same.trans (h : Same f g) (k : Same g t) : Same f t := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact k

private lemma Same.symm (h : Same f g) : Same g f := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨rfl,rfl,rfl⟩

private lemma undo (a : A = C) (b : B = D) (f : Maps A B) :
    Same (renameMap a b f) f := by
  subst C D
  exact ⟨rfl,rfl,rfl⟩

variable (O : Operations.{u})

private lemma Same.lift (h : Same f g) (n : ℕ) :
    Same (O.liftMap f n) (O.liftMap g n) := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨rfl,rfl,rfl⟩

lemma liftFlatten (f : Maps A B) (r n : ℕ) :
    renameMap (flatten A r n) (flatten B r n) (O.liftMap (O.liftMap f r) n) =
      O.liftMap f (r+n) := by
  induction n with
  | zero => rw [O.start]; rfl
  | succ n ih =>
    rw [lift_succ O (O.liftMap f r) n]
    refine Eq.trans ?_ (lift_succ O f (r+n)).symm
    exact (renameUp O (flatten A r n) (flatten B r n) _).trans
      (congrArg (FibreSectionModel.Layer.up O) ih)

private lemma flat (f : Maps A B) (r n : ℕ) :
    Same (O.liftMap (O.liftMap f r) n) (O.liftMap f (r+n)) :=
  ⟨_,_,liftFlatten O f r n⟩

private lemma regroup (f : Maps A B) (r s n h : ℕ) (e : r+s = n+h) :
    Same (O.liftMap (O.liftMap f r) s) (O.liftMap (O.liftMap f n) h) := by
  apply Same.trans (flat O f r s)
  rw [e]
  exact (flat O f n h).symm

private lemma applyMaps (P : Precomposition O) {U V W Z : Sectioned pt.{u}}
    (a : Maps U V) (c : Maps W Z) (w : Maps A B) (f : Maps B C) (y : Maps C D)
    (h : ℕ) (x : ab O V W) (hf : presents O f h x)
    (hw : Same w (O.liftMap a h)) (hy : Same y (O.liftMap c h)) :
    presents O (comp y (comp f w)) h (post O U c (P.pre W a x)) := by
  obtain ⟨p,q,rfl⟩ := hf
  obtain ⟨r,_,hw⟩ := hw
  obtain ⟨_,s,hy⟩ := hy
  refine ⟨r,s,?_⟩
  rw [show P.pre W a (cls (D := V) (E := W) h (renameMap p q f)) = _ from
    preCls O P W a h (renameMap p q f),post_cls,← hw,← hy]
  subst A B C D
  rfl

theorem naturality : naturalityType.{u} := by
  intro O P A B C D k l j m b i hi a c f x hf
  unfold entry
  refine applyMaps O P (O.liftMap a (l+b.toNat)) (O.liftMap c (k+(-b).toNat))
    _ f _ _ x hf ?_ ?_
  · unfold input
    refine Same.trans (Same.lift O (undo _ _ _) j) ?_
    refine Same.trans (Same.lift O (flat O a l ((-i).toNat+m)) j) ?_
    apply regroup
    omega
  · unfold output
    refine Same.trans (undo _ _ _) ?_
    refine Same.trans (Same.lift O (flat O c k i.toNat) m) ?_
    apply regroup
    omega

theorem reference : referenceType.{u} := by
  intro O P A B C D k l j m b i hi v a c f x hf
  have e := naturality O P k l j m b i hi (comp a v) c f x hf
  rw [FibreThomTower.lift_comp O a v] at e
  let V := O.liftMap v (l+b.toNat)
  let W := O.liftMap a (l+b.toNat)
  let Y := O.liftMap c (k+(-b).toNat)
  change presents O _ _ (post O _ Y (pull O P _ (FibreSectionModel.Layer.comp W V) x)) at e
  rw [pre_comp,← CellPages.SectionIncidence.Interval.FlatRow.post_pre O P] at e
  exact e

end IndexGeometry.TOP08.CollapseCap.Coefficient.RectangleRank
