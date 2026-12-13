import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiOrientationGerm
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiFundamental

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
open CategoryTheory AlgebraicGeometry Topology Set
open P202Specs P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open GeoVolumeTwo.Analytification
open scoped OnePoint

namespace GeoVolumeTwo.Betti.Fundamental
open Supports ComplexOrientation

variable {T : Type} [TopologicalSpace T] {P Q : Pair.{0}}

private lemma collapseOpen [T2Space P.space] {i : T → P.space}
    (hi : IsOpenEmbedding i) (ho : ∀ x, i x ∉ P.subspace) :
    ∃ q : P ⟶ based T, ∀ a : P.space, ∀ y : T, q.map a = OnePoint.some y ↔ a = i y := by
  classical
  let c : P.space → OnePoint T := fun a =>
    if h : a ∈ range i then OnePoint.some h.choose else ∞
  have hc (a : P.space) (y : T) : c a = OnePoint.some y ↔ a = i y := by
    unfold c
    split
    next h =>
      rw [OnePoint.some_eq_iff, ← hi.injective.eq_iff, h.choose_spec]
    next h =>
      exact iff_of_false (Ne.symm (OnePoint.coe_ne_infty y)) (fun e => h ⟨y,e.symm⟩)
  have aux (s : Set (OnePoint T)) (hs : ∞ ∉ s) :
      c ⁻¹' s = i '' (((↑) : T → OnePoint T) ⁻¹' s) := by
    ext a
    constructor
    · intro ha
      change c a ∈ s at ha
      by_cases h : a ∈ range i
      · exact ⟨h.choose,by rw [(hc a h.choose).mpr h.choose_spec.symm] at ha; exact ha,
          h.choose_spec⟩
      · rw [show c a = ∞ from dite_eq_right h] at ha
        exact (hs ha).elim
    · rintro ⟨y,hy,rfl⟩
      change c (i y) ∈ s
      rw [(hc _ _).mpr rfl]
      exact hy
  have cont : Continuous c := by
    apply continuous_def.mpr
    intro s hs
    by_cases h : ∞ ∈ s
    · rw [← isClosed_compl_iff, ← preimage_compl, aux _ (notMem_compl_iff.mpr h),
        preimage_compl]
      exact (((OnePoint.isOpen_iff_of_mem h).mp hs).2.image hi.continuous).isClosed
    · rw [aux s h]
      exact hi.isOpenMap _ ((OnePoint.isOpen_iff_of_notMem h).mp hs)
  refine ⟨⟨TopCat.ofHom ⟨c,cont⟩,?_⟩,hc⟩
  intro a ha
  change c a = ∞
  have hn : a ∉ range i := by rintro ⟨y,rfl⟩; exact ho y ha
  exact dite_eq_right hn

private lemma localComparison {i : T → P.space} (hi : IsOpenEmbedding i)
    (ho : ∀ x, i x ∉ P.subspace) (q : P ⟶ based T)
    (hq : ∀ a : P.space, ∀ y : T, q.map a = OnePoint.some y ↔ a = i y)
    (n : ℕ) (z : H P n) (y : T) (v : H (localPair T y) n)
    (hv : Betti.push (localMap _ hi y) n v = Betti.push (point P _ (ho y)) n z) :
    Betti.push (localMap _ OnePoint.isOpenEmbedding_coe y) n v =
      Betti.push (point (based T) (OnePoint.some y) (OnePoint.coe_ne_infty y)) n
        (Betti.push q n z) := by
  let r : localPair P.space (i y) ⟶ localPair (OnePoint T) (OnePoint.some y) :=
    ⟨q.map,fun a ha e => ha ((hq a y).mp e)⟩
  have he : localMap _ hi y ≫ r = localMap _ OnePoint.isOpenEmbedding_coe y := by
    apply PairMap.ext
    ext a : 1
    exact (hq (i a) a).mpr rfl
  rw [← he,← push_comp_apply,hv,push_comp_apply,push_comp_apply]
  rfl

variable {X U : Variety}

private lemma transfer (N : Model U Q) [T2Space P.space]
    {i : Points U → P.space} (hi : IsOpenEmbedding i) (ho : ∀ x, i x ∉ P.subspace)
    (n : ℕ) (z : H P n) :
    ∃ w : H Q n, ∀ y : Points U, ∃ v : H (localPair (Points U) y) n,
      Betti.push (localMap _ hi y) n v = Betti.push (point P _ (ho y)) n z ∧
      Betti.push (localMap _ N.embedding y) n v =
        Betti.push (point Q _ (outside N y)) n w := by
  have : T2Space Q.space := N.separated
  have : CompactSpace Q.space := N.compact
  have : T2Space (Points U) := N.embedding.toIsEmbedding.t2Space
  have : LocallyCompactSpace (Points U) := N.embedding.locallyCompactSpace
  obtain ⟨p,hp⟩ := collapseOpen hi ho
  obtain ⟨q,hq,iso⟩ := comparisonThm Q N.finite (Points U) (interiorEquiv N).symm
  have eq (x : Points U) : q.map (N.incl x) = OnePoint.some x := by
    exact (hq (interiorEquiv N x)).trans (congrArg OnePoint.some
      ((interiorEquiv N).symm_apply_apply x))
  have hq' (a : Q.space) (y : Points U) : q.map a = OnePoint.some y ↔ a = N.incl y := by
    by_cases ha : a ∈ Q.subspace
    · have e : q.map a = ∞ := q.mapsTo ha
      rw [e]
      exact iff_of_false (Ne.symm (OnePoint.coe_ne_infty y))
        (fun h => outside N y (h ▸ ha))
    · obtain ⟨x,rfl⟩ := (show a ∈ range N.incl by rw [N.image]; exact ha)
      rw [eq,OnePoint.some_eq_iff,N.embedding.injective.eq_iff]
  have : IsIso ((relativeHomologyFunctor ℚ ℚ n).map q) := iso n
  have surj : Function.Surjective (Betti.push q n) :=
    (asIso ((relativeHomologyFunctor ℚ ℚ n).map q)).toLinearEquiv.surjective
  obtain ⟨w,hw⟩ := surj (Betti.push p n z)
  refine ⟨w,fun y => ?_⟩
  obtain ⟨v,hv⟩ := (at_bijective hi y _ rfl n).surjective
    (Betti.push (point P _ (ho y)) n z)
  obtain ⟨u,hu⟩ := (at_bijective N.embedding y _ rfl n).surjective
    (Betti.push (point Q _ (outside N y)) n w)
  have a := localComparison hi ho p hp n z y v hv
  have b := localComparison N.embedding (outside N) q hq' n w y u hu
  rw [hw] at b
  have e : v = u := (at_bijective OnePoint.isOpenEmbedding_coe y _ rfl n).injective
    (a.trans b.symm)
  exact ⟨v,hv,e.symm ▸ hu⟩

private lemma chartValue {S : Type} [TopologicalSpace S]
    (M : Model X P) (d : ℕ) (z : H P (2*d : ℕ)) {a b : S → Points X}
    (ha : IsOpenEmbedding (M.incl ∘ a)) (hb : IsOpenEmbedding (M.incl ∘ b))
    (e : a = b) (x : S) (v : H (localPair S x) (2*d : ℕ))
    (h : Betti.push (localMap _ ha x) (2*d : ℕ) v = valueAt M d z (a x)) :
    Betti.push (localMap _ hb x) (2*d : ℕ) v = valueAt M d z (b x) := by
  subst b
  exact h

theorem orientationGermThm : orientationGerm := by
  intro X U j P Q M N d _ hu hj z w hz hw
  have : T2Space P.space := M.separated
  have hi := M.embedding.comp (ComplexPoints.openMaps j hj)
  obtain ⟨u,h⟩ := transfer N hi (fun x => outside M (Analytification.push j x)) (2*d) z
  suffices pos : Positive N d u by
    have e := (integralThm U Q N d hu).unique pos hw
    subst w
    exact ⟨hi,h⟩
  intro Y k p hk hp W x f g hf hg
  let s : W → Points U := fun y => Analytification.push k y.val
  have hs : IsOpenEmbedding s := N.embedding.of_comp _ hf
  have hkj : IsOpenImmersion (k ≫ j).left :=
    inferInstanceAs (IsOpenImmersion (k.left ≫ j.left))
  let a : W → Points X := fun y => Analytification.push (k ≫ j) y.val
  have e : a = Analytification.push j ∘ s := funext fun y => ComplexPoints.push_comp k j y.val
  have ha : IsOpenEmbedding (M.incl ∘ a) := by rw [e]; exact hi.comp hs
  obtain ⟨v,hv,hr⟩ := hz Y (k ≫ j) p hkj hp W x ha hg
  refine ⟨v,?_,hr⟩
  obtain ⟨b,hb,hb'⟩ := h (s x)
  have hv' := chartValue M d z ha (hi.comp hs) e x v hv
  have eq : Betti.push (localMap _ hs x) (2*d : ℕ) v = b := by
    apply (at_bijective hi (s x) _ rfl (2*d)).injective
    rw [push_comp_apply]
    exact hv'.trans hb.symm
  rw [← eq,push_comp_apply] at hb'
  exact hb'

end GeoVolumeTwo.Betti.Fundamental
