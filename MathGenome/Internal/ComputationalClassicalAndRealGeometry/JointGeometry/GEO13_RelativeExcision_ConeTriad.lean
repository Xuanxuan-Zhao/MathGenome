import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeExcision_ConeTriad
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section

open scoped unitInterval
open Set Topology CategoryTheory
open JointGeometry.Spectra.Specs
open JointGeometry.SpaceCofibers.Specs
open JointGeometry.SpaceCofibers.Specs.ConeGeometry
open P202Specs.GoodPairQuotient

universe u

namespace JointGeometry.RelativeExcision.ConeTriad

open JointGeometry.RelativeExcision.ConeTriad.Specs

/-- The terminal map of a strong deformation supplies a based homotopy inverse
to the actual inclusion into the enlarged subspace. -/
theorem subsetMap_hasBasedInverse {T : BasedSpace.{u}} {V S : Set T}
    (d : Deformation V S) (hp : T.point ∈ S) :
    HasBasedInverse (subsetMap (hS := hp) (hV := d.subset hp) d.subset) := by
  let X := subBased T S hp
  let Y := subBased T V (d.subset hp)
  let i : BasedMap X Y := subsetMap d.subset
  let r : BasedMap Y X :=
    ⟨⟨fun x => ⟨(d.homotopy (1, x)).val, d.terminal x⟩,
      (continuous_subtype_val.comp (d.homotopy.continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _⟩,
      by
        apply Subtype.ext
        change (d.homotopy (1, Y.point)).val = T.point
        exact congrArg (fun y : V => y.val) (d.fixed 1 Y.point hp)⟩
  have hri : r.comp i = BasedMap.id X := by
    apply BasedMap.ext
    intro x
    apply Subtype.ext
    change (d.homotopy (1, i x)).val = x.val
    exact congrArg (fun y : V => y.val) (d.fixed 1 (i x) x.property)
  refine ⟨r, ?_, ContinuousMap.HomotopicRel.symm ?_⟩
  · rw [hri]
    exact ContinuousMap.HomotopicRel.refl _
  · refine ⟨⟨⟨d.homotopy, d.zero, fun _ => rfl⟩, ?_⟩⟩
    intro t x hx
    have he : x = Y.point := mem_singleton_iff.mp hx
    subst x
    exact d.fixed t Y.point hp

private def identityDeformation {T : BasedSpace.{u}} (S : Set T) : Deformation S S :=
  ⟨Subset.rfl, ContinuousMap.snd, fun _ => rfl, fun x => x.property, fun _ _ _ => rfl⟩

private def glueDeformations {T : BasedSpace.{u}} {S W B D : Set T}
    (dS : Deformation S B) (dW : Deformation W D)
    (hS : IsClosed ((Subtype.val : (S ∪ W : Set T) → T) ⁻¹' S))
    (hW : IsClosed ((Subtype.val : (S ∪ W : Set T) → T) ⁻¹' W))
    (agree : S ∩ W ⊆ B ∩ D) :
    Deformation (S ∪ W) (B ∪ D) := by
  classical
  let P : Set (I × (S ∪ W : Set T)) := {p | p.2.val ∈ S}
  let Q : Set (I × (S ∪ W : Set T)) := {p | p.2.val ∈ W}
  let H : I × (S ∪ W : Set T) → T := fun p =>
    if h : p.2.val ∈ S then (dS.homotopy (p.1, ⟨p.2.val, h⟩)).val
    else (dW.homotopy (p.1, ⟨p.2.val, p.2.property.resolve_left h⟩)).val
  have onS (p : I × (S ∪ W : Set T)) (h : p.2.val ∈ S) :
      H p = (dS.homotopy (p.1, ⟨p.2.val, h⟩)).val := dite_eq_left h
  have onW (p : I × (S ∪ W : Set T)) (h : p.2.val ∈ W) :
      H p = (dW.homotopy (p.1, ⟨p.2.val, h⟩)).val := by
    by_cases hs : p.2.val ∈ S
    · rw [onS p hs, dS.fixed _ _ (agree ⟨hs, h⟩).1, dW.fixed _ _ (agree ⟨hs, h⟩).2]
    · exact dite_eq_right hs
  have continuousS : ContinuousOn H P := by
    rw [continuousOn_iff_continuous_domRestrict]
    let e : P → I × S := fun p => (p.val.1, ⟨p.val.2.val, p.property⟩)
    have he : Continuous e :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    exact (continuous_subtype_val.comp (dS.homotopy.continuous.comp he)).congr
      fun p => (onS p.val p.property).symm
  have continuousW : ContinuousOn H Q := by
    rw [continuousOn_iff_continuous_domRestrict]
    let e : Q → I × W := fun p => (p.val.1, ⟨p.val.2.val, p.property⟩)
    have he : Continuous e :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    exact (continuous_subtype_val.comp (dW.homotopy.continuous.comp he)).congr
      fun p => (onW p.val p.property).symm
  have hPQ : P ∪ Q = univ := eq_univ_of_forall fun p => p.2.property
  have hc : Continuous H := by
    rw [← continuousOn_univ, ← hPQ]
    exact continuousS.union_of_isClosed continuousW
      (hS.preimage continuous_snd) (hW.preimage continuous_snd)
  have hmem (p : I × (S ∪ W : Set T)) : H p ∈ S ∪ W := by
    rcases p.2.property with h | h
    · rw [onS p h]
      exact Or.inl (Subtype.property _)
    · rw [onW p h]
      exact Or.inr (Subtype.property _)
  refine ⟨union_subset_union dS.subset dW.subset, ⟨fun p => ⟨H p, hmem p⟩, hc.subtype_mk _⟩,
    ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    change H (0, x) = x.val
    rcases x.property with h | h
    · rw [onS (0, x) h, dS.zero]
    · rw [onW (0, x) h, dW.zero]
  · intro x
    change H (1, x) ∈ B ∪ D
    rcases x.property with h | h
    · rw [onS (1, x) h]
      exact Or.inl (dS.terminal _)
    · rw [onW (1, x) h]
      exact Or.inr (dW.terminal _)
  · intro t x h
    apply Subtype.ext
    change H (t, x) = x.val
    rcases h with h | h
    · rw [onS (t, x) (dS.subset h), dS.fixed _ _ h]
    · rw [onW (t, x) (dW.subset h), dW.fixed _ _ h]

private theorem open_enlarged_arm {T : BasedSpace.{u}} {L R M : Set T}
    (hR : IsClosed R) (cover : L ∪ R = univ) (hM : OpenIn R M)
    (hbase : L ∩ R ⊆ M) : IsOpen (L ∪ M) := by
  have eq : (L ∪ M)ᶜ = (Subtype.val : R → T) '' ((Subtype.val : R → T) ⁻¹' M)ᶜ := by
    ext x
    constructor
    · intro hx
      have h : x ∉ L ∧ x ∉ M := not_or.mp hx
      have hr : x ∈ R := (show x ∈ L ∪ R from cover.symm ▸ mem_univ x).resolve_left h.1
      exact ⟨⟨x, hr⟩, h.2, rfl⟩
    · rintro ⟨⟨x, hr⟩, hn, rfl⟩
      exact not_or.mpr ⟨fun hl => hn (hbase ⟨hl, hr⟩), hn⟩
  rw [← isClosed_compl_iff, eq]
  exact hR.isClosedMap_subtype_val _ hM.2.isClosed_compl

theorem openComparison : Specs.openComparison.{u} := by
  intro T L R N M hp hL hR cover hN hM dN dM
  have hm : (L ∪ M) ∩ R = M := by
    ext x
    exact ⟨fun ⟨h, hr⟩ => h.elim (fun hl => dM.subset ⟨hl, hr⟩) id,
      fun h => ⟨Or.inr h, hM.1 h⟩⟩
  have hn : (R ∪ N) ∩ L = N := by
    ext x
    exact ⟨fun ⟨h, hl⟩ => h.elim (fun hr => dN.subset ⟨hl, hr⟩) id,
      fun h => ⟨Or.inr h, hN.1 h⟩⟩
  have eq : (L ∪ M) ∩ (R ∪ N) = N ∪ M := by
    ext x
    constructor
    · rintro ⟨hl | hm, hr | hn⟩
      · exact Or.inl (dN.subset ⟨hl, hr⟩)
      · exact Or.inl hn
      · exact Or.inr hm
      · exact Or.inr hm
    · rintro (hn | hm)
      · exact ⟨Or.inl (hN.1 hn), Or.inr hn⟩
      · exact ⟨Or.inr hm, Or.inl (hM.1 hm)⟩
  have closedL : IsClosed ((Subtype.val : (L ∪ M : Set T) → T) ⁻¹' L) :=
    hL.preimage continuous_subtype_val
  have closedR : IsClosed ((Subtype.val : (R ∪ N : Set T) → T) ⁻¹' R) :=
    hR.preimage continuous_subtype_val
  have closedM : IsClosed ((Subtype.val : (L ∪ M : Set T) → T) ⁻¹' M) := by
    have e : (Subtype.val : (L ∪ M : Set T) → T) ⁻¹' M = Subtype.val ⁻¹' R := by
      ext x
      refine ⟨fun h => hM.1 h, fun h => ?_⟩
      have hx : x.val ∈ (L ∪ M) ∩ R := ⟨x.property, h⟩
      rwa [hm] at hx
    rw [e]
    exact hR.preimage continuous_subtype_val
  have closedN : IsClosed ((Subtype.val : (R ∪ N : Set T) → T) ⁻¹' N) := by
    have e : (Subtype.val : (R ∪ N : Set T) → T) ⁻¹' N = Subtype.val ⁻¹' L := by
      ext x
      refine ⟨fun h => hN.1 h, fun h => ?_⟩
      have hx : x.val ∈ (R ∪ N) ∩ L := ⟨x.property, h⟩
      rwa [hn] at hx
    rw [e]
    exact hL.preimage continuous_subtype_val
  have closedN' : IsClosed ((Subtype.val : (N ∪ M : Set T) → T) ⁻¹' N) := by
    have e : (Subtype.val : (N ∪ M : Set T) → T) ⁻¹' N = Subtype.val ⁻¹' L := by
      ext x
      change x.val ∈ N ↔ x.val ∈ L
      exact ⟨fun h => hN.1 h, fun hl => x.property.elim id (fun hm => dN.subset ⟨hl, hM.1 hm⟩)⟩
    rw [e]
    exact hL.preimage continuous_subtype_val
  have closedM' : IsClosed ((Subtype.val : (N ∪ M : Set T) → T) ⁻¹' M) := by
    have e : (Subtype.val : (N ∪ M : Set T) → T) ⁻¹' M = Subtype.val ⁻¹' R := by
      ext x
      change x.val ∈ M ↔ x.val ∈ R
      exact ⟨fun h => hM.1 h, fun hr => x.property.elim (fun hn => dM.subset ⟨hN.1 hn, hr⟩) id⟩
    rw [e]
    exact hR.preimage continuous_subtype_val
  have left := glueDeformations (identityDeformation L) dM closedL closedM
    (fun _ hx => ⟨hx.1, hx.1, hM.1 hx.2⟩)
  have right := glueDeformations (identityDeformation R) dN closedR closedN
    (fun _ hx => ⟨hx.1, hN.1 hx.2, hx.1⟩)
  have middle := glueDeformations dN dM closedN' closedM'
    (fun _ hx => ⟨⟨hN.1 hx.1, hM.1 hx.2⟩, ⟨hN.1 hx.1, hM.1 hx.2⟩⟩)
  refine ⟨open_enlarged_arm hR cover hM dM.subset,
    open_enlarged_arm hL ((union_comm R L).trans cover) hN
      (fun _ hx => dN.subset ⟨hx.2, hx.1⟩),
    eq_univ_of_forall (fun x => (show x ∈ L ∪ R from cover.symm ▸ mem_univ x).imp Or.inl Or.inl),
    ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, rfl, rfl⟩
  · simpa only [union_eq_left.mpr (inter_subset_left : L ∩ R ⊆ L)] using left
  · simpa only [union_eq_left.mpr (inter_subset_right : L ∩ R ⊆ R)] using right
  · rw [eq]
    simpa only [union_self] using middle

private def coneTargetRetraction {A X : BasedSpace.{u}} (f : BasedMap A X) : mappingCone f → X :=
  Quot.lift (Sum.elim id (fun p => if p.1 = 0 then f p.2 else X.point)) (by
    intro x y h
    cases h with
    | bottom => simp
    | top => simp [one_ne_zero]
    | base => simp)

private def coneComesFromTarget {A X : BasedSpace.{u}} (f : BasedMap A X) :
    mappingCone f → Prop :=
  Quot.lift (Sum.elim (fun _ => True) (fun p => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = A.point)) (by
    intro x y h
    cases h <;> simp)

theorem coneInclusion_closedEmbedding {A X : BasedSpace.{u}} [T1Space A] (f : BasedMap A X) :
    Topology.IsClosedEmbedding (coneInclusion f) := by
  have hi : Function.Injective (coneInclusion f) := fun _ _ h =>
    congrArg (coneTargetRetraction f) h
  apply Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (coneInclusion f).hom.continuous hi
  intro S hS
  apply (isQuotientMap_quot_mk (r := coneRel f)).isCoinducing.isClosed_preimage.mp
  apply isClosed_sum_iff.mpr
  constructor
  · change IsClosed ((coneInclusion f) ⁻¹' (coneInclusion f '' S))
    rw [preimage_image_eq _ hi]
    exact hS
  · change IsClosed ((coneCylinder f) ⁻¹' (coneInclusion f '' S))
    have heq : (coneCylinder f) ⁻¹' (coneInclusion f '' S) =
        ({0} ×ˢ (f ⁻¹' S)) ∪
        (({p | p.1 = 1} ∪ {p | p.2 = A.point}) ∩ {p | X.point ∈ S}) := by
      ext ⟨t, a⟩
      change (∃ x ∈ S, coneInclusion f x = coneCylinder f (t, a)) ↔
        (t = 0 ∧ f a ∈ S) ∨ ((t = 1 ∨ a = A.point) ∧ X.point ∈ S)
      constructor
      · rintro ⟨x, hx, e⟩
        have ht : t = 0 ∨ t = 1 ∨ a = A.point := by
          change coneComesFromTarget f (coneCylinder f (t, a))
          rw [← e]
          trivial
        rcases ht with rfl | rfl | rfl
        · rw [coneCylinder_zero] at e
          exact Or.inl ⟨rfl, hi e ▸ hx⟩
        · rw [coneCylinder_one] at e
          exact Or.inr ⟨Or.inl rfl, hi (show coneInclusion f x = coneInclusion f X.point from e) ▸ hx⟩
        · rw [coneCylinder_point] at e
          exact Or.inr ⟨Or.inr rfl, hi (show coneInclusion f x = coneInclusion f X.point from e) ▸ hx⟩
      · rintro (⟨rfl, hx⟩ | ⟨ht | ha, hx⟩)
        · exact ⟨f a, hx, (coneCylinder_zero f a).symm⟩
        · exact ⟨X.point, hx, by rw [ht, coneCylinder_one]; rfl⟩
        · exact ⟨X.point, hx, by rw [ha, coneCylinder_point]; rfl⟩
    rw [heq]
    exact (isClosed_singleton.prod (hS.preimage f.hom.continuous)).union
      (((isClosed_singleton.preimage continuous_fst).union
      (isClosed_singleton.preimage continuous_snd)).inter isClosed_const)

theorem includeAttachedCone_base {A X : BasedSpace.{u}} (j : BasedMap A X) (a : A) :
    coneInclusion (j) (j a) =
      includeAttachedCone j (coneBase A a) := by
  change _ = coneCylinder j (unitInterval.symm 1, a)
  rw [unitInterval.symm_one, coneCylinder_zero]

theorem mappingCone_cover {A X : BasedSpace.{u}} (j : BasedMap A X) :
    range (coneInclusion j) ∪ range (includeAttachedCone j) = univ := by
  apply eq_univ_of_forall
  intro z
  refine Quot.inductionOn z ?_
  rintro (x | ⟨t, a⟩)
  · exact Or.inl ⟨x, rfl⟩
  · refine Or.inr ⟨coneMk A (unitInterval.symm t, a), ?_⟩
    change coneCylinder j (unitInterval.symm (unitInterval.symm t), a) =
      coneCylinder j (t, a)
    rw [unitInterval.symm_symm]

/-- Glue maps on the two arms of the mapping-cone triad. -/
def attachedConeDesc {A X : BasedSpace.{u}} (j : BasedMap A X) {Y : BasedSpace.{u}}
    (f : BasedMap X Y) (g : BasedMap (reducedCone A) Y)
    (h : ∀ a, f (j a) = g (coneBase A a)) :
    BasedMap (mappingCone j) Y where
  hom := ⟨Quot.lift (Sum.elim f (fun p => g (coneMk A (unitInterval.symm p.1, p.2)))) (by
    intro x y hxy
    cases hxy with
    | bottom a =>
      change g (coneMk A (unitInterval.symm 0, a)) = f (j a)
      rw [unitInterval.symm_zero]
      exact (h a).symm
    | top a =>
      change g (coneMk A (unitInterval.symm 1, a)) = f X.point
      rw [unitInterval.symm_one, coneMk_eq_point (Or.inl rfl), g.point_eq, f.point_eq]
    | base t =>
      change g (coneMk A (unitInterval.symm t, A.point)) = f X.point
      rw [coneMk_eq_point (Or.inr rfl), g.point_eq, f.point_eq]),
    continuous_quot_lift _ (continuous_sum_dom.mpr ⟨f.hom.continuous, g.hom.continuous.comp
      ((coneMk A).continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))⟩)⟩
  point_eq := f.point_eq

theorem attachedConeDesc_comp_target {A X : BasedSpace.{u}} (j : BasedMap A X) {Y : BasedSpace.{u}}
    (f : BasedMap X Y) (g : BasedMap (reducedCone A) Y) (h) :
    (attachedConeDesc j f g h).comp (coneInclusion j) = f := by
  ext x
  rfl

theorem attachedConeDesc_comp_cone {A X : BasedSpace.{u}} (j : BasedMap A X) {Y : BasedSpace.{u}}
    (f : BasedMap X Y) (g : BasedMap (reducedCone A) Y) (h) :
    (attachedConeDesc j f g h).comp (includeAttachedCone j) = g := by
  ext x
  refine Quotient.inductionOn x ?_
  rintro ⟨t, a⟩
  change g (coneMk A (unitInterval.symm (unitInterval.symm t), a)) =
    g (coneMk A (t, a))
  rw [unitInterval.symm_symm]

/-- Maps out of the attached cone are uniquely determined by their two restrictions. -/
theorem attachedConeDesc_unique {A X : BasedSpace.{u}} (j : BasedMap A X) {Y : BasedSpace.{u}}
    (f : BasedMap X Y) (g : BasedMap (reducedCone A) Y) (h)
    (F : BasedMap (mappingCone j) Y)
    (hX : F.comp (coneInclusion j) = f) (hC : F.comp (includeAttachedCone j) = g) :
    F = attachedConeDesc j f g h := by
  apply BasedMap.ext
  intro z
  have hz : z ∈ range (coneInclusion j) ∪ range (includeAttachedCone j) := by
    rw [mappingCone_cover]
    exact mem_univ z
  rcases hz with ⟨x, rfl⟩ | ⟨a, rfl⟩
  · exact congrArg (fun k : BasedMap X Y => k x)
      (hX.trans (attachedConeDesc_comp_target j f g h).symm)
  · exact congrArg (fun k : BasedMap (reducedCone A) Y => k a)
      (hC.trans (attachedConeDesc_comp_cone j f g h).symm)


theorem attachedConePushout : Specs.attachedConePushout.{u} := by
  intro A X Y j f g h
  have agree (a : A) : f (j a) = g (coneBase A a) :=
    congrArg (fun k : BasedMap A Y => k a) h
  refine ⟨attachedConeDesc j f g agree,
    ⟨attachedConeDesc_comp_target j f g agree, attachedConeDesc_comp_cone j f g agree⟩, ?_⟩
  intro F hF
  exact attachedConeDesc_unique j f g agree F hF.1 hF.2

theorem mappingCone_intersection {A X : BasedSpace.{u}} (j : BasedMap A X) :
    range (coneInclusion j) ∩ range (includeAttachedCone j) =
      range ((coneInclusion j).comp j) := by
  ext z
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨a, ha⟩⟩
    revert ha
    refine Quotient.inductionOn a ?_
    rintro ⟨t, a⟩ e
    change coneCylinder j (unitInterval.symm t, a) = coneInclusion j x at e
    have ht : unitInterval.symm t = 0 ∨ unitInterval.symm t = 1 ∨ a = A.point := by
      change coneComesFromTarget j (coneCylinder j (unitInterval.symm t, a))
      rw [e]
      trivial
    rcases ht with ht | ht | rfl
    · rw [ht, coneCylinder_zero] at e
      exact ⟨a, e⟩
    · rw [ht, coneCylinder_one] at e
      exact ⟨A.point, ((congrArg (coneInclusion j) j.point_eq).trans
        (coneInclusion j).point_eq).trans e⟩
    · rw [coneCylinder_point] at e
      exact ⟨A.point, ((congrArg (coneInclusion j) j.point_eq).trans
        (coneInclusion j).point_eq).trans e⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨j a, rfl⟩, ⟨coneBase A a, (includeAttachedCone_base j a).symm⟩⟩

private def attachedConeRetraction {A X : BasedSpace.{u}} (j : BasedMap A X)
    (hj : Function.Injective j) : mappingCone j → reducedCone A := by
  letI : Nonempty A := ⟨A.point⟩
  let g : X → reducedCone A := coneBase A ∘ Function.invFun j
  have hg (a : A) : g (j a) = coneBase A a :=
    congrArg (coneBase A) (Function.leftInverse_invFun hj a)
  have hpt : g X.point = (reducedCone A).point :=
    (congrArg g j.point_eq.symm).trans ((hg A.point).trans (coneBase A).point_eq)
  exact Quot.lift (Sum.elim g (fun p => coneMk A (unitInterval.symm p.1, p.2))) (by
    intro x y h
    cases h with
    | bottom a =>
      change coneMk A (unitInterval.symm 0, a) = g (j a)
      rw [unitInterval.symm_zero, hg]
      rfl
    | top a =>
      change coneMk A (unitInterval.symm 1, a) = g X.point
      rw [unitInterval.symm_one, hpt]
      exact coneMk_eq_point (Or.inl rfl)
    | base t =>
      change coneMk A (unitInterval.symm t, A.point) = g X.point
      rw [hpt]
      exact coneMk_eq_point (Or.inr rfl))

theorem includeAttachedCone_closedEmbedding {A X : BasedSpace.{u}} [T1Space A]
    (j : BasedMap A X) (hj : IsClosedEmbedding j) :
    IsClosedEmbedding (includeAttachedCone j) := by
  have hleft : Function.LeftInverse (attachedConeRetraction j hj.injective)
      (includeAttachedCone j) := by
    intro z
    induction z using Quotient.inductionOn with
    | _ p =>
      change coneMk A (unitInterval.symm (unitInterval.symm p.1), p.2) = coneMk A p
      rw [unitInterval.symm_symm]
      rfl
  have hi := hleft.injective
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    (includeAttachedCone j).hom.continuous hi
  intro S hS
  apply (isQuotientMap_quot_mk (r := coneRel j)).isCoinducing.isClosed_preimage.mp
  apply isClosed_sum_iff.mpr
  constructor
  · change IsClosed (coneInclusion j ⁻¹' (includeAttachedCone j '' S))
    have eq : coneInclusion j ⁻¹' (includeAttachedCone j '' S) = j '' (coneBase A ⁻¹' S) := by
      ext x
      constructor
      · rintro ⟨z, hz, he⟩
        have hm : coneInclusion j x ∈ range (coneInclusion j) ∩ range (includeAttachedCone j) :=
          ⟨⟨x, rfl⟩, ⟨z, he⟩⟩
        rw [mappingCone_intersection] at hm
        obtain ⟨a, ha⟩ := hm
        have hx : j a = x := (coneInclusion_closedEmbedding j).injective ha
        have hz' : coneBase A a = z :=
          hi ((includeAttachedCone_base j a).symm.trans (ha.trans he.symm))
        refine ⟨a, ?_, hx⟩
        change coneBase A a ∈ S
        rwa [hz']
      · rintro ⟨a, ha, rfl⟩
        exact ⟨coneBase A a, ha, (includeAttachedCone_base j a).symm⟩
    rw [eq]
    exact hj.isClosedMap _ (hS.preimage (coneBase A).hom.continuous)
  · let k : C(I × A, reducedCone A) :=
      (coneMk A).comp ⟨fun p => (unitInterval.symm p.1, p.2),
        (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩
    change IsClosed (coneCylinder j ⁻¹' (includeAttachedCone j '' S))
    have eq : coneCylinder j ⁻¹' (includeAttachedCone j '' S) = k ⁻¹' S := by
      ext p
      have he : includeAttachedCone j (k p) = coneCylinder j p := by
        change coneCylinder j (unitInterval.symm (unitInterval.symm p.1), p.2) = _
        rw [unitInterval.symm_symm]
      change (∃ z ∈ S, includeAttachedCone j z = coneCylinder j p) ↔ k p ∈ S
      rw [← he]
      exact ⟨by rintro ⟨z, hz, eq⟩; exact hi eq ▸ hz, fun hz => ⟨_, hz, rfl⟩⟩
    rw [eq]
    exact hS.preimage k.continuous

theorem attachedConeGeometry : Specs.attachedConeGeometry.{u} := by
  intro A X _ j hj
  exact ⟨coneInclusion_closedEmbedding j, includeAttachedCone_closedEmbedding j hj,
    BasedMap.ext (includeAttachedCone_base j), mappingCone_cover j,
    mappingCone_intersection j⟩


private def neighborhoodHomeomorph {X T : BasedSpace.{u}} {f : BasedMap X T}
    (hf : IsEmbedding f) (N : Set X) : N ≃ₜ (f '' N : Set T) :=
  hf.homeomorphImage N

private theorem openIn_image {X T : BasedSpace.{u}} {f : BasedMap X T}
    (hf : IsEmbedding f) {N : Set X} (hN : IsOpen N) :
    OpenIn (range f) (f '' N) := by
  refine ⟨image_subset_range _ _, ?_⟩
  have eq : (Subtype.val : range f → T) ⁻¹' (f '' N) = hf.toHomeomorph '' N := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      exact ⟨y, hy, Subtype.ext he⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
  rw [eq]
  exact hf.toHomeomorph.isOpenMap _ hN

private def imageDeformation {X T : BasedSpace.{u}} {f : BasedMap X T}
    (hf : IsEmbedding f) {N B : Set X} (d : Deformation N B) :
    Deformation (f '' N) (f '' B) := by
  let e := neighborhoodHomeomorph hf N
  have he (x : N) : (e x).val = f x.val := rfl
  let H : C(I × (f '' N : Set T), f '' N) :=
    (⟨e, e.continuous⟩ : C(_, _)).comp (d.homotopy.comp
      ⟨fun p => (p.1, e.symm p.2), continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)⟩)
  refine ⟨image_mono d.subset, H, ?_, ?_, ?_⟩
  · intro x
    change e (d.homotopy (0, e.symm x)) = x
    rw [d.zero, e.apply_symm_apply]
  · intro x
    change (e (d.homotopy (1, e.symm x))).val ∈ f '' B
    rw [he]
    exact mem_image_of_mem f (d.terminal _)
  · intro t x hx
    have h : (e.symm x).val ∈ B := by
      obtain ⟨y, hy, hyx⟩ := hx
      have eq : f (e.symm x).val = f y := by rw [← he, e.apply_symm_apply, hyx]
      exact (hf.injective eq).symm ▸ hy
    change e (d.homotopy (t, e.symm x)) = x
    rw [d.fixed _ _ h, e.apply_symm_apply]

private def dataDeformation {X : BasedSpace.{u}} (D : Data.{u}) (h : D.pair.space = X.space) :
    Deformation (h ▸ D.neighborhood : Set X) (h ▸ D.pair.subspace : Set X) := by
  cases X with
  | mk space point =>
    cases h
    exact ⟨D.subset_neighborhood, D.deformation, D.at_zero, D.at_one, D.fixes⟩

private theorem transport_open {X : BasedSpace.{u}} (D : Data.{u})
    (h : D.pair.space = X.space) : IsOpen (h ▸ D.neighborhood : Set X) := by
  cases X with
  | mk space point =>
    cases h
    exact D.open_neighborhood

theorem attachedOpenComparison {A X : BasedSpace.{u}} [T1Space A]
    (j : BasedMap A X) (hj : IsClosedEmbedding j) (D E : Data.{u})
    (hD : D.pair.space = X.space) (hE : E.pair.space = (reducedCone A).space)
    (hDb : (hD ▸ D.pair.subspace : Set X) = range j)
    (hEb : (hE ▸ E.pair.subspace : Set (reducedCone A)) = range (coneBase A)) :
    AttachedOpenComparison j D E hD hE := by
  let i := coneInclusion j
  let k := includeAttachedCone j
  have hi := coneInclusion_closedEmbedding j
  have hk := includeAttachedCone_closedEmbedding j hj
  have eqL : i '' (hD ▸ D.pair.subspace : Set X) = range i ∩ range k := by
    rw [hDb, ← range_comp, mappingCone_intersection]
    rfl
  have eqR : k '' (hE ▸ E.pair.subspace : Set (reducedCone A)) = range i ∩ range k := by
    rw [hEb, ← range_comp, mappingCone_intersection]
    exact congrArg range (funext fun a => (includeAttachedCone_base j a).symm)
  have dN := imageDeformation hi.isEmbedding (dataDeformation D hD)
  have dM := imageDeformation hk.isEmbedding (dataDeformation E hE)
  rw [eqL] at dN
  rw [eqR] at dM
  have hp : (mappingCone j).point ∈ range i ∩ range k :=
    ⟨⟨X.point, i.point_eq⟩, ⟨(reducedCone A).point, k.point_eq⟩⟩
  exact ⟨hp, dN.subset, dM.subset, openComparison hp hi.isClosed_range hk.isClosed_range
    (mappingCone_cover j) (openIn_image hi.isEmbedding (transport_open D hD))
    (openIn_image hk.isEmbedding (transport_open E hE)) dN dM⟩

theorem mappingConeComparison : Specs.mappingConeComparison.{u} := by
  intro X A
  let : T2Space X.toBasedSpace := X.hausdorff
  let : T1Space (subspace A) := inferInstanceAs (T1Space ↥(A.subcomplex : Set X.toBasedSpace))
  let := X.cells
  let D := JointGeometry.SpaceCofibers.goodPair A
  let E := JointGeometry.SpaceCofibers.ConeGeometry.coneGoodPair
    (JointGeometry.SpaceCofibers.subcomplexCellular A)
  have hD : D.pair = pair A := rfl
  have hE : E.pair = conePair (subspace A) := rfl
  refine ⟨D, E, hD, hE, attachedOpenComparison (inclusion A)
    A.subcomplex.closed.isClosedEmbedding_subtypeVal D E _ _ ?_ rfl⟩
  exact Subtype.range_coe.symm

theorem doubleConeComparison : Specs.doubleConeComparison.{u} := by
  intro X
  let : T2Space X.toBasedSpace := X.hausdorff
  let D := JointGeometry.SpaceCofibers.ConeGeometry.coneGoodPair
    (JointGeometry.SpaceCofibers.basedCellular X)
  exact ⟨D, rfl, attachedOpenComparison (coneBase X.toBasedSpace)
    (JointGeometry.SpaceCofibers.ConeGeometry.coneBase_closedEmbedding X.toBasedSpace)
    D D rfl rfl rfl rfl⟩


/-- Reflection of the suspension interval fixes the marked point. -/
def suspensionReflectionMap (A : BasedSpace.{u}) : BasedMap (suspension A) (suspension A) :=
  suspDesc ⟨fun p => suspMk A (unitInterval.symm p.1) p.2,
    (continuous_suspMk A).comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩ (by
    rintro ⟨t, a⟩ (ht | ht | ha)
    · exact suspMk_eq_point (Or.inr (Or.inl (unitInterval.symm_eq_one.mpr ht)))
    · exact suspMk_eq_point (Or.inl (unitInterval.symm_eq_zero.mpr ht))
    · exact suspMk_eq_point (Or.inr (Or.inr ha)))

private theorem suspensionReflection_involutive (A : BasedSpace.{u}) :
    Function.Involutive (suspensionReflectionMap A) := by
  intro x
  refine Quot.inductionOn x ?_
  rintro ⟨t, a⟩
  change suspMk A (unitInterval.symm (unitInterval.symm t)) a = suspMk A t a
  rw [unitInterval.symm_symm]

def suspensionReflection (A : BasedSpace.{u}) : suspension A ≃ₜ suspension A where
  toEquiv := ⟨suspensionReflectionMap A, suspensionReflectionMap A,
    suspensionReflection_involutive A, suspensionReflection_involutive A⟩
  continuous_toFun := (suspensionReflectionMap A).hom.continuous
  continuous_invFun := (suspensionReflectionMap A).hom.continuous

private def doubleConeCollapse (A : BasedSpace.{u}) :
    C(quotientSpace (doubleConePair A), quotientSpace (conePair A)) := by
  let P := conePair A
  let Q : BasedSpace.{u} := ⟨quotientSpace P, quotientProjection P (reducedCone A).point⟩
  let q : BasedMap (reducedCone A) Q := ⟨(quotientProjection P).hom, rfl⟩
  have h (a : A) : q (coneBase A a) = Q.point :=
    Quotient.sound (Or.inr ⟨⟨a, rfl⟩, ⟨A.point, (coneBase A).point_eq⟩⟩)
  let F := attachedConeDesc (coneBase A) q (BasedMap.const _ Q) h
  have collapse (x) (hx : x ∈ (doubleConePair A).subspace) : F x = Q.point := by
    obtain ⟨a, rfl⟩ := hx
    exact congrArg (fun f : BasedMap (reducedCone A) Q => f a)
      (attachedConeDesc_comp_cone (coneBase A) q (BasedMap.const _ Q) h)
  exact ⟨Quotient.lift F (by
    intro x y hxy
    rcases hxy with rfl | ⟨hx, hy⟩
    · rfl
    · exact (collapse x hx).trans (collapse y hy).symm),
    continuous_quot_lift _ F.hom.continuous⟩

private theorem doubleConeCollapse_on_first (A : BasedSpace.{u}) (x : reducedCone A) :
    doubleConeCollapse A
      (quotientProjection (doubleConePair A) (coneInclusion (coneBase A) x)) =
      quotientProjection (conePair A) x := rfl

private theorem doubleConeCollapse_on_second (A : BasedSpace.{u}) (x : reducedCone A) :
    doubleConeCollapse A
      (quotientProjection (doubleConePair A) (includeAttachedCone (coneBase A) x)) =
      quotientProjection (conePair A) (reducedCone A).point := by
  refine Quotient.inductionOn x ?_
  rintro ⟨t, a⟩
  rfl

/-- The inverse of the quotient inclusion collapses the entire second cone. -/
def doubleConeQuotientHomeomorph (A : BasedSpace.{u}) :
    quotientSpace (doubleConePair A) ≃ₜ quotientSpace (conePair A) := by
  let j := Foundations.quotientMapOfPair (doubleConePairMap A)
  refine ⟨⟨doubleConeCollapse A, j, ?_, ?_⟩, (doubleConeCollapse A).continuous, j.hom.continuous⟩
  · intro z
    refine Quotient.inductionOn z ?_
    intro z
    have hz : z ∈ range (coneInclusion (coneBase A)) ∪ range (includeAttachedCone (coneBase A)) := by
      rw [mappingCone_cover]
      trivial
    rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rfl
    · change j (doubleConeCollapse A (quotientProjection (doubleConePair A)
        (includeAttachedCone (coneBase A) x))) = _
      rw [doubleConeCollapse_on_second]
      apply Quotient.sound
      exact Or.inr ⟨⟨(reducedCone A).point, (includeAttachedCone (coneBase A)).point_eq⟩, ⟨x, rfl⟩⟩
  · intro z
    refine Quotient.inductionOn z ?_
    intro x
    exact doubleConeCollapse_on_first A x

theorem doubleConeQuotient : Specs.doubleConeQuotient.{u} := by
  intro A
  let e := (doubleConeQuotientHomeomorph A).trans
    (JointGeometry.SpaceCofibers.ConeGeometry.coneQuotientHomeomorph A)
  refine ⟨e, suspensionReflection A, (suspensionReflectionMap A).point_eq,
    fun _ _ => rfl, ?_, ?_⟩
  · change JointGeometry.SpaceCofibers.ConeGeometry.coneQuotientHomeomorph A
      (quotientProjection (conePair A) (reducedCone A).point) = _
    rw [JointGeometry.SpaceCofibers.ConeGeometry.coneQuotientHomeomorph_apply]
    exact (toSuspension A).point_eq
  · intro x
    change suspensionReflection A
      (JointGeometry.SpaceCofibers.ConeGeometry.coneQuotientHomeomorph A
        (quotientProjection (conePair A) x)) = coneToSuspension A x
    rw [JointGeometry.SpaceCofibers.ConeGeometry.coneQuotientHomeomorph_apply]
    refine Quotient.inductionOn x ?_
    rintro ⟨t, a⟩
    rfl

end JointGeometry.RelativeExcision.ConeTriad
