import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.SimplicialFiberCriterion
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.KanHomotopyPullback
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.KanReplacement
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.WhiteheadSubcomplexRetraction
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Topology.Order.ProjIcc

import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.KanHomotopyPullback
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomotopicalAlgebra
open scoped Simplicial Topology unitInterval Cardinal
open SSet.modelCategoryQuillen

universe u v w

namespace KTheoryFoundations.SimplicialFiberCriterion

open KTheoryFoundations.Topology
open P202.Topology

open private
  DeformationRetraction DeformationRetraction.mk
  DeformationRetraction.retraction DeformationRetraction.section_eq DeformationRetraction.paths
  DeformationRetraction.start DeformationRetraction.finish DeformationRetraction.fixed
  DeformationRetraction.weakEquivalence DeformationRetraction.ofPushout DeformationRetraction.ofCoproduct
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.RealizedHornAttachments

private def RealizedWeak {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  TopologyModelSpec.IsWeakEquivalence (realization.map f).hom

private theorem realizedWeak_iso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    RealizedWeak f :=
  (whiteheadCompatibility _).mpr
    (homeomorph_weakHomotopyEquivalence (TopCat.homeoOfIso
      (realization.mapIso (asIso f))))

private theorem realizedWeak_comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : RealizedWeak f) (hg : RealizedWeak g) : RealizedWeak (f ≫ g) := by
  unfold RealizedWeak
  rw [Functor.map_comp]
  exact (whiteheadCompatibility _).mpr
    (weakHomotopyEquivalence_comp _ _ ((whiteheadCompatibility _).mp hf)
      ((whiteheadCompatibility _).mp hg))

private theorem weak_of_precomp {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} (hf : IsWeakEquivalence f)
    (h : IsWeakEquivalence (g.comp f))
    (hi : P202Specs.Topology.HasHomotopyInverse f) : IsWeakEquivalence g := by
  obtain ⟨r, _, hr⟩ := hi
  have hid : P202Specs.Topology.IsWeakHomotopyEquivalence (ContinuousMap.id Y) :=
    homeomorph_weakHomotopyEquivalence (Homeomorph.refl Y)
  have hfr := weakHomotopyEquivalence_of_homotopic hr.symm hid
  have hR := weakHomotopyEquivalence_of_comp r f ((whiteheadCompatibility _).mp hf) hfr
  have hG := weakHomotopyEquivalence_comp r (g.comp f) hR ((whiteheadCompatibility _).mp h)
  exact (whiteheadCompatibility _).mpr (weakHomotopyEquivalence_of_homotopic
    (by simpa only [ContinuousMap.comp_assoc, ContinuousMap.comp_id] using
      (ContinuousMap.Homotopic.refl g).comp hr) hG)

private theorem realizedWeak_of_precomp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : RealizedWeak f) (h : RealizedWeak (f ≫ g)) : RealizedWeak g := by
  unfold RealizedWeak at h
  rw [Functor.map_comp] at h
  exact weak_of_precomp hf h (realizationWhitehead _ hf)

private theorem realizedSubcomplexDeformation {X : SSet.{u}} (A : X.Subcomplex)
    (h : RealizedWeak A.ι) : Nonempty (DeformationRetraction (realization.map A.ι)) := by
  let := realizationCWStructure X
  let B := realizationCWSubcomplex A
  let f := (realization.map A.ι).hom
  let e : realization.obj A.toSSet ≃ₜ B :=
    (realizationSubcomplexClosedEmbedding A).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (realizationCWSubcomplex_carrier A).symm)
  have ef (x : realization.obj A.toSSet) : (e x).val = f x := rfl
  have hB : P202Specs.Topology.IsWeakHomotopyEquivalenceInclusion B.carrier := by
    change P202Specs.Topology.IsWeakHomotopyEquivalence
      (P202Specs.Topology.subspaceInclusion B.carrier)
    have he : f.comp (e.symm : C(B, realization.obj A.toSSet)) =
        P202Specs.Topology.subspaceInclusion B.carrier := by
      ext b
      exact (ef (e.symm b)).symm.trans (congrArg Subtype.val (e.apply_symm_apply b))
    rw [← he]
    exact weakHomotopyEquivalence_comp _ _ (homeomorph_weakHomotopyEquivalence e.symm)
      ((whiteheadCompatibility _).mp h)
  obtain ⟨r, H, hr, hzero, hone, hfixed⟩ := whiteheadSubcomplexRetraction B hB
  refine ⟨DeformationRetraction.mk (TopCat.ofHom ((e.symm : C(B, realization.obj A.toSSet)).comp r)) ?_
    (TopCat.ofHom H.curry) hzero ?_ ?_⟩
  · apply TopCat.ext
    intro x
    change e.symm (r (f x)) = x
    rw [← ef, hr, e.symm_apply_apply]
  · intro y
    change H (y, 1) = f (e.symm (r y))
    rw [hone, ← ef, e.apply_symm_apply]
  · intro x t
    change H (f x, t) = f x
    rw [← ef]
    exact hfixed (e x) t

private theorem realizedMonoDeformation {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f]
    (h : RealizedWeak f) : Nonempty (DeformationRetraction (realization.map f)) := by
  have hι : RealizedWeak (SSet.Subcomplex.range f).ι :=
    realizedWeak_of_precomp (realizedWeak_iso (SSet.Subcomplex.toRange f)) (by simpa using h)
  obtain ⟨d⟩ := realizedSubcomplexDeformation (SSet.Subcomplex.range f) hι
  let e := realization.mapIso (asIso (SSet.Subcomplex.toRange f))
  have he : realization.map f = e.hom ≫ realization.map (SSet.Subcomplex.range f).ι := by
    change realization.map f = realization.map (SSet.Subcomplex.toRange f) ≫ _
    rw [← Functor.map_comp, SSet.Subcomplex.toRange_ι]
  rw [he]
  refine ⟨DeformationRetraction.mk (DeformationRetraction.retraction d ≫ e.inv) ?_
    (DeformationRetraction.paths d) (DeformationRetraction.start d) ?_ ?_⟩
  · simp only [Category.assoc, ← Category.assoc (realization.map _) (DeformationRetraction.retraction d),
      DeformationRetraction.section_eq, Category.id_comp, e.hom_inv_id]
  · intro y
    rw [DeformationRetraction.finish d]
    simp
  · intro x t
    exact DeformationRetraction.fixed d (e.hom x) t

private theorem realizedWeak_subcomplex_union {X : SSet.{u}} {B A C : X.Subcomplex}
    (hBA : B ≤ A) (hBC : B ≤ C)
    (hA : RealizedWeak (SSet.Subcomplex.homOfLE hBA))
    (hC : RealizedWeak (SSet.Subcomplex.homOfLE hBC))
    (hAC : RealizedWeak (SSet.Subcomplex.homOfLE (le_inf hBA hBC))) :
    RealizedWeak (SSet.Subcomplex.homOfLE (hBA.trans le_sup_left : B ≤ A ⊔ C)) := by
  let sq : SSet.Subcomplex.BicartSq (A ⊓ C) A C (A ⊔ C) := ⟨rfl, rfl⟩
  have h : RealizedWeak (SSet.Subcomplex.homOfLE sq.le₁₃) :=
    realizedWeak_of_precomp hAC (by simpa [SSet.Subcomplex.homOfLE_comp] using hC)
  obtain ⟨d⟩ := realizedMonoDeformation _ h
  exact realizedWeak_comp hA
    (DeformationRetraction.weakEquivalence
      (DeformationRetraction.ofPushout (sq.isPushout.map realization) d))

section PullbackMaps

variable {P S A B C : SSet.{u}} (p : P ⟶ S)

private def pullbackMap {a : A ⟶ S} {b : B ⟶ S} (i : A ⟶ B) (hi : i ≫ b = a) :
    pullback p a ⟶ pullback p b :=
  pullback.lift (pullback.fst p a) (pullback.snd p a ≫ i)
    (by rw [Category.assoc, hi, pullback.condition])

@[reassoc (attr := simp)]
private theorem pullbackMap_fst {a : A ⟶ S} {b : B ⟶ S} (i : A ⟶ B) (hi : i ≫ b = a) :
    pullbackMap p i hi ≫ pullback.fst p b = pullback.fst p a := by simp [pullbackMap]

@[reassoc (attr := simp)]
private theorem pullbackMap_snd {a : A ⟶ S} {b : B ⟶ S} (i : A ⟶ B) (hi : i ≫ b = a) :
    pullbackMap p i hi ≫ pullback.snd p b = pullback.snd p a ≫ i := by simp [pullbackMap]

private theorem pullbackMap_comp {a : A ⟶ S} {b : B ⟶ S} {c : C ⟶ S}
    (i : A ⟶ B) (hi : i ≫ b = a) (j : B ⟶ C) (hj : j ≫ c = b) :
    pullbackMap p i hi ≫ pullbackMap p j hj =
      pullbackMap p (i ≫ j) (by rw [Category.assoc, hj, hi]) := by
  apply pullback.hom_ext <;> simp

private instance pullbackMap_isIso {a : A ⟶ S} {b : B ⟶ S} (i : A ⟶ B)
    (hi : i ≫ b = a) [IsIso i] : IsIso (pullbackMap p i hi) := by
  refine ⟨⟨pullbackMap p (inv i) (by rw [← hi, IsIso.inv_hom_id_assoc]), ?_, ?_⟩⟩
  all_goals apply pullback.hom_ext <;> simp

open SSet in
/-- Inverse image of a simplicial subcomplex in the pullback of its ambient simplex. -/
private def pullbackSubcomplexIso (a : A ⟶ S) (B : A.Subcomplex) :
    pullback p (B.ι ≫ a) ≅ (B.preimage (pullback.snd p a)).toSSet := by
  let k := pullbackMap p B.ι (rfl : B.ι ≫ a = _)
  let B' := B.preimage (pullback.snd p a)
  let s := B.fromPreimage (pullback.snd p a)
  have hk : Subcomplex.range k ≤ B' := by
    rintro d _ ⟨x, rfl⟩
    change (pullback.snd p a).app d (k.app d x) ∈ B.obj d
    have he := NatTrans.congr_app (pullbackMap_snd p (b := a) B.ι rfl) d
    change ((k ≫ pullback.snd p a).app d) x ∈ B.obj d
    rw [he]
    exact ((pullback.snd p (B.ι ≫ a)).app d x).property
  let h := Subcomplex.lift k hk
  let v : B'.toSSet ⟶ pullback p (B.ι ≫ a) :=
    pullback.lift (B'.ι ≫ pullback.fst p a) s (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
      rfl)
  have hv : v ≫ k = B'.ι := by
    apply pullback.hom_ext <;> simp [v, k, s, B']
  refine ⟨h, v, ?_, ?_⟩
  · apply pullback.hom_ext
    · simp [v, h, k]
    · rw [Category.id_comp]
      apply (cancel_mono B.ι).mp
      simp only [Category.assoc, v, pullback.lift_snd_assoc, s, Subcomplex.fromPreimage_ι]
      rw [← Category.assoc, Subcomplex.lift_ι]
      exact pullbackMap_snd p (b := a) B.ι rfl
  · apply (cancel_mono B'.ι).mp
    simpa [Category.assoc, h] using hv

open SSet in
@[reassoc (attr := simp)]
private theorem pullbackSubcomplexIso_hom_ι (a : A ⟶ S) (B : A.Subcomplex) :
    (pullbackSubcomplexIso p a B).hom ≫ (B.preimage (pullback.snd p a)).ι =
      pullbackMap p B.ι rfl := rfl

end PullbackMaps

section Faces

open SSet

private abbrev pulledFace {P S : SSet.{u}} (p : P ⟶ S) {n : ℕ}
    (a : (Δ[n] : SSet.{u}) ⟶ S) (T : Finset (Fin (n + 1))) : (pullback p a).Subcomplex :=
  (stdSimplex.face T).preimage (pullback.snd p a)

private theorem pulledFace_mono {P S : SSet.{u}} {p : P ⟶ S} {n : ℕ}
    {a : (Δ[n] : SSet.{u}) ⟶ S} {T U : Finset (Fin (n + 1))} (h : T ⊆ U) :
    pulledFace p a T ≤ pulledFace p a U :=
  Subcomplex.preimage_monotone _ ((stdSimplex.face_le_face_iff _ _).mpr h)

private theorem pulledFace_inf {P S : SSet.{u}} (p : P ⟶ S) {n : ℕ}
    (a : (Δ[n] : SSet.{u}) ⟶ S) (T U : Finset (Fin (n + 1))) :
    pulledFace p a (T ∩ U) = pulledFace p a T ⊓ pulledFace p a U := by
  simp only [pulledFace, ← Subcomplex.preimage_min, stdSimplex.face_inter_face]
  rfl

private def vertexInFaces {P S : SSet.{u}} {p : P ⟶ S} {n : ℕ}
    {a : (Δ[n] : SSet.{u}) ⟶ S} {i : Fin (n + 1)} (Ts : List (Finset (Fin (n + 1)))) :
    (pullback p a).Subcomplex :=
  (Ts.map (pulledFace p a)).foldr (· ⊔ ·) (pulledFace p a {i})

private theorem vertexInFaces_le {P S : SSet.{u}} {p : P ⟶ S} {n : ℕ}
    {a : (Δ[n] : SSet.{u}) ⟶ S} {i : Fin (n + 1)} (Ts : List (Finset (Fin (n + 1)))) :
    pulledFace p a {i} ≤ vertexInFaces (p := p) (a := a) (i := i) Ts := by
  induction Ts with
  | nil => exact le_rfl
  | cons T Ts ih => exact ih.trans le_sup_right

private theorem pulledFace_inf_vertexInFaces {P S : SSet.{u}} {p : P ⟶ S} {n : ℕ}
    {a : (Δ[n] : SSet.{u}) ⟶ S} {i : Fin (n + 1)} {T : Finset (Fin (n + 1))}
    (hi : i ∈ T) (Ts : List (Finset (Fin (n + 1)))) :
    pulledFace p a T ⊓ vertexInFaces (p := p) (a := a) (i := i) Ts =
      vertexInFaces (p := p) (a := a) (i := i) (Ts.map (T ∩ ·)) := by
  induction Ts with
  | nil =>
      exact inf_eq_right.mpr (pulledFace_mono (Finset.singleton_subset_iff.mpr hi))
  | cons U Ts ih =>
      change pulledFace p a T ⊓ (pulledFace p a U ⊔ vertexInFaces Ts) =
        pulledFace p a (T ∩ U) ⊔ vertexInFaces (Ts.map (T ∩ ·))
      calc
        _ = (pulledFace p a T ⊓ pulledFace p a U) ⊔
            (pulledFace p a T ⊓ vertexInFaces (i := i) Ts) := by
              ext d x
              change (_ ∧ (_ ∨ _)) ↔ ((_ ∧ _) ∨ (_ ∧ _))
              exact and_or_left
        _ = _ := congrArg₂ (· ⊔ ·) (pulledFace_inf p a T U).symm ih

private theorem realizedWeak_vertexInFaces {P S : SSet.{u}} {p : P ⟶ S} {n : ℕ}
    {a : (Δ[n] : SSet.{u}) ⟶ S} {i : Fin (n + 1)}
    (hface : ∀ (T : Finset (Fin (n + 1))) (h : i ∈ T),
      RealizedWeak (Subcomplex.homOfLE
        (pulledFace_mono (p := p) (a := a) (Finset.singleton_subset_iff.mpr h))))
    (Ts : List (Finset (Fin (n + 1)))) (hTs : ∀ T ∈ Ts, i ∈ T) :
    RealizedWeak (Subcomplex.homOfLE (vertexInFaces_le (p := p) (a := a) (i := i) Ts)) := by
  induction hn : Ts.length using Nat.strong_induction_on generalizing Ts with
  | h k ih =>
    cases Ts with
    | nil => exact realizedWeak_iso (𝟙 _)
    | cons T Ts =>
      have hi := hTs T (by simp)
      have hrest : ∀ U ∈ Ts, i ∈ U :=
        fun U hU => hTs U (List.mem_cons_of_mem _ hU)
      have hl : Ts.length < k := by simp at hn; omega
      have h₁ := ih Ts.length hl Ts hrest rfl
      have h₂ := ih (Ts.map (T ∩ ·)).length (by simpa using hl) (Ts.map (T ∩ ·))
        (by
          intro U hU
          obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
          exact Finset.mem_inter.mpr ⟨hi, hrest V hV⟩) rfl
      have h₃ : RealizedWeak (Subcomplex.homOfLE
          (le_inf (pulledFace_mono (Finset.singleton_subset_iff.mpr hi))
            (vertexInFaces_le (p := p) (a := a) (i := i) Ts))) := by
        let B := pulledFace p a {i}
        have transport {C D : (pullback p a).Subcomplex} (e : C = D)
            (hC : B ≤ C) (hD : B ≤ D) :
            RealizedWeak (Subcomplex.homOfLE hD) → RealizedWeak (Subcomplex.homOfLE hC) := by
          subst D
          exact id
        exact transport (pulledFace_inf_vertexInFaces (p := p) (a := a) hi Ts) _ _ h₂
      exact realizedWeak_subcomplex_union _ _ (hface T hi) h₁ h₃

private theorem realizedWeak_pulledFaces {P S : SSet.{u}} {p : P ⟶ S}
    (h : ∀ (m n : ℕ) (a : (Δ[n] : SSet.{u}) ⟶ S) (θ : ⦋m⦌ ⟶ ⦋n⦌),
      RealizedWeak (SimplicialFiberCriterionSpec.simplexFiberMap p a θ))
    {n : ℕ} (a : (Δ[n] : SSet.{u}) ⟶ S)
    {T U : Finset (Fin (n + 1))} (hT : T.Nonempty) (hTU : T ⊆ U) :
    RealizedWeak (Subcomplex.homOfLE (pulledFace_mono (p := p) (a := a) hTU)) := by
  have hU : U.Nonempty := hT.mono hTU
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hT)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hU)
  let e := stdSimplex.isoOfRepresentableBy
    (stdSimplex.faceRepresentableBy T m (T.orderIsoOfFin hm))
  let d := stdSimplex.isoOfRepresentableBy
    (stdSimplex.faceRepresentableBy U k (U.orderIsoOfFin hk))
  let f := Subcomplex.homOfLE ((stdSimplex.face_le_face_iff T U).mpr hTU)
  let θ := stdSimplex.{u}.preimage (e.hom ≫ f ≫ d.inv)
  have hθ : SSet.stdSimplex.map θ ≫ d.hom = e.hom ≫ f := by simp [θ]
  let b := d.hom ≫ (stdSimplex.face U).ι ≫ a
  let t := e.hom ≫ (stdSimplex.face T).ι ≫ a
  have ht : SSet.stdSimplex.map θ ≫ b = t := by
    dsimp only [b, t]
    rw [← Category.assoc, hθ]
    simp [f]
  let uMap := pullbackMap p d.hom (rfl : d.hom ≫ (stdSimplex.face U).ι ≫ a = b) ≫
    (pullbackSubcomplexIso p a (stdSimplex.face U)).hom
  let tMap := pullbackMap p e.hom (rfl : e.hom ≫ (stdSimplex.face T).ι ≫ a = t) ≫
    (pullbackSubcomplexIso p a (stdSimplex.face T)).hom
  have hθ' : RealizedWeak (pullbackMap p (SSet.stdSimplex.map θ) ht) := by
    have H (c : (Δ[m] : SSet.{u}) ⟶ S) (hc : SSet.stdSimplex.map θ ≫ b = c) :
        RealizedWeak (pullbackMap p (SSet.stdSimplex.map θ) hc) := by
      subst c
      exact h m k b θ
    exact H t ht
  have hcomm : tMap ≫ Subcomplex.homOfLE (pulledFace_mono (p := p) (a := a) hTU) =
      pullbackMap p (SSet.stdSimplex.map θ) ht ≫ uMap := by
    apply (cancel_mono (pulledFace p a U).ι).mp
    change (_ ≫ _) ≫ (Subcomplex.preimage (stdSimplex.face U) (pullback.snd p a)).ι =
      (_ ≫ _) ≫ (Subcomplex.preimage (stdSimplex.face U) (pullback.snd p a)).ι
    simp only [tMap, uMap, Category.assoc, Subcomplex.homOfLE_ι,
      pullbackSubcomplexIso_hom_ι]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullbackMap_fst]
      exact (pullbackMap_fst p _ ht).symm
    · simp only [Category.assoc, pullbackMap_snd_assoc, pullbackMap_snd]
      change pullback.snd p t ≫ e.hom ≫ (stdSimplex.face T).ι =
        pullbackMap p (SSet.stdSimplex.map θ) ht ≫
          pullback.snd p b ≫ d.hom ≫ (stdSimplex.face U).ι
      rw [pullbackMap_snd_assoc,
        ← Category.assoc (SSet.stdSimplex.map θ) d.hom, hθ]
      simp [f]
  apply realizedWeak_of_precomp (realizedWeak_iso tMap)
  rw [hcomm]
  exact realizedWeak_comp hθ' (realizedWeak_iso uMap)

private theorem vertexInFaces_obj {P S : SSet.{u}} {p : P ⟶ S} {n : ℕ}
    {a : (Δ[n] : SSet.{u}) ⟶ S} {i : Fin (n + 1)} (Ts : List (Finset (Fin (n + 1))))
    {d : SimplexCategoryᵒᵖ} {x : (pullback p a).obj d} :
    x ∈ (vertexInFaces (p := p) (a := a) (i := i) Ts).obj d ↔
      x ∈ (pulledFace p a {i}).obj d ∨ ∃ T ∈ Ts, x ∈ (pulledFace p a T).obj d := by
  induction Ts with
  | nil => simp [vertexInFaces]
  | cons T Ts ih =>
    change (x ∈ (pulledFace p a T).obj d ∨
        x ∈ (vertexInFaces (p := p) (a := a) (i := i) Ts).obj d) ↔ _
    rw [ih]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

private theorem realizedWeak_pulledHorn {P S : SSet.{u}} {p : P ⟶ S}
    (h : ∀ (m n : ℕ) (a : (Δ[n] : SSet.{u}) ⟶ S) (θ : ⦋m⦌ ⟶ ⦋n⦌),
      RealizedWeak (SimplicialFiberCriterionSpec.simplexFiberMap p a θ))
    {n : ℕ} (i : Fin (n + 2)) (a : (Δ[n + 1] : SSet.{u}) ⟶ S) :
    RealizedWeak (pullbackMap p (b := a) (horn (n + 1) i).ι rfl) := by
  classical
  let A := (horn (n + 1) i).preimage (pullback.snd p a)
  let Ts := ((Finset.univ.erase i).toList.map fun j : Fin (n + 2) => ({j}ᶜ : Finset _))
  have hTs : ∀ T ∈ Ts, i ∈ T := by
    intro T hT
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hT
    have hj' : j ≠ i := (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1
    simp [Ne.symm hj']
  have hVertex : pulledFace p a {i} ≤ A := by
    obtain ⟨j, hj⟩ := exists_ne i
    have hl : stdSimplex.face.{u} {i} ≤ stdSimplex.face {j}ᶜ :=
      (stdSimplex.face_le_face_iff _ _).mpr (Finset.singleton_subset_iff.mpr (by simp [Ne.symm hj]))
    exact Subcomplex.preimage_monotone _ (hl.trans (face_le_horn j i hj))
  have hA : vertexInFaces (p := p) (a := a) (i := i) Ts = A := by
    ext d x
    rw [vertexInFaces_obj]
    have hm : x ∈ A.obj d ↔ ∃ j : Fin (n + 2), j ≠ i ∧ x ∈ (pulledFace p a {j}ᶜ).obj d := by
      change (pullback.snd p a).app d x ∈ (horn (n + 1) i).obj d ↔ _
      simp only [horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion, Subtype.exists,
        Set.mem_compl_iff, Set.mem_singleton_iff, pulledFace, Subcomplex.preimage_obj,
        Set.mem_preimage]
      simp only [exists_prop]
    rw [hm]
    constructor
    · rintro (hx | ⟨T, hT, hx⟩)
      · exact hm.mp (hVertex d hx)
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hT
        exact ⟨j, (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1, hx⟩
    · rintro ⟨j, hj, hx⟩
      exact Or.inr ⟨{j}ᶜ, List.mem_map.mpr ⟨j, by simpa using hj, rfl⟩, hx⟩
  have hFromVertex : RealizedWeak (Subcomplex.homOfLE hVertex) := by
    have hFinite := realizedWeak_vertexInFaces
      (fun T hi => realizedWeak_pulledFaces h a (Finset.singleton_nonempty i)
        (Finset.singleton_subset_iff.mpr hi)) Ts hTs
    let B := pulledFace p a {i}
    have transport {C D : (pullback p a).Subcomplex} (e : C = D)
        (hC : B ≤ C) (hD : B ≤ D) :
        RealizedWeak (Subcomplex.homOfLE hC) → RealizedWeak (Subcomplex.homOfLE hD) := by
      subst D
      exact id
    exact transport hA _ _ hFinite
  have hAmbient : RealizedWeak (pulledFace p a {i}).ι := by
    have ht : pulledFace p a Finset.univ = ⊤ := by
      ext d x
      simp [pulledFace, Subcomplex.preimage_obj]
    have hw := realizedWeak_pulledFaces h a (Finset.singleton_nonempty i) (Finset.subset_univ _)
    have transport {C : (pullback p a).Subcomplex} (e : C = ⊤)
        (hC : pulledFace p a {i} ≤ C) :
        RealizedWeak (Subcomplex.homOfLE hC) → RealizedWeak (pulledFace p a {i}).ι := by
      subst C
      intro h'
      exact realizedWeak_comp h' (realizedWeak_iso (Subcomplex.topIso _).hom)
    exact transport ht _ hw
  have hι : RealizedWeak A.ι := realizedWeak_of_precomp hFromVertex hAmbient
  rw [← pullbackSubcomplexIso_hom_ι]
  exact realizedWeak_comp (realizedWeak_iso (pullbackSubcomplexIso p a (horn (n + 1) i)).hom) hι

end Faces

section BaseChange

private def typePullback {P S : Type u} (p : P ⟶ S) : Over S ⥤ Type u where
  obj a := Types.PullbackObj p a.hom
  map {a b} i := ↾fun x => ⟨(x.val.1, i.left x.val.2),
    x.property.trans (ConcreteCategory.congr_hom (Over.w i) x.val.2).symm⟩

private def typePullbackRight {P S : Type u} (p : P ⟶ S) : Type u ⥤ Over S where
  obj Y := Over.mk (↾fun t : Σ s : S, {x : P // p x = s} → Y => t.1)
  map f := Over.homMk (↾fun t => ⟨t.1, fun x => f (t.2 x)⟩) rfl

set_option backward.defeqAttrib.useBackward true in
private def typePullbackAdj {P S : Type u} (p : P ⟶ S) : typePullback p ⊣ typePullbackRight p :=
  Adjunction.mkOfHomEquiv {
    homEquiv a Y := {
      toFun g := Over.homMk (↾fun y => ⟨a.hom y, fun x => g ⟨(x, y), x.property⟩⟩) rfl
      invFun g := ↾fun x =>
        (g.left x.val.2).2 ⟨x.val.1,
          x.property.trans (ConcreteCategory.congr_hom (Over.w g) x.val.2).symm⟩
      left_inv g := rfl
      right_inv g := by
        apply Over.OverMorphism.ext
        apply ConcreteCategory.ext
        apply TypeCat.Fun.ext
        funext y
        have key (t : Σ s : S, {x : P // p x = s} → Y) (s : S) (hs : t.1 = s) :
            (⟨s, fun x => t.2 ⟨x.val, x.property.trans hs.symm⟩⟩ :
              Σ s : S, {x : P // p x = s} → Y) = t := by
          subst s
          cases t
          rfl
        have he := ConcreteCategory.congr_hom (Over.w g) y
        change (g.left y).1 = a.hom y at he
        exact key (g.left y) (a.hom y) he }
    homEquiv_naturality_left_symm _ _ := rfl
    homEquiv_naturality_right _ _ := rfl }

private def isColimitOverOfForget {D : Type*} [Category D] {S : D} {J : Type*} [Category J]
    {F : J ⥤ Over S} {c : Cocone F} (hc : IsColimit ((Over.forget S).mapCocone c)) :
    IsColimit c where
  desc d := Over.homMk (hc.desc ((Over.forget S).mapCocone d)) (by
    apply hc.hom_ext
    intro j
    change (c.ι.app j).left ≫ hc.desc ((Over.forget S).mapCocone d) ≫ d.pt.hom =
      (c.ι.app j).left ≫ c.pt.hom
    have e := hc.fac ((Over.forget S).mapCocone d) j
    change (c.ι.app j).left ≫ hc.desc ((Over.forget S).mapCocone d) = (d.ι.app j).left at e
    rw [← Category.assoc, e]
    exact (Over.w (d.ι.app j)).trans (Over.w (c.ι.app j)).symm)
  fac d j := by
    apply Over.OverMorphism.ext
    exact hc.fac ((Over.forget S).mapCocone d) j
  uniq d m hm := by
    apply Over.OverMorphism.ext
    apply hc.uniq ((Over.forget S).mapCocone d)
    intro j
    exact congrArg CommaMorphism.left (hm j)

private def slicePullback {P S : SSet.{u}} (p : P ⟶ S) : Over S ⥤ SSet.{u} where
  obj a := pullback p a.hom
  map i := pullbackMap p i.left (Over.w i)
  map_id a := by apply pullback.hom_ext <;> simp
  map_comp i j := (pullbackMap_comp p i.left (Over.w i) j.left (Over.w j)).symm

private def sliceEval (S : SSet.{u}) (d : SimplexCategoryᵒᵖ) : Over S ⥤ Over (S.obj d) where
  obj a := Over.mk (a.hom.app d)
  map i := Over.homMk (i.left.app d) (NatTrans.congr_app (Over.w i) d)

private def slicePullbackEvalIso {P S : SSet.{u}} (p : P ⟶ S) (d : SimplexCategoryᵒᵖ) :
    slicePullback p ⋙ (evaluation _ _).obj d ≅ sliceEval S d ⋙ typePullback (p.app d) := by
  let e (a : Over S) :=
    isLimitPullbackConeMapOfIsLimit ((evaluation _ _).obj d) (pullback.condition (f := p) (g := a.hom))
      (pullbackIsPullback p a.hom)
  refine NatIso.ofComponents (fun a => Equiv.toIso (PullbackCone.IsLimit.equivPullbackObj (e a))) ?_
  intro a b i
  apply ConcreteCategory.ext
  apply TypeCat.Fun.ext
  funext x
  apply Subtype.ext
  apply Prod.ext
  · change ((pullback.fst p b.hom).app d) (((slicePullback p).map i).app d x) =
      (pullback.fst p a.hom).app d x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullbackMap_fst p i.left (Over.w i)) d) x
  · change ((pullback.snd p b.hom).app d) (((slicePullback p).map i).app d x) =
      i.left.app d ((pullback.snd p a.hom).app d x)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullbackMap_snd p i.left (Over.w i)) d) x

private instance slicePullback_preservesColimits {P S : SSet.{u}} (p : P ⟶ S)
    (J : Type w) [Category.{v} J] [HasColimitsOfShape J (Type u)] :
    PreservesColimitsOfShape J (slicePullback p) :=
  ⟨fun {F} => ⟨fun {c} hc => ⟨by
    apply evaluationJointlyReflectsColimits
    intro d
    letI : PreservesColimitsOfShape J (sliceEval S d) := ⟨fun {D} => ⟨fun {c} hc => ⟨
      isColimitOverOfForget
        (isColimitOfPreserves ((Over.forget S) ⋙ (evaluation _ _).obj d) hc)⟩⟩⟩
    letI := (typePullbackAdj (p.app d)).isLeftAdjoint
    letI : PreservesColimitsOfShape J (slicePullback p ⋙ (evaluation _ _).obj d) :=
      preservesColimitsOfShape_of_natIso (slicePullbackEvalIso p d).symm
    exact isColimitOfPreserves (slicePullback p ⋙ (evaluation _ _).obj d) hc⟩⟩⟩

private def diagramOver {D : Type*} [Category D] {J : Type*} [Category J]
    {F : J ⥤ D} (c : Cocone F) {S : D} (a : c.pt ⟶ S) : J ⥤ Over S :=
  Over.lift F (c.ι ≫ (Functor.const J).map a)

private def coconeOver {D : Type*} [Category D] {J : Type*} [Category J]
    {F : J ⥤ D} (c : Cocone F) {S : D} (a : c.pt ⟶ S) : Cocone (diagramOver c a) where
  pt := Over.mk a
  ι.app j := Over.homMk (c.ι.app j) rfl
  ι.naturality j l k := by
    apply Over.OverMorphism.ext
    change F.map k ≫ c.ι.app l = c.ι.app j ≫ 𝟙 c.pt
    exact (c.w k).trans (Category.comp_id _).symm

private theorem pullbackMap_mono {P S X Y : SSet.{u}} (p : P ⟶ S)
    {a : X ⟶ S} {b : Y ⟶ S} (i : X ⟶ Y) [Mono i] (hi : i ≫ b = a) :
    Mono (pullbackMap p i hi) := by
  constructor
  intro Z g h eq
  apply pullback.hom_ext
  · simpa [Category.assoc, pullbackMap_fst] using
      congrArg (fun t => t ≫ pullback.fst p b) eq
  · apply (cancel_mono i).mp
    simpa [Category.assoc, pullbackMap_snd] using
      congrArg (fun t => t ≫ pullback.snd p b) eq

open MorphismProperty in
private theorem pulledCoproductDeformation {P S : SSet.{u}} {p : P ⟶ S}
    (h : ∀ (m n : ℕ) (a : (Δ[n] : SSet.{u}) ⟶ S) (θ : ⦋m⦌ ⟶ ⦋n⦌),
      RealizedWeak (SimplicialFiberCriterionSpec.simplexFiberMap p a θ))
    {X Y : SSet.{u}} (i : X ⟶ Y) (b : Y ⟶ S) (hi : coproducts.{u} J i) :
    Nonempty (DeformationRetraction (realization.map (pullbackMap p (b := b) i rfl))) := by
  obtain ⟨K, F, G, c, e, hc, he, η, hη⟩ := (coproducts_iff J i).mp hi
  let i := hc.desc (Cocone.mk e.pt (η ≫ e.ι))
  let a := i ≫ b
  let c' := coconeOver c a
  let e' := coconeOver e b
  have hfac (k : Discrete K) : c.ι.app k ≫ i = η.app k ≫ e.ι.app k := hc.fac _ k
  let η' : diagramOver c a ⟶ diagramOver e b := Discrete.natTrans (fun k =>
    Over.homMk (η.app k) (by
      change η.app k ≫ e.ι.app k ≫ b = c.ι.app k ≫ i ≫ b
      rw [← Category.assoc, ← hfac, Category.assoc]))
  let F' := slicePullback p ⋙ realization
  have : PreservesColimitsOfShape (Discrete K) F' := by dsimp [F']; infer_instance
  let i' : c'.pt ⟶ e'.pt := Over.homMk i rfl
  refine ⟨DeformationRetraction.ofCoproduct
    (isColimitOfPreserves F' (isColimitOverOfForget (c := c') hc))
    (isColimitOfPreserves F' (isColimitOverOfForget (c := e') he))
    (Functor.whiskerRight η' F') ?_ ?_⟩
  · intro k
    change F'.map (c'.ι.app k) ≫ F'.map i' =
      F'.map (η'.app k) ≫ F'.map (e'.ι.app k)
    rw [← F'.map_comp, ← F'.map_comp]
    congr 1
    apply Over.OverMorphism.ext
    exact hfac k
  · intro k
    have H (A B : SSet.{u}) (f : A ⟶ B) (hf : J f) (s : B ⟶ S) :
        Nonempty (DeformationRetraction (realization.map (pullbackMap p (b := s) f rfl))) := by
      simp only [J, iSup_iff] at hf
      obtain ⟨n, ⟨j⟩⟩ := hf
      have := pullbackMap_mono p (b := s) (SSet.horn (n + 1) j).ι rfl
      exact realizedMonoDeformation _ (realizedWeak_pulledHorn h j s)
    change DeformationRetraction (realization.map (pullbackMap p (η.app k)
      (b := e.ι.app k ≫ b) (Over.w (η'.app k))))
    have h' := H _ _ (η.app k) (hη k) (e.ι.app k ≫ b)
    have e' (a : F.obj k ⟶ S) (ha : η.app k ≫ (e.ι.app k ≫ b) = a) :
        Nonempty (DeformationRetraction (realization.map (pullbackMap p (η.app k) ha))) := by
      subst a
      exact h'
    exact (e' _ (Over.w (η'.app k))).some

open MorphismProperty in
private theorem pulledAttachmentWeak {P S : SSet.{u}} {p : P ⟶ S}
    (h : ∀ (m n : ℕ) (a : (Δ[n] : SSet.{u}) ⟶ S) (θ : ⦋m⦌ ⟶ ⦋n⦌),
      RealizedWeak (SimplicialFiberCriterionSpec.simplexFiberMap p a θ))
    {X Y : SSet.{u}} (i : X ⟶ Y) (b : Y ⟶ S) (hi : (coproducts.{u} J).pushouts i) :
    RealizedWeak (pullbackMap p (b := b) i rfl) := by
  obtain ⟨A, B, f, x, y, hf, sq⟩ := hi
  let a := i ≫ b
  let d := y ≫ b
  let t := f ≫ d
  let f' : Over.mk t ⟶ Over.mk d := Over.homMk f rfl
  let x' : Over.mk t ⟶ Over.mk a := Over.homMk x (by
    change x ≫ i ≫ b = f ≫ y ≫ b
    rw [← Category.assoc, sq.w, Category.assoc])
  let y' : Over.mk d ⟶ Over.mk b := Over.homMk y rfl
  let i' : Over.mk a ⟶ Over.mk b := Over.homMk i rfl
  have comm : x' ≫ i' = f' ≫ y' := Over.OverMorphism.ext sq.w
  let F := slicePullback p ⋙ realization
  have : PreservesColimitsOfShape WalkingSpan F := by dsimp [F]; infer_instance
  have sq' : IsPushout x' f' i' y' := by
    refine ⟨⟨comm⟩, ⟨isColimitOverOfForget ?_⟩⟩
    exact ((PushoutCocone.mk i' y' comm).isColimitMapCoconeEquiv
      (Over.forget S)).symm sq.isColimit
  exact DeformationRetraction.weakEquivalence
    (DeformationRetraction.ofPushout (sq'.map F) (pulledCoproductDeformation h f d hf).some)

open MorphismProperty in
private theorem pulledSequentialWeak {P S : SSet.{u}} {p : P ⟶ S}
    (h : ∀ (m n : ℕ) (a : (Δ[n] : SSet.{u}) ⟶ S) (θ : ⦋m⦌ ⟶ ⦋n⦌),
      RealizedWeak (SimplicialFiberCriterionSpec.simplexFiberMap p a θ))
    {X Y : SSet.{u}} (i : X ⟶ Y) (b : Y ⟶ S)
    (hi : transfiniteCompositionsOfShape (coproducts.{u} J).pushouts ℕ i) :
    RealizedWeak (pullbackMap p (b := b) i rfl) := by
  obtain ⟨seq⟩ := hi
  let c : Cocone seq.F := ⟨Y, seq.incl⟩
  let D := diagramOver c b
  let c' := coconeOver c b
  let G := slicePullback p
  have : PreservesColimitsOfShape ℕ G := slicePullback_preservesColimits p ℕ
  have hm : (coproducts.{u} J).pushouts ≤ monomorphisms SSet.{u} :=
    pushouts_le_iff.mpr (coproducts_le_iff.mpr J_le_monomorphisms)
  let : IsStableUnderTransfiniteComposition.{u} (monomorphisms SSet.{u}) := inferInstance
  let : IsStableUnderTransfiniteComposition.{0} (monomorphisms SSet.{u}) :=
    IsStableUnderTransfiniteComposition.shrink₀ _
  let mseq := seq.ofLE hm
  have hmono ⦃j k : ℕ⦄ (f : j ⟶ k) : Mono ((D ⋙ G).map f) := by
    have : Mono (seq.F.map f) := (monomorphisms.iff _).mp (mseq.mem_map f)
    exact pullbackMap_mono p (seq.F.map f) (Over.w (D.map f))
  have hstage (n : ℕ) : RealizedWeak ((D ⋙ G).map (homOfLE (Nat.zero_le n))) := by
    induction n with
    | zero =>
      rw [show homOfLE (Nat.zero_le 0) = 𝟙 0 from Subsingleton.elim _ _, (D ⋙ G).map_id]
      exact realizedWeak_iso _
    | succ n ih =>
      rw [← homOfLE_comp (Nat.zero_le n) (Nat.le_succ n), (D ⋙ G).map_comp]
      apply realizedWeak_comp ih
      have hw := pulledAttachmentWeak h _ (seq.incl.app (n + 1) ≫ b)
        (seq.map_mem n (not_isMax n))
      have eq : seq.F.map (homOfLE (Nat.le_succ n)) ≫ seq.incl.app (n + 1) ≫ b =
          seq.incl.app n ≫ b := by rw [← Category.assoc, seq.incl.naturality]; simp
      let x := seq.incl.app n ≫ b
      have transport (a : seq.F.obj n ⟶ S) (ha :
          seq.F.map (homOfLE (Nat.le_succ n)) ≫ seq.incl.app (n + 1) ≫ b = a) :
          RealizedWeak (pullbackMap p (seq.F.map (homOfLE (Nat.le_succ n))) ha) := by
        subst a
        exact hw
      exact transport x eq
  have hc : IsColimit (G.mapCocone c') :=
    isColimitOfPreserves G (isColimitOverOfForget (c := c') seq.isColimit)
  have hW := KTheoryFoundations.Homotopy.weakEquivalence_realizedColimit_stageZero hc
    (fun _ _ f => hmono f) hstage
  let e : Over.mk (i ≫ b) ≅ D.obj 0 := Over.isoMk seq.isoBot.symm (by
    change seq.isoBot.inv ≫ seq.incl.app ⊥ ≫ b = i ≫ b
    rw [← Category.assoc, seq.fac])
  have eq : pullbackMap p (b := b) i rfl = G.map e.hom ≫ (G.mapCocone c').ι.app 0 := by
    change G.map (Over.homMk i rfl) = G.map e.hom ≫ G.map (c'.ι.app 0)
    rw [← Functor.map_comp]
    congr 1
    apply Over.OverMorphism.ext
    exact seq.fac.symm
  rw [eq]
  exact realizedWeak_comp (realizedWeak_iso (G.mapIso e).hom) hW

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType in
open MorphismProperty in
private theorem factorThroughKanFibration {X S : SSet.{u}} (s : X ⟶ S) :
    ∃ (Y : SSet.{u}) (i : X ⟶ Y) (q : Y ⟶ S),
      i ≫ q = s ∧ Fibration q ∧
        transfiniteCompositionsOfShape (coproducts.{u} J).pushouts ℕ i := by
  let i := SmallObject.ιObj J Cardinal.aleph0.{u} s
  let q := SmallObject.πObj J Cardinal.aleph0.{u} s
  refine ⟨_, i, q, SmallObject.ιObj_πObj J Cardinal.aleph0.{u} s,
    (SSet.modelCategoryQuillen.fibration_iff q).mpr
      (SmallObject.rlp_πObj J Cardinal.aleph0.{u} s), ?_⟩
  let e : ℕ ≃o Cardinal.aleph0.{u}.ord.ToType :=
    ULift.orderIso.{u}.symm.trans
      (OrderIso.ofRelIsoLT (Nonempty.some (by simp [← Ordinal.type_eq])))
  obtain ⟨seq⟩ := SmallObject.transfiniteCompositionsOfShape_ιObj J Cardinal.aleph0.{u} s
  exact ⟨seq.ofOrderIso e⟩

end BaseChange

section PathPullbacks

open KanHomotopyPullbackSpec
open scoped Topology.Homotopy

private theorem weak_of_homotopyInverse {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    (hf : P202Specs.Topology.HasHomotopyInverse f) : IsWeakEquivalence f := by
  obtain ⟨r, hr, hf⟩ := hf
  have hrf := weakHomotopyEquivalence_of_homotopic hr.symm
    (homeomorph_weakHomotopyEquivalence (Homeomorph.refl X))
  have hfr := weakHomotopyEquivalence_of_homotopic hf.symm
    (homeomorph_weakHomotopyEquivalence (Homeomorph.refl Y))
  apply (whiteheadCompatibility _).mpr
  constructor
  · have h₁ := hrf.1
    have h₂ := hfr.1
    rw [componentMap_comp] at h₁ h₂
    exact ⟨h₁.injective.of_comp, h₂.surjective.of_comp⟩
  · intro n x
    let F : P202Specs.Topology.PointedMap X Y x (f x) := ⟨f, rfl⟩
    let R : P202Specs.Topology.PointedMap Y X (f x) (r (f x)) := ⟨r, rfl⟩
    let F' : P202Specs.Topology.PointedMap X Y (r (f x)) (f (r (f x))) := ⟨f, rfl⟩
    have h₁ := hrf.2 n x
    have h₂ := hfr.2 n (f x)
    change Function.Bijective (P202Specs.Topology.higherInduced n (R.comp F)) at h₁
    change Function.Bijective (P202Specs.Topology.higherInduced n (F'.comp R)) at h₂
    simp only [higherInduced_comp, MonoidHom.coe_comp] at h₁ h₂
    have hs : Function.Surjective (P202Specs.Topology.higherInduced n F') :=
      h₂.surjective.of_comp
    have hall : Function.Surjective
        ((P202Specs.Topology.higherInduced n F' ∘ P202Specs.Topology.higherInduced n R) ∘
          P202Specs.Topology.higherInduced n F) := hs.comp h₁.surjective
    refine ⟨h₁.injective.of_comp, ?_⟩
    intro y
    obtain ⟨x, hx⟩ := hall ((P202Specs.Topology.higherInduced n F' ∘
      P202Specs.Topology.higherInduced n R) y)
    exact ⟨x, h₂.injective hx⟩

variable {X X' Y Y' Z Z' : Type u} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace Z] [TopologicalSpace Z']

private def pathPullbackMap {f : C(X, Z)} {g : C(Y, Z)}
    {f' : C(X', Z')} {g' : C(Y', Z')} (a : C(X, X')) (b : C(Y, Y')) (c : C(Z, Z'))
    (hf : c.comp f = f'.comp a) (hg : c.comp g = g'.comp b) :
    C(PathHomotopyPullback f g, PathHomotopyPullback f' g') :=
  ⟨fun p => ⟨((a p.val.1.1, b p.val.1.2), c.comp p.val.2),
    (congrArg c p.property.1).trans (DFunLike.congr_fun hf _),
    (congrArg c p.property.2).trans (DFunLike.congr_fun hg _)⟩,
    (((a.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
      (b.continuous.comp (continuous_snd.comp continuous_fst))).prodMk
      ((ContinuousMap.continuous_postcomp c).comp continuous_snd)).comp
      continuous_subtype_val |>.subtype_mk _⟩

private def intervalClamp : C(ℝ, I) :=
  ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩

private theorem intervalClamp_coe (s : I) : intervalClamp s = s :=
  Set.projIcc_val zero_le_one s

private theorem intervalClamp_zero : intervalClamp 0 = 0 :=
  Set.projIcc_left zero_le_one

private theorem intervalClamp_one : intervalClamp 1 = 1 :=
  Set.projIcc_right zero_le_one

/-- Prepend the endpoint's trajectory back to its original position. The new
segment has length `t / 2`, so at time zero the path is unchanged. -/
private def movedLeftPath {f : C(X, Z)} {g : C(Y, Z)} (L : C(X, C(I, X)))
    (hL : ∀ x, L x 0 = x) : C(I × PathHomotopyPullback f g, C(I, Z)) := by
  let A := (I × PathHomotopyPullback f g) × I
  let t (q : A) : ℝ := q.1.1
  let s (q : A) : ℝ := q.2
  let x (q : A) : X := q.1.2.val.1.1
  let γ (q : A) : C(I, Z) := q.1.2.val.2
  let left (q : A) := f (L (x q) (intervalClamp (t q - 2 * s q)))
  let right (q : A) := γ q (intervalClamp ((s q - t q / 2) / (1 - t q / 2)))
  have ht : Continuous t := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hs : Continuous s := continuous_subtype_val.comp continuous_snd
  have hx : Continuous x := ((continuous_fst.comp continuous_fst).comp continuous_subtype_val).comp
    (continuous_snd.comp continuous_fst)
  have hγ : Continuous γ := (continuous_snd.comp continuous_subtype_val).comp
    (continuous_snd.comp continuous_fst)
  have hl : Continuous left := f.continuous.comp (continuous_eval.comp
    ((L.continuous.comp hx).prodMk (intervalClamp.continuous.comp (by fun_prop))))
  have hr : Continuous right := continuous_eval.comp (hγ.prodMk (intervalClamp.continuous.comp
    ((hs.sub (ht.div_const 2)).div (continuous_const.sub (ht.div_const 2)) (fun q => by
      have hq := q.1.1.property.2
      dsimp [t]
      linarith))))
  refine (⟨fun q : A => if s q ≤ t q / 2 then left q else right q,
    hl.if_le hr hs (ht.div_const 2) ?_⟩ : C(A, Z)).curry
  intro q hq
  have h₀ : t q - 2 * s q = 0 := by linarith
  dsimp only [left, right]
  rw [h₀, hq, sub_self, zero_div, intervalClamp_zero, hL]
  exact q.1.2.property.1.symm

private theorem movedLeftPath_apply {f : C(X, Z)} {g : C(Y, Z)} (L : C(X, C(I, X)))
    (hL : ∀ x, L x 0 = x) (t : I) (q : PathHomotopyPullback f g) (s : I) :
    movedLeftPath L hL (t, q) s =
      if (s : ℝ) ≤ (t : ℝ) / 2 then
        f (L q.val.1.1 (intervalClamp ((t : ℝ) - 2 * (s : ℝ))))
      else q.val.2 (intervalClamp (((s : ℝ) - (t : ℝ) / 2) / (1 - (t : ℝ) / 2))) := rfl

private theorem movedLeftPath_at_left {f : C(X, Z)} {g : C(Y, Z)} (L : C(X, C(I, X)))
    (hL : ∀ x, L x 0 = x) (t : I) (q : PathHomotopyPullback f g) :
    movedLeftPath L hL (t, q) 0 = f (L q.val.1.1 t) := by
  rw [movedLeftPath_apply, show ((0 : I) : ℝ) = 0 from rfl, ite_eq_left (by have := t.property.1; positivity)]
  simp only [mul_zero, sub_zero, intervalClamp_coe]

private theorem movedLeftPath_at_right {f : C(X, Z)} {g : C(Y, Z)} (L : C(X, C(I, X)))
    (hL : ∀ x, L x 0 = x) (t : I) (q : PathHomotopyPullback f g) :
    movedLeftPath L hL (t, q) 1 = g q.val.1.2 := by
  have ht : (t : ℝ) ≤ 1 := t.property.2
  rw [movedLeftPath_apply, show ((1 : I) : ℝ) = 1 from rfl, ite_eq_right (by linarith),
    div_self (by linarith), intervalClamp_one, q.property.2]

private theorem movedLeftPath_time_zero {f : C(X, Z)} {g : C(Y, Z)} (L : C(X, C(I, X)))
    (hL : ∀ x, L x 0 = x) (q : PathHomotopyPullback f g) :
    movedLeftPath L hL (0, q) = q.val.2 := by
  ext s
  rw [movedLeftPath_apply, show ((0 : I) : ℝ) = 0 from rfl, zero_div]
  split
  · rename_i hs
    have e : s = 0 := Subtype.ext (le_antisymm hs s.property.1)
    subst s
    simpa [intervalClamp_zero, hL] using q.property.1.symm
  · simp [intervalClamp_coe]

private def changeLeft {A B : TopCat.{u}} (j : A ⟶ B) (f : C(B, Z)) (g : C(Y, Z)) :
    C(PathHomotopyPullback (f.comp j.hom) g, PathHomotopyPullback f g) :=
  pathPullbackMap j.hom (ContinuousMap.id Y) (ContinuousMap.id Z)
    (ContinuousMap.id_comp _) (by rw [ContinuousMap.id_comp, ContinuousMap.comp_id])

private theorem weak_changeLeft {A B : TopCat.{u}} {j : A ⟶ B}
    (d : DeformationRetraction j) (f : C(B, Z)) (g : C(Y, Z)) :
    IsWeakEquivalence (changeLeft j f g) := by
  let L := (DeformationRetraction.paths d).hom
  let r := (DeformationRetraction.retraction d).hom
  let L₀ : ∀ x, L x 0 = x := DeformationRetraction.start d
  let M := movedLeftPath (f := f) (g := g) L L₀
  let J := changeLeft j f g
  let Q := PathHomotopyPullback (f.comp j.hom) g
  let Q' := PathHomotopyPullback f g
  have hjr (x : A) : r (j x) = x := CategoryTheory.congr_fun (DeformationRetraction.section_eq d) x
  let R : C(Q', Q) :=
    ⟨fun q => ⟨((r q.val.1.1, q.val.1.2), M (1, q)),
      (movedLeftPath_at_left L L₀ 1 q).trans (congrArg f (DeformationRetraction.finish d _)),
      movedLeftPath_at_right L L₀ 1 q⟩,
      (((r.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)).comp continuous_subtype_val |>.prodMk
        (M.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  apply weak_of_homotopyInverse
  refine ⟨R, ?_, ?_⟩
  · apply Nonempty.intro
    let K : C(I × Q, Q) :=
      ⟨fun z => ⟨(z.2.val.1, M (z.1, J z.2)),
        (movedLeftPath_at_left L L₀ z.1 (J z.2)).trans
          (congrArg f (DeformationRetraction.fixed d _ _)),
        movedLeftPath_at_right L L₀ z.1 (J z.2)⟩,
        (((continuous_fst.comp continuous_subtype_val).comp continuous_snd).prodMk
          (M.continuous.comp (continuous_fst.prodMk (J.continuous.comp continuous_snd)))).subtype_mk _⟩
    refine ContinuousMap.Homotopy.symm ⟨K, ?_, ?_⟩
    · intro q
      apply Subtype.ext
      change (q.val.1, M (0, J q)) = q.val
      rw [movedLeftPath_time_zero]
      rfl
    · intro q
      apply Subtype.ext
      exact Prod.ext (Prod.ext (hjr q.val.1.1).symm rfl) rfl
  · apply Nonempty.intro
    let H : C(I × Q', Q') :=
      ⟨fun z => ⟨((L z.2.val.1.1 z.1, z.2.val.1.2), M z),
        movedLeftPath_at_left L L₀ z.1 z.2, movedLeftPath_at_right L L₀ z.1 z.2⟩,
        ((continuous_eval.comp
            ((L.continuous.comp ((continuous_fst.comp continuous_fst).comp
              (continuous_subtype_val.comp continuous_snd))).prodMk continuous_fst)).prodMk
          ((continuous_snd.comp continuous_fst).comp
              (continuous_subtype_val.comp continuous_snd)) |>.prodMk M.continuous).subtype_mk _⟩
    refine ContinuousMap.Homotopy.symm ⟨H, ?_, ?_⟩
    · intro q
      apply Subtype.ext
      exact Prod.ext (Prod.ext (L₀ _) rfl) (movedLeftPath_time_zero L L₀ q)
    · intro q
      apply Subtype.ext
      exact Prod.ext (Prod.ext (DeformationRetraction.finish d _) rfl) rfl

private def flipPathPullback (f : C(X, Z)) (g : C(Y, Z)) :
    PathHomotopyPullback f g ≃ₜ PathHomotopyPullback g f where
  toFun q := ⟨((q.val.1.2, q.val.1.1),
    q.val.2.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩),
    by simpa using q.property.2, by simpa using q.property.1⟩
  invFun q := ⟨((q.val.1.2, q.val.1.1),
    q.val.2.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩),
    by simpa using q.property.2, by simpa using q.property.1⟩
  left_inv q := by
    apply Subtype.ext
    refine Prod.ext rfl (ContinuousMap.ext (fun t => ?_))
    change q.val.2 (unitInterval.symm (unitInterval.symm t)) = q.val.2 t
    rw [unitInterval.symm_symm]
  right_inv q := by
    apply Subtype.ext
    refine Prod.ext rfl (ContinuousMap.ext (fun t => ?_))
    change q.val.2 (unitInterval.symm (unitInterval.symm t)) = q.val.2 t
    rw [unitInterval.symm_symm]
  continuous_toFun :=
    (((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_fst)).prodMk
      ((ContinuousMap.continuous_precomp ⟨unitInterval.symm, unitInterval.continuous_symm⟩).comp
        continuous_snd)).comp continuous_subtype_val |>.subtype_mk _
  continuous_invFun :=
    (((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_fst)).prodMk
      ((ContinuousMap.continuous_precomp ⟨unitInterval.symm, unitInterval.continuous_symm⟩).comp
        continuous_snd)).comp continuous_subtype_val |>.subtype_mk _

private def changeRight {A B : TopCat.{u}} (j : A ⟶ B) (f : C(X, Z)) (g : C(B, Z)) :
    C(PathHomotopyPullback f (g.comp j.hom), PathHomotopyPullback f g) :=
  pathPullbackMap (ContinuousMap.id X) j.hom (ContinuousMap.id Z)
    (by rw [ContinuousMap.id_comp, ContinuousMap.comp_id]) (ContinuousMap.id_comp _)

private theorem weak_changeRight {A B : TopCat.{u}} {j : A ⟶ B}
    (d : DeformationRetraction j) (f : C(X, Z)) (g : C(B, Z)) :
    IsWeakEquivalence (changeRight j f g) := by
  let e := flipPathPullback f (g.comp j.hom)
  let e' := flipPathPullback g f
  let a := changeLeft j g f
  let e₁ : C(PathHomotopyPullback f (g.comp j.hom),
      PathHomotopyPullback (g.comp j.hom) f) := e
  let e₂ : C(PathHomotopyPullback g f, PathHomotopyPullback f g) := e'
  have eq : changeRight j f g = e₂.comp (a.comp e₁) := by
    ext q : 1
    apply Subtype.ext
    refine Prod.ext rfl (ContinuousMap.ext (fun t => ?_))
    change q.val.2 t = q.val.2 (unitInterval.symm (unitInterval.symm t))
    rw [unitInterval.symm_symm]
  rw [eq]
  exact (whiteheadCompatibility _).mpr (weakHomotopyEquivalence_comp _ _
    (weakHomotopyEquivalence_comp _ _ (homeomorph_weakHomotopyEquivalence e)
      ((whiteheadCompatibility _).mp (weak_changeLeft d g f)))
    (homeomorph_weakHomotopyEquivalence e'))

private def changeBase {A B : TopCat.{u}} (j : A ⟶ B) (f : C(X, A)) (g : C(Y, A)) :
    C(PathHomotopyPullback f g, PathHomotopyPullback (j.hom.comp f) (j.hom.comp g)) :=
  pathPullbackMap (ContinuousMap.id X) (ContinuousMap.id Y) j.hom
    (ContinuousMap.comp_id _).symm (ContinuousMap.comp_id _).symm

private theorem weak_changeBase {A B : TopCat.{u}} {j : A ⟶ B}
    (d : DeformationRetraction j) (f : C(X, A)) (g : C(Y, A)) :
    IsWeakEquivalence (changeBase j f g) := by
  let Q := PathHomotopyPullback f g
  let Q' := PathHomotopyPullback (j.hom.comp f) (j.hom.comp g)
  let r := (DeformationRetraction.retraction d).hom
  let L := (DeformationRetraction.paths d).hom
  let J := changeBase j f g
  have hr (x : A) : r (j x) = x := CategoryTheory.congr_fun (DeformationRetraction.section_eq d) x
  let R : C(Q', Q) :=
    ⟨fun q => ⟨(q.val.1, r.comp q.val.2), (congrArg r q.property.1).trans (hr _),
        (congrArg r q.property.2).trans (hr _)⟩,
      (continuous_fst.prodMk ((ContinuousMap.continuous_postcomp r).comp continuous_snd)).comp
        continuous_subtype_val |>.subtype_mk _⟩
  have hR : Function.LeftInverse R J := by
    intro q
    apply Subtype.ext
    exact Prod.ext rfl (ContinuousMap.ext (fun t => hr (q.val.2 t)))
  let M : C(I × Q', C(I, B)) :=
    (⟨fun q : (I × Q') × I => L (q.1.2.val.2 q.2) q.1.1,
      continuous_eval.comp ((L.continuous.comp (continuous_eval.comp
        (((continuous_snd.comp continuous_subtype_val).comp (continuous_snd.comp continuous_fst)).prodMk
          continuous_snd))).prodMk (continuous_fst.comp continuous_fst))⟩ :
          C((I × Q') × I, B)).curry
  let H : C(I × Q', Q') :=
    ⟨fun z => ⟨(z.2.val.1, M z),
      (congrArg (fun v => L v z.1) z.2.property.1).trans (DeformationRetraction.fixed d _ _),
      (congrArg (fun v => L v z.1) z.2.property.2).trans (DeformationRetraction.fixed d _ _)⟩,
      (((continuous_fst.comp continuous_subtype_val).comp continuous_snd).prodMk
        M.continuous).subtype_mk _⟩
  have hH : (ContinuousMap.id Q').Homotopy (J.comp R) :=
    ⟨H, fun q => Subtype.ext (Prod.ext rfl (ContinuousMap.ext (fun _ =>
      DeformationRetraction.start d _))),
      fun q => Subtype.ext (Prod.ext rfl (ContinuousMap.ext (fun _ =>
        DeformationRetraction.finish d _)))⟩
  exact (whiteheadCompatibility _).mpr (weakHomotopyEquivalence_of_comp J R
    (weakHomotopyEquivalence_of_deformation R J hR hH)
    (by
      have e : R.comp J = ContinuousMap.id Q := ContinuousMap.ext (fun q => hR q)
      rw [e]
      exact homeomorph_weakHomotopyEquivalence (Homeomorph.refl _)))

private def relabelPathPullback {f f' : C(X, Z)} {g g' : C(Y, Z)}
    (hf : f = f') (hg : g = g') : PathHomotopyPullback f g ≃ₜ PathHomotopyPullback f' g' where
  toFun q := ⟨q.val, hf ▸ q.property.1, hg ▸ q.property.2⟩
  invFun q := ⟨q.val, hf.symm ▸ q.property.1, hg.symm ▸ q.property.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

private theorem weak_pathPullbackMap
    {A A' B B' D D' : TopCat.{u}} {a : A ⟶ A'} {b : B ⟶ B'} {c : D ⟶ D'}
    (da : DeformationRetraction a) (db : DeformationRetraction b) (dc : DeformationRetraction c)
    {f : C(A, D)} {g : C(B, D)} {f' : C(A', D')} {g' : C(B', D')}
    (hf : c.hom.comp f = f'.comp a.hom) (hg : c.hom.comp g = g'.comp b.hom) :
    IsWeakEquivalence (pathPullbackMap a.hom b.hom c.hom hf hg) := by
  let C := changeBase c f g
  let e := relabelPathPullback hf hg
  let L := changeLeft a f' (g'.comp b.hom)
  let R := changeRight b f' g'
  have e₀ : pathPullbackMap a.hom b.hom c.hom hf hg =
      R.comp (L.comp ((e : C(_, _)).comp C)) := by
    apply ContinuousMap.ext
    intro q
    apply Subtype.ext
    rfl
  rw [e₀]
  apply (whiteheadCompatibility _).mpr
  exact weakHomotopyEquivalence_comp _ _
    (weakHomotopyEquivalence_comp _ _
      (weakHomotopyEquivalence_comp _ _ ((whiteheadCompatibility _).mp (weak_changeBase dc f g))
        (homeomorph_weakHomotopyEquivalence e))
      ((whiteheadCompatibility _).mp (weak_changeLeft da f' (g'.comp b.hom))))
    ((whiteheadCompatibility _).mp (weak_changeRight db f' g'))

end PathPullbacks

section Comparison

open KanHomotopyPullbackSpec
open KTheoryFoundations.Homotopy

private theorem realizedSquare {X Y Z W : SSet.{u}} {a : X ⟶ Y} {b : X ⟶ Z}
    {c : Y ⟶ W} {d : Z ⟶ W} (h : a ≫ c = b ≫ d) :
    (realization.map c).hom.comp (realization.map a).hom =
      (realization.map d).hom.comp (realization.map b).hom := by
  have he := congrArg realization.map h
  rw [Functor.map_comp, Functor.map_comp] at he
  exact congrArg TopCat.Hom.hom he

private theorem comparison_naturality
    {X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
    (hf : f ≫ c = a ≫ f') (hg : g ≫ c = b ≫ g')
    (k : pullback f g ⟶ pullback f' g')
    (hfst : k ≫ pullback.fst f' g' = pullback.fst f g ≫ a)
    (hsnd : k ≫ pullback.snd f' g' = pullback.snd f g ≫ b) :
    (pathPullbackMap (realization.map a).hom (realization.map b).hom
      (realization.map c).hom (realizedSquare hf) (realizedSquare hg)).comp
      (kanPullbackComparison f g) =
        (kanPullbackComparison f' g').comp (realization.map k).hom := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  have hx := DFunLike.congr_fun (realizedSquare hfst) x
  have hy := DFunLike.congr_fun (realizedSquare hsnd) x
  have hz := DFunLike.congr_fun (realizedSquare hf) (realization.map (pullback.fst f g) x)
  refine Prod.ext (Prod.ext hx.symm hy.symm) (ContinuousMap.ext (fun _ => ?_))
  change (realization.map c).hom ((realization.map f).hom
      ((realization.map (pullback.fst f g)).hom x)) =
    (realization.map f').hom ((realization.map (pullback.fst f' g')).hom ((realization.map k).hom x))
  exact hz.trans (congrArg _ hx.symm)

open private mono_cocone_of_sequence from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.RealizedHornAttachments
open private exSequence_map_mono exSequenceCoconeIsColimit
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.KanReplacement

private theorem exInfinityUnit_mono (X : SSet.{u}) : Mono (exInfinityUnit.app X) :=
  mono_cocone_of_sequence (exSequenceCoconeIsColimit exUnit X)
    (fun _ _ a => exSequence_map_mono X a) 0

private theorem exInfinityUnit_weak (X : SSet.{u}) : RealizedWeak (exInfinityUnit.app X) :=
  exInfinityUnitWeakEquivalence_of_exUnitWeakEquivalence exUnitWeakEquivalence X

private theorem comparison_of_fibration (hKan : kanPullbackWeakEquivalence.{u})
    {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) [Fibration g] :
    IsWeakEquivalence (kanPullbackComparison f g) := by
  let E := exInfinity.{u}
  let j := exInfinityUnit.{u}
  let : PreservesFiniteLimits E := exInfinityPreservesFiniteLimits
  let : SSet.KanComplex (E.obj X) := exInfinityKan X
  let : SSet.KanComplex (E.obj Y) := exInfinityKan Y
  let : SSet.KanComplex (E.obj Z) := exInfinityKan Z
  let : Fibration (E.map g) := exInfinityPreservesFibrations g inferInstance
  let k := j.app (pullback f g) ≫ (PreservesPullback.iso E f g).hom
  have hk : RealizedWeak k :=
    realizedWeak_comp (exInfinityUnit_weak _) (realizedWeak_iso (PreservesPullback.iso E f g).hom)
  have hx : k ≫ pullback.fst (E.map f) (E.map g) = pullback.fst f g ≫ j.app X := by
    simp only [k, Category.assoc, PreservesPullback.iso_hom_fst]
    exact (j.naturality (pullback.fst f g)).symm
  have hy : k ≫ pullback.snd (E.map f) (E.map g) = pullback.snd f g ≫ j.app Y := by
    simp only [k, Category.assoc, PreservesPullback.iso_hom_snd]
    exact (j.naturality (pullback.snd f g)).symm
  have hf : f ≫ j.app Z = j.app X ≫ E.map f := j.naturality f
  have hg : g ≫ j.app Z = j.app Y ≫ E.map g := j.naturality g
  let M := pathPullbackMap (realization.map (j.app X)).hom (realization.map (j.app Y)).hom
    (realization.map (j.app Z)).hom (realizedSquare hf) (realizedSquare hg)
  have : Mono (j.app X) := exInfinityUnit_mono X
  have : Mono (j.app Y) := exInfinityUnit_mono Y
  have : Mono (j.app Z) := exInfinityUnit_mono Z
  have hM : IsWeakEquivalence M :=
    weak_pathPullbackMap (realizedMonoDeformation (j.app X) (exInfinityUnit_weak X)).some
      (realizedMonoDeformation (j.app Y) (exInfinityUnit_weak Y)).some
      (realizedMonoDeformation (j.app Z) (exInfinityUnit_weak Z)).some
      (realizedSquare hf) (realizedSquare hg)
  apply (whiteheadCompatibility _).mpr
  apply weakHomotopyEquivalence_of_comp _ M ((whiteheadCompatibility _).mp hM)
  rw [show M.comp (kanPullbackComparison f g) = _ from comparison_naturality hf hg k hx hy]
  exact weakHomotopyEquivalence_comp _ _ ((whiteheadCompatibility _).mp hk)
    ((whiteheadCompatibility _).mp (hKan (E.map f) (E.map g)))

private theorem comparison_at_vertexMap
    (hKan : kanPullbackWeakEquivalence.{u}) {P S : SSet.{u}} (p : P ⟶ S)
    (h : ∀ (m n : ℕ) (a : (Δ[n] : SSet.{u}) ⟶ S) (θ : ⦋m⦌ ⟶ ⦋n⦌),
      RealizedWeak (SimplicialFiberCriterionSpec.simplexFiberMap p a θ))
    (s : (Δ[0] : SSet.{u}) ⟶ S) : IsWeakEquivalence (kanPullbackComparison p s) := by
  obtain ⟨Y, i, q, hi, hF, hSeq⟩ := factorThroughKanFibration s
  have : Fibration q := hF
  have hq := comparison_of_fibration hKan p q
  let k := pullbackMap p i hi
  have hk : RealizedWeak k := by
    have H (s' : (Δ[0] : SSet.{u}) ⟶ S) (e : i ≫ q = s') :
        RealizedWeak (pullbackMap p i e) := by
      subst s'
      exact pulledSequentialWeak h i q hSeq
    exact H s hi
  have hf : p ≫ 𝟙 S = 𝟙 P ≫ p := by simp
  have hg : s ≫ 𝟙 S = i ≫ q := (Category.comp_id _).trans hi.symm
  let M := pathPullbackMap (realization.map (𝟙 P)).hom (realization.map i).hom
    (realization.map (𝟙 S)).hom (realizedSquare hf) (realizedSquare hg)
  have hMono : Mono i := by
    open MorphismProperty in
    have hm : (coproducts.{u} J).pushouts ≤ monomorphisms SSet.{u} :=
      pushouts_le_iff.mpr (coproducts_le_iff.mpr J_le_monomorphisms)
    let : IsStableUnderTransfiniteComposition.{u} (monomorphisms SSet.{u}) := inferInstance
    let : IsStableUnderTransfiniteComposition.{0} (monomorphisms SSet.{u}) :=
      IsStableUnderTransfiniteComposition.shrink₀ _
    obtain ⟨seq⟩ := hSeq
    exact (monomorphisms.iff _).mp
      ((monomorphisms SSet.{u}).transfiniteCompositionsOfShape_le _ _ ⟨seq.ofLE hm⟩)
  have hiWeak : RealizedWeak i :=
    weakEquivalence_realizedHornAttachments (by
      intro n j
      obtain ⟨r, hr, ⟨H⟩⟩ := realizedHorn_deformationRetraction n j
      exact ⟨r, hr, H.toHomotopy, fun t x => H.eq_fst t ⟨x, rfl⟩⟩) i hSeq
  have hM : IsWeakEquivalence M :=
    weak_pathPullbackMap (realizedMonoDeformation (𝟙 P) (realizedWeak_iso _)).some
      (realizedMonoDeformation i hiWeak).some
      (realizedMonoDeformation (𝟙 S) (realizedWeak_iso _)).some
      (realizedSquare hf) (realizedSquare hg)
  have hx : k ≫ pullback.fst p q = pullback.fst p s ≫ 𝟙 P :=
    (pullbackMap_fst p i hi).trans (Category.comp_id _).symm
  have hy : k ≫ pullback.snd p q = pullback.snd p s ≫ i := pullbackMap_snd p i hi
  apply (whiteheadCompatibility _).mpr
  apply weakHomotopyEquivalence_of_comp _ M ((whiteheadCompatibility _).mp hM)
  rw [show M.comp (kanPullbackComparison p s) = _ from comparison_naturality hf hg k hx hy]
  exact weakHomotopyEquivalence_comp _ _ ((whiteheadCompatibility _).mp hk)
    ((whiteheadCompatibility _).mp hq)

private def vertexPathPullbackHomeomorph {P S : SSet.{u}} (p : P ⟶ S) (s : S _⦋0⦌) :
    PathHomotopyPullback (realization.map p).hom
      (realization.map (SSet.yonedaEquiv.symm s)).hom ≃ₜ
      HomotopyFiber (realization.map p).hom (vertex s) where
  toFun q := ⟨(q.val.1.1, q.val.2), q.property.1,
    q.property.2.trans (congrArg (realization.map (SSet.yonedaEquiv.symm s)).hom
      (Subsingleton.elim _ default))⟩
  invFun q := ⟨((q.val.1, default), q.val.2), q.property.1, q.property.2⟩
  left_inv _ := Subtype.ext (Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) rfl)
  right_inv _ := Subtype.ext rfl
  continuous_toFun :=
    (((continuous_fst.comp continuous_fst).prodMk continuous_snd).comp
      continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (((continuous_fst.prodMk continuous_const).prodMk continuous_snd).comp
      continuous_subtype_val).subtype_mk _

private theorem vertexFiberComparison_eq {P S : SSet.{u}} (p : P ⟶ S) (s : S _⦋0⦌) :
    SimplicialFiberCriterionSpec.vertexFiberComparison p s =
      (vertexPathPullbackHomeomorph p s : C(_, _)).comp
        (kanPullbackComparison p (SSet.yonedaEquiv.symm s)) := by
  apply ContinuousMap.ext
  intro q
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply ContinuousMap.ext
    intro t
    change vertex s = realization.map p
      (realization.map (pullback.fst p (SSet.yonedaEquiv.symm s)) q)
    exact (SimplicialFiberCriterionSpec.vertexFiberComparison p s q).property.1

end Comparison

/-- The simplexwise criterion, conditional on the frozen Kan pullback and
singular-realization comparison interfaces. The Kan comparison already targets
the topological path pullback, so the counit need not be applied separately. -/
theorem simplicialFiberCriterion_conditional
    (hKan : KanHomotopyPullbackSpec.kanPullbackWeakEquivalence.{u})
    (_hSing : KanHomotopyPullbackSpec.singularRealizationWeakEquivalence.{u}) :
    SimplicialFiberCriterionSpec.simplicialFiberCriterion.{u} := by
  intro P S p h s
  rw [vertexFiberComparison_eq]
  exact (whiteheadCompatibility _).mpr (weakHomotopyEquivalence_comp _ _
    ((whiteheadCompatibility _).mp (comparison_at_vertexMap hKan p h (SSet.yonedaEquiv.symm s)))
    (homeomorph_weakHomotopyEquivalence (vertexPathPullbackHomeomorph p s)))

end KTheoryFoundations.SimplicialFiberCriterion

universe v8_closure_96710273d4b3535c_u0
theorem _root_.«KTheoryFoundations».«SimplicialFiberCriterion».«simplicialFiberCriterion» : _root_.«KTheoryFoundations».«SimplicialFiberCriterionSpec».«simplicialFiberCriterion».{v8_closure_96710273d4b3535c_u0} :=
  @_root_.«KTheoryFoundations».«SimplicialFiberCriterion».«simplicialFiberCriterion_conditional».{v8_closure_96710273d4b3535c_u0} (@_root_.«KTheoryFoundations».«KanHomotopyPullback».«kanPullbackWeakEquivalence».{v8_closure_96710273d4b3535c_u0}) (@_root_.«KTheoryFoundations».«KanHomotopyPullback».«singularRealizationWeakEquivalence».{v8_closure_96710273d4b3535c_u0})
