import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableCoefficients_MappingTower
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopyExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits
open JointGeometry.Spectra.Specs

universe u v

namespace JointGeometry.StableCoefficients

open scoped DirectSum in
/-- In a tower dual to a direct system of vector spaces, the difference map
on the product is onto. There is no finite-dimensionality hypothesis. -/
theorem dualTowerDifference_surjective
    (K : Type) [Field K] (V : ℕ → Type u) [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    (t : ∀ n, V n →ₗ[K] V (n + 1)) :
    Function.Surjective (fun a : ∀ n, V n →ₗ[K] K =>
      fun n => a n - (a (n + 1)).comp (t n)) := by
  let W := ⨁ n, V n
  let ι : ∀ n, V n →ₗ[K] W := DirectSum.lof K ℕ V
  let p : ∀ n, W →ₗ[K] V n := DirectSum.component K ℕ V
  let shift : W →ₗ[K] W := DirectSum.toModule K ℕ W fun n => (ι (n + 1)).comp (t n)
  have shift_ι (n : ℕ) (x : V n) : shift (ι n x) = ι (n + 1) (t n x) :=
    DirectSum.toModule_lof K n x
  have shift_zero (x : W) : p 0 (shift x) = 0 := by
    have he : (p 0).comp shift = 0 := by
      apply DirectSum.linearMap_ext
      intro n
      ext y
      change p 0 (shift (ι n y)) = 0
      rw [shift_ι]
      dsimp only [p, ι]
      rw [DirectSum.component.of K]
      exact dite_eq_right (Nat.succ_ne_zero n)
    exact LinearMap.congr_fun he x
  have shift_succ (n : ℕ) (x : W) : p (n + 1) (shift x) = t n (p n x) := by
    have he : (p (n + 1)).comp shift = (t n).comp (p n) := by
      apply DirectSum.linearMap_ext
      intro j
      ext y
      change p (n + 1) (shift (ι j y)) = t n (p n (ι j y))
      rw [shift_ι]
      by_cases h : j = n
      · subst j
        dsimp only [p, ι]
        rw [DirectSum.component.lof_self K, DirectSum.component.lof_self K]
      · have hs : j + 1 ≠ n + 1 := by omega
        dsimp only [p, ι]
        rw [DirectSum.component.of K, DirectSum.component.of K, dite_eq_right hs,
          dite_eq_right h, map_zero]
    exact LinearMap.congr_fun he x
  let d : W →ₗ[K] W := LinearMap.id - shift
  have hd : Function.Injective d := by
    apply (injective_iff_map_eq_zero d).mpr
    intro x hx
    have he : x = shift x := sub_eq_zero.mp hx
    apply DirectSum.ext_component K
    change ∀ n, p n x = p n 0
    intro n
    rw [map_zero]
    induction n with
    | zero => exact (congrArg (p 0) he).trans (shift_zero x)
    | succ n ih =>
      exact (congrArg (p (n + 1)) he).trans (by rw [shift_succ, ih, map_zero])
  intro b
  let b' : W →ₗ[K] K := DirectSum.toModule K ℕ K b
  let f : LinearMap.range d →ₗ[K] K := b'.comp (LinearEquiv.ofInjective d hd).symm.toLinearMap
  obtain ⟨L, hL⟩ := f.exists_extend
  refine ⟨fun n => L.comp (ι n), ?_⟩
  funext n
  ext x
  have he : L (d (ι n x)) = b n x := by
    have hh := LinearMap.congr_fun hL ((LinearEquiv.ofInjective d hd) (ι n x))
    change L (d (ι n x)) = b' ((LinearEquiv.ofInjective d hd).symm
      ((LinearEquiv.ofInjective d hd) (ι n x))) at hh
    rw [LinearEquiv.symm_apply_apply] at hh
    exact hh.trans (DirectSum.toModule_lof K n x)
  change L (ι n x) - L (ι (n + 1) (t n x)) = b n x
  change L (ι n x - shift (ι n x)) = b n x at he
  simpa only [map_sub, shift_ι] using he

section StageClasses

open scoped unitInterval
open SpaceCofibers.Specs

/-- Extend a based homotopy along a parametrized CW subcomplex. -/
private theorem extendBasedHomotopy
    {U V W : BasedSpace.{u}} {X : BasedCW.{u}} (A : BasedPair X)
    (e : U ≃ₜ subspace A) (j : X.toBasedSpace ≃ₜ V)
    (i : BasedMap U V) (hi : ∀ x, i x = j (e x).val)
    (f : BasedMap V W) (g : BasedMap U W)
    (H : (f.comp i).hom.HomotopyRel g.hom {U.point}) :
    ∃ f' : BasedMap V W, f.hom.HomotopicRel f'.hom {V.point} ∧ f'.comp i = g := by
  let := SpaceCofibers.cwStructure X
  let B := SpaceCofibers.toP202Subcomplex X A.subcomplex
  have hB : B.carrier = (A.subcomplex : Set X.toBasedSpace) :=
    SpaceCofibers.toP202Subcomplex_carrier X A.subcomplex
  let a : B ≃ₜ subspace A := Homeomorph.setCongr hB
  let k : B ≃ₜ U := a.trans e.symm
  have hk (x : B) : i (k x) = j x.val := by
    rw [hi]
    change j (e (e.symm (a x))).val = _
    rw [e.apply_symm_apply]
    rfl
  let F : C(X.toBasedSpace, W) := f.hom.comp ⟨j, j.continuous⟩
  let G : C(B, W) := g.hom.comp ⟨k, k.continuous⟩
  let H' : (F.comp (P202Specs.Topology.HomotopyExtension.subcomplexInclusion B)).Homotopy G :=
    { toFun := fun p => H (p.1, k p.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk (k.continuous.comp continuous_snd))
      map_zero_left := fun x => by
        rw [H.apply_zero]
        exact congrArg f (hk x)
      map_one_left := fun x => H.apply_one (k x) }
  obtain ⟨T, L, hL⟩ := P202.Topology.cwHomotopyExtension X.toBasedSpace W B F G H'
  have hfix (s : I) (x : U) : L (s, j.symm (i x)) = H (s, x) := by
    have hh := hL s (k.symm x)
    change L (s, (k.symm x).val) = H (s, k (k.symm x)) at hh
    rw [k.apply_symm_apply] at hh
    have he := hk (k.symm x)
    rw [k.apply_symm_apply] at he
    rw [he, j.symm_apply_apply]
    exact hh
  have hpt (s : I) : L (s, j.symm V.point) = W.point := by
    have he := hfix s U.point
    rw [i.point_eq, H.eq_fst s (Set.mem_singleton _)] at he
    exact he.trans (f.comp i).point_eq
  let f' : BasedMap V W :=
    ⟨T.comp ⟨j.symm, j.symm.continuous⟩, (L.apply_one (j.symm V.point)).symm.trans (hpt 1)⟩
  refine ⟨f', ⟨{
    toFun := fun p => L (p.1, j.symm p.2)
    continuous_toFun := L.continuous.comp (continuous_fst.prodMk
      (j.symm.continuous.comp continuous_snd))
    map_zero_left := fun x => by
      rw [L.apply_zero]
      change f (j (j.symm x)) = f x
      rw [j.apply_symm_apply]
    map_one_left := fun x => L.apply_one (j.symm x)
    prop' := fun s x hx => by
      rw [Set.mem_singleton_iff.mp hx]
      exact (hpt s).trans f.point_eq.symm }⟩, ?_⟩
  apply BasedMap.ext
  intro x
  exact (L.apply_one (j.symm (i x))).symm.trans ((hfix 1 x).trans (H.apply_one x))

open private extendSuspensionHomotopy from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

/-- Compatible based stage classes on a CW spectrum admit a strict representative.
At each step, the prescribed homotopy on the suspended preceding stage
extends across the next CW stage. -/
theorem realizeCompatibleStageMaps {E F : Spectrum.{u}}
    (hE : CWReplacement.Specs.HasCWStructure E)
    (g : ∀ n, BasedMap (E.stage n) (F.stage n))
    (hg : ∀ n, ((g (n+1)).comp (E.structureMap n)).hom.HomotopicRel
      ((F.structureMap n).comp (suspMap (g n))).hom {(suspension (E.stage n)).point}) :
    ∃ f : E ⟶ F, ∀ n, (g n).hom.HomotopicRel (f.level n).hom {(E.stage n).point} := by
  obtain ⟨X, e, _, hs, _⟩ := hE
  let Candidate (n : ℕ) := {a : BasedMap (E.stage n) (F.stage n) //
    (g n).hom.HomotopicRel a.hom {(E.stage n).point}}
  have step (n : ℕ) (a : Candidate n) :
      ∃ b : Candidate (n+1), b.val.comp (E.structureMap n) =
        (F.structureMap n).comp (suspMap a.val) := by
    obtain ⟨A, i, hi⟩ := hs n
    obtain ⟨H⟩ := a.property
    obtain ⟨b, hb, he⟩ := extendBasedHomotopy A i (e (n+1)) (E.structureMap n) hi
      (g (n+1)) ((F.structureMap n).comp (suspMap a.val))
      (Classical.choice ((hg n).trans ⟨extendSuspensionHomotopy H (F.structureMap n)⟩))
    exact ⟨⟨b, hb⟩, he⟩
  let a : (n : ℕ) → Candidate n :=
    fun n => n.rec ⟨g 0, ContinuousMap.HomotopicRel.refl _⟩
      (fun k x => Classical.choose (step k x))
  let f : E ⟶ F :=
    { level := fun n => (a n).val
      commute := fun n t x =>
        DFunLike.congr_fun (congrArg BasedMap.hom (Classical.choose_spec (step n (a n))))
          (suspMk (E.stage n) t x) }
  exact ⟨f, fun n => (a n).property⟩

open CWReplacement.Specs in
/-- Evaluation of a localized map on stage homotopy classes, using a CW
source and an omega-spectrum target. -/
def localizedStageClass {E F : ConvenientSpectrum.{u}}
    (hE : HasCWStructure E.obj) (hF : IsOmegaSpectrum F.obj)
    (a : stableMap E F) (n : ℕ) : basedHomotopyClasses (E.obj.stage n) (F.obj.stage n) :=
  Quotient.mk _ ((Classical.choose ((StableModels.cwOmegaMaps E F hE hF).1 a)).hom.level n)

open CWReplacement.Specs in
theorem localizedStageClass_map {E F : ConvenientSpectrum.{u}}
    (hE : HasCWStructure E.obj) (hF : IsOmegaSpectrum F.obj)
    (f : E ⟶ F) (n : ℕ) :
    localizedStageClass hE hF (stableLocalization.map f) n = Quotient.mk _ (f.hom.level n) := by
  let compare := StableModels.cwOmegaMaps E F hE hF
  obtain ⟨H⟩ := (compare.2 (Classical.choose (compare.1 (stableLocalization.map f))) f).mp
    (Classical.choose_spec (compare.1 (stableLocalization.map f)))
  exact Quotient.sound ⟨H.level n⟩

open CWReplacement.Specs in
theorem localizedStageClass_natural {A E F : ConvenientSpectrum.{u}}
    (hA : HasCWStructure A.obj) (hE : HasCWStructure E.obj) (hF : IsOmegaSpectrum F.obj)
    (f : A ⟶ E) (a : stableMap E F) (n : ℕ) :
    ∃ g : BasedMap (E.obj.stage n) (F.obj.stage n),
      localizedStageClass hE hF a n = Quotient.mk _ g ∧
      localizedStageClass hA hF (stableLocalization.map f ≫ a) n =
        Quotient.mk _ (g.comp (f.hom.level n)) := by
  obtain ⟨l, rfl⟩ := (StableModels.cwOmegaMaps E F hE hF).1 a
  refine ⟨l.hom.level n, localizedStageClass_map hE hF l n, ?_⟩
  change localizedStageClass hA hF (stableLocalization.map f ≫ stableLocalization.map l) n = _
  exact (congrArg (fun a => localizedStageClass hA hF a n)
    (stableLocalization.map_comp f l).symm).trans (localizedStageClass_map hA hF (f ≫ l) n)

open CWReplacement.Specs in
theorem localizedStageClass_realizes {E F : ConvenientSpectrum.{u}}
    (hE : HasCWStructure E.obj) (hF : IsOmegaSpectrum F.obj)
    (g : ∀ n, BasedMap (E.obj.stage n) (F.obj.stage n))
    (hg : ∀ n, ((g (n+1)).comp (E.obj.structureMap n)).hom.HomotopicRel
      ((F.obj.structureMap n).comp (suspMap (g n))).hom {(suspension (E.obj.stage n)).point}) :
    ∃ a : stableMap E F, ∀ n, localizedStageClass hE hF a n = Quotient.mk _ (g n) := by
  obtain ⟨f, hf⟩ := realizeCompatibleStageMaps hE g hg
  refine ⟨stableLocalization.map ⟨f⟩, fun n => ?_⟩
  exact (localizedStageClass_map hE hF ⟨f⟩ n).trans (Quotient.sound (hf n).symm)

open Set P202.Cellular in
/-- Lift a deformation of the homotopy on a CW subcomplex while fixing the
two endpoint maps of the homotopy on the whole CW space. -/
theorem extendCylinderHomotopy {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] (A : Subcomplex X)
    (f : C(I × X, Y)) (g : C(I × A, Y))
    (H : (f.comp ⟨fun p : I × A => (p.1, p.2.val),
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩).Homotopy g)
    (hEnds : ∀ (s t : I) (a : A), t = 0 ∨ t = 1 → H (s, (t, a)) = f (t, a.val)) :
    ∃ G : C(I × X, Y), ∃ L : f.Homotopy G,
      (∀ (s t : I) (a : A), L (s, (t, a.val)) = H (s, (t, a))) ∧
      ∀ (s t : I) (x : X), t = 0 ∨ t = 1 → L (s, (t, x)) = f (t, x) := by
  classical
  let := P202.Topology.CellularApproximation.Cylinder.cylinderCWStructure X
  obtain ⟨B, hB⟩ := P202.Topology.CellularApproximation.Cylinder.cylinderCW_relativeSubcomplex X A
  let S : Set (I × B) := {p | p.2.val.2 ∈ A.carrier}
  let T : Set (I × B) := {p | p.2.val.1 = 0 ∨ p.2.val.1 = 1}
  have hS : IsClosed S :=
    (P202.Topology.subcomplexClosed A).preimage (continuous_snd.comp
      (continuous_subtype_val.comp continuous_snd))
  have hT : IsClosed T :=
    (isClosed_singleton.union isClosed_singleton).preimage (continuous_fst.comp
      (continuous_subtype_val.comp continuous_snd))
  have hST : S ∪ T = univ := by
    apply eq_univ_of_forall
    intro p
    have hp : p.2.val ∈ cylinderRelativeSet A :=
      Set.mem_of_mem_of_subset p.2.property (le_of_eq hB)
    rcases hp with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  let j (p : I × B) : Y := if h : p ∈ S then H (p.1, (p.2.val.1, ⟨p.2.val.2, h⟩)) else f p.2.val
  have hjS : ContinuousOn j S := by
    rw [continuousOn_iff_continuous_domRestrict]
    let i : S → I × (I × A) := fun p =>
      (p.val.1, (p.val.2.val.1, ⟨p.val.2.val.2, p.property⟩))
    have hi : Continuous i := by
      have hp : Continuous (fun p : S => p.val.2.val) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      exact (continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_fst.comp hp |>.prodMk ((continuous_snd.comp hp).subtype_mk _))
    apply (H.continuous.comp hi).congr
    intro p
    change H (i p) = j p.val
    simp only [j, dite_eq_left p.property]
    rfl
  have jT (p : I × B) (hp : p ∈ T) : j p = f p.2.val := by
    dsimp only [j]
    split
    · exact hEnds _ _ _ hp
    · rfl
  have hjT : ContinuousOn j T :=
    (f.continuous.comp (continuous_subtype_val.comp continuous_snd)).continuousOn.congr jT
  have hj : Continuous j :=
    continuousOn_univ.mp (hST ▸ hjS.union_of_isClosed hjT hS hT)
  let gB : C(B, Y) := ⟨fun p => j (1, p),
    hj.comp (continuous_const.prodMk continuous_id)⟩
  let H' : (f.comp (P202Specs.Topology.HomotopyExtension.subcomplexInclusion B)).Homotopy gB :=
    { toFun := j
      continuous_toFun := hj
      map_zero_left := fun p => by
        change j (0, p) = f p.val
        dsimp only [j]
        split
        · exact H.apply_zero _
        · rfl
      map_one_left := fun _ => rfl }
  obtain ⟨G, L, hL⟩ := P202.Topology.cwHomotopyExtension (I × X) Y B f gB H'
  refine ⟨G, L, ?_, ?_⟩
  · intro s t a
    have ha : (t, a.val) ∈ B.carrier := hB.symm ▸ Or.inr (Or.inr a.property)
    have h := hL s ⟨(t, a.val), ha⟩
    exact h.trans (dite_eq_left (show (s, ⟨(t, a.val), ha⟩) ∈ S from a.property))
  · intro s t x ht
    have hx : (t, x) ∈ B.carrier := hB.symm ▸ ht.imp_right Or.inl
    exact (hL s ⟨(t, x), hx⟩).trans (jT _ ht)

/-- The endpoints and basepoint line of the based homotopy cylinder. -/
def basedCylinderBoundary (U : BasedSpace.{u}) : Set (I × U) :=
  {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = U.point}

def basedCylinderMap {U V : BasedSpace.{u}} (i : BasedMap U V) : C(I × U, I × V) :=
  ⟨fun p => (p.1, i p.2), continuous_fst.prodMk (i.hom.continuous.comp continuous_snd)⟩

/-- Extend a deformation of a based homotopy on the given CW subcomplex,
preserving the original endpoint maps on the entire ambient space. -/
theorem rectifyBasedCylinder
    {U V W : BasedSpace.{u}} {X : BasedCW.{u}} (A : BasedPair X)
    (e : U ≃ₜ subspace A) (j : X.toBasedSpace ≃ₜ V)
    (i : BasedMap U V) (hi : ∀ x, i x = j (e x).val)
    {f g : BasedMap V W}
    (h : f.hom.HomotopyRel g.hom {V.point}) (k : C(I × U, W))
    (H : (h.toContinuousMap.comp (basedCylinderMap i)).HomotopyRel k
      (basedCylinderBoundary U)) :
    ∃ h' : f.hom.HomotopyRel g.hom {V.point},
      h.toContinuousMap.HomotopicRel h'.toContinuousMap (basedCylinderBoundary V) ∧
      h'.toContinuousMap.comp (basedCylinderMap i) = k := by
  let := JointGeometry.SpaceCofibers.cwStructure X
  let B := JointGeometry.SpaceCofibers.toP202Subcomplex X A.subcomplex
  have hB : B.carrier = (A.subcomplex : Set X.toBasedSpace) :=
    JointGeometry.SpaceCofibers.toP202Subcomplex_carrier X A.subcomplex
  let c : B ≃ₜ subspace A := Homeomorph.setCongr hB
  let a : B ≃ₜ U := c.trans e.symm
  have ha (x : B) : i (a x) = j x.val := by
    rw [hi]
    change j (e (e.symm (c x))).val = _
    rw [e.apply_symm_apply]
    rfl
  let v : C(I × X.toBasedSpace, I × V) :=
    ⟨fun p => (p.1, j p.2), continuous_fst.prodMk (j.continuous.comp continuous_snd)⟩
  let w : C(I × B, I × U) :=
    ⟨fun p => (p.1, a p.2), continuous_fst.prodMk (a.continuous.comp continuous_snd)⟩
  let f₀ : C(I × X.toBasedSpace, W) := h.toContinuousMap.comp v
  let g₀ : C(I × B, W) := k.comp w
  let H₀ : (f₀.comp ⟨fun p : I × B => (p.1, p.2.val),
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩).Homotopy g₀ :=
    { toFun := fun p => H (p.1, w p.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk
        (w.continuous.comp continuous_snd))
      map_zero_left := fun p => by
        change H (0, w p) = h (p.1, j p.2.val)
        rw [H.apply_zero]
        change h (p.1, i (a p.2)) = _
        rw [ha]
      map_one_left := fun p => H.apply_one (w p) }
  have hEnds (s t : I) (x : B) (ht : t = 0 ∨ t = 1) :
      H₀ (s, (t, x)) = f₀ (t, x.val) := by
    have ht' : w (t, x) ∈ basedCylinderBoundary U := ht.imp_right Or.inl
    change H (s, w (t, x)) = h (t, j x.val)
    rw [H.eq_fst s ht']
    change h (t, i (a x)) = _
    rw [ha]
  obtain ⟨G, L, hSide, hEnd⟩ := extendCylinderHomotopy B f₀ g₀ H₀ hEnds
  have hSide' (s t : I) (x : U) :
      L (s, (t, j.symm (i x))) = H (s, (t, x)) := by
    have he := ha (a.symm x)
    rw [a.apply_symm_apply] at he
    rw [he, j.symm_apply_apply]
    have hh := hSide s t (a.symm x)
    change L (s, (t, (a.symm x).val)) = H (s, (t, a (a.symm x))) at hh
    rwa [a.apply_symm_apply] at hh
  have hPt (s t : I) : L (s, (t, j.symm V.point)) = f V.point := by
    have hh := hSide' s t U.point
    rw [i.point_eq, H.eq_fst s (show (t, U.point) ∈ basedCylinderBoundary U from
      Or.inr (Or.inr rfl))] at hh
    exact hh.trans (by
      change h (t, i U.point) = f V.point
      rw [i.point_eq, h.eq_fst t (Set.mem_singleton _)])
  have hEnd' (s t : I) (x : V) (ht : t = 0 ∨ t = 1) :
      L (s, (t, j.symm x)) = h (t, x) := by
    rw [hEnd s t (j.symm x) ht]
    change h (t, j (j.symm x)) = _
    rw [j.apply_symm_apply]
  let h' : f.hom.HomotopyRel g.hom {V.point} :=
    { toFun := fun p => G (p.1, j.symm p.2)
      continuous_toFun := G.continuous.comp (continuous_fst.prodMk
        (j.symm.continuous.comp continuous_snd))
      map_zero_left := fun x => (L.apply_one (0, j.symm x)).symm.trans
        ((hEnd' 1 0 x (Or.inl rfl)).trans (h.apply_zero x))
      map_one_left := fun x => (L.apply_one (1, j.symm x)).symm.trans
        ((hEnd' 1 1 x (Or.inr rfl)).trans (h.apply_one x))
      prop' := fun t x hx => by
        rw [Set.mem_singleton_iff.mp hx]
        exact (L.apply_one (t, j.symm V.point)).symm.trans (hPt 1 t) }
  refine ⟨h', ⟨{
    toFun := fun p => L (p.1, (p.2.1, j.symm p.2.2))
    continuous_toFun := L.continuous.comp (continuous_fst.prodMk
      (continuous_snd.fst.prodMk (j.symm.continuous.comp continuous_snd.snd)))
    map_zero_left := fun p => by
      rw [L.apply_zero]
      change h (p.1, j (j.symm p.2)) = _
      rw [j.apply_symm_apply]
      exact congrArg h (Prod.eta p)
    map_one_left := fun p => L.apply_one (p.1, j.symm p.2)
    prop' := fun s p hp => by
      rcases hp with ht | ht | hx
      · exact hEnd' s p.1 p.2 (Or.inl ht)
      · exact hEnd' s p.1 p.2 (Or.inr ht)
      · have hx' : p.2 = V.point := hx
        change L (s, (p.1, j.symm p.2)) = h (p.1, p.2)
        rw [hx']
        exact (hPt s p.1).trans (h.eq_fst p.1 (Set.mem_singleton _)).symm }⟩, ?_⟩
  ext p
  exact (L.apply_one (p.1, j.symm (i p.2))).symm.trans
    ((hSide' 1 p.1 p.2).trans (H.apply_one p))


private theorem suspendCylinderDeformation
    {U V W : BasedSpace.{u}} {f g : BasedMap U V}
    {H J : f.hom.HomotopyRel g.hom {U.point}}
    (h : H.toContinuousMap.HomotopicRel J.toContinuousMap (basedCylinderBoundary U))
    (k : BasedMap (suspension V) W) :
    (extendSuspensionHomotopy H k).toContinuousMap.HomotopicRel
      (extendSuspensionHomotopy J k).toContinuousMap (basedCylinderBoundary (suspension U)) := by
  obtain ⟨L⟩ := h
  let b (p : (I × I) × (I × U)) : W :=
    k (suspMk V p.2.1 (L (p.1.1, (p.1.2, p.2.2))))
  have hb : Continuous b := k.hom.continuous.comp <|
    (continuous_suspMk V).comp <|
      continuous_snd.fst.prodMk (L.continuous.comp <|
        continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd.snd))
  have collapse (s t : I) (z : I × U)
      (hz : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = U.point) : b ((s, t), z) = W.point := by
    change k (suspMk V z.1 (L (s, (t, z.2)))) = W.point
    rw [show suspMk V z.1 (L (s, (t, z.2))) = (suspension V).point from ?_, k.point_eq]
    apply suspMk_eq_point
    rcases hz with h0 | h1 | hx
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · refine Or.inr (Or.inr ?_)
      have hh : (t, z.2) ∈ basedCylinderBoundary U := Or.inr (Or.inr hx)
      rw [L.eq_fst s hh]
      change H (t, z.2) = V.point
      rw [hx, H.eq_fst t (Set.mem_singleton _), f.point_eq]
  let B : (I × I) × suspension U → W := fun p =>
    Quot.lift (fun z => b (p.1, z))
      (fun z w hz => (collapse p.1.1 p.1.2 z hz.1).trans
        (collapse p.1.1 p.1.2 w hz.2).symm) p.2
  have hB : Continuous B := isQuotientMap_quot_mk.continuous_lift_prod_right hb
  refine ⟨{
    toFun := fun p => B ((p.1, p.2.1), p.2.2)
    continuous_toFun := hB.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)
    map_zero_left := fun p => ?_
    map_one_left := fun p => ?_
    prop' := fun s p hp => ?_ }⟩
  · rcases p with ⟨t, q⟩
    induction q using Quot.ind with
    | mk z =>
      change k (suspMk V z.1 (L (0, (t, z.2)))) =
        k (suspMk V z.1 (H (t, z.2)))
      rw [L.apply_zero]
      rfl
  · rcases p with ⟨t, q⟩
    induction q using Quot.ind with
    | mk z =>
      change k (suspMk V z.1 (L (1, (t, z.2)))) =
        k (suspMk V z.1 (J (t, z.2)))
      rw [L.apply_one]
      rfl
  · rcases p with ⟨t, q⟩
    have simple (ht : t = 0 ∨ t = 1) :
        B ((s, t), q) = (extendSuspensionHomotopy H k) (t, q) := by
      induction q using Quot.ind with
      | mk z =>
        change k (suspMk V z.1 (L (s, (t, z.2)))) =
          k (suspMk V z.1 (H (t, z.2)))
        rw [L.eq_fst s (show (t, z.2) ∈ basedCylinderBoundary U from ht.imp_right Or.inl)]
        rfl
    rcases hp with h0 | h1 | hq
    · exact simple (Or.inl h0)
    · exact simple (Or.inr h1)
    · change q = (suspension U).point at hq
      change B ((s, t), q) = (extendSuspensionHomotopy H k) (t, q)
      subst q
      exact (collapse s t (0, U.point) (Or.inl rfl)).trans
        (((extendSuspensionHomotopy H k).eq_fst t (Set.mem_singleton _)).trans
          ((k.comp (suspMap f)).point_eq)).symm

/-- Stage homotopies that commute with the structure maps up to deformation
relative to their endpoints and basepoint can be made strictly compatible. -/
theorem realizeCompatibleStageHomotopies {E F : Spectrum.{u}}
    (hE : CWReplacement.Specs.HasCWStructure E) {f g : E ⟶ F}
    (H : ∀ n, (f.level n).hom.HomotopyRel (g.level n).hom {(E.stage n).point})
    (hH : ∀ n,
      ((H (n+1)).toContinuousMap.comp (basedCylinderMap (E.structureMap n))).HomotopicRel
        (extendSuspensionHomotopy (H n) (F.structureMap n)).toContinuousMap
        (basedCylinderBoundary (suspension (E.stage n)))) :
    Nonempty (StableModels.Specs.SpectrumHomotopy f g) := by
  obtain ⟨X, e, _, hs, _⟩ := hE
  let Candidate (n : ℕ) := {K : (f.level n).hom.HomotopyRel (g.level n).hom {(E.stage n).point} //
    (H n).toContinuousMap.HomotopicRel K.toContinuousMap (basedCylinderBoundary (E.stage n))}
  have step (n : ℕ) (a : Candidate n) : ∃ b : Candidate (n+1),
      b.val.toContinuousMap.comp (basedCylinderMap (E.structureMap n)) =
        (extendSuspensionHomotopy a.val (F.structureMap n)).toContinuousMap := by
    obtain ⟨A, i, hi⟩ := hs n
    obtain ⟨b, hb, he⟩ := rectifyBasedCylinder A i (e (n+1)) (E.structureMap n) hi (H (n+1))
      (extendSuspensionHomotopy a.val (F.structureMap n)).toContinuousMap
      (Classical.choice ((hH n).trans (suspendCylinderDeformation a.property (F.structureMap n))))
    exact ⟨⟨b, hb⟩, he⟩
  let a : (n : ℕ) → Candidate n :=
    fun n => n.rec ⟨H 0, ContinuousMap.HomotopicRel.refl _⟩
      (fun k x => Classical.choose (step k x))
  refine ⟨⟨fun n => (a n).val, fun n s t x => ?_⟩⟩
  exact DFunLike.congr_fun (Classical.choose_spec (step n (a n)))
    (s, suspMk (E.stage n) t x)

open private continuousUncurry forgetConvenientBasedMappingSpace shiftStageMap
  convenientBasedMappingSpace_continuous from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableCoefficients_MappingTower

def basedHomotopyPath {X Y : BasedSpace.{u}} {f g : BasedMap X Y}
    (H : f.hom.HomotopyRel g.hom {X.point}) :
    Path (basedMappingPoint f) (basedMappingPoint g) where
  toFun t := ⟨H.toContinuousMap.curry t, (H.eq_fst t (Set.mem_singleton _)).trans f.point_eq⟩
  continuous_toFun := H.toContinuousMap.curry.continuous.subtype_mk _
  source' := Subtype.ext (ContinuousMap.ext H.apply_zero)
  target' := Subtype.ext (ContinuousMap.ext H.apply_one)

/-- A path in the based mapping space gives a jointly continuous based homotopy. -/
def homotopyOfBasedPath {X Y : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} X]
    {f g : BasedMap X Y} (p : Path (basedMappingPoint f) (basedMappingPoint g)) :
    f.hom.HomotopyRel g.hom {X.point} where
  toFun z := (p z.1).val z.2
  continuous_toFun := continuousUncurry (f := fun t => (p t).val) (continuous_subtype_val.comp p.continuous)
  map_zero_left x := congrArg (fun a : BasedMappingSpace X Y => a.val x) p.source
  map_one_left x := congrArg (fun a : BasedMappingSpace X Y => a.val x) p.target
  prop' t x hx := by
    rw [Set.mem_singleton_iff.mp hx]
    exact (p t).property.trans f.point_eq.symm

theorem basedHomotopyPath_inverse {X Y : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} X]
    {f g : BasedMap X Y} (p : Path (basedMappingPoint f) (basedMappingPoint g)) :
    basedHomotopyPath (homotopyOfBasedPath p) = p := by
  ext t
  change (p t).val _ = (p t).val _; rfl

/-- An endpoint-fixed deformation of mapping-space paths is jointly continuous
on the based cylinder and fixes its endpoints and basepoint line. -/
theorem deformBasedPath {X Y : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} X]
    {f g : BasedMap X Y} {H J : f.hom.HomotopyRel g.hom {X.point}}
    (h : (basedHomotopyPath H).Homotopic (basedHomotopyPath J)) :
    H.toContinuousMap.HomotopicRel J.toContinuousMap
      {z : I × X | z.1 = 0 ∨ z.1 = 1 ∨ z.2 = X.point} := by
  obtain ⟨D⟩ := h
  refine ⟨{
    toFun := fun p => (D (p.1, p.2.1)).val p.2.2
    continuous_toFun := (continuousUncurry (f := fun t => (D t).val) (continuous_subtype_val.comp D.continuous)).comp
      ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)
    map_zero_left := fun p => congrArg (fun a : BasedMappingSpace X Y => a.val p.2) (D.apply_zero p.1)
    map_one_left := fun p => congrArg (fun a : BasedMappingSpace X Y => a.val p.2) (D.apply_one p.1)
    prop' := fun t p hp => ?_ }⟩
  rcases hp with h0 | h1 | hx
  · exact congrArg (fun a : BasedMappingSpace X Y => a.val p.2)
      (D.eq_fst t (Or.inl h0))
  · exact congrArg (fun a : BasedMappingSpace X Y => a.val p.2)
      (D.eq_fst t (Or.inr h1))
  · rcases p with ⟨s, x⟩
    change x = X.point at hx
    subst x
    exact (D (t, s)).property.trans
      ((H.eq_fst s (Set.mem_singleton _)).trans f.point_eq).symm


open scoped Topology
/-- Interpret a based homotopy as a path in the compactly generated mapping space. -/
def convenientBasedHomotopyPath {X Y : BasedSpace.{u}} {f g : BasedMap X Y}
    (H : f.hom.HomotopyRel g.hom {X.point}) :
    Path (convenientMappingPoint f) (convenientMappingPoint g) where
  toFun t := ⟨basedHomotopyPath H t⟩
  continuous_toFun := (convenientBasedMappingSpace_continuous (P := CompHaus.of (ULift.{u} I))
    ⟨fun t => basedHomotopyPath H t.down,
      (basedHomotopyPath H).continuous.comp continuous_uliftDown⟩).comp continuous_uliftUp
  source' := congrArg ConvenientBasedMappingSpace.mk (basedHomotopyPath H).source
  target' := congrArg ConvenientBasedMappingSpace.mk (basedHomotopyPath H).target

def homotopyOfConvenientBasedPath {X Y : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} X]
    {f g : BasedMap X Y} (p : Path (convenientMappingPoint f) (convenientMappingPoint g)) :
    f.hom.HomotopyRel g.hom {X.point} :=
  homotopyOfBasedPath (f := f) (g := g)
    { toFun := fun t => (p t).raw
      continuous_toFun := (forgetConvenientBasedMappingSpace X Y).continuous.comp p.continuous
      source' := congrArg ConvenientBasedMappingSpace.raw p.source
      target' := congrArg ConvenientBasedMappingSpace.raw p.target }

theorem convenientBasedHomotopyPath_inverse {X Y : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} X]
    {f g : BasedMap X Y} (p : Path (convenientMappingPoint f) (convenientMappingPoint g)) :
    convenientBasedHomotopyPath (homotopyOfConvenientBasedPath p) = p := by
  apply Path.ext
  funext t
  apply ConvenientBasedMappingSpace.ext
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  change (p t).raw.val x = (p t).raw.val x
  rfl

/-- Turn a deformation in the mapping space into a deformation on the
cylinder, fixing its two ends and the basepoint line. -/
theorem deformConvenientBasedPath {X Y : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} X]
    {f g : BasedMap X Y} {H J : f.hom.HomotopyRel g.hom {X.point}}
    (h : (convenientBasedHomotopyPath H).Homotopic (convenientBasedHomotopyPath J)) :
    H.toContinuousMap.HomotopicRel J.toContinuousMap
      {z : I × X | z.1 = 0 ∨ z.1 = 1 ∨ z.2 = X.point} := by
  obtain ⟨D⟩ := h
  refine deformBasedPath ⟨{
    toFun := fun p => (D p).raw
    continuous_toFun := (forgetConvenientBasedMappingSpace X Y).continuous.comp D.continuous
    map_zero_left := fun t => congrArg ConvenientBasedMappingSpace.raw (D.apply_zero t)
    map_one_left := fun t => congrArg ConvenientBasedMappingSpace.raw (D.apply_one t)
    prop' := fun s t ht => congrArg ConvenientBasedMappingSpace.raw (D.eq_fst s ht) }⟩

private theorem pathCast_homotopic {T : Type u} [TopologicalSpace T]
    {x y x' y' : T} (ex : x = x') (ey : y = y')
    (p : Path x y) (q : Path x' y')
    (hh : (show FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y from Quotient.mk _ p) ≫
      eqToHom (congrArg FundamentalGroupoid.mk ey) =
      eqToHom (congrArg FundamentalGroupoid.mk ex) ≫
      (show FundamentalGroupoid.mk x' ⟶ FundamentalGroupoid.mk y' from Quotient.mk _ q)) :
    p.Homotopic (q.cast ex ey) := by
  subst x'
  subst y'
  change p.Homotopic q
  exact Quotient.exact (by
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hh :
      (Quotient.mk (Path.Homotopic.setoid x y) p) = Quotient.mk _ q)

/-- Compatible paths in the stage fundamental groupoids produce a homotopy
through strict spectrum maps. The coherence is required on the suspended
source, as prescribed by the spectrum structure maps. -/
theorem realizeStageGroupoidPaths {E F : ConvenientSpectrum.{u}} {f g : E ⟶ F}
    (hE : CWReplacement.Specs.HasCWStructure E.obj)
    (q : ∀ n, stageMappingObject f n ⟶ stageMappingObject g n)
    (hq : ∀ n, (stageMappingLeft E F n).map (q n) ≫ eqToHom (stageMappingObject_compatible g n) =
      eqToHom (stageMappingObject_compatible f n) ≫ (stageMappingRight E F n).map (q (n+1))) :
    Nonempty (StableModels.Specs.SpectrumHomotopy f.hom g.hom) := by
  let p (n : ℕ) : Path (convenientMappingPoint (f.hom.level n))
      (convenientMappingPoint (g.hom.level n)) :=
    Classical.choose (Quotient.mk_surjective (q n))
  have hp (n : ℕ) : (Quotient.mk _ (p n) : stageMappingObject f n ⟶ stageMappingObject g n) = q n :=
    Classical.choose_spec (Quotient.mk_surjective (q n))
  let H (n : ℕ) :=
    letI := (E.property n).1
    homotopyOfConvenientBasedPath (f := f.hom.level n) (g := g.hom.level n) (p n)
  apply realizeCompatibleStageHomotopies hE H
  intro n
  let := (E.property n).1
  let := (suspension_isCGWH _ (E.property n)).1
  let P := (p n).map (convenientSuspensionPostcomp (F.obj.structureMap n)).continuous
  let Q := (p (n+1)).map (convenientBasedPrecomp (E.obj.structureMap n)).continuous
  let ef := congrArg convenientMappingPoint (shiftStageMap f n)
  let eg := congrArg convenientMappingPoint (shiftStageMap g n)
  have hh : P.Homotopic (Q.cast ef eg) := by
    apply pathCast_homotopic
    have h := hq n
    rw [← hp n, ← hp (n+1)] at h
    exact h
  have he : convenientBasedHomotopyPath (extendSuspensionHomotopy (H n) (F.obj.structureMap n)) = P :=
    Path.ext (funext fun t => ConvenientBasedMappingSpace.ext
      (Subtype.ext (ContinuousMap.ext fun z => Quot.inductionOn z fun _ => rfl)))
  let B := homotopyOfConvenientBasedPath
    (f := (F.obj.structureMap n).comp (suspMap (f.hom.level n)))
    (g := (F.obj.structureMap n).comp (suspMap (g.hom.level n))) (Q.cast ef eg)
  have hb : B.toContinuousMap = (H (n+1)).toContinuousMap.comp (basedCylinderMap (E.obj.structureMap n)) := by
    apply ContinuousMap.ext
    intro z
    rfl
  rw [← hb]
  apply ContinuousMap.HomotopicRel.symm
  apply deformConvenientBasedPath
  rw [convenientBasedHomotopyPath_inverse, he]
  exact hh

/-- Correct a compatible family of arrows up to errors at their origins.
A solution of the difference equations on the origin loops gives equally
compatible arrows with the same endpoints. -/
theorem correctStagePaths {C : ℕ → Type u} {D : ℕ → Type v}
    [∀ n, Groupoid (C n)] [∀ n, Groupoid (D n)]
    (L : ∀ n, C n ⥤ D n) (R : ∀ n, C (n+1) ⥤ D n)
    (x y : ∀ n, C n)
    (ex : ∀ n, (L n).obj (x n) = (R n).obj (x (n+1)))
    (ey : ∀ n, (L n).obj (y n) = (R n).obj (y (n+1)))
    (p : ∀ n, x n ⟶ y n)
    (b : ∀ n, x n ⟶ x n)
    (hb : ∀ n, (L n).map (b n) ≫ (L n).map (p n) ≫ eqToHom (ey n) ≫
      Groupoid.inv ((R n).map (p (n+1))) =
        eqToHom (ex n) ≫ (R n).map (b (n+1))) :
    ∃ q : ∀ n, x n ⟶ y n, ∀ n,
      (L n).map (q n) ≫ eqToHom (ey n) = eqToHom (ex n) ≫ (R n).map (q (n+1)) := by
  refine ⟨fun n => b n ≫ p n, fun n => ?_⟩
  simp only [Functor.map_comp, Category.assoc]
  have he := congrArg (fun z => z ≫ (R n).map (p (n+1))) (hb n)
  simpa [Category.assoc] using he

/-- A loop difference with values in an additive group acts on a family
of arrows between their fixed endpoints. -/
theorem compatibleStagePaths_of_surjectiveDifference {C : ℕ → Type u} {D : ℕ → Type v}
    [∀ n, Groupoid (C n)] [∀ n, Groupoid (D n)]
    (L : ∀ n, C n ⥤ D n) (R : ∀ n, C (n+1) ⥤ D n)
    (x y : ∀ n, C n)
    (ex : ∀ n, (L n).obj (x n) = (R n).obj (x (n+1)))
    (ey : ∀ n, (L n).obj (y n) = (R n).obj (y (n+1)))
    (p : ∀ n, x n ⟶ y n)
    (V : ℕ → Type u) (W : ℕ → Type v)
    [∀ n, AddCommGroup (W n)]
    (src : ∀ n, (x n ⟶ x n) ≃ V n)
    (dst : ∀ n, ((L n).obj (x n) ⟶ (L n).obj (x n)) ≃ W n)
    (hcomp : ∀ n g h, dst n (g ≫ h) = dst n g + dst n h)
    (left : ∀ n, V n → W n) (right : ∀ n, V (n+1) → W n)
    (hl : ∀ n g, dst n ((L n).map g) = left n (src n g))
    (hr : ∀ n g, dst n (eqToHom (ex n) ≫ (R n).map g ≫ eqToHom (ex n).symm) =
      right n (src (n+1) g))
    (hs : Function.Surjective (fun a : ∀ n, V n => fun n => right n (a (n+1)) - left n (a n)))
    :
    ∃ q : ∀ n, x n ⟶ y n, ∀ n,
      (L n).map (q n) ≫ eqToHom (ey n) = eqToHom (ex n) ≫ (R n).map (q (n+1)) := by
  let defect (n : ℕ) := (L n).map (p n) ≫ eqToHom (ey n) ≫
    Groupoid.inv ((R n).map (p (n+1))) ≫ eqToHom (ex n).symm
  obtain ⟨a, ha⟩ := hs (fun n => dst n (defect n))
  let b (n : ℕ) := (src n).symm (a n)
  apply correctStagePaths L R x y ex ey p b
  intro n
  have h : (L n).map (b n) ≫ defect n =
      eqToHom (ex n) ≫ (R n).map (b (n+1)) ≫ eqToHom (ex n).symm := by
    apply (dst n).injective
    rw [hcomp, hl, hr, show src n (b n) = a n from (src n).apply_symm_apply _,
      show src (n+1) (b (n+1)) = a (n+1) from (src (n+1)).apply_symm_apply _]
    rw [← congrFun ha n]
    rw [add_comm, sub_add_cancel]
  simpa [defect, Category.assoc] using congrArg (fun g => g ≫ eqToHom (ex n)) h

end StageClasses

/-- Compatible functionals on all stages are exactly the functionals on the
module colimit. This uses the full algebraic dual at each stage. -/
theorem dualColimit_bijective {K : Type v} [Field K]
    (V : ℕ ⥤ ModuleCat.{u} K) (W : ModuleCat.{u} K) :
    Function.Bijective
      (fun f : ↥(colimit V : ModuleCat.{u} K) →ₗ[K] W =>
        (⟨fun n => f.comp (colimit.ι V n).hom,
          fun n => by
            ext x
            exact congrArg f (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
              (colimit.w V (homOfLE (Nat.le_succ n))).symm) x)⟩ :
          {a : ∀ n, V.obj n →ₗ[K] W // ∀ n,
            a n = (a (n+1)).comp (V.map (homOfLE (Nat.le_succ n))).hom})) := by
  constructor
  · intro f g h
    have eq : ModuleCat.ofHom f = ModuleCat.ofHom g := by
      apply colimit.hom_ext
      intro n
      ext x
      exact LinearMap.congr_fun (congrFun (congrArg Subtype.val h) n) x
    exact congrArg ModuleCat.Hom.hom eq
  · intro a
    let c : Cocone V :=
      { pt := W
        ι := NatTrans.ofSequence (fun n => ModuleCat.ofHom (a.val n)) fun n => by
          ext x
          exact (LinearMap.congr_fun (a.property n) x).symm }
    refine ⟨(colimit.desc V c).hom, Subtype.ext (funext fun n => ?_)⟩
    ext x
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (colimit.ι_desc c n)) x



section StageEvaluation

open CWReplacement.Specs
open scoped unitInterval

open private shiftStageMap from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableCoefficients_MappingTower

/-- Stage evaluation with the structure-map compatibility included in its codomain. -/
def localizedStageEvaluation {E F : ConvenientSpectrum.{u}}
    (hE : HasCWStructure E.obj) (hF : IsOmegaSpectrum F.obj) (a : stableMap E F) :
    CoherentStageClasses E F := by
  refine ⟨localizedStageClass hE hF a, ?_⟩
  obtain ⟨f, rfl⟩ := (StableModels.cwOmegaMaps E F hE hF).1 a
  refine ⟨f.hom.level, localizedStageClass_map hE hF f, fun n => ?_⟩
  rw [shiftStageMap]
  exact ContinuousMap.HomotopicRel.refl _

theorem stageEvaluation : MappingTower.Specs.Expected.stageEvaluation.{u} :=
  ⟨fun hE hF a => localizedStageEvaluation hE hF a,
    fun hE hF c => by
      obtain ⟨g, hg, hc⟩ := c.property
      obtain ⟨a, ha⟩ := localizedStageClass_realizes hE hF g hc
      exact ⟨a, Subtype.ext (funext fun n => (ha n).trans (hg n).symm)⟩,
    fun hE hF f n => localizedStageClass_map hE hF f n,
    fun hA hE hF f a n => localizedStageClass_natural hA hE hF f a n⟩

theorem stageDetection : MappingTower.Specs.Expected.stageDetection.{u} := by
  intro E F hE hF hs f
  let z := constantSpectrumMap E F
  let comparison := StableModels.cwOmegaMaps E F hE hF
  constructor
  · intro h n
    obtain ⟨H⟩ := (comparison.2 f z).mp h
    exact Quotient.sound ⟨H.level n⟩
  · intro h
    have paths (n : ℕ) : Nonempty (stageMappingObject z n ⟶ stageMappingObject f n) := by
      obtain ⟨H⟩ := Quotient.exact (h n).symm
      exact ⟨Quotient.mk _ (convenientBasedHomotopyPath H)⟩
    let p (n : ℕ) := Classical.choice (paths n)
    let ex := stageMappingObject_compatible z
    let ey := stageMappingObject_compatible f
    let L := stageMappingLeft E F
    let R := stageMappingRight E F
    let defect (n : ℕ) := (L n).map (p n) ≫ eqToHom (ey n) ≫
      Groupoid.inv ((R n).map (p (n+1))) ≫ eqToHom (ex n).symm
    obtain ⟨a, ha⟩ := hs defect
    have hc : ∀ n, (L n).map (a n) ≫ (L n).map (p n) ≫ eqToHom (ey n) ≫
        Groupoid.inv ((R n).map (p (n+1))) = eqToHom (ex n) ≫ (R n).map (a (n+1)) := by
      intro n
      have he := congrFun ha n
      change Groupoid.inv ((L n).map (a n)) ≫
        (eqToHom (ex n) ≫ (R n).map (a (n+1)) ≫ eqToHom (ex n).symm) = defect n at he
      have hl := congrArg (fun g => (L n).map (a n) ≫ g) he
      rw [← Category.assoc, Groupoid.comp_inv, Category.id_comp] at hl
      have hl' := congrArg (fun g => g ≫ eqToHom (ex n)) hl
      simpa [defect, Category.assoc] using hl'.symm
    obtain ⟨q, hq⟩ := correctStagePaths L R (stageMappingObject z) (stageMappingObject f)
      ex ey p a hc
    exact ((comparison.2 z f).mpr (realizeStageGroupoidPaths hE q hq)).symm

/-- A localized class is zero if its stage classes are zero and the origin
loop difference is onto. -/
theorem localizedStageClass_detectsZero {E F : ConvenientSpectrum.{u}}
    (hE : HasCWStructure E.obj) (hF : IsOmegaSpectrum F.obj)
    (hs : OriginDifferenceSurjective E F) (a : stableMap E F) :
    a = stableLocalization.map (constantSpectrumMap E F) ↔
      ∀ n, localizedStageClass hE hF a n =
        Quotient.mk _ (BasedMap.const (E.obj.stage n) (F.obj.stage n)) := by
  obtain ⟨f, rfl⟩ := (StableModels.cwOmegaMaps E F hE hF).1 a
  simpa only [localizedStageClass_map] using stageDetection hE hF hs f

end StageEvaluation

section LoopSuspension

open scoped unitInterval

open private convenientBasedMappingSpace_continuous from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableCoefficients_MappingTower

private theorem loopSuspensionMap_suspensionLoopPath {X Y : BasedSpace.{u}}
    [UCompactlyGeneratedSpace.{u} X] (f : BasedMap (suspension X) Y) :
    loopSuspensionMap (suspensionLoopPath f) = f := by
  apply BasedMap.ext
  intro x
  induction x using Quot.ind with
  | mk x => rfl

private theorem suspensionLoopPath_loopSuspensionMap {X Y : BasedSpace.{u}}
    [UCompactlyGeneratedSpace.{u} X] (p : OriginPath X Y) :
    suspensionLoopPath (loopSuspensionMap p) = p := by
  apply Path.ext
  funext t
  apply ConvenientBasedMappingSpace.ext
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  rfl

private theorem loopSuspensionMap_homotopic {X Y : BasedSpace.{u}}
    [UCompactlyGeneratedSpace.{u} X] {p q : OriginPath X Y} (h : p.Homotopic q) :
    (loopSuspensionMap p).hom.HomotopicRel (loopSuspensionMap q).hom {(suspension X).point} := by
  let H := homotopyOfConvenientBasedPath (f := BasedMap.const X Y) (g := BasedMap.const X Y) p
  let J := homotopyOfConvenientBasedPath (f := BasedMap.const X Y) (g := BasedMap.const X Y) q
  have h' : (convenientBasedHomotopyPath H).Homotopic (convenientBasedHomotopyPath J) := by
    simpa only [H, J, convenientBasedHomotopyPath_inverse] using h
  obtain ⟨D⟩ := deformConvenientBasedPath h'
  have hCollapse (s : I) (z : I × X)
      (hz : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = X.point) : D (s, z) = Y.point := by
    rw [D.eq_fst s hz]
    rcases z with ⟨t, x⟩
    rcases hz with ht | ht | hx
    · exact (congrArg (fun r => H (r, x)) ht).trans (H.apply_zero x)
    · exact (congrArg (fun r => H (r, x)) ht).trans (H.apply_one x)
    · exact (congrArg (fun r => H (t, r)) hx).trans (H.eq_fst t (Set.mem_singleton _))
  let T : C(I × suspension X, Y) := liftInterval
    (r := collapseRel fun z : I × X => z.1 = 0 ∨ z.1 = 1 ∨ z.2 = X.point) D.toContinuousMap (fun s _ _ hab =>
    (hCollapse s _ hab.1).trans (hCollapse s _ hab.2).symm)
  refine ⟨{
    toContinuousMap := T
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_
    prop' := fun s z hz => ?_ }⟩
  · induction z using Quot.ind with
    | mk z => exact D.apply_zero z
  · induction z using Quot.ind with
    | mk z => exact D.apply_one z
  · rw [Set.mem_singleton_iff.mp hz]
    exact (hCollapse s (0, X.point) (Or.inl rfl)).trans (loopSuspensionMap p).point_eq.symm

private theorem suspensionLoopPath_homotopic {X Y : BasedSpace.{u}}
    {f g : BasedMap (suspension X) Y}
    (h : f.hom.HomotopicRel g.hom {(suspension X).point}) :
    (suspensionLoopPath f).Homotopic (suspensionLoopPath g) := by
  obtain ⟨H⟩ := h
  let A : C((I × I) × X, Y) := H.toContinuousMap.comp
    ⟨fun z => (z.1.1, suspMk X z.1.2 z.2),
      continuous_fst.fst.prodMk ((continuous_suspMk X).comp
        (continuous_fst.snd.prodMk continuous_snd))⟩
  have hCollapse (s t : I) (x : X) (hx : t = 0 ∨ t = 1 ∨ x = X.point) :
      A ((s, t), x) = Y.point := by
    change H (s, suspMk X t x) = Y.point
    rw [suspMk_eq_point hx, H.eq_fst s (Set.mem_singleton _), f.point_eq]
  let B (z : I × I) : BasedMappingSpace X Y :=
    ⟨A.curry z, hCollapse z.1 z.2 X.point (Or.inr (Or.inr rfl))⟩
  have hB : Continuous B := A.curry.continuous.subtype_mk _
  let B' : C(I × I, ConvenientBasedMappingSpace X Y) :=
    ⟨fun z => ⟨B z⟩,
      (convenientBasedMappingSpace_continuous (P := CompHaus.of (ULift.{u} (I × I)))
        ⟨fun z => B z.down, hB.comp continuous_uliftDown⟩).comp continuous_uliftUp⟩
  refine ⟨{
    toContinuousMap := B'
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun s t ht => ?_ }⟩
  · exact ConvenientBasedMappingSpace.ext (Subtype.ext (ContinuousMap.ext fun x =>
      H.apply_zero (suspMk X t x)))
  · exact ConvenientBasedMappingSpace.ext (Subtype.ext (ContinuousMap.ext fun x =>
      H.apply_one (suspMk X t x)))
  · apply ConvenientBasedMappingSpace.ext
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    change A ((s, t), x) = f (suspMk X t x)
    exact (hCollapse s t x (ht.imp_right Or.inl)).trans
      ((H.apply_zero (suspMk X t x)).symm.trans (hCollapse 0 t x (ht.imp_right Or.inl))).symm

/-- Evaluation of an origin loop on the reduced cylinder induces an
equivalence on homotopy classes. -/
def originLoopEquiv {X Y : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} X] :
    OriginLoop X Y ≃ basedHomotopyClasses (suspension X) Y where
  toFun := Quotient.map loopSuspensionMap (fun _ _ => loopSuspensionMap_homotopic)
  invFun := Quotient.map suspensionLoopPath (fun _ _ => suspensionLoopPath_homotopic)
  left_inv := Quotient.ind fun p => congrArg (Quotient.mk _) (suspensionLoopPath_loopSuspensionMap p)
  right_inv := Quotient.ind fun f => congrArg (Quotient.mk _) (loopSuspensionMap_suspensionLoopPath f)

/-- On a suspension representative the pinch uses the first map on the
first half of the interval and the second map on the second half. -/
theorem suspensionPinchSum_apply {X Y : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} X]
    (f g : BasedMap (suspension X) Y) (t : I) (x : X) :
    suspensionPinchSum f g (suspMk X t x) =
      if h : (t : ℝ) ≤ 1 / 2 then
        f (suspMk X ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩ x)
      else g (suspMk X ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩ x) := by
  change (((suspensionLoopPath f).trans (suspensionLoopPath g)) t).raw.val x = _
  rw [Path.trans_apply]
  split <;> rfl

theorem loopSuspensionComparison : MappingTower.Specs.Expected.loopSuspensionComparison.{u} :=
  fun _ _ _ => ⟨originLoopEquiv, fun _ => rfl, fun _ _ => rfl⟩

private theorem suspendPostcomp_origin {U V W : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} U]
    (k : BasedMap (suspension V) W) :
    convenientSuspensionPostcomp k (convenientMappingPoint (BasedMap.const U V)) =
      convenientMappingPoint (BasedMap.const (suspension U) W) := by
  apply ConvenientBasedMappingSpace.ext
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  induction z using Quot.ind with
  | mk z =>
    change k (suspMk V z.1 V.point) = W.point
    rw [suspMk_eq_point (Or.inr (Or.inr rfl)), k.point_eq]

/-- The loop induced by suspension and postcomposition, with its endpoint
identified with the constant map. -/
def suspendPostcompOriginPath {U V W : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} U]
    (k : BasedMap (suspension V) W) (p : OriginPath U V) :
    OriginPath (suspension U) W :=
  (p.map (convenientSuspensionPostcomp k).continuous).cast
    (suspendPostcomp_origin k).symm (suspendPostcomp_origin k).symm

/-- The loop induced by precomposition with a based map. -/
def precompOriginPath {U V W : BasedSpace.{u}} (i : BasedMap U V) (p : OriginPath V W) :
    OriginPath U W :=
  p.map (convenientBasedPrecomp i).continuous

theorem loopStructureComparison : MappingTower.Specs.Expected.loopStructureComparison.{u} := by
  constructor
  · intro U V W _ _ k p
    refine ⟨suspendPostcompOriginPath k p, fun _ => rfl, ?_⟩
    apply BasedMap.ext
    intro z
    induction z using Quot.ind with
    | mk z =>
      obtain ⟨s, z⟩ := z
      induction z using Quot.ind with
      | mk z => rfl
  · intro U V W _ _ i p
    refine ⟨precompOriginPath i p, fun _ => rfl, ?_⟩
    apply BasedMap.ext
    intro z
    induction z using Quot.ind with
    | mk z => rfl

end LoopSuspension

section OriginCoordinates

open scoped unitInterval

private theorem castLoop_class {X : Type u} [TopologicalSpace X] {x y : X}
    (e : x = y) (p : Path x x) :
    (Quotient.mk _ (p.cast e.symm e.symm) :
      FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk y) =
      eqToHom (congrArg FundamentalGroupoid.mk e).symm ≫
        (Quotient.mk _ p : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x) ≫
        eqToHom (congrArg FundamentalGroupoid.mk e) := by
  subst y
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg (Quotient.mk _) (Path.ext (Path.cast_coe p _ _))

/-- The structure-map image of a loop at the constant map has the constant
map as its endpoint in the suspended-source mapping space. -/
theorem stageLeftOrigin_eq (E F : ConvenientSpectrum.{u}) (n : ℕ) :
    (stageMappingLeft E F n).obj (BasedOrigin (E.obj.stage n) (F.obj.stage n)) =
      BasedOrigin (suspension (E.obj.stage n)) (F.obj.stage (n+1)) :=
  letI := (E.property n).1
  congrArg FundamentalGroupoid.mk (suspendPostcomp_origin (F.obj.structureMap n))

/-- Identify the left origin with the constant map on the suspended source. -/
def suspendedOriginEquiv (E F : ConvenientSpectrum.{u}) (n : ℕ) :
    ((stageMappingLeft E F n).obj (BasedOrigin (E.obj.stage n) (F.obj.stage n)) ⟶
      (stageMappingLeft E F n).obj (BasedOrigin (E.obj.stage n) (F.obj.stage n))) ≃
    OriginLoop (suspension (E.obj.stage n)) (F.obj.stage (n+1)) :=
  (eqToIso (stageLeftOrigin_eq E F n)).homCongr (eqToIso (stageLeftOrigin_eq E F n))

theorem suspendedOriginEquiv_comp (E F : ConvenientSpectrum.{u}) (n : ℕ) (g h) :
    suspendedOriginEquiv E F n (g ≫ h) =
      suspendedOriginEquiv E F n g ≫ suspendedOriginEquiv E F n h := by
  simp [suspendedOriginEquiv, Iso.homCongr, Category.assoc]

theorem suspendedOriginEquiv_left (E F : ConvenientSpectrum.{u}) (n : ℕ)
    (p : OriginPath (E.obj.stage n) (F.obj.stage n)) :
    letI := (E.property n).1
    suspendedOriginEquiv E F n ((stageMappingLeft E F n).map (Quotient.mk _ p)) =
      Quotient.mk _ (suspendPostcompOriginPath (F.obj.structureMap n) p) := by
  let := (E.property n).1
  change eqToHom (stageLeftOrigin_eq E F n).symm ≫
      (stageMappingLeft E F n).map (Quotient.mk _ p) ≫ eqToHom (stageLeftOrigin_eq E F n) = _
  exact (castLoop_class (suspendPostcomp_origin (F.obj.structureMap n))
    (p.map (convenientSuspensionPostcomp (F.obj.structureMap n)).continuous)).symm

theorem suspendedOriginEquiv_right (E F : ConvenientSpectrum.{u}) (n : ℕ)
    (p : OriginPath (E.obj.stage (n+1)) (F.obj.stage (n+1))) :
    suspendedOriginEquiv E F n (rightOriginLoop E F n (Quotient.mk _ p)) =
      Quotient.mk _ (precompOriginPath (E.obj.structureMap n) p) := by
  let ex := stageMappingObject_compatible (constantSpectrumMap E F) n
  have he : stageLeftOrigin_eq E F n = ex := Subsingleton.elim _ _
  change eqToHom (stageLeftOrigin_eq E F n).symm ≫
    (eqToHom ex ≫ (stageMappingRight E F n).map (Quotient.mk _ p) ≫ eqToHom ex.symm) ≫
    eqToHom (stageLeftOrigin_eq E F n) = _
  rw [he]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rfl

/-- Additive coordinates turn the origin-loop equation into an additive
difference equation. The codomain coordinates are used at the actual left
origin in the suspended-source mapping groupoid. -/
theorem originDifferenceSurjective_of_coordinates (E F : ConvenientSpectrum.{u})
    (V W : ℕ → Type v) [∀ n, AddCommGroup (W n)]
    (src : ∀ n, OriginLoop (E.obj.stage n) (F.obj.stage n) ≃ V n)
    (dst : ∀ n,
      ((stageMappingLeft E F n).obj (BasedOrigin (E.obj.stage n) (F.obj.stage n)) ⟶
        (stageMappingLeft E F n).obj (BasedOrigin (E.obj.stage n) (F.obj.stage n))) ≃ W n)
    (hcomp : ∀ n g h, dst n (g ≫ h) = dst n g + dst n h)
    (left : ∀ n, V n → W n) (right : ∀ n, V (n+1) → W n)
    (hl : ∀ n g, dst n ((stageMappingLeft E F n).map g) = left n (src n g))
    (hr : ∀ n g, dst n (rightOriginLoop E F n g) = right n (src (n+1) g))
    (hs : Function.Surjective (fun a : ∀ n, V n => fun n => right n (a (n+1)) - left n (a n))) :
    OriginDifferenceSurjective E F := by
  intro d
  obtain ⟨b, hb⟩ := hs (fun n => dst n (d n))
  refine ⟨fun n => (src n).symm (b n), funext fun n => ?_⟩
  apply (dst n).injective
  have hzero : dst n (𝟙 _) = 0 := by
    have he := hcomp n (𝟙 _) (𝟙 _)
    rw [Category.id_comp] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  have hinv (g) : dst n (Groupoid.inv g) = -dst n g := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hcomp, Groupoid.inv_comp, hzero]
  change dst n (Groupoid.inv ((stageMappingLeft E F n).map ((src n).symm (b n))) ≫
    rightOriginLoop E F n ((src (n+1)).symm (b (n+1)))) = dst n (d n)
  rw [hcomp, hinv, hl, hr, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    add_comm, ← sub_eq_add_neg]
  exact congrFun hb n

end OriginCoordinates

end JointGeometry.StableCoefficients
