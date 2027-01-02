import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomLevels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Grassmann
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.UniversalBundle hiding Disk
open Topology
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.ThomLevels
universe u

open JointGeometry.MO JointGeometry.Grassmann in
theorem realModelTheorem : realModel := by
  obtain ⟨m,hm,hc⟩ := sequentialThomSpectrum
  exact ⟨⟨m,⟨_,hc⟩,hm,rfl⟩,compatibleSchubertThomCW,finiteStageThom,
    finiteSuspensionModel,suspensionIdentification,finiteProductSmash,
    continuousBlockProduct,blockAmbientCompatibility,blockSuspensionCompatibility,
    blockAssociativity,blockUnit,embeddingCoherence⟩

theorem evenIndex_final (j : ℤ) : (evenIndex j).Final := by
  apply Functor.final_of_exists_of_isFiltered
  · intro n
    exact ⟨n,⟨homOfLE (show n ≤ tailStart j % 2 + 2*n by omega)⟩⟩
  · intro d c s t
    exact ⟨c,𝟙 _,Subsingleton.elim _ _⟩

theorem evenComparisonTheorem : evenComparison.{u} := by
  intro E j
  let := evenIndex_final j
  constructor
  · intro n
    refine ⟨tailStart j / 2 + tailStart j % 2 + n, ?_⟩
    simp only [evenIndex]
    omega
  · infer_instance

section
variable (X : ℕ → BasedSpace.{u})
  (d : ∀ n, BasedMap (suspension (suspension (X n))) (X (n+1)))

private def levels (m : ℕ) : BasedSpace.{u} :=
  if m % 2 = 0 then X (m/2) else suspension (X (m/2))

private theorem ev (n : ℕ) : levels X (2*n) = X n := by simp [levels]
private theorem od (n : ℕ) : levels X (2*n+1) = suspension (X n) := by
  unfold levels
  rw [ite_eq_right (by omega), show (2*n+1)/2 = n by omega]

private theorem moveMap {A B C D : BasedSpace.{u}} (h : A = C) (k : B = D)
    (f : BasedMap C D) : ∃ g : BasedMap A B, HEq g f := by
  subst A B
  exact ⟨f,HEq.rfl⟩

theorem interpolationTheorem : interpolation.{u} := by
  intro X h d
  have step (m : ℕ) : ∃ g : BasedMap (suspension (levels X m)) (levels X (m+1)),
      (∀ n, m = 2*n → HEq g (BasedMap.id (suspension (X n)))) ∧
      (∀ n, m = 2*n+1 → HEq g (d n)) := by
    obtain ⟨n, hn⟩ : ∃ n, m = 2*n ∨ m = 2*n+1 := ⟨m/2, by omega⟩
    rcases hn with rfl|rfl
    · obtain ⟨g,hg⟩ := moveMap (congrArg suspension (ev X n)) (od X n)
        (BasedMap.id (suspension (X n)))
      exact ⟨g, fun k e => by rw [show k = n by omega]; exact hg, fun k e => by omega⟩
    · have he : levels X (2*n+1+1) = X (n+1) := by
        rw [show 2*n+1+1 = 2*(n+1) by omega, ev]
      obtain ⟨g,hg⟩ := moveMap (congrArg suspension (od X n)) he (d n)
      exact ⟨g, fun k e => by omega, fun k e => by rw [show k = n by omega]; exact hg⟩
  choose g hg using step
  have hc (m : ℕ) : IsCGWH (levels X m) := by
    unfold levels
    split
    · exact h _
    · exact suspension_isCGWH _ (h _)
  exact ⟨⟨⟨levels X,g⟩,hc⟩, fun n => ⟨ev X n, od X n,
    (hg _).1 n rfl, (hg _).2 n rfl⟩⟩
end

open private basedCollapse_t2 collapseRel_eq_iff collapseHomeomorph
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
open private collapse_eq_iff diskClass_eq_basepoint_iff
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann

private theorem collapseCompact {A : Type} [TopologicalSpace A] [CompactSpace A]
    (s : A → Prop) : CompactSpace (BasedCollapse s) :=
  isQuotientMap_quot_mk.surjective.compactSpace continuous_quot_mk

private theorem smashFacts (X Y : BasedSpace.{0}) [CompactSpace X] [CompactSpace Y]
    [T2Space X] [T2Space Y] :
    Continuous (fun p : X × Y => pairClass (X := X) (Y := Y) p.1 p.2) ∧
    T2Space (smash X Y) := by
  let s := fun p : X × Y => p.1 = X.point ∨ p.2 = Y.point
  have h : TopologicalSpace.compactlyGenerated.{0} (X × Y) =
      (inferInstance : TopologicalSpace (X × Y)) := eq_compactlyGenerated.symm
  constructor
  · have hc := @continuous_quot_mk (X × Y)
      (TopologicalSpace.compactlyGenerated.{0} (X × Y)) (collapseRel s)
    rw [h] at hc
    -- Keep the quotient topology on the codomain fixed while rewriting the domain.
    change @Continuous (X × Y) _ _ (@instTopologicalSpaceQuot _ (collapseRel s)
      (TopologicalSpace.compactlyGenerated.{0} (X × Y))) (Quot.mk _)
    rw [h]
    exact hc
  · change @T2Space (Quot (collapseRel s)) (@instTopologicalSpaceQuot _ _
      (TopologicalSpace.compactlyGenerated.{0} (X × Y)))
    rw [h]
    let : T2Space (BasedCollapse s) := basedCollapse_t2
      ((isClosed_singleton.preimage continuous_fst).union
        (isClosed_singleton.preimage continuous_snd))
    exact (collapseHomeomorph (X.point,Y.point) (Or.inl rfl : s _)).symm.isEmbedding.t2Space

private theorem identifyCollapse {A : Type} [TopologicalSpace A] [CompactSpace A]
    (s : A → Prop) (Z : BasedSpace.{0}) [T2Space Z] (f : C(A,Z))
    (hf : ∀ x, f x = Z.point ↔ s x)
    (hi : ∀ x y, f x = f y → ¬s x → x = y)
    (hs : ∀ z : Z, z ≠ Z.point → ∃ x, f x = z) :
    ∃ h : BasedCollapse s ≃ₜ Z, h (basepoint s) = Z.point ∧
      ∀ x, h (diskClass s x) = f x := by
  let g : Unit ⊕ A → Z := Sum.elim (fun _ => Z.point) f
  have hg (p : Unit ⊕ A) : g p = Z.point ↔ Sum.elim (fun _ => True) s p := by
    cases p with
    | inl => exact iff_of_true rfl trivial
    | inr x => exact hf x
  let q : BasedCollapse s → Z := Quot.lift g fun a b h =>
    ((hg a).2 h.1).trans ((hg b).2 h.2).symm
  have hc : Continuous q := continuous_quot_lift _
    (continuous_sum_dom.mpr ⟨continuous_const,f.continuous⟩)
  have inj : Function.Injective q := by
    rintro ⟨a⟩ ⟨b⟩ h
    change g a = g b at h
    by_cases e : g a = Z.point
    · exact Quot.sound ⟨(hg a).1 e,(hg b).1 (h.symm.trans e)⟩
    cases a with
    | inl => exact (e rfl).elim
    | inr x =>
      cases b with
      | inl => exact (e h).elim
      | inr y => rw [hi x y h (fun hx => e ((hf x).2 hx))]
  have sur : Function.Surjective q := by
    intro z
    by_cases h : z = Z.point
    · exact ⟨basepoint s,h.symm⟩
    obtain ⟨x,hx⟩ := hs z h
    exact ⟨diskClass s x,hx⟩
  let := collapseCompact s
  exact ⟨(Equiv.ofBijective q ⟨inj,sur⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap,
    rfl,fun _ => rfl⟩

private theorem disk_unique {A : Type} {s : A → Prop} {a b : A}
    (h : diskClass s a = diskClass s b) (ha : ¬s a) : a = b :=
  ((collapse_eq_iff (S := s) (.inr a) (.inr b)).mp h).elim Sum.inr.inj
    (fun e => (ha e.1).elim)

theorem productDisksTheorem : productDisks := by
  intro A B _ _ _ _ _ _ s t hs ht X Y f
  let : CompactSpace X := collapseCompact s
  let : CompactSpace Y := collapseCompact t
  let : T2Space X := basedCollapse_t2 hs
  let : T2Space Y := basedCollapse_t2 ht
  obtain ⟨hc,hT⟩ := smashFacts X Y
  let g : C(A × B,smash X Y) :=
    ⟨fun p => pairClass (X := X) (Y := Y) (diskClass s p.1) (diskClass t p.2),
      hc.comp ((continuous_quot_mk.comp (continuous_inr.comp continuous_fst)).prodMk
        (continuous_quot_mk.comp (continuous_inr.comp continuous_snd)))⟩
  let w := fun p : X × Y => p.1 = X.point ∨ p.2 = Y.point
  let u := fun p : A × B => ((diskClass s p.1,diskClass t p.2) : X × Y)
  have hw (p) : w (u p) ↔ f p :=
    or_congr (diskClass_eq_basepoint_iff _) (diskClass_eq_basepoint_iff _)
  have he (p) : g p = (smash X Y).point ↔ f p := by
    rw [← hw]
    exact ⟨fun h => ((collapseRel_eq_iff (S := w) (u p) (X.point,Y.point)).mp h).elim
      (fun e => Or.inl (congrArg Prod.fst e)) And.left,
      fun h => Quot.sound ⟨h,Or.inl rfl⟩⟩
  have hi (p q) (h : g p = g q) (hp : ¬f p) : p = q := by
    have e := ((collapseRel_eq_iff (S := w) (u p) (u q)).mp h).resolve_right
      (fun e => hp ((hw p).mp e.1))
    exact Prod.ext (disk_unique (congrArg Prod.fst e) (fun a => hp (Or.inl a)))
      (disk_unique (congrArg Prod.snd e) (fun b => hp (Or.inr b)))
  have sur (z : smash X Y) (hz : z ≠ (smash X Y).point) : ∃ p, g p = z := by
    induction z using Quot.inductionOn with
    | _ z =>
      obtain ⟨x,y⟩ := z
      induction x using Quot.inductionOn with
      | _ x =>
        induction y using Quot.inductionOn with
        | _ y =>
          rcases x with ⟨⟩|a
          · exact (hz (Quot.sound ⟨Or.inl rfl,Or.inl rfl⟩)).elim
          rcases y with ⟨⟩|b
          · exact (hz (Quot.sound ⟨Or.inr rfl,Or.inl rfl⟩)).elim
          exact ⟨(a,b),rfl⟩
  obtain ⟨e,hb,hd⟩ := identifyCollapse f _ g he hi sur
  exact ⟨e,hb,fun a b => hd (a,b)⟩

open Set in
private theorem compactifyOpen {A P : Type} [TopologicalSpace A] [T2Space A]
    [LocallyCompactSpace A] [TopologicalSpace P] [CompactSpace P] [T2Space P]
    (i : A → P) (hi : IsOpenEmbedding i) (s : P → Prop)
    (hs : ∀ p, s p ↔ p ∉ range i) (p₀ : P) (hp : s p₀) :
    ∃ e : Quot (collapseRel s) ≃ₜ OnePoint A,
      e (Quot.mk _ p₀) = ∞ ∧ ∀ x, e (Quot.mk _ (i x)) = OnePoint.some x := by
  let f := Function.extend i OnePoint.some (fun _ => (∞ : OnePoint A))
  have onR (x) : f (i x) = OnePoint.some x := hi.injective.extend_apply _ _ _
  have offR (p) (h : s p) : f p = ∞ := Function.extend_apply' _ _ _ ((hs p).mp h)
  have hf : Continuous f := by
    apply continuous_def.mpr
    intro U hU
    have image (V : Set (OnePoint A)) (hv : ∞ ∉ V) :
        f ⁻¹' V = i '' (OnePoint.some ⁻¹' V) := by
      ext p
      constructor
      · intro h
        by_cases e : p ∈ range i
        · obtain ⟨x,rfl⟩ := e
          exact ⟨x,show OnePoint.some x ∈ V by rw [← onR]; exact h,rfl⟩
        · exact (hv (offR p ((hs p).mpr e) ▸ (show f p ∈ V from h))).elim
      · rintro ⟨x,hx,rfl⟩
        rw [mem_preimage,onR]
        exact hx
    by_cases hu : ∞ ∈ U
    · apply isClosed_compl_iff.mp
      rw [← preimage_compl,image _ (notMem_compl_iff.mpr hu)]
      exact (((OnePoint.isOpen_iff_of_mem hu).mp hU).2.image hi.continuous).isClosed
    · rw [image _ hu]
      exact hi.isOpenMap _ (hU.preimage OnePoint.continuous_coe)
  let q : Quot (collapseRel s) → OnePoint A :=
    Quot.lift f (fun a b h => (offR a h.1).trans (offR b h.2).symm)
  have hc : Continuous q := continuous_quot_lift _ hf
  have inj : Function.Injective q := by
    rintro ⟨a⟩ ⟨b⟩ h
    change f a = f b at h
    by_cases ha : a ∈ range i
    · obtain ⟨x,rfl⟩ := ha
      rw [onR] at h
      by_cases hb : b ∈ range i
      · obtain ⟨y,rfl⟩ := hb
        rw [onR] at h
        rw [OnePoint.coe_injective h]
      exact (OnePoint.coe_ne_infty x (h.trans (offR b ((hs b).mpr hb)))).elim
    · rw [offR a ((hs a).mpr ha)] at h
      by_cases hb : b ∈ range i
      · obtain ⟨y,rfl⟩ := hb
        exact (OnePoint.coe_ne_infty y ((onR y).symm.trans h.symm)).elim
      exact Quot.sound ⟨(hs a).mpr ha,(hs b).mpr hb⟩
  have sur : Function.Surjective q := by
    intro z
    induction z using OnePoint.rec with
    | infty => exact ⟨Quot.mk _ p₀,offR p₀ hp⟩
    | coe x => exact ⟨Quot.mk _ (i x),onR x⟩
  let : CompactSpace (Quot (collapseRel s)) :=
    isQuotientMap_quot_mk.surjective.compactSpace continuous_quot_mk
  exact ⟨(Equiv.ofBijective q ⟨inj,sur⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap,
    offR p₀ hp,onR⟩

private abbrev J := Set.Ioo (0 : I) 1
private def lineCoord (t : J) : ℝ := chart t.val

private theorem lineCoord_mono : StrictMono lineCoord := by
  have aux (t : J) : lineCoord t = 1 / (1 - (t.val : ℝ)) - 1 / (t.val : ℝ) := by
    have h : (0 : ℝ) < t.val := t.property.1
    have k : (t.val : ℝ) < 1 := t.property.2
    unfold lineCoord chart
    field_simp
    ring
  intro a b h
  rw [aux,aux]
  have ha : (0 : ℝ) < a.val := a.property.1
  have hb : (b.val : ℝ) < 1 := b.property.2
  have hab : (a.val : ℝ) < b.val := h
  exact sub_lt_sub (one_div_lt_one_div_of_lt (by linarith) (by linarith))
    (one_div_lt_one_div_of_lt ha hab)

private theorem lineCoord_surj : Function.Surjective lineCoord := by
  intro y
  let f := fun x : ℝ => 2*x - 1 - y*(x*(1-x))
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨x,hx,h⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f 0) (f 1) by norm_num [f])
  refine ⟨⟨⟨x, hx.1.le,hx.2.le⟩,hx.1,hx.2⟩, ?_⟩
  change (2*x-1)/(x*(1-x)) = y
  exact (div_eq_iff (mul_pos hx.1 (sub_pos.mpr hx.2)).ne').mpr (sub_eq_zero.mp h)

theorem lineFormulaTheorem : lineFormula := by
  intro B _ _ _
  let e := (StrictMono.orderIsoOfSurjective lineCoord lineCoord_mono lineCoord_surj).toHomeomorph
  let i : ℝ → I := fun x => (e.symm x).val
  have hi : IsOpenEmbedding i :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  let s := fun p : I × OnePoint B => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = ∞
  have hs (p) : s p ↔ p ∉ Set.range (Prod.map i (@OnePoint.some B)) := by
    constructor
    · rintro h ⟨⟨x,b⟩,rfl⟩
      exact h.elim (e.symm x).property.1.ne' (fun h => h.elim
        (e.symm x).property.2.ne (OnePoint.coe_ne_infty b))
    · intro h
      by_contra hn
      unfold s at hn
      push Not at hn
      let t : J := ⟨p.1,lt_of_le_of_ne bot_le hn.1.symm,lt_of_le_of_ne le_top hn.2.1⟩
      obtain ⟨b,hb⟩ := not_not.mp (mt OnePoint.notMem_range_coe_iff.mp hn.2.2)
      exact h ⟨(e t,b),Prod.ext (congrArg Subtype.val (e.symm_apply_apply t)) hb⟩
  obtain ⟨g,hg,hx⟩ := compactifyOpen _ (hi.prodMap OnePoint.isOpenEmbedding_coe)
    s hs (0,∞) (Or.inl rfl)
  refine ⟨g,hg,?_⟩
  intro t ht ht' b
  let v : J := ⟨t,lt_of_le_of_ne bot_le ht.symm,lt_of_le_of_ne le_top ht'⟩
  have he : i (chart t) = t := congrArg Subtype.val (e.symm_apply_apply v)
  have h := hx (chart t,b)
  change g (Quot.mk _ (i (chart t),OnePoint.some b)) = _ at h
  rw [he] at h
  exact h

theorem exteriorOfHausdorff (A B : Type) [TopologicalSpace A] [TopologicalSpace B]
    [T2Space (OnePoint A)] [T2Space (OnePoint B)] : exterior A B := by
  let : T2Space A := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : T2Space B := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace A := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let : LocallyCompactSpace B := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let s := fun p : OnePoint A × OnePoint B => p.1 = ∞ ∨ p.2 = ∞
  let i := Prod.map (@OnePoint.some A) (@OnePoint.some B)
  have hs (p) : s p ↔ p ∉ Set.range i := by
    constructor
    · rintro h ⟨⟨a,b⟩,rfl⟩
      exact h.elim (OnePoint.coe_ne_infty a) (OnePoint.coe_ne_infty b)
    · intro h
      by_contra hn
      unfold s at hn
      push Not at hn
      obtain ⟨a,ha⟩ := not_not.mp (mt OnePoint.notMem_range_coe_iff.mp hn.1)
      obtain ⟨b,hb⟩ := not_not.mp (mt OnePoint.notMem_range_coe_iff.mp hn.2)
      exact h ⟨(a,b),Prod.ext ha hb⟩
  have aux := compactifyOpen i
    (OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe) s hs (∞,∞) (Or.inl rfl)
  change ∃ h : @Homeomorph (Quot (collapseRel s)) (OnePoint (A × B))
      (@instTopologicalSpaceQuot _ _ (TopologicalSpace.compactlyGenerated.{0}
        (OnePoint A × OnePoint B))) _,
    h (Quot.mk _ (∞,∞)) = ∞ ∧ ∀ a b, h (Quot.mk _ (i (a,b))) = OnePoint.some (a,b)
  have ht : TopologicalSpace.compactlyGenerated.{0} (OnePoint A × OnePoint B) =
      (inferInstance : TopologicalSpace (OnePoint A × OnePoint B)) := eq_compactlyGenerated.symm
  rw [ht]
  obtain ⟨e,he,h⟩ := aux
  exact ⟨e,he,fun a b => h (a,b)⟩

section
open Set JointTopology.Bundles.Frames
variable {K : Type} [RCLike K] {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {eval : ∀ r N, Frame K r N × Std K r → T r N}

theorem Tower.exteriorFormula (A : Tower K T eval) (r s N M : ℕ) :
    exterior (T r N) (T s M) := by
  let := A.haus r N
  let := A.haus s M
  exact exteriorOfHausdorff _ _

/-- An escaping sequence in a sequential final topology has closed discrete range. -/
theorem unionReduction {D : ℕ → Type} [∀ n, TopologicalSpace (D n)] [∀ n, T1Space (D n)]
    (U : GrassSpec.Union D) : GrassSpec.Factors.{u} D U.inc := by
  have mono : Monotone fun n => range (U.inc n) := by
    apply monotone_nat_of_le_succ
    rintro n _ ⟨a,rfl⟩
    exact ⟨U.step n a,U.compat n a⟩
  intro Y _ _ f
  suffices ∃ n, range f ⊆ range (U.inc n) by
    obtain ⟨n,h⟩ := this
    choose g hg using fun y => h (mem_range_self y)
    exact ⟨n,⟨g,(U.emb n).continuous_iff.mpr (f.continuous.congr fun y => (hg y).symm)⟩,hg⟩
  by_contra! h
  choose x hx out using fun n => not_subset.mp (h n)
  have closed {V : Set U.space} (hv : V ⊆ range x) : IsClosed V := by
    apply (U.finalTopology V).mpr
    intro n
    apply Set.Finite.isClosed
    apply (((finite_lt_nat n).image x).preimage (U.emb n).injective.injOn).subset
    intro z hz
    obtain ⟨m,hm⟩ := hv hz
    refine ⟨m,?_,hm⟩
    exact lt_of_not_ge fun hnm => out m (mono hnm ⟨z,hm.symm⟩)
  have comp := (isCompact_range f.continuous).of_isClosed_subset
    (closed Subset.rfl) (range_subset_iff.mpr hx)
  have disc : IsDiscrete (range x) := by
    rw [isDiscrete_iff_forall_mem_exists_isClosed]
    exact fun V hv => ⟨V,closed hv,inter_eq_left.mpr hv⟩
  choose m hm using U.cover
  obtain ⟨N,hN⟩ := ((comp.finite disc).image m).exists_le
  exact out N (mono (hN _ ⟨x N,mem_range_self _,rfl⟩) (hm (x N)))

theorem Tower.reduction (A : Tower K T eval) : A.finiteReduction := by
  intro r
  let : ∀ n, T2Space (OnePoint (T r n)) := A.haus r
  exact unionReduction (A.U r)
end

section Frames
open JointTopology.Bundles.Frames JointTopology.Bundles.Grass
open Charts Models
variable {K : Type} [RCLike K] {r s N M L : ℕ}

def addFrame (a : Frame K r N) : Frame K (r+1) (N+1) :=
  Grassmann.Tower.shiftFrame (fun _ h =>
    WithTop.coe_le_coe.mpr (Nat.succ_le_succ (WithTop.coe_le_coe.mp h))) a

theorem addFrame_spec (a : Frame K r N) : addsLine a (addFrame a) :=
  fun _ => ⟨rfl,fun _ => rfl⟩

def place (i : Fin N ↪ Fin L) : Std K N →ₗ[K] Std K L where
  toFun v := Function.extend i v 0
  map_add' x y := by
    funext j
    by_cases h : ∃ k, i k = j
    · obtain ⟨k,rfl⟩ := h
      simp [i.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
  map_smul' c x := by
    funext j
    by_cases h : ∃ k, i k = j
    · obtain ⟨k,rfl⟩ := h
      simp [i.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]

theorem pairing_place (i : Fin N ↪ Fin L) (x y : Std K N) :
    pairing (place i x) (place i y) = pairing x y := by
  symm
  apply Fintype.sum_of_injective i i.injective
  · intro j h
    change star (Function.extend i x 0 j) * Function.extend i y 0 j = 0
    rw [Function.extend_apply' _ _ _ h]
    simp
  · intro j
    change _ = star (Function.extend i x 0 (i j)) * Function.extend i y 0 (i j)
    rw [i.injective.extend_apply,i.injective.extend_apply]

def frameOfLinear (f : Std K r →ₗ[K] Std K N)
    (hf : ∀ v w, pairing (f v) (f w) = pairing v w) : Frame K r N where
  eval := zeroPad.comp f
  inj := by
    intro v w h
    have he : f v = f w := by
      funext j
      change zeroPad (f v) = zeroPad (f w) at h
      simpa using congrFun h j.val
    funext j
    rw [← pairing_single v j,← pairing_single w j,← hf,← hf,he]
  orth := by
    refine ⟨N,le_rfl,?_,?_⟩
    · intro v j hj
      simp [zeroPad,not_lt.mpr hj]
    · intro v w
      simpa only [LinearMap.comp_apply,zeroPad_fin] using hf v w

def juxtapose (a : Frame K r N) (b : Frame K s M) :
    Std K (r+s) →ₗ[K] Std K (N+M) where
  toFun z := Fin.append (fun j : Fin N => a.eval (fun k => z (Fin.castAdd s k)) j.val)
    (fun j : Fin M => b.eval (fun k => z (Fin.natAdd r k)) j.val)
  map_add' x y := by
    funext j
    have e (f : Fin r → Fin (r+s)) :
        (fun k => (x+y) (f k)) = (x ∘ f) + (y ∘ f) := rfl
    have e' (f : Fin s → Fin (r+s)) :
        (fun k => (x+y) (f k)) = (x ∘ f) + (y ∘ f) := rfl
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
      rw [Pi.add_apply] <;> simp only [Fin.append_left,Fin.append_right,e,e',map_add] <;> rfl
  map_smul' c x := by
    funext j
    have e {d} (f : Fin d → Fin (r+s)) :
        (fun k => (c • x) (f k)) = c • (x ∘ f) := rfl
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
      rw [Pi.smul_apply] <;> simp only [Fin.append_left,Fin.append_right,e,map_smul] <;> rfl

theorem finitePair (a : Frame K r N) (v w : Std K r) :
    pairing (fun j : Fin N => a.eval v j.val) (fun j => a.eval w j.val) = pairing v w := by
  rw [← eu_pair]
  exact Schubert.finite_inner a v w

theorem pairing_juxtapose (a : Frame K r N) (b : Frame K s M) (x y) :
    pairing (juxtapose a b x) (juxtapose a b y) = pairing x y := by
  unfold pairing
  rw [Fin.sum_univ_add,Fin.sum_univ_add]
  simp only [juxtapose,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_left,Fin.append_right]
  exact congrArg₂ (· + ·)
    (finitePair a (fun j => x (Fin.castAdd s j)) (fun j => y (Fin.castAdd s j)))
    (finitePair b (fun j => x (Fin.natAdd r j)) (fun j => y (Fin.natAdd r j)))

def blockFrame (i : Fin (N+M) ↪ Fin L) (a : Frame K r N) (b : Frame K s M) :
    Frame K (r+s) L :=
  frameOfLinear ((place i).comp (juxtapose a b)) (by
    intro v w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,pairing_place,pairing_juxtapose])

theorem blockFrame_spec (i : Fin (N+M) ↪ Fin L) (a : Frame K r N) (b : Frame K s M) :
    joined i a b (blockFrame i a b) := by
  intro v w j
  change zeroPad (place i (juxtapose a b (Fin.append v w))) j.val = _
  rw [zeroPad_fin]
  simp only [juxtapose,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_left,Fin.append_right]
  rfl
end Frames

section Placement
open JointTopology.Bundles JointTopology.Bundles.Frames JointTopology.Bundles.Grass
variable {K : Type} [RCLike K] {n L : ℕ}

def coordinateFrame (i : Fin n ↪ Fin L) : Frame K n L :=
  frameOfLinear (place i) (pairing_place i)

theorem enlargedConnected (h : n < L) : PathConnectedSpace (Frame K n L) := by
  obtain ⟨e,_⟩ := Stages.prove_comparison K L n
  have hd : 0 < Module.finrank ℝ K := Module.finrank_pos
  have hl : 0 < Module.finrank ℝ K * (L+1-n) - 1 := by
    have := Nat.mul_le_mul_right (L+1-n) hd
    omega
  let := (Stages.conn K L n h.le).2.1 hl
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

/-- A continuously parametrized action on finite representatives is independent
of the placement up to based homotopy after enlarging the ambient dimension. -/
theorem placementHomotopy {X Y : BasedSpace.{0}}
    (p : ∀ L, Frame K n L → BasedMap X Y)
    (hc : ∀ L, Continuous fun z : Frame K n L × X => p L z.1 z.2)
    (hp : ∀ L (a : Frame K n L), p (L+1) (extend (by simp) a) = p L a)
    {M : ℕ} (a : Frame K n L) (b : Frame K n M) :
    (p L a).hom.HomotopicRel (p M b).hom {X.point} := by
  have lift (l m : ℕ) (h : l ≤ m) (x : Frame K n l) :
      ∃ y : Frame K n m, p m y = p l x := by
    induction m,h using Nat.le_induction with
    | base => exact ⟨x,rfl⟩
    | succ m _ ih =>
      obtain ⟨y,hy⟩ := ih
      exact ⟨_,(hp m y).trans hy⟩
  let k := n+L+M+1
  obtain ⟨a',ha⟩ := lift L k (by unfold k; omega) a
  obtain ⟨b',hb⟩ := lift M k (by unfold k; omega) b
  rw [← ha,← hb]
  let := enlargedConnected (K := K) (show n < k by unfold k; omega)
  obtain ⟨γ⟩ := PathConnectedSpace.joined a' b'
  refine ⟨{ toFun := fun z => p k (γ z.1) z.2
            continuous_toFun := (hc k).comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x
    simp
  · intro x
    simp
  · rintro t x (rfl : x = X.point)
    exact (p k (γ t)).point_eq.trans (p k a').point_eq.symm

variable {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {eval : ∀ r N, Frame K r N × Std K r → T r N}

theorem Tower.blocks_of_family (A : Tower K T eval)
    (family : ∀ r s N M,
      let X := smash (compactify (T r N)) (compactify (T s M))
      ∃ p : ∀ L, Frame K (N+M) L → BasedMap X (A.level (r+s)),
        (∀ L, Continuous fun z : Frame K (N+M) L × X => p L z.1 z.2) ∧
        (∀ L (a : Frame K (N+M) L), p (L+1) (extend (by simp) a) = p L a) ∧
        ∀ L i (a : Frame K r N) (b : Frame K s M) v w,
          p L (coordinateFrame i) (pairClass (X := compactify (T r N)) (Y := compactify (T s M))
            (OnePoint.some (eval r N (a,v))) (OnePoint.some (eval s M (b,w)))) =
            A.rep (blockFrame i a b) (Fin.append v w)) : A.blocks := by
  intro r s N M X
  obtain ⟨p,hc,hp,h⟩ := family r s N M
  exact ⟨fun L i => p L (coordinateFrame i),
    fun L i a b => ⟨_,blockFrame_spec i a b,h L i a b⟩,
    fun _ _ i j => placementHomotopy p hc hp (coordinateFrame i) (coordinateFrame j)⟩
end Placement

section Ordered
open JointTopology.Bundles JointTopology.Bundles.Frames JointTopology.Bundles.Grass
variable {K : Type} [RCLike K] {r s N M L : ℕ}

def appendEquiv : (Std K r × Std K s) ≃ₗ[K] Std K (r+s) where
  toFun z := Fin.append z.1 z.2
  invFun z := (z ∘ Fin.castAdd s,z ∘ Fin.natAdd r)
  left_inv z := by simp [Function.comp_def]
  right_inv z := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  map_add' x y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  map_smul' c x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem pairing_append (x y : Std K r × Std K s) :
    pairing (appendEquiv x) (appendEquiv y) =
      pairing x.1 y.1 + pairing x.2 y.2 := by
  change pairing (Fin.append x.1 x.2) (Fin.append y.1 y.2) = _
  unfold pairing
  rw [Fin.sum_univ_add]
  simp

def sumIsometry (g : isometryGroup K r) (h : isometryGroup K s) :
    isometryGroup K (r+s) :=
  ⟨(appendEquiv.symm.trans (g.val.prodCongr h.val)).trans appendEquiv, by
    intro x y
    obtain ⟨x,rfl⟩ := (appendEquiv (r := r) (s := s)).surjective x
    obtain ⟨y,rfl⟩ := (appendEquiv (r := r) (s := s)).surjective y
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,pairing_append,
      LinearEquiv.prodCongr_apply]
    exact congrArg₂ (· + ·) (g.property _ _) (h.property _ _)⟩

theorem sumIsometry_det (g : isometryGroup K r) (h : isometryGroup K s) :
    LinearEquiv.det (sumIsometry g h).val = LinearEquiv.det g.val * LinearEquiv.det h.val := by
  unfold sumIsometry
  rw [LinearEquiv.det_conj]
  apply Units.ext
  rw [Units.val_mul,LinearEquiv.coe_det,LinearEquiv.coe_det,LinearEquiv.coe_det]
  exact LinearMap.det_prodMap g.val.toLinearMap h.val.toLinearMap

def sumRotation (g : rotationGroup r) (h : rotationGroup s) : rotationGroup (r+s) :=
  ⟨sumIsometry g.val h.val, by
    change LinearEquiv.det (sumIsometry g.val h.val).val = 1
    rw [sumIsometry_det,show LinearEquiv.det g.val.val = 1 from g.property,
      show LinearEquiv.det h.val.val = 1 from h.property,one_mul]⟩

def actBlock (c : Frame K (N+M) L) (a : Frame K r N) (b : Frame K s M) :
    Frame K (r+s) L where
  eval := c.eval.comp (juxtapose a b)
  inj := by
    apply c.inj.comp
    intro x y e
    funext j
    rw [← Charts.pairing_single x j,← Charts.pairing_single y j,
      ← pairing_juxtapose a b,← pairing_juxtapose a b,e]
  orth := by
    obtain ⟨l,hl,hz,hp⟩ := c.orth
    exact ⟨l,hl,fun _ => hz _,fun v w =>
      (hp (juxtapose a b v) (juxtapose a b w)).trans (pairing_juxtapose a b v w)⟩

theorem actBlock_coord (i : Fin (N+M) ↪ Fin L) (a : Frame K r N) (b : Frame K s M) :
    actBlock (coordinateFrame i) a b = blockFrame i a b := rfl

theorem actBlock_right (c : Frame K (N+M) L) (a : Frame K r N) (b : Frame K s M)
    (g : isometryGroup K r) (h : isometryGroup K s) :
    Grass.right (actBlock c a b) (sumIsometry g h) =
      actBlock c (Grass.right a g) (Grass.right b h) := by
  apply Charts.columns_injective
  suffices e : ∀ v, (actBlock c a b).eval ((sumIsometry g h).val v) =
      (actBlock c (Grass.right a g) (Grass.right b h)).eval v from funext fun j => e _
  intro v
  obtain ⟨⟨x,y⟩,rfl⟩ := (appendEquiv (r := r) (s := s)).surjective v
  change c.eval (juxtapose a b (appendEquiv ((g.val.prodCongr h.val)
    (appendEquiv.symm (appendEquiv (x,y)))))) = _
  rw [LinearEquiv.symm_apply_apply]
  simp only [actBlock,LinearMap.comp_apply,juxtapose,LinearMap.coe_mk,AddHom.coe_mk,
    appendEquiv,LinearEquiv.coe_mk,Fin.append_left,Fin.append_right]
  rfl

theorem actBlock_oriented (c : Frame ℝ (N+M) L)
    {a a' : Frame ℝ r N} {b b' : Frame ℝ s M}
    (ha : orientedSpan a = orientedSpan a') (hb : orientedSpan b = orientedSpan b') :
    orientedSpan (actBlock c a b) = orientedSpan (actBlock c a' b') := by
  obtain ⟨g,rfl⟩ := Quotient.exact ha
  obtain ⟨h,rfl⟩ := Quotient.exact hb
  exact Quotient.sound ⟨sumRotation g h,actBlock_right c a b g.val h.val⟩

theorem actBlock_span (c : Frame K (N+M) L)
    {a a' : Frame K r N} {b b' : Frame K s M}
    (ha : spanMap a = spanMap a') (hb : spanMap b = spanMap b') :
    spanMap (actBlock c a b) = spanMap (actBlock c a' b') := by
  obtain ⟨g,rfl⟩ := Charts.same_span a a' ha
  obtain ⟨h,rfl⟩ := Charts.same_span b b' hb
  rw [← actBlock_right]
  exact (Charts.span_right _ _).symm
end Ordered

section Descent
open JointTopology.Bundles JointTopology.Bundles.Grass JointTopology.Bundles.Frames
variable {K : Type} [RCLike K] {r s N M L : ℕ}

theorem continuous_actBlock :
    Continuous (fun p : Frame K (N+M) L × Frame K r N × Frame K s M =>
      actBlock p.1 p.2.1 p.2.2) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro j
  let v : Std K (r+s) := Pi.single j 1
  have hj : Continuous (fun p : Frame K r N × Frame K s M => juxtapose p.1 p.2 v) := by
    apply continuous_pi
    intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [juxtapose,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_left]
      exact (continuous_apply i.val).comp
        (Models.vector_cont.comp (continuous_fst.prodMk continuous_const))
    · simp only [juxtapose,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_right]
      exact (continuous_apply i.val).comp
        (Models.vector_cont.comp (continuous_snd.prodMk continuous_const))
  exact Models.vector_cont.comp (continuous_fst.prodMk (hj.comp continuous_snd))

theorem actBlock_eval (c : Frame K (N+M) L) (a : Frame K r N) (b : Frame K s M)
    (v : Std K r) (w : Std K s) :
    (actBlock c a b).eval (Fin.append v w) =
      c.eval (Fin.append (fun j : Fin N => a.eval v j.val) (fun j : Fin M => b.eval w j.val)) := by
  simp only [actBlock,LinearMap.comp_apply,juxtapose,LinearMap.coe_mk,AddHom.coe_mk,
    Fin.append_left,Fin.append_right]

def RespectsBlocks (T : ℕ → ℕ → Type)
    (ev : ∀ r N, Frame K r N × Std K r → T r N) : Prop :=
  ∀ {r s N M L} (c : Frame K (N+M) L) (a a' : Frame K r N) (b b' : Frame K s M)
    v v' w w', ev r N (a,v) = ev r N (a',v') → ev s M (b,w) = ev s M (b',w') →
    ev (r+s) L (actBlock c a b,Fin.append v w) =
      ev (r+s) L (actBlock c a' b',Fin.append v' w')

theorem oriented_respectsBlocks : RespectsBlocks SOtotal (K := ℝ) (fun _ _ => evaluateOriented) := by
  intro r s N M L c a a' b b' v v' w w' ha hb
  apply (Models.oriented (r+s) L).ext
  · exact actBlock_oriented c (congrArg OrientedTautological.base ha)
      (congrArg OrientedTautological.base hb)
  · have e : a.eval v = a'.eval v' := congrArg (fun z => z.vector.val) ha
    have f : b.eval w = b'.eval w' := congrArg (fun z => z.vector.val) hb
    change (actBlock c a b).eval (Fin.append v w) = (actBlock c a' b').eval (Fin.append v' w')
    rw [actBlock_eval,actBlock_eval,e,f]

theorem complex_respectsBlocks : RespectsBlocks Utotal (K := ℂ) (fun _ _ => evaluate) := by
  intro r s N M L c a a' b b' v v' w w' ha hb
  apply (Models.standard ℂ (r+s) L).ext
  · exact actBlock_span c (congrArg Grass.Tautological.base ha) (congrArg Grass.Tautological.base hb)
  · have e : a.eval v = a'.eval v' := congrArg (fun z => z.vector.val) ha
    have f : b.eval w = b'.eval w' := congrArg (fun z => z.vector.val) hb
    change (actBlock c a b).eval (Fin.append v w) = (actBlock c a' b').eval (Fin.append v' w')
    rw [actBlock_eval,actBlock_eval,e,f]
end Descent

section CompactFrames
open JointTopology.Bundles JointTopology.Bundles.Grass JointTopology.Bundles.Frames
open Charts Set
variable {K : Type} [RCLike K] {r N : ℕ}

theorem frameHausdorff : T2Space (Frame K r N) := by
  obtain ⟨e,_⟩ := Stages.prove_comparison K N r
  exact e.isEmbedding.t2Space

theorem frameCompact : CompactSpace (Frame K r N) := by
  obtain ⟨e,_⟩ := Stages.prove_comparison K N r
  let D := {a : Fin r → Stages.Ambient K N | Orthonormal K a}
  have hd : IsClosed D := by
    simp only [D,orthonormal_iff_ite,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  have hc : IsCompact D := by
    apply (isCompact_closedBall (0 : Fin r → Stages.Ambient K N) 1).of_isClosed_subset hd
    intro a ha
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (show Orthonormal K a from ha).norm_eq_one i |>.le
  let : CompactSpace (Stages.V K N r) := isCompact_iff_compactSpace.mp hc
  exact e.symm.surjective.compactSpace e.symm.continuous

theorem evalProper {Z : Type} [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z]
    (f : Frame K r N × Std K r → Z) (hf : Continuous f)
    (v : Z → ℕ → K) (hv : Continuous v) (he : ∀ a x, v (f (a,x)) = a.eval x) :
    IsProperMap f := by
  let : CompactSpace (Frame K r N) := frameCompact
  let q : Z → Euc K N := fun z => eu (fun i => v z i.val)
  have cq : Continuous q := eu.continuous.comp (continuous_pi fun i =>
    (continuous_apply i.val).comp hv)
  have hn (a : Frame K r N) (x : Std K r) : ‖q (f (a,x))‖ = ‖eu x‖ := by
    have h : inner K (q (f (a,x))) (q (f (a,x))) = inner K (eu x) (eu x) := by
      unfold q
      rw [he,eu_pair,eu_pair,finitePair]
    rw [norm_eq_sqrt_re_inner (𝕜 := K), h, ← norm_eq_sqrt_re_inner]
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hf,?_⟩
  intro S hS
  obtain ⟨R,hR⟩ := (hS.image cq).isBounded.exists_norm_le
  apply (isCompact_univ.prod ((isCompact_closedBall (0 : Euc K r) R).image
    eu.symm.continuous)).of_isClosed_subset (hS.isClosed.preimage hf)
  rintro ⟨a,x⟩ h
  refine ⟨trivial,eu x,?_,eu.symm_apply_apply x⟩
  rw [Metric.mem_closedBall,dist_zero_right,← hn a x]
  exact hR _ (mem_image_of_mem q h)
end CompactFrames

section Proper
open Filter Function
variable {P D Z Y : Type} [TopologicalSpace P] [TopologicalSpace D]
  [TopologicalSpace Z] [TopologicalSpace Y]

theorem descendProper (q : D → Y) (hq : IsProperMap q) (hs : Surjective q)
    (f : D → Z) (hf : IsProperMap f) (he : ∀ x y, q x = q y → f x = f y) :
    ∃ g : Y → Z, IsProperMap g ∧ ∀ x, g (q x) = f x := by
  let g := f ∘ surjInv hs
  have hg : g ∘ q = f := funext fun x => he _ _ (surjInv_eq hs (q x))
  have hc : Continuous g := (hq.isClosedMap.isQuotientMap hq.continuous hs).continuous_iff.mpr
    (hg.symm ▸ hf.continuous)
  exact ⟨g,isProperMap_of_comp_of_surj hq.continuous hc (hg.symm ▸ hf) hs,congrFun hg⟩

theorem properFamily [CompactSpace P] [T2Space P] [T2Space D] [LocallyCompactSpace D]
    [T2Space Z] [LocallyCompactSpace Z] (f : P × D → Z) (hf : IsProperMap f) :
    Continuous (fun z : P × OnePoint D => OnePoint.map (fun d => f (z.1,d)) z.2) := by
  rcases isEmpty_or_nonempty P with h|hp
  · exact continuous_of_discreteTopology
  let p := Classical.choice hp
  let i := Prod.map (@id P) (@OnePoint.some D)
  let s := fun z : P × OnePoint D => z.2 = ∞
  have hs (z) : s z ↔ z ∉ Set.range i := by
    rw [show s z = (z.2 = ∞) from rfl,← OnePoint.notMem_range_coe_iff]
    exact not_congr ⟨fun ⟨d,h⟩ => ⟨(z.1,d),Prod.ext rfl h⟩,
      fun ⟨x,h⟩ => ⟨x.2,congrArg Prod.snd h⟩⟩
  obtain ⟨e,hb,hd⟩ := compactifyOpen i
    (IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe) s hs (p,∞) rfl
  have h : Continuous (OnePoint.map f) := OnePoint.continuous_map hf.continuous (by
    rw [coclosedCompact_eq_cocompact,coclosedCompact_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp hf).2)
  apply (h.comp (e.continuous.comp continuous_quot_mk)).congr
  rintro ⟨a,x⟩
  induction x using OnePoint.rec with
  | infty =>
    have he : Quot.mk (collapseRel s) (a,∞) = Quot.mk _ (p,∞) := Quot.sound ⟨rfl,rfl⟩
    simp only [comp_apply,he,hb,OnePoint.map_infty]
  | coe d =>
    change OnePoint.map f (e (Quot.mk _ (i (a,d)))) = _
    rw [hd]
    rfl
end Proper

section BlockProper
open JointTopology.Bundles JointTopology.Bundles.Grass JointTopology.Bundles.Frames
variable {K : Type} [RCLike K] {r s N M L : ℕ}
abbrev Raw (K : Type) [RCLike K] (r N : ℕ) := Frame K r N × Std K r

def blockRaw (p : Frame K (N+M) L × Raw K r N × Raw K s M) : Raw K (r+s) L :=
  (actBlock p.1 p.2.1.1 p.2.2.1,Fin.append p.2.1.2 p.2.2.2)

theorem properBlockRaw : IsProperMap (@blockRaw K _ r s N M L) := by
  let : T2Space (Frame K (r+s) L) := frameHausdorff
  let : CompactSpace (Frame K (N+M) L) := frameCompact
  let : CompactSpace (Frame K r N) := frameCompact
  let : CompactSpace (Frame K s M) := frameCompact
  let e : (Std K r × Std K s) ≃L[K] Std K (r+s) := appendEquiv.toContinuousLinearEquiv
  let f := fun p : Frame K (N+M) L × Raw K r N × Raw K s M => (p.2.1.2,p.2.2.2)
  have pf : IsProperMap f := (isProperMap_snd_of_compactSpace.prodMap
    isProperMap_snd_of_compactSpace).comp isProperMap_snd_of_compactSpace
  apply isProperMap_of_comp_of_t2 _ continuous_snd (e.toHomeomorph.isProperMap.comp pf)
  exact (continuous_actBlock.comp (continuous_fst.prodMk
    ((continuous_snd.fst.fst).prodMk continuous_snd.snd.fst))).prodMk
    (e.continuous.comp pf.continuous)

variable {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {evl : ∀ r N, Raw K r N → T r N}

theorem finiteBlockMap (hp : ∀ r N, IsProperMap (evl r N))
    (hs : ∀ r N, Function.Surjective (evl r N)) (he : RespectsBlocks T evl)
    (r s N M L : ℕ) :
    ∃ g : Frame K (N+M) L × T r N × T s M → T (r+s) L,
      IsProperMap g ∧ ∀ c a b v w, g (c,evl r N (a,v),evl s M (b,w)) =
        evl (r+s) L (actBlock c a b,Fin.append v w) := by
  have hq := (isProperMap_id (X := Frame K (N+M) L)).prodMap ((hp r N).prodMap (hp s M))
  have hsur := (Function.surjective_id (α := Frame K (N+M) L)).prodMap
    ((hs r N).prodMap (hs s M))
  obtain ⟨g,pg,hg⟩ := descendProper _ hq hsur _ ((hp (r+s) L).comp properBlockRaw) (by
    rintro ⟨c,⟨a,v⟩,b,w⟩ ⟨c',⟨a',v'⟩,b',w'⟩ h
    have ce : c = c' := congrArg Prod.fst h
    subst c'
    exact he c a a' b b' v v' w w' (congrArg (fun z => z.2.1) h) (congrArg (fun z => z.2.2) h))
  exact ⟨g,pg,fun c a b v w => hg (c,(a,v),b,w)⟩
end BlockProper

section UniversalBlocks
open JointTopology.Bundles JointTopology.Bundles.Grass JointTopology.Bundles.Frames
variable {K : Type} [RCLike K] {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {evl : ∀ r N, Raw K r N → T r N}

theorem Tower.blocks_of_eval (A : Tower K T evl)
    (hp : ∀ r N, IsProperMap (evl r N))
    (hs : ∀ r N, Function.Surjective (evl r N)) (he : RespectsBlocks T evl) : A.blocks := by
  let : ∀ r N, T2Space (OnePoint (T r N)) := A.haus
  let : ∀ r N, T2Space (T r N) := fun _ _ => OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : ∀ r N, LocallyCompactSpace (T r N) := fun _ _ =>
    OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  apply A.blocks_of_family
  intro r s N M X
  obtain ⟨e,hb,hd⟩ := A.exteriorFormula r s N M
  choose g pg hg using finiteBlockMap hp hs he r s N M
  let f := fun L (c : Frame K (N+M) L) (x : X) =>
    (A.U (r+s)).inc L (OnePoint.map (fun z => g L (c,z)) (e x))
  have hc (L) : Continuous (fun z : Frame K (N+M) L × X => f L z.1 z.2) := by
    let : CompactSpace (Frame K (N+M) L) := frameCompact
    let : T2Space (Frame K (N+M) L) := frameHausdorff
    exact ((A.U (r+s)).emb L).continuous.comp ((properFamily _ (pg L)).comp
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  have hf (L) (c : Frame K (N+M) L) : f L c X.point = A.pt (r+s) := by
    unfold f
    rw [show e X.point = ∞ from hb,OnePoint.map_infty,A.basedInc]
  let p (L) (c : Frame K (N+M) L) : BasedMap X (A.level (r+s)) :=
    ⟨⟨f L c,(hc L).comp (continuous_const.prodMk continuous_id)⟩, hf L c⟩
  refine ⟨p,hc,?_,?_⟩
  · intro L c
    apply BasedMap.ext
    intro x
    change f (L+1) _ x = f L c x
    unfold f
    generalize e x = z
    induction z using OnePoint.rec with
    | infty => rw [OnePoint.map_infty,OnePoint.map_infty,A.basedInc,A.basedInc]
    | coe z =>
      obtain ⟨u,v⟩ := z
      obtain ⟨⟨a,x⟩,rfl⟩ := hs r N u
      obtain ⟨⟨b,y⟩,rfl⟩ := hs s M v
      rw [OnePoint.map_some,OnePoint.map_some,hg,hg,← (A.U (r+s)).compat L,A.step]
      rfl
  · intro L i a b v w
    change f L (coordinateFrame i) _ = _
    unfold f
    rw [hd,OnePoint.map_some,hg,actBlock_coord]
    rfl

theorem soBlocks (A : SOtower) : A.blocks := by
  apply A.blocks_of_eval _ _ oriented_respectsBlocks
  · intro r N
    let := A.haus r N
    let : T2Space (SOtotal r N) := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
    let : LocallyCompactSpace (SOtotal r N) := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
    exact evalProper _ (Models.oriented r N).ce _ (Models.oriented r N).cv (Models.oriented r N).value
  · rintro r N ⟨a,v⟩
    obtain ⟨a,rfl⟩ := Charts.oriented_surjective a
    obtain ⟨x,hx⟩ := (fiberEquiv a).surjective v
    exact ⟨(a,x),congrArg (OrientedTautological.mk _) hx⟩

theorem uBlocks (A : Utower) : A.blocks := by
  apply A.blocks_of_eval _ _ complex_respectsBlocks
  · intro r N
    let := A.haus r N
    let : T2Space (Utotal r N) := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
    let : LocallyCompactSpace (Utotal r N) := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
    exact evalProper _ (Models.standard ℂ r N).ce _ (Models.standard ℂ r N).cv
      (Models.standard ℂ r N).value
  · rintro r N ⟨a,v⟩
    obtain ⟨a,rfl⟩ := Charts.span_surjective a
    obtain ⟨x,hx⟩ := (fiberEquiv a).surjective v
    exact ⟨(a,x),congrArg (Grass.Tautological.mk _) hx⟩
end UniversalBlocks

section Assembly
open JointTopology.Bundles JointTopology.Bundles.Grass JointTopology.Bundles.Frames
open P202.Cellular JointTopology.HCWGlueSpec
variable {K : Type} [RCLike K] {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {evl : ∀ r N, Raw K r N → T r N}

/-- Finite cellular input for a fixed choice of universal bundles. -/
structure StageCells (K : Type) [RCLike K] (T : ℕ → ℕ → Type)
    [∀ r N, TopologicalSpace (T r N)] (evl : ∀ r N, Raw K r N → T r N) where
  cw : ∀ r N, CWStructure (OnePoint (T r N))
  vertex : ∀ r, letI := cw r 0
                ∃ c : Cell (OnePoint (T r 0)) 0, openCell _ 0 c = {∞}
  inc : ∀ r N, C(OnePoint (T r N),OnePoint (T r (N+1)))
  base : ∀ r N, inc r N ∞ = ∞
  rep : ∀ r N a v, inc r N (OnePoint.some (evl r N (a,v))) =
    OnePoint.some (evl r (N+1) (extend (by simp) a,v))
  cells : ∀ r N, letI := cw r N
                 letI := cw r (N+1)
                 SubcomplexMap (inc r N)

theorem StageCells.toTower (D : StageCells K T evl) : Nonempty (Tower K T evl) := by
  let : ∀ r N, CWStructure (OnePoint (T r N)) := D.cw
  have build (r) := Grassmann.Tower.build.{0} (A := fun n => OnePoint (T r n)) (D.inc r) (D.cells r)
  choose U hu using build
  refine ⟨{ U := U
            pt := fun r => (U r).inc 0 ∞
            basedInc := ?_
            vertex := ?_
            compact := fun _ _ => inferInstance
            haus := fun _ _ => inferInstance
            cg := ?_
            step := ?_ }⟩
  · intro r N
    induction N with
    | zero => rfl
    | succ n ih =>
      have h := (U r).compat n ∞
      simp only [(hu r).1,D.base] at h
      exact h.trans ih
  · intro r
    obtain ⟨c,hc⟩ := D.vertex r
    obtain ⟨d,hd⟩ := (hu r).2.2 0 0 c
    exact ⟨d,hd.symm.trans (by rw [hc,Set.image_singleton])⟩
  · intro r
    let := (U r).cw
    refine ⟨?_,(show WeakHausdorff.{0} (U r).space from weakHausdorff_of_t2)⟩
    change UCompactlyGeneratedSpace.{0} (U r).space
    apply uCompactlyGeneratedSpace_of_isClosed
    intro S hs
    apply ((U r).finalTopology S).mpr
    exact fun n => hs (CompHaus.of (OnePoint (T r n))) ⟨_,((U r).emb n).continuous⟩
  · intro r N a v
    rw [(hu r).1]
    exact D.rep r N a v

theorem assembleSO (A : SOtower)
    (d : ∀ r, BasedMap (suspension (A.level r)) (A.level (r+1)))
    (hd : ∀ r, IsEmbedding (d r).hom)
    (h : ∀ r N (a : Frame ℝ r N) (t : I), t ≠ 0 → t ≠ 1 → ∀ v,
      d r (suspMk _ t (A.rep a v)) = A.rep (addFrame a) (Fin.cons (chart t) v)) :
    orientedModel := by
  let E : Spectrum.{0} := ⟨A.level,d⟩
  exact ⟨A,d,⟨E,A.cg⟩,rfl,A.reduction,soBlocks A,hd,A.exteriorFormula,
    fun r N a => ⟨_,addFrame_spec a,h r N a⟩⟩

theorem assembleU (A : Utower)
    (d : ∀ r, BasedMap (suspension (suspension (A.level r))) (A.level (r+1)))
    (hd : ∀ r, IsEmbedding (d r).hom)
    (h : ∀ r N (a : Frame ℂ r N) (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ v,
      d r (suspMk _ t (suspMk _ u (A.rep a v))) =
        A.rep (addFrame a) (Fin.cons (⟨chart t,chart u⟩ : ℂ) v)) : complexModel := by
  obtain ⟨E,hE⟩ := interpolationTheorem A.level A.cg d
  exact ⟨A,d,E,hE,A.reduction,uBlocks A,hd,A.exteriorFormula,
    fun r N a => ⟨_,addFrame_spec a,h r N a⟩⟩
end Assembly

section Stabilization
open JointTopology.Bundles JointTopology.Bundles.Grass JointTopology.Bundles.Frames
open Grassmann.Tower
variable {K : Type} [RCLike K] {r N : ℕ}

theorem continuous_addFrame : Continuous (@addFrame K _ r N) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro j
  apply continuous_pi
  rintro (_|i)
  · exact continuous_const
  · exact (continuous_apply i).comp (Models.vector_cont.comp (continuous_id.prodMk
      (continuous_const (y := Fin.tail (Pi.single j (1 : K) : Std K (r+1))))))

theorem addFrame_eval (a : Frame K r N) (u : K) (v : Std K r) :
    (addFrame a).eval (Fin.cons u v) = Grassmann.Tower.cons u (a.eval v) := by
  funext j
  cases j with
  | zero => change (Fin.cons u v : Std K (r+1)) 0 = u; simp
  | succ i =>
    change a.eval (Fin.tail (Fin.cons u v : Std K (r+1))) i = _
    rw [Fin.tail_cons]
    rfl

theorem addFrame_vec_iff (a b : Frame K r N) (u w : K) (x y : Std K r) :
    (addFrame a).eval (Fin.cons u x) = (addFrame b).eval (Fin.cons w y) ↔
      u = w ∧ a.eval x = b.eval y := by
  rw [addFrame_eval,addFrame_eval]
  exact ⟨fun e => ⟨congrFun e 0,funext fun i => congrFun e (i+1)⟩,
    fun h => congrArg₂ Grassmann.Tower.cons h.1 h.2⟩

theorem addFrame_span_iff (a b : Frame K r N) :
    spanMap (addFrame a) = spanMap (addFrame b) ↔ spanMap a = spanMap b := by
  have he {m n : ℕ} (x y : Frame K m n) :
      spanMap x = spanMap y ↔ spanMap (extend le_top x) = spanMap (extend le_top y) := by
    constructor
    · exact congrArg (extendPlane le_top)
    · exact fun h => (Plane.mk.injEq ..).mpr (congrArg Plane.space h)
  rw [he (addFrame a) (addFrame b),he a b]
  change spanMap (upFrame (extend le_top a)) = spanMap (upFrame (extend le_top b)) ↔ _
  rw [← up_span,← up_span]
  exact up_inj.eq_iff

theorem addFrame_oriented_iff (a b : Frame ℝ r N) :
    orientedSpan (addFrame a) = orientedSpan (addFrame b) ↔ orientedSpan a = orientedSpan b := by
  have he {m n : ℕ} (x y : Frame ℝ m n) :
      orientedSpan x = orientedSpan y ↔
        orientedSpan (extend le_top x) = orientedSpan (extend le_top y) := by
    constructor
    · exact congrArg (extendOriented le_top)
    · intro h
      obtain ⟨g,e⟩ := Quotient.exact h
      exact Quotient.sound ⟨g,Charts.columns_injective (congrArg (columns (s := ⊤)) e)⟩
  rw [he (addFrame a) (addFrame b),he a b]
  change upO r (orientedSpan (extend le_top a)) = upO r (orientedSpan (extend le_top b)) ↔ _
  exact upO_inj.eq_iff

def ShiftRelation (T : ℕ → ℕ → Type) (q : ∀ r N, Raw K r N → T r N) : Prop :=
  ∀ {r N} (a b : Frame K r N) (u w : K) (x y : Std K r),
    q (r+1) (N+1) (addFrame a,Fin.cons u x) = q (r+1) (N+1) (addFrame b,Fin.cons w y) ↔
      u = w ∧ q r N (a,x) = q r N (b,y)

theorem shiftSO : ShiftRelation SOtotal (K := ℝ) (fun _ _ => evaluateOriented) := by
  intro r N a b u w x y
  constructor
  · intro h
    obtain ⟨e,f⟩ := (addFrame_vec_iff a b u w x y).mp (congrArg (fun z => z.vector.val) h)
    exact ⟨e,(Models.oriented r N).ext _ _
      ((addFrame_oriented_iff a b).mp (congrArg OrientedTautological.base h)) f⟩
  · rintro ⟨e,h⟩
    exact (Models.oriented (r+1) (N+1)).ext _ _
      ((addFrame_oriented_iff a b).mpr (congrArg OrientedTautological.base h))
      ((addFrame_vec_iff a b u w x y).mpr ⟨e,congrArg (fun z => z.vector.val) h⟩)

theorem shiftU : ShiftRelation Utotal (K := ℂ) (fun _ _ => evaluate) := by
  intro r N a b u w x y
  constructor
  · intro h
    obtain ⟨e,f⟩ := (addFrame_vec_iff a b u w x y).mp (congrArg (fun z => z.vector.val) h)
    exact ⟨e,(Models.standard ℂ r N).ext _ _
      ((addFrame_span_iff a b).mp (congrArg Grass.Tautological.base h)) f⟩
  · rintro ⟨e,h⟩
    exact (Models.standard ℂ (r+1) (N+1)).ext _ _
      ((addFrame_span_iff a b).mpr (congrArg Grass.Tautological.base h))
      ((addFrame_vec_iff a b u w x y).mpr ⟨e,congrArg (fun z => z.vector.val) h⟩)
end Stabilization

section ShiftProper
open JointTopology.Bundles JointTopology.Bundles.Grass JointTopology.Bundles.Frames
variable {K : Type} [RCLike K] {r N : ℕ}

def rawShift (p : K × Raw K r N) : Raw K (r+1) (N+1) :=
  (addFrame p.2.1,Fin.cons p.1 p.2.2)

theorem rawShiftProper : IsProperMap (@rawShift K _ r N) := by
  let : T2Space (Frame K (r+1) (N+1)) := frameHausdorff
  let : CompactSpace (Frame K r N) := frameCompact
  let g : Raw K (r+1) (N+1) → K × Std K r := fun z => (z.2 0,fun i => z.2 i.succ)
  have hg : Continuous g := ((continuous_apply 0).comp continuous_snd).prodMk
    (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd)
  have e : g ∘ (@rawShift K _ r N) = Prod.map id Prod.snd := by
    funext z
    simp [g,rawShift]
    rfl
  apply isProperMap_of_comp_of_t2 _ hg (e.symm ▸ isProperMap_id.prodMap isProperMap_snd_of_compactSpace)
  apply (continuous_addFrame.comp continuous_snd.fst).prodMk
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simp; exact continuous_fst
  | succ i => simp; exact (continuous_apply i).comp continuous_snd.snd

variable {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {q : ∀ r N, Raw K r N → T r N}

theorem finiteShift (hp : ∀ r N, IsProperMap (q r N))
    (hs : ∀ r N, Function.Surjective (q r N)) (he : ShiftRelation T q) (r N : ℕ) :
    ∃ f : K × T r N → T (r+1) (N+1), IsProperMap f ∧ Function.Injective f ∧
      ∀ u a x, f (u,q r N (a,x)) = q (r+1) (N+1) (addFrame a,Fin.cons u x) := by
  obtain ⟨f,pf,hf⟩ := descendProper _ ((isProperMap_id (X := K)).prodMap (hp r N))
    (Function.surjective_id.prodMap (hs r N)) _ ((hp (r+1) (N+1)).comp rawShiftProper) (by
      rintro ⟨u,a,x⟩ ⟨w,b,y⟩ e
      exact (he a b u w x y).mpr ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩)
  have eq (u a x) : f (u,q r N (a,x)) = q (r+1) (N+1) (addFrame a,Fin.cons u x) :=
    hf (u,a,x)
  refine ⟨f,pf,?_,eq⟩
  rintro ⟨u,z⟩ ⟨w,t⟩ h
  obtain ⟨⟨a,x⟩,rfl⟩ := hs r N z
  obtain ⟨⟨b,y⟩,rfl⟩ := hs r N t
  rw [eq,eq,he] at h
  exact Prod.ext h.1 h.2
end ShiftProper


section TotalSpaces
open JointTopology.Bundles JointTopology.Bundles.Grass JointTopology.Bundles.Frames
open Models Charts
variable {K : Type} [RCLike K] {r N : ℕ} {B Z : Type} [TopologicalSpace B] [TopologicalSpace Z]

theorem evaluationSurj (E : Evaluation K r N B Z) (hs : Function.Surjective E.q) :
    Function.Surjective E.ev := by
  intro z
  obtain ⟨a,h⟩ := hs (E.base z)
  obtain ⟨v,hv⟩ := E.onto a z h.symm
  exact ⟨(a,v),E.ext _ _ ((E.proj a v).trans h) ((E.value a v).trans hv)⟩

theorem evaluationHaus [T2Space B] (E : Evaluation K r N B Z)
    (hs : Function.Surjective E.q) (hc : IsCoinducing E.ev) : T2Space (OnePoint Z) := by
  let : CompactSpace (Frame K r N) := frameCompact
  let : CompactSpace B := hs.compactSpace E.cq
  have hq : IsQuotientMap E.ev := ⟨hc,evaluationSurj E hs⟩
  have hb : Continuous E.base := by
    apply hq.continuous_iff.mpr
    exact (E.cq.comp continuous_fst).congr fun p => (E.proj p.1 p.2).symm
  let j := fun z : Z => (E.base z,fun i : Fin N => E.vec z i.val)
  have cj : Continuous j :=
    hb.prodMk (continuous_pi fun i => (continuous_apply i.val).comp E.cv)
  have hpad (a : Frame K r N) (v) : zeroPad (j (E.ev (a,v))).2 = a.eval v := by
    funext i
    by_cases h : i < N
    · simpa [j,E.value] using zeroPad_fin (j (E.ev (a,v))).2 ⟨i,h⟩
    · simp [zeroPad,h,(Stages.padded a).1 v i (le_of_not_gt h)]
  have proper := evalProper (j ∘ E.ev) (cj.comp E.ce)
    (fun p => zeroPad p.2) ((zeroPad (K := K) (N := N)).continuous_of_finiteDimensional.comp
      continuous_snd) hpad
  have inj : Function.Injective j := by
    intro x y h
    obtain ⟨⟨a,v⟩,rfl⟩ := hq.surjective x
    obtain ⟨⟨b,w⟩,rfl⟩ := hq.surjective y
    apply E.ext _ _ (congrArg Prod.fst h)
    rw [E.value,E.value,← hpad a v,← hpad b w,h]
  have emb : IsClosedEmbedding j :=
    IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
      ⟨cj,inj,(isProperMap_of_comp_of_surj E.ce cj proper hq.surjective).isClosedMap⟩
  let := emb.isEmbedding.t2Space
  let := emb.locallyCompactSpace
  infer_instance

theorem orientedTotalHaus (r N : ℕ) : T2Space (OnePoint (SOtotal r N)) := by
  have ht : T2Space (Oriented r ↑N) := by
    cases r with
    | zero =>
      let : Subsingleton (Oriented 0 ↑N) := by
        constructor
        intro x y
        obtain ⟨a,rfl⟩ := oriented_surjective x
        obtain ⟨b,rfl⟩ := oriented_surjective y
        exact congrArg orientedSpan (columns_injective (funext fun i => i.elim0))
      infer_instance
    | succ n => exact (orientedT2 _ (Nat.succ_pos n)).1 N
  exact evaluationHaus (Models.oriented r N) oriented_surjective ⟨rfl⟩

theorem complexTotalHaus (r N : ℕ) : T2Space (OnePoint (Utotal r N)) := by
  have ht : T2Space (Plane ℂ r ↑N) := by
    cases r with
    | zero =>
      let := ((Schubert.start ℂ).1 (↑N)).some
      infer_instance
    | succ n => exact (planesT2 ℂ _ (Nat.succ_pos n)).1 N
  exact evaluationHaus (Models.standard ℂ r N) span_surjective ⟨rfl⟩

theorem properEvaluation (E : Evaluation K r N B Z) (ht : T2Space (OnePoint Z)) :
    IsProperMap E.ev := by
  let : T2Space Z := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace Z := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  exact evalProper _ E.ce _ E.cv E.value

theorem finiteSOShift (r N : ℕ) :
    ∃ f : ℝ × SOtotal r N → SOtotal (r+1) (N+1), IsProperMap f ∧ Function.Injective f ∧
      ∀ u (a : Frame ℝ r N) x, f (u,evaluateOriented (a,x)) =
        evaluateOriented (addFrame a,Fin.cons u x) :=
  finiteShift (fun n m => properEvaluation (Models.oriented n m) (orientedTotalHaus n m))
    (fun n m => evaluationSurj (Models.oriented n m) oriented_surjective) shiftSO r N

theorem finiteUShift (r N : ℕ) :
    ∃ f : ℂ × Utotal r N → Utotal (r+1) (N+1), IsProperMap f ∧ Function.Injective f ∧
      ∀ u (a : Frame ℂ r N) x, f (u,evaluate (a,x)) =
        evaluate (addFrame a,Fin.cons u x) :=
  finiteShift (fun n m => properEvaluation (Models.standard ℂ n m) (complexTotalHaus n m))
    (fun n m => evaluationSurj (Models.standard ℂ n m) span_surjective) shiftU r N
end TotalSpaces


section FiniteSuspension
open JointTopology.Bundles.Grass

def suspCongr {X Y : BasedSpace.{0}} (h : X ≃ₜ Y) (e : h X.point = Y.point) :
    suspension X ≃ₜ suspension Y where
  toFun := suspMap (⟨⟨h,h.continuous⟩,e⟩ : BasedMap X Y)
  invFun := suspMap (⟨⟨h.symm,h.symm.continuous⟩,h.symm_apply_eq.mpr e.symm⟩ : BasedMap Y X)
  left_inv := by
    rintro ⟨t,x⟩
    change suspMk X t (h.symm (h x)) = _
    rw [h.symm_apply_apply]
    rfl
  right_inv := by
    rintro ⟨t,y⟩
    change suspMk Y t (h (h.symm y)) = _
    rw [h.apply_symm_apply]
    rfl
  continuous_toFun := (suspMap (⟨⟨h,h.continuous⟩,e⟩ : BasedMap X Y)).hom.continuous
  continuous_invFun := (suspMap (⟨⟨h.symm,h.symm.continuous⟩,h.symm_apply_eq.mpr e.symm⟩ :
    BasedMap Y X)).hom.continuous

theorem complexLineFormula (B : Type) [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B] :
    ∃ e : suspension (suspension (compactify B)) ≃ₜ OnePoint (ℂ × B),
      e (suspension (suspension (compactify B))).point = ∞ ∧
      ∀ t u : I, t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ b : B,
        e (suspMk _ t (suspMk (compactify B) u (OnePoint.some b))) =
          OnePoint.some ((⟨chart t,chart u⟩ : ℂ),b) := by
  obtain ⟨g,hg,eg⟩ := lineFormulaTheorem B
  obtain ⟨h,hh,eh⟩ := lineFormulaTheorem (ℝ × B)
  let a := suspCongr (X := suspension (compactify B)) (Y := compactify (ℝ × B)) g hg
  let k := (Homeomorph.prodAssoc ℝ ℝ B).symm.trans
    (Complex.equivRealProdCLM.symm.toHomeomorph.prodCongr (Homeomorph.refl B))
  refine ⟨(a.trans h).trans k.onePointCongr,?_,?_⟩
  · have ha : a (suspension (suspension (compactify B))).point =
        (suspension (compactify (ℝ × B))).point :=
      suspMk_eq_point (X := compactify (ℝ × B)) (t := 0) (x := g (suspension (compactify B)).point) (Or.inl rfl)
    rw [Homeomorph.trans_apply,Homeomorph.trans_apply,ha,hh]
    rfl
  · intro t u ht ht' hu hu' b
    change k.onePointCongr (h (suspMk (compactify (ℝ × B)) t
      (g (suspMk (compactify B) u (OnePoint.some b))))) = _
    rw [eg u hu hu',eh t ht ht']
    rfl

theorem compactifyShift {D Z : Type} [TopologicalSpace D] [TopologicalSpace Z]
    [T2Space (OnePoint D)] [T2Space (OnePoint Z)] (f : D → Z)
    (hf : IsProperMap f) (hi : Function.Injective f) :
    IsClosedEmbedding (OnePoint.map f) := by
  let : T2Space D := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : T2Space Z := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace Z := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  have hc := OnePoint.continuous_map hf.continuous (by
    rw [Filter.coclosedCompact_eq_cocompact,Filter.coclosedCompact_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp hf).2)
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap hc _ hc.isClosedMap
  intro x y
  induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
    simp [hi.eq_iff]

theorem suspendedSOShift (r N : ℕ) :
    ∃ d : BasedMap (suspension (compactify (SOtotal r N))) (compactify (SOtotal (r+1) (N+1))),
      IsClosedEmbedding d.hom ∧ ∀ t : I, t ≠ 0 → t ≠ 1 → ∀ (a : Frame ℝ r N) v,
      d (suspMk _ t (OnePoint.some (evaluateOriented (a,v)))) =
        OnePoint.some (evaluateOriented (addFrame a,Fin.cons (chart t) v)) := by
  let := orientedTotalHaus r N
  let := orientedTotalHaus (r+1) (N+1)
  let : T2Space (SOtotal r N) := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace (SOtotal r N) := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  obtain ⟨f,hf,hi,eq⟩ := finiteSOShift r N
  obtain ⟨e,hb,he⟩ := lineFormulaTheorem (SOtotal r N)
  have emb := (compactifyShift f hf hi).comp e.isClosedEmbedding
  refine ⟨⟨⟨_,emb.continuous⟩,?_⟩,emb,?_⟩
  · change OnePoint.map f (e _) = ∞
    rw [hb,OnePoint.map_infty]
  · intro t h h' a v
    change OnePoint.map f (e _) = _
    rw [he t h h',OnePoint.map_some,eq]

theorem suspendedUShift (r N : ℕ) :
    ∃ d : BasedMap (suspension (suspension (compactify (Utotal r N))))
        (compactify (Utotal (r+1) (N+1))),
      IsClosedEmbedding d.hom ∧ ∀ t u : I, t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 →
      ∀ (a : Frame ℂ r N) v, d (suspMk _ t (suspMk _ u (OnePoint.some (evaluate (a,v))))) =
        OnePoint.some (evaluate (addFrame a,Fin.cons (⟨chart t,chart u⟩ : ℂ) v)) := by
  let := complexTotalHaus r N
  let := complexTotalHaus (r+1) (N+1)
  let : T2Space (Utotal r N) := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace (Utotal r N) := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  obtain ⟨f,hf,hi,eq⟩ := finiteUShift r N
  obtain ⟨e,hb,he⟩ := complexLineFormula (Utotal r N)
  have emb := (compactifyShift f hf hi).comp e.isClosedEmbedding
  refine ⟨⟨⟨_,emb.continuous⟩,?_⟩,emb,?_⟩
  · change OnePoint.map f (e _) = ∞
    rw [hb,OnePoint.map_infty]
  · intro t u h h' k k' a v
    change OnePoint.map f (e _) = _
    rw [he t u h h' k k',OnePoint.map_some,eq]

end FiniteSuspension

section DirectLimit
open Set

/-- A presentation by a sequence of based subspaces with the final topology. -/
structure Presentation (X : BasedSpace.{0}) (D : ℕ → BasedSpace.{0}) where
  inc : ∀ n, BasedMap (D n) X
  inj : ∀ n, Function.Injective (inc n)
  cover : ∀ x : X, ∃ n, x ∈ range (inc n)
  finalTop : ∀ s : Set X, (∀ n, IsClosed (inc n ⁻¹' s)) → IsClosed s
  step : ∀ n, BasedMap (D n) (D (n+1))
  compat : ∀ n x, inc (n+1) (step n x) = inc n x

namespace Presentation
variable {X Y : BasedSpace.{0}} {D E : ℕ → BasedSpace.{0}}

theorem quotient (A : Presentation X D) :
    IsQuotientMap (fun p : Σ n, D n => A.inc p.1 p.2) := by
  refine isQuotientMap_iff_isClosed.mpr ⟨?_,?_⟩
  · intro x
    obtain ⟨n,u,hu⟩ := A.cover x
    exact ⟨⟨n,u⟩,hu⟩
  · intro s
    exact ⟨fun h => h.preimage (continuous_sigma_iff.mpr fun n => (A.inc n).hom.continuous),
      fun h => A.finalTop s fun n => h.preimage (continuous_sigmaMk (i := n))⟩

theorem suspInj {f : BasedMap X Y} (h : Function.Injective f) :
    Function.Injective (suspMap f) := by
  rintro ⟨t,x⟩ ⟨u,y⟩ e
  let s := fun p : I × Y => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = Y.point
  rcases (collapseRel_eq_iff (S := s) (t,f x) (u,f y)).mp e with e|⟨e,g⟩
  · obtain ⟨et,ex⟩ := Prod.mk.inj e
    subst u
    rw [h ex]
  · have aux (t : I) (x : X) (hx : s (t,f x)) : t = 0 ∨ t = 1 ∨ x = X.point :=
      hx.imp_right fun h' => h'.imp_right fun e' => h (e'.trans f.point_eq.symm)
    exact Quot.sound ⟨aux t x e,aux u y g⟩

def susp (A : Presentation X D) :
    Presentation (suspension X) (fun n => suspension (D n)) where
  inc n := suspMap (A.inc n)
  inj n := suspInj (A.inj n)
  cover := by
    rintro ⟨t,x⟩
    obtain ⟨n,y,rfl⟩ := A.cover x
    exact ⟨n,suspMk _ t y,rfl⟩
  finalTop := by
    intro s hs
    apply isQuotientMap_quot_mk.isClosed_preimage.mp
    let f := fun p : X × I => suspMk X p.2 p.1
    have hh (n) : IsClosed ((fun p : D n × I => f (A.inc n p.1,p.2)) ⁻¹' s) :=
      (hs n).preimage ((continuous_suspMk (D n)).comp continuous_swap)
    have hd : IsClosed ((fun p : (Σ n, D n) × I => f (A.inc p.1.1 p.1.2,p.2)) ⁻¹' s) := by
      let e : ((Σ n, D n) × I) ≃ₜ (Σ n, D n × I) := Homeomorph.sigmaProdDistrib
      exact e.symm.isQuotientMap.isClosed_preimage.mp (isClosed_sigma_iff.mpr hh)
    have hq := A.quotient
    have hz : IsClosed (f ⁻¹' s) := by
      rw [← isOpen_compl_iff, isOpen_iff_continuous_mem]
      apply hq.continuous_lift_prod_left
      rw [continuous_Prop]
      exact hd.isOpen_compl
    exact hz.preimage continuous_swap
  step n := suspMap (A.step n)
  compat := by
    rintro n ⟨t,x⟩
    exact congrArg (suspMk X t) (A.compat n x)

/-- Glue closed embeddings over the shifted stages. The pullback condition
ensures that each target stage tests closedness on a single source stage. -/
theorem glue (A : Presentation X D) (B : Presentation Y E)
    (d : ∀ n, BasedMap (D n) (E (n+1))) (hd : ∀ n, IsClosedEmbedding (d n).hom)
    (comm : ∀ n x, d (n+1) (A.step n x) = B.step (n+1) (d n x))
    (pull : ∀ n x, d (n+1) x ∈ range (B.step (n+1)) → x ∈ range (A.step n)) :
    ∃ f : BasedMap X Y, IsEmbedding f.hom ∧
      ∀ n x, f (A.inc n x) = B.inc (n+1) (d n x) := by
  let g := fun n (x : D n) => B.inc (n+1) (d n x)
  have up (n m : ℕ) (h : n ≤ m) (x : D n) :
      ∃ y : D m, A.inc m y = A.inc n x ∧ g m y = g n x := by
    induction m,h using Nat.le_induction with
    | base => exact ⟨x,rfl,rfl⟩
    | succ m _ ih =>
      obtain ⟨y,hy,ey⟩ := ih
      refine ⟨A.step m y,(A.compat m y).trans hy,?_⟩
      unfold g at *
      rw [comm,B.compat,ey]
  choose n z hz using A.cover
  let f : X → Y := fun x => g (n x) (z x)
  have eq (m) (x : D m) : f (A.inc m x) = g m x := by
    let u := A.inc m x
    obtain ⟨a,ha,ea⟩ := up _ _ (le_max_left (n u) m) (z u)
    obtain ⟨b,hb,eb⟩ := up _ _ (le_max_right (n u) m) x
    have e := A.inj _ (ha.trans ((hz u).trans hb.symm))
    exact ea.symm.trans ((congrArg (g _) e).trans eb)
  have cf : Continuous f := by
    apply continuous_iff_isClosed.mpr
    intro s hs
    apply A.finalTop
    intro m
    simp only [preimage_preimage,eq]
    exact hs.preimage ((B.inc _).hom.continuous.comp (d m).hom.continuous)
  have inj : Function.Injective f := by
    intro x y e
    obtain ⟨a,ha,_⟩ := up _ _ (le_max_left (n x) (n y)) (z x)
    obtain ⟨b,hb,_⟩ := up _ _ (le_max_right (n x) (n y)) (z y)
    have h : f (A.inc _ a) = f (A.inc _ b) := by rw [ha,hb,hz,hz,e]
    rw [eq,eq] at h
    have ab := (hd _).injective (B.inj _ h)
    exact (ha.trans (hz x)).symm.trans ((congrArg (A.inc _) ab).trans (hb.trans (hz y)))
  have down (k m : ℕ) (h : k ≤ m) (x : D m) (y : E (k+1))
      (e : g m x = B.inc (k+1) y) : ∃ a, A.inc k a = A.inc m x ∧ d k a = y := by
    induction m,h using Nat.le_induction with
    | base => exact ⟨x,rfl,B.inj _ e⟩
    | succ m h ih =>
      have mono : Monotone (fun k => range (B.inc k)) := by
        apply monotone_nat_of_le_succ
        rintro i _ ⟨u,rfl⟩
        exact ⟨_,B.compat i u⟩
      obtain ⟨b,hb⟩ := mono (Nat.succ_le_succ h) (mem_range_self (f := B.inc (k+1)) y)
      have he := B.inj _ ((B.compat (m+1) b).trans (hb.trans e.symm))
      obtain ⟨u,rfl⟩ := pull m x ⟨b,he⟩
      have ge : g (m+1) (A.step m u) = g m u := by unfold g; rw [comm,B.compat]
      obtain ⟨a,ha,da⟩ := ih u (ge.symm.trans e)
      exact ⟨a,ha.trans (A.compat _ _).symm,da⟩
  have closed : IsClosedMap f := by
    intro s hs
    have test (k) : IsClosed (B.inc (k+1) ⁻¹' (f '' s)) := by
      have e : B.inc (k+1) ⁻¹' (f '' s) = d k '' (A.inc k ⁻¹' s) := by
        ext y
        constructor
        · rintro ⟨x,hx,ex⟩
          obtain ⟨a,ha,ea⟩ := up _ _ (le_max_left (n x) k) (z x)
          obtain ⟨b,hb,eb⟩ := down _ _ (le_max_right (n x) k) a y (ea.trans ex)
          exact ⟨b,show A.inc k b ∈ s by rw [hb,ha,hz]; exact hx,eb⟩
        · rintro ⟨a,ha,rfl⟩
          exact ⟨_,ha,eq k a⟩
      rw [e]
      exact (hd k).isClosedMap _ (hs.preimage (A.inc _).hom.continuous)
    apply B.finalTop
    rintro (_|k)
    · have e : (B.inc 0 : E 0 → Y) = (B.inc 1 : E 1 → Y) ∘ B.step 0 := funext fun x => (B.compat 0 x).symm
      rw [e]
      exact (test 0).preimage (B.step 0).hom.continuous
    · exact test k
  have pt : f X.point = Y.point := by
    have h := eq 0 (D 0).point
    unfold g at h
    simpa using h
  exact ⟨⟨⟨f,cf⟩,pt⟩,(IsClosedEmbedding.of_continuous_injective_isClosedMap cf inj closed).isEmbedding,eq⟩

end Presentation
end DirectLimit

section Support
open JointTopology.Bundles JointTopology.Bundles.Frames JointTopology.Bundles.Grass Set
variable {K : Type} [RCLike K] {r N : ℕ}
  {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {evl : ∀ r N, Raw K r N → T r N}

def Tower.presentation (A : Tower K T evl) (r : ℕ) :
    Presentation (A.level r) (fun n => compactify (T r n)) where
  inc n := ⟨⟨(A.U r).inc n,((A.U r).emb n).continuous⟩,A.basedInc r n⟩
  inj n := ((A.U r).emb n).injective
  cover := (A.U r).cover
  finalTop s := ((A.U r).finalTopology s).mpr
  step n := ⟨⟨(A.U r).step n,((A.U r).emb (n+1)).continuous_iff.mpr
    (((A.U r).emb n).continuous.congr fun x => ((A.U r).compat n x).symm)⟩,
    ((A.U r).emb (n+1)).injective (((A.U r).compat n ∞).trans
      ((A.basedInc r n).trans (A.basedInc r (n+1)).symm))⟩
  compat := (A.U r).compat

theorem truncateFrame (a : Frame K r (N+1)) (h : ∀ x, a.eval x N = 0) :
    ∃ b : Frame K r N, extend (by simp) b = a := by
  have hz (x i) (hi : N ≤ i) : a.eval x i = 0 := by
    rcases hi.eq_or_lt with rfl|hl
    · exact h x
    exact (Stages.padded a).1 x i hl
  have hp (x y) : pairing (n := N) (fun i => a.eval x i.val) (fun i => a.eval y i.val) =
      pairing x y := by
    have e := (Stages.padded a).2 x y
    unfold pairing at *
    rw [Fin.sum_univ_castSucc] at e
    simpa [h] using e
  exact ⟨⟨a.eval,a.inj,N,by simp,hz,hp⟩,rfl⟩

def DetectsPlane (T : ℕ → ℕ → Type) (q : ∀ r N, Raw K r N → T r N) : Prop :=
  ∀ {r N} (a b : Frame K r N) v w, q r N (a,v) = q r N (b,w) → spanMap a = spanMap b

theorem Tower.pullSupport (A : Tower K T evl)
    (sur : ∀ r N, Function.Surjective (evl r N)) (det : DetectsPlane T evl)
    (a : Frame K r (N+1)) (v : Std K r) (u : K)
    (h : OnePoint.some (evl (r+1) (N+2) (addFrame a,Fin.cons u v)) ∈
      range ((A.U (r+1)).step (N+1))) :
    OnePoint.some (evl r (N+1) (a,v)) ∈ range ((A.U r).step N) := by
  obtain ⟨x,hx⟩ := h
  induction x using OnePoint.rec with
  | infty =>
    have hb : (A.U (r+1)).step (N+1) ∞ = ∞ :=
      ((A.presentation (r+1)).step (N+1)).point_eq
    exact (OnePoint.coe_ne_infty _ (hx.symm.trans hb)).elim
  | coe z =>
    obtain ⟨⟨b,w⟩,rfl⟩ := sur _ _ z
    rw [A.step] at hx
    have he := det _ _ _ _ (OnePoint.coe_injective hx)
    have hz (y : Std K r) : a.eval y N = 0 := by
      have hm : (addFrame a).eval (Fin.cons 0 y) ∈ (spanMap (addFrame a)).space :=
        ⟨_,rfl⟩
      rw [← he] at hm
      obtain ⟨p,hp⟩ := hm
      have e : b.eval p = (addFrame a).eval (Fin.cons 0 y) := hp
      rw [addFrame_eval] at e
      exact (congrFun e (N+1)).symm.trans ((Stages.padded b).1 p _ le_rfl)
    obtain ⟨a',ha⟩ := truncateFrame a hz
    exact ⟨_,(A.step r N a' v).trans (by rw [ha])⟩

theorem splitSusp (X : BasedSpace.{0}) (x : suspension X) :
    x = (suspension X).point ∨
      ∃ (t : I) (z : X), t ≠ 0 ∧ t ≠ 1 ∧ z ≠ X.point ∧ x = suspMk X t z := by
  induction x using Quot.inductionOn with
  | _ p =>
    obtain ⟨t,z⟩ := p
    by_cases h : t = 0 ∨ t = 1 ∨ z = X.point
    · exact Or.inl (suspMk_eq_point h)
    push Not at h
    exact Or.inr ⟨t,z,h.1,h.2.1,h.2.2,rfl⟩

theorem splitFinite (sur : Function.Surjective (evl r N))
    (x : compactify (T r N)) (h : x ≠ (compactify (T r N)).point) :
    ∃ a v, x = OnePoint.some (evl r N (a,v)) := by
  change OnePoint (T r N) at x
  induction x using OnePoint.rec with
  | infty => exact (h rfl).elim
  | coe z =>
    obtain ⟨⟨a,v⟩,rfl⟩ := sur z
    exact ⟨a,v,rfl⟩
end Support

section UniversalShifts
open JointTopology.Bundles JointTopology.Bundles.Frames JointTopology.Bundles.Grass Set

theorem orientedOfTower (A : SOtower) : orientedModel := by
  have sur (r n : ℕ) : Function.Surjective (@evaluateOriented r ↑n) :=
    evaluationSurj (Models.oriented r n) Charts.oriented_surjective
  have det : DetectsPlane SOtotal (K := ℝ) (fun _ _ => evaluateOriented) :=
    fun _ _ _ _ h => congrArg Grass.forget (congrArg OrientedTautological.base h)
  suffices ∀ r, ∃ d : BasedMap (suspension (A.level r)) (A.level (r+1)),
      IsEmbedding d.hom ∧ ∀ N (a : Frame ℝ r N) (t : I), t ≠ 0 → t ≠ 1 → ∀ v,
        d (suspMk _ t (A.rep a v)) = A.rep (addFrame a) (Fin.cons (chart t) v) by
    choose d hd he using this
    exact assembleSO A d hd he
  intro r
  choose d hd he using suspendedSOShift r
  let X := A.presentation r
  let Y := A.presentation (r+1)
  have comm (n) (x : suspension (compactify (SOtotal r n))) :
      d (n+1) (X.susp.step n x) = Y.step (n+1) (d n x) := by
    rcases splitSusp _ x with rfl|⟨t,z,h,k,hz,rfl⟩
    · simp
    obtain ⟨a,v,rfl⟩ := splitFinite (evl := fun r n => @evaluateOriented r ↑n) (sur r n) z hz
    change d (n+1) (suspMk _ t ((A.U r).step n _)) = (A.U (r+1)).step (n+1) _
    rw [A.step,he _ t h k,he _ t h k,A.step]
    rfl
  have pull (n) (x : suspension (compactify (SOtotal r (n+1))))
      (hx : d (n+1) x ∈ range (Y.step (n+1))) : x ∈ range (X.susp.step n) := by
    rcases splitSusp _ x with rfl|⟨t,z,h,k,hz,rfl⟩
    · exact ⟨_,(X.susp.step n).point_eq⟩
    obtain ⟨a,v,rfl⟩ := splitFinite (evl := fun r n => @evaluateOriented r ↑n) (sur r (n+1)) z hz
    rw [he _ t h k] at hx
    obtain ⟨b,hb⟩ := A.pullSupport sur det a v (chart t) hx
    exact ⟨suspMk _ t b, congrArg (suspMk _ t) hb⟩
  obtain ⟨f,hf,h⟩ := X.susp.glue Y d hd comm pull
  refine ⟨f,hf,?_⟩
  intro n a t ht ht' v
  exact (h n (suspMk _ t (OnePoint.some (evaluateOriented (a,v))))).trans
    (congrArg (Y.inc (n+1)) (he n t ht ht' a v))

theorem complexOfTower (A : Utower) : complexModel := by
  have sur (r n : ℕ) : Function.Surjective (@evaluate ℂ _ r ↑n) :=
    evaluationSurj (Models.standard ℂ r n) Charts.span_surjective
  have det : DetectsPlane Utotal (K := ℂ) (fun _ _ => evaluate) :=
    fun _ _ _ _ h => congrArg Grass.Tautological.base h
  suffices ∀ r, ∃ d : BasedMap (suspension (suspension (A.level r))) (A.level (r+1)),
      IsEmbedding d.hom ∧ ∀ N (a : Frame ℂ r N) (t u : I),
        t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ v,
        d (suspMk _ t (suspMk _ u (A.rep a v))) =
          A.rep (addFrame a) (Fin.cons (⟨chart t,chart u⟩ : ℂ) v) by
    choose d hd he using this
    exact assembleU A d hd he
  intro r
  choose d hd he using suspendedUShift r
  let X := A.presentation r
  let Y := A.presentation (r+1)
  have comm (n) (x : suspension (suspension (compactify (Utotal r n)))) :
      d (n+1) (X.susp.susp.step n x) = Y.step (n+1) (d n x) := by
    rcases splitSusp _ x with rfl|⟨t,z,h,k,hz,rfl⟩
    · simp
    rcases splitSusp _ z with e|⟨u,w,j,l,hw,rfl⟩
    · exact (hz e).elim
    obtain ⟨a,v,rfl⟩ := splitFinite (evl := fun r n => @evaluate ℂ _ r ↑n) (sur r n) w hw
    change d (n+1) (suspMk _ t (suspMk _ u ((A.U r).step n _))) = (A.U (r+1)).step (n+1) _
    rw [A.step,he _ t u h k j l,he _ t u h k j l,A.step]
    rfl
  have pull (n) (x : suspension (suspension (compactify (Utotal r (n+1)))))
      (hx : d (n+1) x ∈ range (Y.step (n+1))) : x ∈ range (X.susp.susp.step n) := by
    rcases splitSusp _ x with rfl|⟨t,z,h,k,hz,rfl⟩
    · exact ⟨_,(X.susp.susp.step n).point_eq⟩
    rcases splitSusp _ z with e|⟨u,w,j,l,hw,rfl⟩
    · exact (hz e).elim
    obtain ⟨a,v,rfl⟩ := splitFinite (evl := fun r n => @evaluate ℂ _ r ↑n) (sur r (n+1)) w hw
    rw [he _ t u h k j l] at hx
    obtain ⟨b,hb⟩ := A.pullSupport sur det a v (⟨chart t,chart u⟩ : ℂ) hx
    exact ⟨suspMk _ t (suspMk _ u b),congrArg (fun y =>
      suspMk _ t (suspMk (compactify (Utotal r (n+1))) u y)) hb⟩
  obtain ⟨f,hf,h⟩ := X.susp.susp.glue Y d hd comm pull
  refine ⟨f,hf,?_⟩
  intro n a t u ht ht' hu hu' v
  exact (h n (suspMk _ t (suspMk _ u (OnePoint.some (evaluate (a,v)))))).trans
    (congrArg (Y.inc (n+1)) (he n t u ht ht' hu hu' a v))
end UniversalShifts

namespace CellAssembly
open P202.Cellular Set JointTopology.Bundles.Grass

variable {J Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]
  {δ : J → ℕ} {l : Z → J} {k : W → J} {n : ℕ} {j : J}

/-- A characteristic disk indexed by the label of its interior. -/
structure Chart (δ : J → ℕ) (l : Z → J) (n : ℕ) (j : J) where
  f : C(Disk n,Z)
  inj : Function.Injective (f ∘ interiorInclusion n)
  image : ∀ z, z ∈ range (f ∘ interiorInclusion n) ↔ l z = j
  lower : ∀ x, δ (l (f (boundaryInclusion n x))) < n

structure Inclusion (l : Z → J) (k : W → J) where
  f : C(Z,W)
  inj : Function.Injective f
  lab : ∀ z, k (f z) = l z
  sat : ∀ w, k w ∈ range l → w ∈ range f

def Chart.push (c : Chart δ l n j) (i : Inclusion l k) (h : j ∈ range l) :
    Chart δ k n j where
  f := i.f.comp c.f
  inj := i.inj.comp c.inj
  image w := by
    constructor
    · rintro ⟨z,rfl⟩
      exact (i.lab _).trans ((c.image _).mp (mem_range_self z))
    · intro e
      obtain ⟨z,rfl⟩ := i.sat w (e.symm ▸ h)
      obtain ⟨u,hu⟩ := (c.image z).mpr ((i.lab z).symm.trans e)
      exact ⟨u,congrArg i.f hu⟩
  lower x := by rw [ContinuousMap.comp_apply,i.lab]; exact c.lower x

abbrev Atlas (δ : J → ℕ) (l : Z → J) :=
  ∀ j ∈ range l, Chart δ l (δ j) j

def extendAtlas (i : Inclusion l k) (a : Atlas δ l) (b : Atlas δ k) : Atlas δ k := by
  classical
  exact fun j h => if e : j ∈ range l then (a j e).push i e else b j h

abbrev Tag (δ : J → ℕ) (l : Z → J) (n : ℕ) :=
  {j : J // j ∈ range l ∧ δ j = n}

def entry (a : Atlas δ l) (n) (c : Tag δ l n) : Chart δ l n c.val :=
  Eq.rec (motive := fun m _ => Chart δ l m c.val) (a c.val c.property.1) c.property.2

@[instance_reducible] def data (a : Atlas δ l) : CellStructure Z where
  Cell := Tag δ l
  characteristic n c := (entry a n c).f

theorem construct [T2Space Z] (a : Atlas δ l) (fin : (range l).Finite) :
    ∃ C : CWStructure Z, C.toCellStructure = data a := by
  classical
  let := data a
  let tag : (Σ n, Cell Z n) → J := fun c => (show Tag δ l c.1 from c.2).val
  have inj : Function.Injective tag := by
    rintro ⟨_,⟨j,h,rfl⟩⟩ ⟨_,⟨i,p,rfl⟩⟩ (e : j = i)
    subst i
    rfl
  have finite : (univ : Set (Σ n, Cell Z n)).Finite := by
    apply (fin.preimage inj.injOn).subset
    exact fun c _ => (show Tag δ l c.1 from c.2).property.1
  have hit (z : Z) : z ∈ openCell Z (δ (l z)) (⟨l z,mem_range_self z,rfl⟩ : Tag δ l _) :=
    (entry a _ ⟨l z,mem_range_self z,rfl⟩).image z |>.mpr rfl
  apply P202.Topology.weakCWConstructor
  · intro m c
    let t : Tag δ l m := c
    apply Schubert.interior_embedding (entry a m t).f (entry a m t).inj
    intro x h
    have e := (entry a m t).lower x
    rw [((entry a m t).image _).mp h,t.property.2] at e
    exact lt_irrefl _ e
  · rintro ⟨m,c⟩ _ ⟨p,d⟩ _ ne
    apply disjoint_left.mpr
    intro z hc hd
    exact ne (inj (((entry a m c).image z).mp hc |>.symm.trans (((entry a p d).image z).mp hd)))
  · exact eq_univ_of_forall fun z => mem_iUnion₂.mpr ⟨_,_,hit z⟩
  · intro m c x _
    exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨(entry a m c).lower x,
      mem_iUnion.mpr ⟨_,hit _⟩⟩⟩
  · intro m c
    exact ⟨finite.toFinset,fun z _ => mem_iUnion₂.mpr
      ⟨⟨_,_⟩,finite.mem_toFinset.mpr (mem_univ _),hit z⟩⟩
  · intro S
    refine ⟨fun h n c => h.preimage (characteristic Z n c).continuous,?_⟩
    intro h
    let B (t : Σ n, Cell Z n) := characteristic Z t.1 t.2 ''
      (characteristic Z t.1 t.2 ⁻¹' S)
    have e : S = ⋃ t ∈ (univ : Set (Σ n, Cell Z n)), B t := by
      ext z
      constructor
      · intro hz
        obtain ⟨x,hx⟩ := hit z
        exact mem_iUnion₂.mpr ⟨⟨δ (l z),⟨l z,mem_range_self z,rfl⟩⟩,mem_univ _,
          interiorInclusion _ x,show interiorMap Z _ _ x ∈ S from hx.symm ▸ hz,hx⟩
      · intro hz
        obtain ⟨t,_,v,hv,rfl⟩ := mem_iUnion₂.mp hz
        exact hv
    exact e.symm ▸ finite.isClosed_biUnion (fun t _ =>
      ((h _ _).isCompact.image (characteristic Z t.1 t.2).continuous).isClosed)

theorem realize [T2Space Z] (a : Atlas δ l) (fin : (range l).Finite) :
    ∃ C : CWStructure Z, letI := C
      (∀ n (c : Cell Z n), ∃ t : Tag δ l n, characteristic Z n c = (entry a n t).f) ∧
      ∀ j (h : j ∈ range l), ∃ c : Cell Z (δ j), characteristic Z _ c = (a j h).f := by
  obtain ⟨C,e⟩ := construct a fin
  refine ⟨C,?_⟩
  let P (s : CellStructure Z) := letI := s
    (∀ n (c : Cell Z n), ∃ t : Tag δ l n, characteristic Z n c = (entry a n t).f) ∧
      ∀ j (h : j ∈ range l), ∃ c : Cell Z (δ j), characteristic Z _ c = (a j h).f
  change P C.toCellStructure
  rw [e]
  exact ⟨fun n c => ⟨c,rfl⟩,fun j h => ⟨⟨j,h,rfl⟩,rfl⟩⟩

theorem compatible {V : ℕ → Type} [∀ n, TopologicalSpace (V n)] [∀ n, T2Space (V n)]
    (lab : ∀ n, V n → J) (dim : J → ℕ) (fin : ∀ n, (range (lab n)).Finite)
    (a : ∀ n, Atlas dim (lab n)) (i : ∀ n, Inclusion (lab n) (lab (n+1)))
    (p : V 0) (hp : dim (lab 0 p) = 0) (hu : ∀ z, lab 0 z = lab 0 p → z = p) :
    ∃ C : ∀ n, CWStructure (V n), letI := C
      (∃ c : Cell (V 0) 0, openCell _ 0 c = {p}) ∧
      ∀ n, JointTopology.HCWGlueSpec.SubcomplexMap (i n).f := by
  classical
  let b : ∀ n, Atlas dim (lab n) := Nat.rec (a 0) fun n t => extendAtlas (i n) t (a (n+1))
  choose C h using fun n => realize (b n) (fin n)
  let := C
  refine ⟨C,?_,?_⟩
  · suffices ∃ c : Cell (V 0) (dim (lab 0 p)), openCell _ _ c = {p} by rwa [hp] at this
    obtain ⟨c,hc⟩ := (h 0).2 (lab 0 p) (mem_range_self p)
    refine ⟨c,?_⟩
    unfold openCell interiorMap
    rw [hc]
    ext z
    rw [(b 0 (lab 0 p) _).image,mem_singleton_iff]
    exact ⟨hu z,fun e => congrArg _ e⟩
  · intro n
    apply Grassmann.Tower.byCells (i n).f (i n).inj
    intro m c
    obtain ⟨⟨j,hj,rfl⟩,hc⟩ := (h n).1 m c
    obtain ⟨z,hz⟩ := hj
    obtain ⟨d,hd⟩ := (h (n+1)).2 j ⟨_,((i n).lab z).trans hz⟩
    refine ⟨d,?_⟩
    rw [hd,hc]
    change (extendAtlas (i n) (b n) (a (n+1)) j _).f = _
    unfold extendAtlas
    rw [dite_eq_left (show j ∈ range (lab n) from ⟨z,hz⟩)]
    rfl

open JointTopology.Bundles JointTopology.Bundles.Frames P202.Topology

abbrev Idx (X : Type) [TopologicalSpace X] [CWStructure X] := Σ m, Cell X m

section Base
variable {X : Type} [TopologicalSpace X] [CWStructure X]

theorem existsIndex (x : X) : ∃ j : Idx X, x ∈ openCell X j.1 j.2 := by
  have h : x ∈ ⋃ n, ⋃ c : Cell X n, openCell X n c := by rw [CWStructure.cover]; trivial
  obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp h
  exact ⟨⟨n,c⟩,hc⟩

def idx (x : X) : Idx X := (existsIndex x).choose

theorem idx_iff (x : X) (j : Idx X) : idx x = j ↔ x ∈ openCell X j.1 j.2 := by
  have h : x ∈ openCell X (idx x).1 (idx x).2 := (existsIndex x).choose_spec
  exact ⟨fun e => e ▸ h,fun hx => CWStructure.disjoint_interiors.elim_set
    (mem_univ _) (mem_univ _) x h hx⟩

theorem idxLower (j : Idx X) (x : Sphere j.1) :
    (idx (boundaryMap X j.1 j.2 x)).1 < j.1 := by
  have h := CWStructure.boundary_lands (X := X) j.1 j.2 (mem_univ x)
  obtain ⟨m,hm,hm'⟩ := mem_iUnion₂.mp h
  obtain ⟨c,hc⟩ := mem_iUnion.mp hm'
  rw [(idx_iff _ ⟨m,c⟩).mpr hc]
  exact hm

theorem idxSub (S : Subcomplex X) (x : X) :
    x ∈ S.carrier ↔ (idx x).2 ∈ S.cells (idx x).1 := by
  constructor
  · intro h
    obtain ⟨m,c,hc⟩ := mem_iUnion₂.mp h
    rw [(idx_iff _ ⟨m,c.val⟩).mpr hc]
    exact c.property
  · intro h
    exact mem_iUnion₂.mpr ⟨_,⟨_,h⟩,(idx_iff x _).mp rfl⟩

theorem idxFinite {D : Type} [TopologicalSpace D] [CompactSpace D] (f : C(D,X)) :
    (range (idx ∘ f)).Finite := by
  obtain ⟨S,hS,h⟩ := compactImageFiniteSupport f
  apply hS.subset
  rintro _ ⟨z,rfl⟩
  exact (idxSub S _).mp (h (mem_range_self z))

theorem charSub (S : Subcomplex X) (j : Idx X)
    (hj : j.2 ∈ S.cells j.1) (x : Disk j.1) :
    characteristic X j.1 j.2 x ∈ S.carrier := by
  apply S.contains_closures _ _ hj
  change characteristic X j.1 j.2 x ∈ closure (range (characteristic X j.1 j.2 ∘ interiorInclusion _))
  rw [range_comp]
  apply image_closure_subset_closure_image (characteristic X j.1 j.2).continuous
  refine ⟨x,?_,rfl⟩
  have e : range (interiorInclusion j.1) = Subtype.val ⁻¹' OpenDisk j.1 := by
    ext v
    exact ⟨by rintro ⟨u,rfl⟩; exact u.property, fun h => ⟨⟨v.val,h⟩,rfl⟩⟩
  rw [e, IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact Metric.ball_subset_closedBall),
    OpenDisk,closure_ball _ one_ne_zero]
  exact x.property
end Base

section Fiber
open Charts
variable {K : Type} [RCLike K] {r : ℕ}

def fiberDim (K : Type) [RCLike K] (r : ℕ) := Module.finrank ℝ K * r

def ballCoord (K : Type) [RCLike K] (r : ℕ) :
    Std K r ≃ₜ OpenDisk (fiberDim K r) :=
  (eu.toHomeomorph.trans (Schubert.realCoordinates K r).symm.toHomeomorph).trans
    Homeomorph.unitBall

theorem interior_open (m : ℕ) : IsOpenEmbedding (interiorInclusion m) := by
  refine ⟨IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _)
    continuous_subtype_val IsEmbedding.subtypeVal,?_⟩
  have e : range (interiorInclusion m) = Subtype.val ⁻¹' OpenDisk m := by
    ext v
    exact ⟨by rintro ⟨u,rfl⟩; exact u.property,fun h => ⟨⟨v.val,h⟩,rfl⟩⟩
  rw [e]
  exact Metric.isOpen_ball.preimage continuous_subtype_val

theorem diskCompactification (K : Type) [RCLike K] (r : ℕ) :
    ∃ q : C(Disk (fiberDim K r),OnePoint (Std K r)),
      (∀ x, q (interiorInclusion _ x) = OnePoint.some ((ballCoord K r).symm x)) ∧
      ∀ y, ‖y.val‖ = 1 → q y = ∞ := by
  let m := fiberDim K r
  let i : Std K r → Disk m := interiorInclusion m ∘ ballCoord K r
  have hi : IsOpenEmbedding i := (interior_open m).comp (ballCoord K r).isOpenEmbedding
  have out (y : Disk m) (h : ‖y.val‖ = 1) : y ∉ range i := by
    rintro ⟨x,rfl⟩
    have hl : ‖(i x).val‖ < 1 := by
      change ‖(ballCoord K r x).val‖ < 1
      simpa only [Metric.mem_ball,dist_zero_right] using (ballCoord K r x).property
    exact hl.ne h
  by_cases hs : Function.Surjective i
  · let e := ((Equiv.ofBijective i ⟨hi.injective,hs⟩).toHomeomorphOfContinuousOpen
      hi.continuous hi.isOpenMap)
    refine ⟨⟨fun y => OnePoint.some (e.symm y),OnePoint.continuous_coe.comp e.symm.continuous⟩,?_,
      fun y h => (out y h (hs y)).elim⟩
    intro x
    apply congrArg OnePoint.some
    apply e.symm_apply_eq.mpr
    exact congrArg (interiorInclusion _) ((ballCoord K r).apply_symm_apply x).symm
  unfold Function.Surjective at hs
  push Not at hs
  obtain ⟨p,hp⟩ := hs
  let s := fun y => y ∉ range i
  have h : s p := fun ⟨z,hz⟩ => hp z hz
  obtain ⟨e,he,hx⟩ := compactifyOpen i hi s (fun _ => Iff.rfl) p h
  refine ⟨⟨fun y => e (Quot.mk _ y),e.continuous.comp continuous_quot_mk⟩,?_,
    fun y hy => (congrArg e (Quot.sound ⟨out y hy,h⟩)).trans he⟩
  intro x
  have H := hx ((ballCoord K r).symm x)
  simp only [i,Function.comp_apply,Homeomorph.apply_symm_apply] at H
  exact H
end Fiber

section BaseStage
variable {K : Type} [RCLike K] {X B Z : Type}
  [TopologicalSpace X] [CWStructure X] [TopologicalSpace B] [TopologicalSpace Z]
  {r N : ℕ}

structure BaseStage (X : Type) [TopologicalSpace X] [CWStructure X]
    (E : Models.Evaluation K r N B Z) where
  sur : Function.Surjective E.q
  j : B → X
  emb : IsEmbedding j
  sub : Subcomplex X
  carrier : sub.carrier = range j
  lift : ∀ m (b : C(Disk m,B)), ∃ a : C(Disk m,Frame K r N), ∀ x, E.q (a x) = b x

namespace BaseStage
variable {E : Models.Evaluation K r N B Z} (D : BaseStage X E)

def proj (z : Z) : X := D.j (E.base z)

def label : OnePoint Z → Option (Idx X) :=
  fun p => OnePoint.elim p none (fun z => some (idx (D.proj z)))

def deg (X K : Type) [TopologicalSpace X] [CWStructure X] [RCLike K] (r : ℕ) :
    Option (Idx X) → ℕ
  | none => 0
  | some c => c.1 + fiberDim K r

theorem valEq (z : Z) (a : Frame K r N) (v) (h : E.ev (a,v) = z) :
    D.proj z = D.j (E.q a) := by
  subst z
  exact congrArg D.j (E.proj a v)

theorem fiber (a : Frame K r N) (z : Z) (h : D.proj z = D.j (E.q a)) :
    ∃ v, E.ev (a,v) = z := by
  obtain ⟨v,hv⟩ := E.onto a z (D.emb.injective h)
  exact ⟨v,E.ext _ _ ((E.proj a v).trans (D.emb.injective h).symm)
    ((E.value a v).trans hv)⟩

theorem finite : (range D.label).Finite := by
  let : CompactSpace (Frame K r N) := frameCompact
  let f : C(Frame K r N,X) := ⟨D.j ∘ E.q,D.emb.continuous.comp E.cq⟩
  apply (((idxFinite f).image some).insert none).subset
  rintro _ ⟨z,rfl⟩
  induction z using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe z =>
    obtain ⟨a,ha⟩ := D.sur (E.base z)
    exact Or.inr ⟨_,mem_range_self a,congrArg (fun b => some (idx (D.j b))) ha⟩

theorem supported {c : Idx X} (hc : some c ∈ range D.label) : c.2 ∈ D.sub.cells c.1 := by
  obtain ⟨z,hz⟩ := hc
  induction z using OnePoint.rec with
  | infty => cases hz
  | coe z =>
    have e : idx (D.proj z) = c := Option.some.inj hz
    subst c
    rw [← idxSub,D.carrier]
    exact mem_range_self _

theorem frames (c : Idx X) (hc : some c ∈ range D.label) :
    ∃ a : C(Disk c.1,Frame K r N), ∀ x, D.j (E.q (a x)) = characteristic X c.1 c.2 x := by
  have h (x : Disk c.1) : characteristic X c.1 c.2 x ∈ range D.j := by
    rw [← D.carrier]
    exact charSub _ c (D.supported hc) x
  choose b hb using h
  have cb : Continuous b := D.emb.continuous_iff.mpr
    ((characteristic X c.1 c.2).continuous.congr fun x => (hb x).symm)
  obtain ⟨a,ha⟩ := D.lift _ ⟨b,cb⟩
  exact ⟨a,fun x => (congrArg D.j (ha x)).trans (hb x)⟩
end BaseStage
end BaseStage

section Product
theorem open_norm {n} (x : OpenDisk n) : ‖x.val‖ < 1 := by
  simpa only [Metric.mem_ball,dist_zero_right] using x.property

theorem closed_norm {n} (x : Disk n) : ‖x.val‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall,dist_zero_right] using x.property

theorem boundary_norm {n} (x : Sphere n) : ‖x.val‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using x.property

theorem productChart {m d : ℕ} (f : C(↥(Disk m) × ↥(Disk d),Z))
    (h : Function.Injective (fun p : ↥(OpenDisk m) × ↥(OpenDisk d) =>
      f (interiorInclusion _ p.1,interiorInclusion _ p.2)))
    (im : ∀ z, (∃ x y, f (interiorInclusion _ x,interiorInclusion _ y) = z) ↔ l z = j)
    (bd : ∀ (x : Disk m) (y : Disk d), ‖x.val‖ = 1 ∨ ‖y.val‖ = 1 →
      δ (l (f (x,y))) < m+d) :
    Nonempty (Chart δ l (m+d) j) := by
  obtain ⟨e,he⟩ := Schubert.disk_product (m := m+d) (n := m) (k := d) rfl
  have split (z : OpenDisk (m+d)) :
      ∃ x y, e.symm (interiorInclusion _ z) = (interiorInclusion _ x,interiorInclusion _ y) := by
    obtain ⟨⟨x,y⟩,hxy⟩ := e.surjective (interiorInclusion _ z)
    have hh := (he x y).mp (by rw [hxy]; exact open_norm z)
    exact ⟨⟨x.val,by simpa only [Metric.mem_ball,dist_zero_right] using hh.1⟩,
      ⟨y.val,by simpa only [Metric.mem_ball,dist_zero_right] using hh.2⟩,e.symm_apply_eq.mpr hxy.symm⟩
  refine ⟨⟨f.comp ⟨_,e.symm.continuous⟩,?_,?_,?_⟩⟩
  · intro z w hz
    obtain ⟨x,y,hxy⟩ := split z
    obtain ⟨u,v,huv⟩ := split w
    change f (e.symm (interiorInclusion _ z)) = f (e.symm (interiorInclusion _ w)) at hz
    rw [hxy,huv] at hz
    have hp : (x,y) = (u,v) := h hz
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    exact (interior_open _).injective (e.symm.injective (hxy.trans huv.symm))
  · intro z
    rw [← im]
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨x,y,hxy⟩ := split w
      exact ⟨x,y,congrArg f hxy.symm⟩
    · rintro ⟨x,y,rfl⟩
      let a := (interiorInclusion _ x,interiorInclusion _ y)
      have ha : ‖(e a).val‖ < 1 := (he _ _).mpr ⟨open_norm x,open_norm y⟩
      exact ⟨⟨(e a).val,by simpa only [Metric.mem_ball,dist_zero_right] using ha⟩,
        congrArg f (e.symm_apply_apply a)⟩
  · intro z
    change δ (l (f (e.symm (boundaryInclusion _ z)))) < _
    obtain ⟨⟨x,y⟩,hxy⟩ := e.surjective (boundaryInclusion _ z)
    rw [← hxy,e.symm_apply_apply]
    apply bd
    by_contra! h
    have hl := (he x y).mpr ⟨lt_of_le_of_ne (closed_norm x) h.1,lt_of_le_of_ne (closed_norm y) h.2⟩
    rw [hxy] at hl
    exact hl.ne (boundary_norm z)
end Product

namespace BaseStage
variable {K : Type} [RCLike K] {X B Z : Type}
  [TopologicalSpace X] [CWStructure X] [TopologicalSpace B] [TopologicalSpace Z]
  {r N : ℕ} {E : Models.Evaluation K r N B Z} (D : BaseStage X E)

theorem label_none (z) : D.label z = none ↔ z = ∞ := by
  induction z using OnePoint.rec with
  | infty => exact iff_of_true rfl rfl
  | coe z => exact iff_of_false (by intro h; cases h) (OnePoint.coe_ne_infty z)

def pointChart : Chart (deg X K r) D.label 0 none where
  f := ContinuousMap.const _ ∞
  inj := fun _ _ _ => Subsingleton.elim _ _
  image z := by
    rw [D.label_none]
    exact ⟨fun ⟨_,e⟩ => e.symm,fun h => ⟨⟨0,Metric.mem_ball_self zero_lt_one⟩,h.symm⟩⟩
  lower x := by
    have e := boundary_norm x
    rw [Subsingleton.elim x.val 0,norm_zero] at e
    exact (zero_ne_one e).elim

theorem someChart [T2Space (OnePoint Z)] (c : Idx X) (hc : some c ∈ range D.label) :
    Nonempty (Chart (deg X K r) D.label (c.1 + fiberDim K r) (some c)) := by
  obtain ⟨a,ha⟩ := D.frames c hc
  obtain ⟨q,hq,hb⟩ := diskCompactification K r
  let : T2Space Z := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace Z := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let : CompactSpace (Frame K r N) := frameCompact
  let : T2Space (Frame K r N) := frameHausdorff
  let f : C(↥(Disk c.1) × ↥(Disk (fiberDim K r)), OnePoint Z) :=
    ⟨fun p => OnePoint.map (fun v => E.ev (a p.1,v)) (q p.2),
      (properFamily _ (properEvaluation E inferInstance)).comp (a.continuous.prodMap q.continuous)⟩
  have fe (x : Disk c.1) (y : OpenDisk (fiberDim K r)) :
      f (x,interiorInclusion _ y) = OnePoint.some (E.ev (a x,(ballCoord K r).symm y)) := by
    change OnePoint.map _ (q _) = _
    rw [hq,OnePoint.map_some]
  have base (x) (v) : D.proj (E.ev (a x,v)) = characteristic X c.1 c.2 x :=
    (D.valEq _ _ _ rfl).trans (ha x)
  apply productChart f
  · rintro ⟨x,y⟩ ⟨u,v⟩ e
    dsimp only at e
    rw [fe,fe] at e
    have e' := OnePoint.coe_injective e
    have ex := congrArg D.proj e'
    rw [base,base] at ex
    have xu : x = u := (CWStructure.interior_embedding (X := X) c.1 c.2).injective ex
    subst u
    have ev := congrArg E.vec e'
    rw [E.value,E.value] at ev
    exact Prod.ext rfl ((ballCoord K r).symm.injective ((a _).inj ev))
  · intro z
    constructor
    · rintro ⟨x,y,rfl⟩
      rw [fe]
      apply congrArg some
      rw [base]
      exact (idx_iff _ c).mpr ⟨x,rfl⟩
    · intro e
      induction z using OnePoint.rec with
      | infty => cases e
      | coe z =>
        have ez : idx (D.proj z) = c := Option.some.inj e
        obtain ⟨x,hx⟩ := (idx_iff _ c).mp ez
        obtain ⟨v,hv⟩ := D.fiber (a (interiorInclusion _ x)) z
          (hx.symm.trans (ha _).symm)
        exact ⟨x,ballCoord K r v,by rw [fe,Homeomorph.symm_apply_apply,hv]⟩
  · intro x y h
    rcases (closed_norm y).lt_or_eq with hy|hy
    · have hx := h.resolve_right hy.ne
      let u : Sphere c.1 := ⟨x.val,by simpa only [Metric.mem_sphere,dist_zero_right] using hx⟩
      let v : OpenDisk (fiberDim K r) :=
        ⟨y.val,by simpa only [Metric.mem_ball,dist_zero_right] using hy⟩
      change deg X K r (D.label (f (boundaryInclusion _ u,interiorInclusion _ v))) < _
      rw [fe]
      change (idx (D.proj (E.ev _))).1 + fiberDim K r < _
      rw [base]
      exact Nat.add_lt_add_right (idxLower c u) _
    · change deg X K r (D.label (OnePoint.map _ (q y))) < _
      rw [hb y hy,OnePoint.map_infty]
      change 0 < c.1 + fiberDim K r
      by_contra! he
      have eq : fiberDim K r = 0 := by omega
      have hn : ∀ n, n = 0 → ∀ w : Disk n, ‖w.val‖ ≠ 1 := by
        rintro _ rfl w
        rw [Subsingleton.elim w.val 0,norm_zero]
        exact zero_ne_one
      exact hn _ eq y hy

def atlas [T2Space (OnePoint Z)] : Atlas (deg X K r) D.label
  | none,_ => D.pointChart
  | some c,h => (D.someChart c h).some

end BaseStage

namespace BaseStage
variable {K : Type} [RCLike K] {X B Z B' Z' : Type}
  [TopologicalSpace X] [CWStructure X] [TopologicalSpace B] [TopologicalSpace Z]
  [TopologicalSpace B'] [TopologicalSpace Z']
  {r N : ℕ} {E : Models.Evaluation K r N B Z} {F : Models.Evaluation K r (N+1) B' Z'}
  (D : BaseStage X E) (G : BaseStage X F)

theorem transition [T2Space (OnePoint Z)] [T2Space (OnePoint Z')]
    (coh : ∀ a, G.j (F.q (extend (by simp) a)) = D.j (E.q a)) :
    ∃ i : Inclusion D.label G.label, i.f ∞ = ∞ ∧
      ∀ a v, i.f (OnePoint.some (E.ev (a,v))) = OnePoint.some (F.ev (extend (by simp) a,v)) := by
  let u : Frame K r N → Frame K r (N+1) := extend (by simp)
  let : CompactSpace (Frame K r N) := frameCompact
  let : T2Space (Frame K r (N+1)) := frameHausdorff
  have cu : Continuous u := continuous_induced_rng.mpr
    (show Continuous (columns : Frame K r N → _) from continuous_induced_dom)
  let t := Prod.map u (@id (Std K r))
  have pt : IsProperMap t := cu.isProperMap.prodMap isProperMap_id
  have eq (a b : Frame K r N) (v w) :
      F.ev (u a,v) = F.ev (u b,w) ↔ E.ev (a,v) = E.ev (b,w) := by
    have e (x : Frame K r N) y : G.proj (F.ev (u x,y)) = D.proj (E.ev (x,y)) :=
      (G.valEq _ _ _ rfl).trans ((coh x).trans (D.valEq _ _ _ rfl).symm)
    constructor
    · intro h
      apply E.ext
      · exact D.emb.injective ((e a v).symm.trans ((congrArg G.proj h).trans (e b w)))
      · rw [E.value,E.value]
        exact (F.value (u a) v).symm.trans ((congrArg F.vec h).trans (F.value (u b) w))
    · intro h
      apply F.ext
      · exact G.emb.injective ((e a v).trans ((congrArg D.proj h).trans (e b w).symm))
      · rw [F.value,F.value]
        exact (E.value a v).symm.trans ((congrArg E.vec h).trans (E.value b w))
  obtain ⟨g,pg,hg⟩ := descendProper E.ev (properEvaluation E inferInstance)
    (evaluationSurj E D.sur) _ ((properEvaluation F inferInstance).comp pt)
    (fun ⟨a,v⟩ ⟨b,w⟩ => (eq a b v w).mpr)
  have eg (a v) : g (E.ev (a,v)) = F.ev (u a,v) := hg (a,v)
  have inj : Function.Injective g := by
    intro z w
    obtain ⟨⟨a,x⟩,rfl⟩ := evaluationSurj E D.sur z
    obtain ⟨⟨b,y⟩,rfl⟩ := evaluationSurj E D.sur w
    rw [eg,eg]
    exact (eq _ _ _ _).mp
  have p := compactifyShift g pg inj
  refine ⟨⟨⟨OnePoint.map g,p.continuous⟩,p.injective,?_,?_⟩,rfl,fun a v => congrArg OnePoint.some (eg a v)⟩
  · intro z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z =>
      obtain ⟨⟨a,v⟩,rfl⟩ := evaluationSurj E D.sur z
      change some (idx (G.proj (g (E.ev (a,v))))) = some (idx (D.proj (E.ev (a,v))))
      rw [eg]
      exact congrArg (fun x => some (idx x)) ((G.valEq _ _ _ rfl).trans
        ((coh a).trans (D.valEq _ _ _ rfl).symm))
  · intro z h
    induction z using OnePoint.rec with
    | infty => exact ⟨∞,rfl⟩
    | coe z =>
      have sub := D.supported (c := idx (G.proj z)) h
      rw [← idxSub,D.carrier] at sub
      obtain ⟨b,hb⟩ := sub
      obtain ⟨a,rfl⟩ := D.sur b
      obtain ⟨v,rfl⟩ := G.fiber (u a) z (hb.symm.trans (coh a).symm)
      exact ⟨OnePoint.some (E.ev (a,v)),congrArg OnePoint.some (eg a v)⟩

end BaseStage

section Build
variable {K : Type} [RCLike K] {r : ℕ}
  {B Z : ℕ → Type} [∀ n, TopologicalSpace (B n)] [∀ n, TopologicalSpace (Z n)]
  {X : Type} [TopologicalSpace X] [CWStructure X]

def RankCells (K : Type) [RCLike K] (r : ℕ) (Z : ℕ → Type) [∀ n, TopologicalSpace (Z n)]
    (q : ∀ n, Raw K r n → Z n) : Prop :=
  ∃ (cw : ∀ n, CWStructure (OnePoint (Z n)))
    (i : ∀ n, C(OnePoint (Z n),OnePoint (Z (n+1)))), letI := cw
    (∃ c : Cell (OnePoint (Z 0)) 0, openCell _ 0 c = {∞}) ∧
    (∀ n, i n ∞ = ∞) ∧
    (∀ n a v, i n (OnePoint.some (q n (a,v))) =
      OnePoint.some (q (n+1) (extend (by simp) a,v))) ∧
    ∀ n, JointTopology.HCWGlueSpec.SubcomplexMap (i n)

theorem buildRank [∀ n, T2Space (OnePoint (Z n))]
    (E : ∀ n, Models.Evaluation K r n (B n) (Z n))
    (D : ∀ n, BaseStage X (E n))
    (coh : ∀ n a, (D (n+1)).j ((E (n+1)).q (extend (by simp) a)) = (D n).j ((E n).q a)) :
    RankCells K r Z (fun n => (E n).ev) := by
  choose i hi he using fun n => (D n).transition (D (n+1)) (coh n)
  obtain ⟨C,v,h⟩ := compatible (fun n => (D n).label) (BaseStage.deg X K r)
    (fun n => (D n).finite) (fun n => (D n).atlas) i ∞ rfl
      (fun z => ((D 0).label_none z).mp)
  exact ⟨C,fun n => (i n).f,v,hi,he,h⟩

theorem buildAll {T : ℕ → ℕ → Type} [∀ r n, TopologicalSpace (T r n)]
    (q : ∀ r n, Raw K r n → T r n) (h : ∀ r, RankCells K r (T r) (q r)) :
    Nonempty (Tower K T q) := by
  choose cw inc hc using h
  exact StageCells.toTower ⟨cw,fun r => (hc r).1,inc,fun r => (hc r).2.1,
    fun r => (hc r).2.2.1,fun r => (hc r).2.2.2⟩
end Build

section Specializations
open Charts

theorem complexRank (r : ℕ) : RankCells ℂ r (Utotal r) (fun _ => evaluate) := by
  let M := Grassmann.Tower.models ℂ r
  let := M.cw
  let := complexTotalHaus r
  have stage (n : ℕ) : ∃ D : BaseStage (Plane ℂ r ⊤) (Models.standard ℂ r n),
      D.j = extendPlane le_top := by
    obtain ⟨S,hS,_,he,_⟩ := M.stages n
    exact ⟨⟨Charts.span_surjective,extendPlane le_top,he,S,hS,
      fun _ b => Schubert.disk_frame b⟩,rfl⟩
  choose D hD using stage
  apply buildRank (fun n => Models.standard ℂ r n) D
  intro n a
  rw [hD,hD]
  rfl

theorem orientedDisk {r N m : ℕ} (hr : 1 ≤ r) (b : C(Disk m,Oriented r ↑N)) :
    ∃ a : C(Disk m,Frame ℝ r N), ∀ x, orientedSpan (a x) = b x := by
  obtain ⟨_,_,_,P,hP,_,num,_⟩ := (Charts.rotations r hr).1 N
  have lift := (JointTopology.Covering.principal.{0,0} P num).1.2.1 (Disk m)
  rw [hP] at lift
  let : ContractibleSpace (Disk m) :=
    (convex_closedBall _ _).contractibleSpace ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨x,hx⟩ := id_nullhomotopic (Disk m)
  obtain ⟨H⟩ := hx.symm
  obtain ⟨a,ha⟩ := Charts.oriented_surjective (b x)
  let F : C(↥(Disk m) × I,Oriented r ↑N) :=
    b.comp (H.toContinuousMap.comp ⟨Prod.swap,continuous_swap⟩)
  have h0 (z : Disk m) : orientedSpan a = F (z,0) := by
    change orientedSpan a = b (H (0,z))
    exact ha.trans (congrArg b (H.map_zero_left z).symm)
  obtain ⟨f,_,hf,_⟩ := lift F (ContinuousMap.const _ a) h0
  refine ⟨⟨fun z => f (z,1),f.continuous.comp (continuous_id.prodMk continuous_const)⟩,?_⟩
  intro z
  exact (hf (z,1)).trans (congrArg b (H.map_one_left z))

theorem orientedRankSucc (r : ℕ) :
    RankCells ℝ (r+1) (SOtotal (r+1)) (fun _ => evaluateOriented) := by
  let M := Grassmann.Tower.models ℝ (r+1)
  let := M.cw
  let := Grassmann.Tower.ocw r
  let := orientedTotalHaus (r+1)
  have stage (n : ℕ) : ∃ D : BaseStage (Oriented (r+1) ⊤) (Models.oriented (r+1) n),
      D.j = extendOriented le_top := by
    obtain ⟨S,hS,_⟩ := M.stages n
    obtain ⟨T,hT⟩ := (Grassmann.Tower.lifts r).choose_spec.choose_spec.2 S
    obtain ⟨h,he⟩ := (Schubert.oriented (r+1) (Nat.succ_pos r)).2.2 n
    refine ⟨⟨Charts.oriented_surjective,extendOriented le_top,he,T,?_,
      fun _ b => orientedDisk (Nat.succ_pos r) b⟩,rfl⟩
    exact hT.trans ((congrArg (fun s => Grass.forget ⁻¹' s) hS).trans h)
  choose D hD using stage
  apply buildRank (fun n => Models.oriented (r+1) n) D
  intro n a
  rw [hD,hD]
  rfl

theorem orientedRankZero :
    RankCells ℝ 0 (SOtotal 0) (fun _ => evaluateOriented) := by
  let M := Grassmann.Tower.models ℝ 0
  let := M.cw
  let := orientedTotalHaus 0
  let := ((Schubert.start ℝ).1 ⊤).some
  have stage (n : ℕ) : ∃ D : BaseStage (Plane ℝ 0 ⊤) (Models.oriented 0 n),
      D.j = (fun o => extendPlane le_top (Grass.forget o)) := by
    let : Subsingleton (Oriented 0 ↑n) := by
      constructor
      intro x y
      obtain ⟨a,rfl⟩ := Charts.oriented_surjective x
      obtain ⟨b,rfl⟩ := Charts.oriented_surjective y
      exact congrArg orientedSpan (columns_injective (funext fun i => i.elim0))
    let a : Frame ℝ 0 n := Schubert.standardFrame ℝ (by simp)
    obtain ⟨S,hS,_⟩ := M.stages n
    refine ⟨⟨Charts.oriented_surjective,fun o => extendPlane le_top (Grass.forget o),
      IsEmbedding.of_subsingleton _,S,?_,
      fun _ b => ⟨ContinuousMap.const _ a,fun _ => Subsingleton.elim _ _⟩⟩,rfl⟩
    rw [hS]
    ext x
    exact iff_of_true ⟨spanMap a,Subsingleton.elim _ _⟩ ⟨orientedSpan a,Subsingleton.elim _ _⟩
  choose D hD using stage
  apply buildRank (fun n => Models.oriented 0 n) D
  intro n a
  exact Subsingleton.elim _ _
end Specializations
end CellAssembly

theorem orientedModelTheorem : orientedModel := by
  obtain ⟨A⟩ := CellAssembly.buildAll (K := ℝ) (T := SOtotal)
    (fun _ _ => JointTopology.Bundles.Grass.evaluateOriented)
    (fun r => Nat.casesOn r CellAssembly.orientedRankZero CellAssembly.orientedRankSucc)
  exact orientedOfTower A

theorem complexModelTheorem : complexModel := by
  obtain ⟨A⟩ := CellAssembly.buildAll (K := ℂ) (T := Utotal)
    (fun _ _ => JointTopology.Bundles.Grass.evaluate) CellAssembly.complexRank
  exact complexOfTower A

end IndexGeometry.TOP05.ThomLevels
