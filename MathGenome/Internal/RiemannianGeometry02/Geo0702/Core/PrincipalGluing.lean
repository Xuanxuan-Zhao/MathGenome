import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.PrincipalGluing
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Principal
import Mathlib.Topology.FiberBundle.Basic

set_option autoImplicit false
noncomputable section

namespace Geo0702.PrincipalGluing

open Set Bundle Topology Filter TopologicalSpace
open Specs.Geo0702.Core.PrincipalGluing
open Specs.Geo0702.Core.Principal (PrincipalChart PrincipalBundle RightAction PrincipalIso)
open scoped Topology

universe u
variable {I M N G P Q : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace G] [Group G] [TopologicalSpace P] [TopologicalSpace Q]
  {U : Cover I M}

private def transition (C : Cocycle U G) (i j : I) (x : M) : G := by
  classical
  exact if h : x ∈ U.U i ∩ U.U j then C.g i j ⟨x, h⟩ else 1

private theorem transition_eq (C : Cocycle U G) (i j : I) (x : M)
    (hi : x ∈ U.U i) (hj : x ∈ U.U j) :
    transition C i j x = C.g i j ⟨x, hi, hj⟩ := by
  classical
  exact dite_eq_left ⟨hi, hj⟩

private def core [IsTopologicalGroup G] (C : Cocycle U G) : FiberBundleCore I M G where
  baseSet := U.U
  isOpen_baseSet := U.isOpen_U
  indexAt x := (U.covers x).choose
  mem_baseSet_at x := (U.covers x).choose_spec
  coordChange i j x v := transition C j i x * v
  coordChange_self i x hx v := by rw [transition_eq C i i x hx hx, C.one i x hx, one_mul]
  continuousOn_coordChange i j := by
    rw [continuousOn_iff_continuous_domRestrict]
    let pr : ↥((U.U i ∩ U.U j) ×ˢ (univ : Set G)) → ↥(U.U j ∩ U.U i) :=
      fun z => ⟨z.val.1, z.property.1.2, z.property.1.1⟩
    have hpr : Continuous pr := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    apply ((C.continuous_g j i).comp hpr |>.mul
      (continuous_snd.comp continuous_subtype_val)).congr
    intro z
    change C.g j i (pr z) * z.val.2 = transition C j i z.val.1 * z.val.2
    rw [transition_eq C j i z.val.1 z.property.1.2 z.property.1.1]
  coordChange_comp i j k x hx v := by
    rw [transition_eq C k j x hx.2 hx.1.2, transition_eq C j i x hx.1.2 hx.1.1,
      ← mul_assoc, C.mul k j i x hx.2 hx.1.2 hx.1.1, transition_eq C k i x hx.2 hx.1.1]

section Core

variable [IsTopologicalGroup G] (C : Cocycle U G)

private def action : RightAction G (core C).TotalSpace where
  act p g := ⟨p.1, (show G from p.2) * g⟩
  act_one := by rintro ⟨x, v⟩; exact congrArg (TotalSpace.mk x) (mul_one (show G from v))
  act_mul := by
    rintro ⟨x, v⟩ g h
    exact congrArg (TotalSpace.mk x) (mul_assoc (show G from v) g h)

private theorem continuous_action :
    Continuous (fun z : (core C).TotalSpace × G => (action C).act z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let Z := core C
  let i := Z.indexAt z.1.proj
  let e := (Z.localTriv i).toOpenPartialHomeomorph
  have hz : z.1 ∈ e.source := Z.mem_baseSet_at _
  have ha : (fun w : Z.TotalSpace × G => (action C).act w.1 w.2) ⁻¹' e.source ∈ 𝓝 z :=
    continuous_fst.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hz)
  apply (e.continuousAt_iff_continuousAt_comp_left ha).mpr
  have hc : ContinuousAt (fun w : Z.TotalSpace × G => e w.1) z :=
    (e.continuousAt hz).comp continuous_fst.continuousAt
  convert hc.fst.prodMk (hc.snd.mul continuous_snd.continuousAt) using 1
  funext w
  change (w.1.proj, transition C i (Z.indexAt w.1.proj) w.1.proj * ((show G from w.1.2) * w.2)) =
    (w.1.proj, (transition C i (Z.indexAt w.1.proj) w.1.proj * (show G from w.1.2)) * w.2)
  rw [mul_assoc]

private def chart (i : I) : PrincipalChart (core C).proj (action C) where
  baseSet := U.U i
  isOpen_baseSet := U.isOpen_U i
  trivialization := (core C).localTriv i |>.preimageHomeomorph (by intro x hx; exact hx)
  over_base := by intros; rfl
  equivariant := by
    intro p g h
    change transition C i ((core C).indexAt p.val.proj) p.val.proj * ((show G from p.val.2) * g) =
      (transition C i ((core C).indexAt p.val.proj) p.val.proj * (show G from p.val.2)) * g
    rw [mul_assoc]

private def bundle : PrincipalBundle G M (core C).TotalSpace where
  group_topology := inferInstance
  proj := (core C).proj
  continuous_proj := (core C).continuous_proj
  action := action C
  continuous_action := continuous_action C
  proj_act := by intros; rfl
  charts := range (chart C)
  covers x := by
    obtain ⟨i, hi⟩ := U.covers x
    exact ⟨chart C i, mem_range_self i, hi⟩

private def charts : Charts U (bundle C) where
  chart := chart C
  mem_charts := mem_range_self (f := chart C)
  baseSet_eq := fun _ => rfl

private theorem realizes : (charts C).Realizes C := by
  intro i j x hi hj v
  let k := (core C).indexAt x
  have hk : x ∈ U.U k := (core C).mem_baseSet_at x
  change transition C i k x * (transition C k j x * v) = C.g i j ⟨x, hi, hj⟩ * v
  rw [← mul_assoc, transition_eq C i k x hi hk, transition_eq C k j x hk hj, C.mul i k j x hi hk hj]

private theorem hausdorff (hM : T2Space M) (hG : T2Space G) :
    T2Space (core C).TotalSpace := by
  let := hM
  let := hG
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y hxy
  by_cases hbase : x.proj = y.proj
  · let Z := core C
    let e := (Z.localTriv (Z.indexAt x.proj)).toOpenPartialHomeomorph
    have hx : x ∈ e.source := Z.mem_baseSet_at _
    have hy : y ∈ e.source := by
      change y.proj ∈ U.U (Z.indexAt x.proj)
      rw [← hbase]
      exact Z.mem_baseSet_at _
    exact (e.continuousAt hx).disjoint
      (disjoint_nhds_nhds.mpr (fun h => hxy (e.injOn hx hy h))) (e.continuousAt hy)
  · exact (core C).continuous_proj.continuousAt.disjoint
      (disjoint_nhds_nhds.mpr hbase) (core C).continuous_proj.continuousAt

private theorem secondCountable (hM : SecondCountableTopology M) (hG : SecondCountableTopology G) :
    SecondCountableTopology (core C).TotalSpace := by
  let := hM
  let := hG
  obtain ⟨J, hJ, hcover⟩ := isOpen_iUnion_countable U.U U.isOpen_U
  let _ : Countable J := hJ.to_subtype
  let V (j : J) := ((core C).localTriv j.val).source
  let (j : J) : SecondCountableTopology (V j) :=
    ((core C).localTriv j.val).toOpenPartialHomeomorph.secondCountableTopology_source
  apply secondCountableTopology_of_countable_cover (U := V)
    (fun j => ((core C).localTriv j.val).open_source)
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  have hx : x.proj ∈ ⋃ i ∈ J, U.U i := by
    rw [hcover]
    exact mem_iUnion.mpr (U.covers x.proj)
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
  exact ⟨⟨i, hi⟩, hxi⟩

end Core

theorem topologicalGluing : topologicalGluingType := by
  intro I M G _ _ _ _ U C
  exact ⟨(core C).TotalSpace, (core C).toTopologicalSpace, bundle C,
    charts C, realizes C, hausdorff C, secondCountable C⟩


section Charts

variable {B : PrincipalBundle G M P} {D : PrincipalBundle G M Q} (A : Charts U B)

private def coords (i : I) : (B.proj ⁻¹' U.U i) ≃ₜ (U.U i × G) :=
  (Homeomorph.setCongr (congrArg (B.proj ⁻¹' ·) (A.baseSet_eq i).symm)).trans
    ((A.chart i).trivialization.trans
      ((Homeomorph.setCongr (A.baseSet_eq i)).prodCongr (Homeomorph.refl G)))

private theorem coords_apply (i : I) (p : B.proj ⁻¹' U.U i) :
    coords A i p = (⟨B.proj p.val, p.property⟩, A.coord i p.val p.property) := by
  apply Prod.ext
  · exact Subtype.ext ((A.chart i).over_base _)
  · rfl

private theorem coords_symm_apply (i : I) (x : U.U i) (v : G) :
    ((coords A i).symm (x, v)).val = A.point i x v := rfl

private theorem point_coord (i : I) (p : P) (hp : B.proj p ∈ U.U i) :
    A.point i ⟨B.proj p, hp⟩ (A.coord i p hp) = p := by
  rw [← coords_symm_apply, ← coords_apply A i ⟨p, hp⟩, Homeomorph.symm_apply_apply]

private theorem coord_point (i : I) (x : U.U i) (v : G) :
    A.coord i (A.point i x v) (by rw [A.proj_point]; exact x.property) = v := by
  have h := congrArg Prod.snd ((coords A i).apply_symm_apply (x, v))
  rw [coords_apply] at h
  exact h

private theorem coord_act (i : I) (p : P) (hp : B.proj p ∈ U.U i) (g : G) :
    A.coord i (B.action.act p g) (by rwa [B.proj_act]) = A.coord i p hp * g :=
  (A.chart i).equivariant ⟨p, by
    change B.proj p ∈ (A.chart i).baseSet
    rw [A.baseSet_eq i]
    exact hp⟩ g _

private theorem point_act (i : I) (x : U.U i) (v g : G) :
    B.action.act (A.point i x v) g = A.point i x (v * g) := by
  have hx : B.proj (A.point i x v) ∈ U.U i := by
    rw [A.proj_point]; exact x.property
  have hy : B.proj (B.action.act (A.point i x v) g) ∈ U.U i := by rwa [B.proj_act]
  have h := point_coord A i _ hy
  rw [coord_act A i _ hx, coord_point] at h
  have e : (⟨B.proj (B.action.act (A.point i x v) g), hy⟩ : U.U i) = x :=
    Subtype.ext ((B.proj_act _ _).trans (A.proj_point i x v))
  rw [e] at h
  exact h.symm

private theorem continuous_point (i : I) : Continuous (fun z : U.U i × G => A.point i z.1 z.2) := by
  change Continuous (fun z : U.U i × G => ((coords A i).symm z).val)
  exact continuous_subtype_val.comp (coords A i).symm.continuous

private theorem continuous_coord (i : I) :
    Continuous (fun p : B.proj ⁻¹' U.U i => A.coord i p.val p.property) := by
  convert continuous_snd.comp (coords A i).continuous using 1
  funext p
  rw [Function.comp_apply, coords_apply]

private def inducedG (i j : I) (x : ↥(U.U i ∩ U.U j)) : G :=
  A.coord i (A.point j ⟨x.val, x.property.2⟩ 1)
    (by rw [A.proj_point]; exact x.property.1)

private theorem coord_congr (i : I) {p q : P} (h : p = q)
    (hp : B.proj p ∈ U.U i) (hq : B.proj q ∈ U.U i) :
    A.coord i p hp = A.coord i q hq := by subst q; rfl

private theorem induced_transition (i j : I) (x : M) (hi : x ∈ U.U i) (hj : x ∈ U.U j)
    (v : G) :
    A.coord i (A.point j ⟨x, hj⟩ v) (by rw [A.proj_point]; exact hi) =
      inducedG A i j ⟨x, hi, hj⟩ * v := by
  have h := coord_act A i (A.point j ⟨x, hj⟩ 1)
    (by rw [A.proj_point]; exact hi) v
  exact (coord_congr A i (by rw [point_act, one_mul]) _ _).symm.trans h

private theorem point_transition (C : Cocycle U G) (h : A.Realizes C)
    (i j : I) (x : M) (hi : x ∈ U.U i) (hj : x ∈ U.U j) (v : G) :
    A.point j ⟨x, hj⟩ v = A.point i ⟨x, hi⟩ (C.g i j ⟨x, hi, hj⟩ * v) := by
  have he := point_coord A i (A.point j ⟨x, hj⟩ v)
    (by rw [A.proj_point]; exact hi)
  rw [h i j x hi hj v] at he
  have e : (⟨B.proj (A.point j ⟨x, hj⟩ v), by rw [A.proj_point]; exact hi⟩ : U.U i) = ⟨x, hi⟩ :=
    Subtype.ext (A.proj_point j ⟨x, hj⟩ v)
  rw [e] at he
  exact he.symm

private def inducedCocycle : Cocycle U G where
  g := inducedG A
  one i x hi := coord_point A i ⟨x, hi⟩ _
  mul i j k x hi hj hk := by
    have h := point_coord A j (A.point k ⟨x, hk⟩ 1)
      (by rw [A.proj_point]; exact hj)
    change A.point j ⟨B.proj (A.point k ⟨x, hk⟩ 1), _⟩
      (inducedG A j k ⟨x, hj, hk⟩) = _ at h
    have he : (⟨B.proj (A.point k ⟨x, hk⟩ 1), by rw [A.proj_point]; exact hj⟩ : U.U j) = ⟨x, hj⟩ :=
      Subtype.ext (A.proj_point k ⟨x, hk⟩ 1)
    rw [he] at h
    exact (induced_transition A i j x hi hj _).symm.trans
      (coord_congr A i h _ _)
  continuous_g i j := by
    let p : ↥(U.U i ∩ U.U j) → P := fun x => A.point j ⟨x.val, x.property.2⟩ 1
    have hp : Continuous p := (continuous_point A j).comp
      ((continuous_subtype_val.subtype_mk _).prodMk continuous_const)
    have hm (x : ↥(U.U i ∩ U.U j)) : B.proj (p x) ∈ U.U i := by
      change B.proj (A.point j _ 1) ∈ U.U i
      rw [A.proj_point]
      exact x.property.1
    exact (continuous_coord A i).comp (hp.subtype_mk hm)

theorem arbitraryPresentation : arbitraryPresentationType := by
  intro I M G P _ _ _ _ U B A
  exact ⟨inducedCocycle A, induced_transition A⟩

theorem pullbackPresentation : pullbackPresentationType := by
  intro I M N G P _ _ _ _ _ U B A C hA f hf i j x hi hj v
  change A.coord i (A.point j ⟨f x, hj⟩ v) (by rw [A.proj_point]; exact hi) = C.g i j ⟨f x, hi, hj⟩ * v
  exact hA i j (f x) hi hj v

end Charts


section Change

variable {B : PrincipalBundle G M P} {D : PrincipalBundle G M Q}
  (A : Charts U B) (F : Charts U D) {C E : Cocycle U G}
  (hA : A.Realizes C) (hF : F.Realizes E) (a : (i : I) → U.U i → G)

private def compareMap (p : P) : Q :=
  let i := (U.covers (B.proj p)).choose
  let hi := (U.covers (B.proj p)).choose_spec
  F.point i ⟨B.proj p, hi⟩ (a i ⟨B.proj p, hi⟩ * A.coord i p hi)

include hA hF in
private theorem compareMap_coord (ha : Compatible C E a) (i : I) (p : P)
    (hi : B.proj p ∈ U.U i) :
    compareMap A F a p = F.point i ⟨B.proj p, hi⟩ (a i ⟨B.proj p, hi⟩ * A.coord i p hi) := by
  let x := B.proj p
  let j := (U.covers x).choose
  have hj : x ∈ U.U j := (U.covers x).choose_spec
  let v := A.coord i p hi
  have hcoord : A.coord j p hj = C.g j i ⟨x, hj, hi⟩ * v :=
    (coord_congr A j (point_coord A i p hi).symm _ _).trans (hA j i x hj hi v)
  change F.point j ⟨x, hj⟩ (a j ⟨x, hj⟩ * A.coord j p hj) =
    F.point i ⟨x, hi⟩ (a i ⟨x, hi⟩ * v)
  rw [hcoord, ← mul_assoc, ha j i x hj hi, mul_assoc, ← point_transition F E hF]

include hA hF in
private theorem compareMap_point (ha : Compatible C E a) (i : I) (x : U.U i) (v : G) :
    compareMap A F a (A.point i x v) = F.point i x (a i x * v) := by
  have hx : B.proj (A.point i x v) ∈ U.U i := by rw [A.proj_point]; exact x.property
  have he : (⟨B.proj (A.point i x v), hx⟩ : U.U i) = x := Subtype.ext (A.proj_point i x v)
  rw [compareMap_coord A F hA hF a ha i _ hx, he, coord_point]

include hA hF in
private theorem continuous_compareMap (ha : Compatible C E a) (hc : ∀ i, Continuous (a i)) :
    Continuous (compareMap A F a) := by
  let := D.group_topology
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨i, hi⟩ := U.covers (B.proj p)
  let V := B.proj ⁻¹' U.U i
  have hV : IsOpen V := (U.isOpen_U i).preimage B.continuous_proj
  apply (continuousWithinAt_iff_continuousAt (hV.mem_nhds hi)).mp
  apply (continuousWithinAt_iff_continuousAt_domRestrict (compareMap A F a) (s := V) hi).mpr
  have hx : Continuous (fun z : V => (⟨B.proj z.val, z.property⟩ : U.U i)) :=
    (B.continuous_proj.comp continuous_subtype_val).subtype_mk _
  exact ((continuous_point F i).comp
    (hx.prodMk ((hc i |>.comp hx).mul (continuous_coord A i)))).continuousAt.congr
      (Eventually.of_forall (fun z : V =>
        (compareMap_coord A F hA hF a ha i z.val z.property).symm))

private theorem inverse_compatible (ha : Compatible C E a) :
    Compatible E C (fun i x => (a i x)⁻¹) := by
  intro i j x hi hj
  dsimp
  have h := congrArg (fun z : G => (a i ⟨x, hi⟩)⁻¹ * z * (a j ⟨x, hj⟩)⁻¹)
    (ha i j x hi hj)
  simpa [← mul_assoc] using h.symm

theorem changeOfSections : changeOfSectionsType := by
  intro I M G P Q _ _ _ _ _ U B D A F C E hA hF a
  let := B.group_topology
  constructor
  · rintro ⟨hc, ha⟩
    let b (i : I) (x : U.U i) := (a i x)⁻¹
    have hb : Compatible E C b := inverse_compatible a ha
    have hB (p : P) : ∃ (i : I) (x : U.U i) (v : G), p = A.point i x v := by
      obtain ⟨i, hi⟩ := U.covers (B.proj p)
      exact ⟨i, ⟨_, hi⟩, _, (point_coord A i p hi).symm⟩
    have hD (q : Q) : ∃ (i : I) (x : U.U i) (v : G), q = F.point i x v := by
      obtain ⟨i, hi⟩ := U.covers (D.proj q)
      exact ⟨i, ⟨_, hi⟩, _, (point_coord F i q hi).symm⟩
    refine ⟨⟨{
      toFun := compareMap A F a
      invFun := compareMap F A b
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := continuous_compareMap A F hA hF a ha hc
      continuous_invFun := continuous_compareMap F A hF hA b hb (fun i => (hc i).inv)
    }, ?_, ?_⟩, compareMap_point A F hA hF a ha⟩
    · intro p
      obtain ⟨i, x, v, rfl⟩ := hB p
      rw [compareMap_point A F hA hF a ha, compareMap_point F A hF hA b hb]
      simp [b, ← mul_assoc]
    · intro q
      obtain ⟨i, x, v, rfl⟩ := hD q
      rw [compareMap_point F A hF hA b hb, compareMap_point A F hA hF a ha]
      simp [b, ← mul_assoc]
    · intro p
      obtain ⟨i, x, v, rfl⟩ := hB p
      change D.proj (compareMap A F a (A.point i x v)) = B.proj (A.point i x v)
      rw [compareMap_point A F hA hF a ha, F.proj_point, A.proj_point]
    · intro p g
      obtain ⟨i, x, v, rfl⟩ := hB p
      change compareMap A F a (B.action.act (A.point i x v) g) =
        D.action.act (compareMap A F a (A.point i x v)) g
      rw [point_act, compareMap_point A F hA hF a ha, compareMap_point A F hA hF a ha,
        point_act, mul_assoc]

  · rintro ⟨φ, hφ⟩
    constructor
    · intro i
      let p : U.U i → Q := fun x => φ.toHomeomorph (A.point i x 1)
      have hp : Continuous p := φ.toHomeomorph.continuous.comp
        ((continuous_point A i).comp (continuous_id.prodMk continuous_const))
      have hmem (x : U.U i) : D.proj (p x) ∈ U.U i := by
        change D.proj (φ.toHomeomorph (A.point i x 1)) ∈ U.U i
        rw [φ.over_base, A.proj_point]
        exact x.property
      apply ((continuous_coord F i).comp (hp.subtype_mk hmem)).congr
      intro x
      change F.coord i (p x) (hmem x) = a i x
      have he : p x = F.point i x (a i x) := by simpa [p] using hφ i x 1
      exact (coord_congr F i he _ _).trans (coord_point F i x _)
    · intro i j x hi hj
      have he := congrArg φ.toHomeomorph (point_transition A C hA i j x hi hj 1)
      rw [hφ, hφ, mul_one, point_transition F E hF i j] at he
      have hh : F.point i ⟨x, hi⟩ (E.g i j ⟨x, hi, hj⟩ * a j ⟨x, hj⟩) =
          F.point i ⟨x, hi⟩ (a i ⟨x, hi⟩ * C.g i j ⟨x, hi, hj⟩) := by
        simpa only [mul_one] using he
      exact ((coord_point F i ⟨x, hi⟩ _).symm.trans
        ((coord_congr F i hh (by rw [F.proj_point]; exact hi)
          (by rw [F.proj_point]; exact hi)).trans (coord_point F i ⟨x, hi⟩ _))).symm

end Change


section Smooth

open _root_.SmoothManifolds
open _root_.SmoothManifolds.ProductData _root_.SmoothManifolds.LieBracketData
open Specs.Geo0702.Core.Principal (openManifold PrincipalProduct principalProduct)

variable {n d m : ℕ} {k l : ModelKind} {S : SmoothManifold n k M}
  {T : SmoothManifold m l N} {L : SmoothManifold d .euclidean G}

private theorem openChart_mem {V : Set M} (hV : IsOpen V) (z : V)
    (c : ModelChart n k M) (hc : c ∈ S.smoothStructure.val) :
    c.subtypeRestr (s := ⟨V, hV⟩) ⟨z⟩ ∈ (openManifold S V hV).smoothStructure.val := by
  change _ ∈ (exists_openSubset_smoothManifold S V hV).choose.smoothStructure.val
  rw [(exists_openSubset_smoothManifold S V hV).choose_spec.2.1]
  exact subset_maximalExtension
    (openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 V hV)
    ⟨⟨z⟩, c, hc, rfl⟩

private theorem smooth_restrict {V : Set N} {W : Set M} (hV : IsOpen V) (hW : IsOpen W)
    (f : N → M) (hf : IsSmoothMap T S f) (hm : MapsTo f V W) :
    IsSmoothMap (openManifold T V hV) (openManifold S W hW)
      (fun z : V => ⟨f z.val, hm z.property⟩) := by
  intro z
  let f' : V → W := fun y => ⟨f y.val, hm y.property⟩
  have hc' : ContinuousAt f' z := IsInducing.subtypeVal.continuousAt_iff.mpr ((hf z.val).1.comp continuousAt_subtype_val)
  obtain ⟨c, hc, hcz⟩ := T.smoothStructure.property.1.1 z.val
  obtain ⟨e, he, hez⟩ := S.smoothStructure.property.1.1 (f z.val)
  apply (manifoldContDiffAt_iff_oneChart _ _ _
    (openManifold T V hV).smoothStructure.property.1
    (openManifold S W hW).smoothStructure.property.1 f' z).mpr
  refine ⟨hc', _, openChart_mem hV z c hc, _, openChart_mem hW (f' z) e he,
    by simpa only [OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage] using hcz,
    by simpa only [OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage] using hez, ?_⟩
  exact LocalCoordinateExtension.precomp ((hf z.val).2 c hc e he hcz hez)
    continuousAt_subtype_val rfl

private theorem smooth_pull_cocycle (C : Cocycle U G) (hC : C.IsSmooth S L)
    (f : N → M) (hf : Continuous f) (hs : IsSmoothMap T S f) :
    (C.pull f hf).IsSmooth T L := by
  intro i j
  let V := (U.pull f hf).U i ∩ (U.pull f hf).U j
  let W := U.U i ∩ U.U j
  let hV : IsOpen V := ((U.pull f hf).isOpen_U i).inter ((U.pull f hf).isOpen_U j)
  let hW : IsOpen W := (U.isOpen_U i).inter (U.isOpen_U j)
  let R := openManifold S W hW
  let ff : V → W := fun x => ⟨f x.val, x.property.1, x.property.2⟩
  have hh : IsSmoothMap (openManifold T V hV) R ff :=
    smooth_restrict hV hW f hs (fun _ h => h)
  exact manifoldContDiff_comp _ _ _ _ R.smoothStructure.property.1.1
    ff (C.g i j) hh (hC i j)

private theorem lieGroup_topological (H : LieGroupStructure L) : IsTopologicalGroup G where
  continuous_mul := continuous_iff_continuousAt.mpr (fun p => (H.multiplication_smooth p).1)
  continuous_inv := continuous_iff_continuousAt.mpr (fun p => (H.inversion_smooth p).1)


private theorem smooth_pair {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {a b c e : ModelKind} {r s t : ℕ}
    {SX : SmoothManifold r a X} {SY : SmoothManifold s b Y} {SZ : SmoothManifold t c Z}
    (R : PrincipalProduct (c := e) SX SY) (f : Z → X) (g : Z → Y)
    (hf : IsSmoothMap SZ SX f) (hg : IsSmoothMap SZ SY g) :
    IsSmoothMap SZ R.manifold (fun z => (f z, g z)) :=
  (differential_pair SX SY SZ R.coordinates R.manifold R.atlas_eq f g hf hg).1

section Atlas

open scoped ContDiff

variable [IsTopologicalGroup G] (C : Cocycle U G)
variable (R : ProductCoordinates n k d .euclidean (productKind n k d .euclidean))

private def totalChart (i : I) (c : ModelChart n k M) (e : ModelChart d .euclidean G) :
    ModelChart (n + d) (productKind n k d .euclidean) (core C).TotalSpace :=
  ((core C).localTriv i).toOpenPartialHomeomorph.trans (productChart R c e)

private def fiberCoord (i : I) (p : (core C).TotalSpace) : G :=
  ((core C).localTriv i p).2

private theorem totalChart_source (i : I) (c : ModelChart n k M) (e : ModelChart d .euclidean G)
    (p : (core C).TotalSpace) :
    p ∈ (totalChart C R i c e).source ↔
      p.proj ∈ U.U i ∧ p.proj ∈ c.source ∧ fiberCoord C i p ∈ e.source := by
  simp only [totalChart, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
    productChart_source, mem_prod]
  rfl

private theorem totalChart_val (i : I) (c : ModelChart n k M) (e : ModelChart d .euclidean G)
    (p : (core C).TotalSpace) :
    (totalChart C R i c e p).val = R.linearEquiv ((c p.proj).val, (e (fiberCoord C i p)).val) := rfl

private theorem fiberCoord_transition (i j : I) (p : (core C).TotalSpace)
    (hi : p.proj ∈ U.U i) (hj : p.proj ∈ U.U j) :
    fiberCoord C j p = C.g j i ⟨p.proj, hj, hi⟩ * fiberCoord C i p := by
  let q := p.proj
  let z := (core C).indexAt q
  have hz : q ∈ U.U z := (core C).mem_baseSet_at q
  change transition C j z q * (show G from p.2) =
    C.g j i ⟨q, hj, hi⟩ * (transition C i z q * (show G from p.2))
  rw [← mul_assoc, transition_eq C i z q hi hz, C.mul j i z q hj hi hz,
    transition_eq C j z q hj hz]

private def totalAtlas : Set (ModelChart (n + d) (productKind n k d .euclidean)
    (core C).TotalSpace) :=
  {a | ∃ i c, c ∈ S.smoothStructure.val ∧ ∃ e ∈ L.smoothStructure.val,
    a = totalChart C R i c e}

private theorem totalChart_transition (H : LieGroupStructure L) (hC : C.IsSmooth S L)
    (i j : I) (c b : ModelChart n k M) (e v : ModelChart d .euclidean G)
    (hc : c ∈ S.smoothStructure.val) (hb : b ∈ S.smoothStructure.val)
    (he : e ∈ L.smoothStructure.val) (hv : v ∈ L.smoothStructure.val)
    (p : (core C).TotalSpace) (hp : p ∈ (totalChart C R i c e).source)
    (hp' : p ∈ (totalChart C R j b v).source) :
    ChartContDiffAt (⊤ : ℕ∞) (totalChart C R i c e) (totalChart C R j b v) id p := by
  obtain ⟨hi, hpc, hpe⟩ := (totalChart_source C R i c e p).mp hp
  obtain ⟨hj, hpb, hpv⟩ := (totalChart_source C R j b v p).mp hp'
  let W := U.U j ∩ U.U i
  let hW : IsOpen W := (U.isOpen_U j).inter (U.isOpen_U i)
  let SW := openManifold S W hW
  let Z := principalProduct SW L R
  let x : W := ⟨p.proj, hj, hi⟩
  let y : W × G := (x, fiberCoord C i p)
  let f : W × G → M × G := fun q => (q.1.val, C.g j i q.1 * q.2)
  let Y := principalProduct S L R
  have hfst : IsSmoothMap Z.manifold SW Prod.fst :=
    (differential_product SW L R Z.manifold Z.atlas_eq).1
  have hsnd : IsSmoothMap Z.manifold L Prod.snd :=
    (differential_product SW L R Z.manifold Z.atlas_eq).2.1
  have hinc := (exists_openSubset_smoothManifold S W hW).choose_spec.2.2
  have h₁ : IsSmoothMap Z.manifold S (fun q : W × G => q.1.val) :=
    manifoldContDiff_comp _ _ _ _ SW.smoothStructure.property.1.1 _ _ hfst hinc
  have hg : IsSmoothMap Z.manifold L (fun q : W × G => C.g j i q.1) :=
    manifoldContDiff_comp _ _ _ _ SW.smoothStructure.property.1.1 _ _ hfst (hC j i)
  let ZG : PrincipalProduct (c := .euclidean) L L :=
    ⟨H.productCoordinates, H.productManifold, H.productAtlas⟩
  have h₂ : IsSmoothMap Z.manifold L (fun q : W × G => C.g j i q.1 * q.2) :=
    manifoldContDiff_comp _ _ _ _ ZG.manifold.smoothStructure.property.1.1 _ _
      (smooth_pair ZG _ _ hg hsnd) H.multiplication_smooth
  have hf : IsSmoothMap Z.manifold Y.manifold f := smooth_pair Y _ _ h₁ h₂
  let cW := c.subtypeRestr (s := ⟨W, hW⟩) ⟨x⟩
  have hcW := openChart_mem hW x c hc
  have hu : productChart R cW e ∈ Z.manifold.smoothStructure.val := by
    rw [Z.atlas_eq]
    exact subset_maximalExtension
      (productAtlas_isContDiffAtlas R _ _ _ SW.smoothStructure.property.1 L.smoothStructure.property.1)
      ⟨cW, hcW, e, he, rfl⟩
  have hv' : productChart R b v ∈ Y.manifold.smoothStructure.val := by
    rw [Y.atlas_eq]
    exact subset_maximalExtension
      (productAtlas_isContDiffAtlas R _ _ _ S.smoothStructure.property.1 L.smoothStructure.property.1)
      ⟨b, hb, v, hv, rfl⟩
  have hy : y ∈ (productChart R cW e).source := by
    rw [productChart_source]
    exact ⟨by simpa only [cW, OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage] using hpc, hpe⟩
  have hy' : f y ∈ (productChart R b v).source := by
    rw [productChart_source]
    exact ⟨hpb, by
      change C.g j i ⟨p.proj, hj, hi⟩ * fiberCoord C i p ∈ v.source
      rw [← fiberCoord_transition C i j p hi hj]
      exact hpv⟩
  let g : (core C).TotalSpace → W × G := fun p' => by
    classical
    exact (if h : p'.proj ∈ W then ⟨p'.proj, h⟩ else x, fiberCoord C i p')
  have hg₁ : ContinuousAt (fun q => (g q).1) p := by
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    apply (core C).continuous_proj.continuousAt.congr
    filter_upwards [(core C).continuous_proj.continuousAt.preimage_mem_nhds (hW.mem_nhds ⟨hj, hi⟩)]
      with q hq
    change q.proj ∈ W at hq
    simp [g, hq]
  have hg₂ : ContinuousAt (fun q => (g q).2) p := by
    change ContinuousAt (fun q => ((core C).localTriv i q).2) p
    exact continuous_snd.continuousAt.comp
      (((core C).localTriv i).toOpenPartialHomeomorph.continuousAt hi)
  have hgp : g p = y := by simp [g, show p.proj ∈ W from ⟨hj, hi⟩, y, x]
  have h := LocalCoordinateExtension.precomp
    ((hf y).2 _ hu _ hv' hy hy') (hg₁.prodMk hg₂) hgp
  obtain ⟨O, hO, hzO, F, hF, heq⟩ := h
  refine ⟨O, hO, ?_, F, hF, ?_⟩
  · simpa only [Function.comp_apply, hgp, totalChart_val, productChart_val, cW,
      OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply, y, x] using hzO
  · filter_upwards [heq,
      (core C).continuous_proj.continuousAt.preimage_mem_nhds (hW.mem_nhds ⟨hj, hi⟩)]
      with q hq hqW
    change q.proj ∈ W at hqW
    simpa only [Function.comp_apply, totalChart_val, productChart_val, id_eq,
      g, dite_eq_left hqW, cW, OpenPartialHomeomorph.subtypeRestr_coe,
      Set.domRestrict_apply, f, ← fiberCoord_transition C i j q hqW.2 hqW.1] using hq

private theorem totalAtlas_compatible (H : LieGroupStructure L) (hC : C.IsSmooth S L) :
    IsContDiffAtlas (⊤ : ℕ∞) (totalAtlas (S := S) (L := L) C R) := by
  constructor
  · intro p
    obtain ⟨i, hi⟩ := U.covers p.proj
    obtain ⟨c, hc, hpc⟩ := S.smoothStructure.property.1.1 p.proj
    obtain ⟨e, he, hpe⟩ := L.smoothStructure.property.1.1 (fiberCoord C i p)
    exact ⟨_, ⟨i, c, hc, e, he, rfl⟩, (totalChart_source C R i c e p).mpr ⟨hi, hpc, hpe⟩⟩
  · rintro _ ⟨i, c, hc, e, he, rfl⟩ _ ⟨j, b, hb, v, hv, rfl⟩
    exact contDiffCompatible_of_germs (totalChart_transition C R H hC i j c b e v hc hb he hv)
      (totalChart_transition C R H hC j i b c v e hb hc hv he)

private def totalManifold (H : LieGroupStructure L) (hC : C.IsSmooth S L) :
    SmoothManifold (n + d) (productKind n k d .euclidean) (core C).TotalSpace where
  topologicalManifold := ⟨hausdorff C S.topologicalManifold.hausdorff L.topologicalManifold.hausdorff,
    secondCountable C S.topologicalManifold.secondCountable L.topologicalManifold.secondCountable,
    _, (totalAtlas_compatible C R H hC).1⟩
  smoothStructure := ⟨_, maximalExtension_isMaximal (totalAtlas_compatible C R H hC)⟩


private theorem totalChart_mem (H : LieGroupStructure L) (hC : C.IsSmooth S L)
    (i : I) (c : ModelChart n k M) (e : ModelChart d .euclidean G)
    (hc : c ∈ S.smoothStructure.val) (he : e ∈ L.smoothStructure.val) :
    totalChart C R i c e ∈ (totalManifold C R H hC).smoothStructure.val :=
  subset_maximalExtension (totalAtlas_compatible C R H hC) ⟨i, c, hc, e, he, rfl⟩

private theorem projection_smooth (H : LieGroupStructure L) (hC : C.IsSmooth S L) :
    IsSmoothMap (totalManifold C R H hC) S (core C).proj := by
  intro p
  obtain ⟨i, hi⟩ := U.covers p.proj
  obtain ⟨c, hc, hpc⟩ := S.smoothStructure.property.1.1 p.proj
  obtain ⟨e, he, hpe⟩ := L.smoothStructure.property.1.1 (fiberCoord C i p)
  apply (manifoldContDiffAt_iff_oneChart _ _ _
    (totalManifold C R H hC).smoothStructure.property.1 S.smoothStructure.property.1 _ p).mpr
  refine ⟨(core C).continuous_proj.continuousAt,
    _, totalChart_mem C R H hC i c e hc he, c, hc,
    (totalChart_source C R i c e p).mpr ⟨hi, hpc, hpe⟩, hpc,
    univ, isOpen_univ, mem_univ _, fun z => (R.linearEquiv.symm z).1,
    R.linearEquiv.symm.contDiff.fst.contDiffOn, ?_⟩
  exact Eventually.of_forall (fun q => by
    change (R.linearEquiv.symm (totalChart C R i c e q).val).1 = (c q.proj).val
    rw [totalChart_val, R.linearEquiv.symm_apply_apply])

private theorem fiberCoord_act (i : I) (p : (core C).TotalSpace) (g : G) :
    fiberCoord C i ((action C).act p g) = fiberCoord C i p * g := by
  change transition C i ((core C).indexAt p.proj) p.proj * ((show G from p.2) * g) =
    (transition C i ((core C).indexAt p.proj) p.proj * (show G from p.2)) * g
  rw [mul_assoc]

private theorem action_smooth (H : LieGroupStructure L) (hC : C.IsSmooth S L)
    (Z : PrincipalProduct (c := productKind (n + d) (productKind n k d .euclidean) d .euclidean)
      (totalManifold C R H hC) L) :
    IsSmoothMap Z.manifold (totalManifold C R H hC)
      (fun z => (action C).act z.1 z.2) := by
  let X := totalManifold C R H hC
  let f := fun z : (core C).TotalSpace × G => (action C).act z.1 z.2
  intro z
  obtain ⟨i, hi⟩ := U.covers z.1.proj
  obtain ⟨c, hc, hzc⟩ := S.smoothStructure.property.1.1 z.1.proj
  obtain ⟨e, he, hze⟩ := L.smoothStructure.property.1.1 (fiberCoord C i z.1)
  obtain ⟨b, hb, hzb⟩ := L.smoothStructure.property.1.1 z.2
  obtain ⟨v, hv, hzv⟩ := L.smoothStructure.property.1.1 (fiberCoord C i z.1 * z.2)
  have hsource : productChart Z.coordinates (totalChart C R i c e) b ∈
      Z.manifold.smoothStructure.val := by
    rw [Z.atlas_eq]
    exact subset_maximalExtension (productAtlas_isContDiffAtlas _ _ _ _
      X.smoothStructure.property.1 L.smoothStructure.property.1)
      ⟨_, totalChart_mem C R H hC i c e hc he, b, hb, rfl⟩
  have hprod : productChart H.productCoordinates e b ∈ H.productManifold.smoothStructure.val := by
    rw [H.productAtlas]
    exact subset_maximalExtension (productAtlas_isContDiffAtlas _ _ _ _
      L.smoothStructure.property.1 L.smoothStructure.property.1) ⟨e, he, b, hb, rfl⟩
  have hprodsource : (fiberCoord C i z.1, z.2) ∈
      (productChart H.productCoordinates e b).source := by
    rw [productChart_source]
    exact ⟨hze, hzb⟩
  let t : (core C).TotalSpace × G → G × G := fun q => (fiberCoord C i q.1, q.2)
  have ht : ContinuousAt t z :=
    (continuous_snd.continuousAt.comp
      ((((core C).localTriv i).toOpenPartialHomeomorph.continuousAt hi).comp
        continuous_fst.continuousAt)).prodMk continuous_snd.continuousAt
  obtain ⟨W, hW, hWz, F, hF, hEq⟩ :=
    LocalCoordinateExtension.precomp
      ((H.multiplication_smooth (t z)).2 _ hprod _ hv hprodsource hzv) ht rfl
  let base (q : Euclidean ((n + d) + d)) :=
    (R.linearEquiv.symm (Z.coordinates.linearEquiv.symm q).1).1
  let arg (q : Euclidean ((n + d) + d)) :=
    H.productCoordinates.linearEquiv
      ((R.linearEquiv.symm (Z.coordinates.linearEquiv.symm q).1).2,
        (Z.coordinates.linearEquiv.symm q).2)
  have hbase : ContDiff ℝ (⊤ : ℕ∞) base :=
    (R.linearEquiv.symm.contDiff.comp Z.coordinates.linearEquiv.symm.contDiff.fst).fst
  have harg : ContDiff ℝ (⊤ : ℕ∞) arg :=
    H.productCoordinates.linearEquiv.contDiff.comp
      ((R.linearEquiv.symm.contDiff.comp Z.coordinates.linearEquiv.symm.contDiff.fst).snd.prodMk
        Z.coordinates.linearEquiv.symm.contDiff.snd)
  let src := productChart Z.coordinates (totalChart C R i c e) b
  have hval (q : (core C).TotalSpace × G) :
      base (src q).val = (c q.1.proj).val ∧
      arg (src q).val = (productChart H.productCoordinates e b (t q)).val := by
    simp only [base, arg, src, t, productChart_val, totalChart_val,
      ContinuousLinearEquiv.symm_apply_apply, and_self]
  apply (manifoldContDiffAt_iff_oneChart _ _ _ Z.manifold.smoothStructure.property.1
    X.smoothStructure.property.1 f z).mpr
  refine ⟨(continuous_action C).continuousAt, src, hsource, _,
    totalChart_mem C R H hC i c v hc hv, ?_, ?_,
    arg ⁻¹' W, hW.preimage harg.continuous, ?_,
    fun q => R.linearEquiv (base q, F (arg q)), ?_, ?_⟩
  · change z ∈ (productChart Z.coordinates (totalChart C R i c e) b).source
    rw [productChart_source]
    exact ⟨(totalChart_source C R i c e z.1).mpr ⟨hi, hzc, hze⟩, hzb⟩
  · apply (totalChart_source C R i c v (f z)).mpr
    exact ⟨hi, hzc, (fiberCoord_act C i z.1 z.2).symm ▸ hzv⟩
  · change arg (src z).val ∈ W
    rw [(hval z).2]
    exact hWz
  · exact R.linearEquiv.contDiff.contDiffOn.comp
      (hbase.contDiffOn.prodMk (hF.comp harg.contDiffOn (fun _ h => h))) (mapsTo_univ _ _)
  · filter_upwards [hEq] with q hq
    rw [(hval q).1, (hval q).2]
    change F (productChart H.productCoordinates e b (t q)).val =
      (v ((t q).1 * (t q).2)).val at hq
    rw [hq, totalChart_val, fiberCoord_act]
    rfl


private theorem chart_smooth (H : LieGroupStructure L) (hC : C.IsSmooth S L) (i : I) :
    let hol := U.isOpen_U i
    let hop := hol.preimage (core C).continuous_proj
    let X := openManifold (totalManifold C R H hC) ((core C).proj ⁻¹' U.U i) hop
    let Z := principalProduct (openManifold S (U.U i) hol) L R
    IsSmoothMap X Z.manifold (chart C i).trivialization ∧
      IsSmoothMap Z.manifold X (chart C i).trivialization.symm := by
  dsimp only
  let hol := U.isOpen_U i
  let hop := hol.preimage (core C).continuous_proj
  let X := openManifold (totalManifold C R H hC) ((core C).proj ⁻¹' U.U i) hop
  let B := openManifold S (U.U i) hol
  let Z := principalProduct B L R
  let f := (chart C i).trivialization
  have hproj (p : (core C).proj ⁻¹' U.U i) : (f p).1.val = p.val.proj := rfl
  have hcoord (p : (core C).proj ⁻¹' U.U i) : (f p).2 = fiberCoord C i p.val := rfl
  have pick (p : (core C).proj ⁻¹' U.U i) :
      ∃ c ∈ S.smoothStructure.val, ∃ e ∈ L.smoothStructure.val,
        p.val.proj ∈ c.source ∧ fiberCoord C i p.val ∈ e.source := by
    obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p.val.proj
    obtain ⟨e, he, hq⟩ := L.smoothStructure.property.1.1 (fiberCoord C i p.val)
    exact ⟨c, hc, e, he, hp, hq⟩
  have chartPairs (p : (core C).proj ⁻¹' U.U i) :
      ∃ cp ∈ X.smoothStructure.val, ∃ cz ∈ Z.manifold.smoothStructure.val,
        p ∈ cp.source ∧ f p ∈ cz.source ∧
        ∀ q : (core C).proj ⁻¹' U.U i, (cp q).val = (cz (f q)).val := by
    obtain ⟨c, hc, e, he, hpc, hpe⟩ := pick p
    let cp := (totalChart C R i c e).subtypeRestr
      (s := ⟨(core C).proj ⁻¹' U.U i, hop⟩) ⟨p⟩
    let cb := c.subtypeRestr (s := ⟨U.U i, hol⟩) ⟨(f p).1⟩
    let cz := productChart R cb e
    have hcz : cz ∈ Z.manifold.smoothStructure.val := by
      rw [Z.atlas_eq]
      exact subset_maximalExtension (productAtlas_isContDiffAtlas _ _ _ _
        B.smoothStructure.property.1 L.smoothStructure.property.1)
        ⟨cb, openChart_mem hol (f p).1 c hc, e, he, rfl⟩
    refine ⟨cp, openChart_mem hop p _ (totalChart_mem C R H hC i c e hc he),
      cz, hcz, ?_, ?_, ?_⟩
    · simp only [cp, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage]
      exact (totalChart_source C R i c e p.val).mpr ⟨p.property, hpc, hpe⟩
    · simp only [cz, productChart_source, cb, OpenPartialHomeomorph.subtypeRestr_source]
      exact ⟨hpc, hpe⟩
    · intro q
      change (totalChart C R i c e q.val).val =
        R.linearEquiv ((c (f q).1.val).val, (e (f q).2).val)
      rw [totalChart_val, hproj, hcoord]
  constructor
  · intro p
    obtain ⟨cp, hcp, cz, hcz, hp, hz, hEq⟩ := chartPairs p
    exact (manifoldContDiffAt_iff_oneChart _ _ _ X.smoothStructure.property.1
      Z.manifold.smoothStructure.property.1 f p).mpr
      ⟨f.continuous.continuousAt, cp, hcp, cz, hcz, hp, hz,
        (LocalCoordinateExtension.self _ (fun q => (cp q).val) p).congr
          (Eventually.of_forall hEq)⟩
  · intro z
    obtain ⟨cp, hcp, cz, hcz, hp, hz, hEq⟩ := chartPairs (f.symm z)
    exact (manifoldContDiffAt_iff_oneChart _ _ _ Z.manifold.smoothStructure.property.1
      X.smoothStructure.property.1 f.symm z).mpr
      ⟨f.symm.continuous.continuousAt, cz, hcz, cp, hcp, by
          have eq : f (f.symm z) = z := f.apply_symm_apply z
          exact eq ▸ hz,
        hp, (LocalCoordinateExtension.self _ (fun q => (cz q).val) z).congr
          (Eventually.of_forall (fun q => by
            have eq : f (f.symm q) = q := f.apply_symm_apply q
            exact congrArg (fun r => (cz r).val) eq.symm |>.trans (hEq (f.symm q)).symm))⟩

private def smoothBundle (H : LieGroupStructure L) (hC : C.IsSmooth S L) :
    Specs.Geo0702.Core.Principal.SmoothPrincipalBundle S L H (core C).TotalSpace where
  toPrincipalBundle := bundle C
  totalManifold := totalManifold C R H hC
  smooth_proj := projection_smooth C R H hC
  actionProduct := principalProduct (totalManifold C R H hC) L
    (exists_productCoordinates (Or.inr (Or.inl rfl))).some
  smooth_action := action_smooth C R H hC _
  smooth_charts := by
    rintro c ⟨i, rfl⟩
    exact ⟨principalProduct (openManifold S (U.U i) (U.isOpen_U i)) L R,
      chart_smooth C R H hC i⟩

end Atlas

theorem smoothGluing : smoothGluingType := by
  intro I M G _ _ _ n d k S L H U C hC
  let := lieGroup_topological H
  let R : ProductCoordinates n k d .euclidean (productKind n k d .euclidean) :=
    (exists_productCoordinates (Or.inr (Or.inl rfl))).some
  exact ⟨_, (core C).toTopologicalSpace, smoothBundle C R H hC, charts C, realizes C⟩


private theorem smooth_comp {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {a b c : ModelKind} {r s t : ℕ}
    {SX : SmoothManifold r a X} {SY : SmoothManifold s b Y} {SZ : SmoothManifold t c Z}
    {f : X → Y} {g : Y → Z} (hf : IsSmoothMap SX SY f) (hg : IsSmoothMap SY SZ g) :
    IsSmoothMap SX SZ (fun x => g (f x)) :=
  manifoldContDiff_comp _ _ _ _ SY.smoothStructure.property.1.1 f g hf hg

private theorem smooth_to_open {W : Set M} (hW : IsOpen W) (f : N → M)
    (hf : IsSmoothMap T S f) (h : ∀ x, f x ∈ W) :
    IsSmoothMap T (openManifold S W hW) (fun x => (⟨f x, h x⟩ : W)) := by
  intro x
  let f' : N → W := fun y => ⟨f y, h y⟩
  obtain ⟨c, hc, hcx⟩ := T.smoothStructure.property.1.1 x
  obtain ⟨e, he, hex⟩ := S.smoothStructure.property.1.1 (f x)
  exact (manifoldContDiffAt_iff_oneChart _ _ _ T.smoothStructure.property.1
    (openManifold S W hW).smoothStructure.property.1 f' x).mpr
    ⟨IsInducing.subtypeVal.continuousAt_iff.mpr (hf x).1,
      c, hc, _, openChart_mem hW (f' x) e he, hcx,
      by simpa only [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hex,
      (hf x).2 c hc e he hcx hex⟩

private theorem smooth_of_restrictions {J : Type u} (V : J → Set M) (hV : ∀ j, IsOpen (V j))
    (covers : ∀ x, ∃ j, x ∈ V j) (f : M → N)
    (hf : ∀ j, IsSmoothMap (openManifold S (V j) (hV j)) T (fun x => f x.val)) :
    IsSmoothMap S T f := by
  intro p
  obtain ⟨j, hj⟩ := covers p
  let z : V j := ⟨p, hj⟩
  have hs := hf j z
  refine ⟨(hV j).isOpenEmbedding_subtypeVal.continuousAt_iff.mp hs.1, ?_⟩
  intro c hc e he hpc hpe
  have hex := hs.2 _ (openChart_mem (hV j) z c hc) e he
    (by simpa only [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hpc) hpe
  exact (localCoordinateExtension_open_subtype_iff (hV j)
    (fun y => (c y).val) (fun y => (e (f y)).val) z).mp hex

open Specs.Geo0702.Core.Principal (SmoothPrincipalBundle SmoothPrincipalIso)

private theorem smooth_coords_for_chart {H : LieGroupStructure L}
    (B : SmoothPrincipalBundle S L H P) (c : PrincipalChart B.proj B.action)
    (hc : c ∈ B.charts) (V : Set M) (hV : IsOpen V) (h : c.baseSet = V) :
    let X := openManifold B.totalManifold (B.proj ⁻¹' V) (hV.preimage B.continuous_proj)
    let Y := openManifold S V hV
    ∃ R : PrincipalProduct (c := productKind n k d .euclidean) Y L,
      IsSmoothMap X R.manifold
        (fun p : B.proj ⁻¹' V =>
          let z := c.trivialization ⟨p.val, (by rw [h]; exact p.property)⟩
          ((⟨z.1.val, h ▸ z.1.property⟩ : V), z.2)) ∧
      IsSmoothMap R.manifold X (fun z : V × G =>
        let p := c.trivialization.symm (⟨z.1.val, (by rw [h]; exact z.1.property)⟩, z.2)
        (⟨p.val, (by rw [← h]; exact p.property)⟩ : B.proj ⁻¹' V)) := by
  subst V
  exact B.smooth_charts c hc

private theorem smooth_coords {H : LieGroupStructure L}
    (B : SmoothPrincipalBundle S L H P) (A : Charts U B.toPrincipalBundle) (i : I) :
    let X := openManifold B.totalManifold (B.proj ⁻¹' U.U i)
      ((U.isOpen_U i).preimage B.continuous_proj)
    let Y := openManifold S (U.U i) (U.isOpen_U i)
    ∃ R : PrincipalProduct (c := productKind n k d .euclidean) Y L,
      IsSmoothMap X R.manifold (coords A i) ∧ IsSmoothMap R.manifold X (coords A i).symm :=
  smooth_coords_for_chart B (A.chart i) (A.mem_charts i) (U.U i) (U.isOpen_U i) (A.baseSet_eq i)

private theorem smooth_of_local_formula {H : LieGroupStructure L}
    {B : SmoothPrincipalBundle S L H P} {D : SmoothPrincipalBundle S L H Q}
    (A : Charts U B.toPrincipalBundle) (F : Charts U D.toPrincipalBundle)
    (f : P → Q) (a : (i : I) → U.U i → G)
    (ha : ∀ i, IsSmoothMap (openManifold S (U.U i) (U.isOpen_U i)) L (a i))
    (hf : ∀ i x v, f (A.point i x v) = F.point i x (a i x * v)) :
    IsSmoothMap B.totalManifold D.totalManifold f := by
  let V i := B.proj ⁻¹' U.U i
  let hV i : IsOpen (V i) := (U.isOpen_U i).preimage B.continuous_proj
  apply smooth_of_restrictions V hV (fun p => U.covers (B.proj p))
  intro i
  obtain ⟨Z, hZ, _⟩ := smooth_coords B A i
  obtain ⟨W, _, hW⟩ := smooth_coords D F i
  let Y := openManifold S (U.U i) (U.isOpen_U i)
  let XQ := openManifold D.totalManifold (D.proj ⁻¹' U.U i)
    ((U.isOpen_U i).preimage D.continuous_proj)
  let GG : PrincipalProduct (c := .euclidean) L L :=
    ⟨H.productCoordinates, H.productManifold, H.productAtlas⟩
  have hproj := differential_product Y L Z.coordinates Z.manifold Z.atlas_eq
  have hpair : IsSmoothMap Z.manifold GG.manifold (fun z => (a i z.1, z.2)) :=
    smooth_pair GG _ _ (smooth_comp hproj.1 (ha i)) hproj.2.1
  have hmul : IsSmoothMap Z.manifold L (fun z => a i z.1 * z.2) :=
    smooth_comp hpair H.multiplication_smooth
  have hprod : IsSmoothMap Z.manifold W.manifold (fun z => (z.1, a i z.1 * z.2)) :=
    smooth_pair W _ _ hproj.1 hmul
  have hincl : IsSmoothMap XQ D.totalManifold Subtype.val :=
    (exists_openSubset_smoothManifold _ _ _).choose_spec.2.2
  have hloc := smooth_comp hZ (smooth_comp hprod (smooth_comp hW hincl))
  convert hloc using 1
  funext p
  rw [coords_apply]
  change f p.val = F.point i ⟨B.proj p.val, p.property⟩ (a i ⟨B.proj p.val, p.property⟩ *
    A.coord i p.val p.property)
  exact (congrArg f (point_coord A i p.val p.property)).symm.trans
    (hf i _ _)

theorem smoothChangeOfSections : smoothChangeOfSectionsType := by
  intro I M G P Q _ _ _ _ _ U n d k S L H B D A F C E hA hF a
  constructor
  · rintro ⟨ha, hc⟩
    obtain ⟨φ, hφ⟩ := (changeOfSections A F C E hA hF a).mp
      ⟨fun i => continuous_iff_continuousAt.mpr (fun x => (ha i x).1), hc⟩
    have hinv (i : I) (x : U.U i) (v : G) :
        φ.toHomeomorph.symm (F.point i x v) = A.point i x ((a i x)⁻¹ * v) := by
      apply φ.toHomeomorph.injective
      rw [φ.toHomeomorph.apply_symm_apply, hφ, ← mul_assoc, mul_inv_cancel, one_mul]
    exact ⟨⟨φ, smooth_of_local_formula A F _ a ha hφ,
      smooth_of_local_formula F A _ _ (fun i => smooth_comp (ha i) H.inversion_smooth) hinv⟩, hφ⟩
  · rintro ⟨φ, hφ⟩
    refine ⟨?_, ((changeOfSections A F C E hA hF a).mpr ⟨φ.toPrincipalIso, hφ⟩).2⟩
    intro i
    let Y := openManifold S (U.U i) (U.isOpen_U i)
    obtain ⟨Z, _, hZ⟩ := smooth_coords B A i
    obtain ⟨W, hW, _⟩ := smooth_coords D F i
    let XP := openManifold B.totalManifold (B.proj ⁻¹' U.U i)
      ((U.isOpen_U i).preimage B.continuous_proj)
    have h₁ : IsSmoothMap Y Z.manifold (fun x => (x, 1)) :=
      smooth_pair Z id (fun _ => 1)
        (manifoldContDiff_id _ _ Y.smoothStructure.property.1)
        (LieBrackets.constant_smooth Y 1)
    have hincl : IsSmoothMap XP B.totalManifold Subtype.val :=
      (exists_openSubset_smoothManifold _ _ _).choose_spec.2.2
    have h₂ : IsSmoothMap Y D.totalManifold
        (fun x => φ.toHomeomorph (A.point i x 1)) :=
      smooth_comp (f := fun x : U.U i => (x, (1 : G))) (g := fun z : U.U i × G =>
        φ.toHomeomorph (((coords A i).symm z).val)) h₁
        (smooth_comp (f := (coords A i).symm) (g := fun p : B.proj ⁻¹' U.U i =>
          φ.toHomeomorph p.val) hZ (smooth_comp (f := Subtype.val) hincl φ.smooth_toFun))
    have hmem (x : U.U i) : D.proj (φ.toHomeomorph (A.point i x 1)) ∈ U.U i := by
      rw [φ.over_base, A.proj_point]
      exact x.property
    have h₃ := smooth_to_open ((U.isOpen_U i).preimage D.continuous_proj) _ h₂ hmem
    have hs := smooth_comp h₃ (smooth_comp hW
      (differential_product Y L W.coordinates W.manifold W.atlas_eq).2.1)
    convert hs using 1
    funext x
    rw [coords_apply]
    change a i x = F.coord i (φ.toHomeomorph (A.point i x 1)) (hmem x)
    have eq : φ.toHomeomorph (A.point i x 1) = F.point i x (a i x) := by
      simpa only [mul_one] using hφ i x 1
    exact ((coord_congr F i eq _ _).trans (coord_point F i x _)).symm


private theorem smooth_open_inclusion {X : Type u} [TopologicalSpace X]
    {r : ℕ} {a : ModelKind} {SX : SmoothManifold r a X} {V W : Set X}
    (hV : IsOpen V) (hW : IsOpen W) (h : V ⊆ W) :
    IsSmoothMap (openManifold SX V hV) (openManifold SX W hW) (Set.inclusion h) :=
  smooth_restrict hV hW id (manifoldContDiff_id _ _ SX.smoothStructure.property.1) h

private theorem inducedCocycle_smooth {H : LieGroupStructure L}
    (B : SmoothPrincipalBundle S L H P) (A : Charts U B.toPrincipalBundle) :
    (inducedCocycle A).IsSmooth S L := by
  intro i j
  let Wi := openManifold S (U.U i) (U.isOpen_U i)
  let Wj := openManifold S (U.U j) (U.isOpen_U j)
  let hW := (U.isOpen_U i).inter (U.isOpen_U j)
  let W := openManifold S (U.U i ∩ U.U j) hW
  obtain ⟨Z, hZ, _⟩ := smooth_coords B A i
  obtain ⟨Y, _, hY⟩ := smooth_coords B A j
  have hfst : IsSmoothMap W Wj (Set.inclusion inter_subset_right) :=
    smooth_open_inclusion hW (U.isOpen_U j) inter_subset_right
  have hs : IsSmoothMap W Y.manifold
      (fun x : ↥(U.U i ∩ U.U j) => ((⟨x.val, x.property.2⟩ : U.U j), 1)) :=
    smooth_pair Y _ _ hfst (LieBrackets.constant_smooth W 1)
  have hincl : IsSmoothMap (openManifold B.totalManifold (B.proj ⁻¹' U.U j)
      ((U.isOpen_U j).preimage B.continuous_proj)) B.totalManifold Subtype.val :=
    (exists_openSubset_smoothManifold _ _ _).choose_spec.2.2
  have hp : IsSmoothMap W B.totalManifold (fun x => A.point j ⟨x.val, x.property.2⟩ 1) :=
    smooth_comp (g := fun z : U.U j × G => ((coords A j).symm z).val) hs
      (smooth_comp (f := (coords A j).symm) (g := Subtype.val) hY hincl)
  have hmem (x : ↥(U.U i ∩ U.U j)) : A.point j ⟨x.val, x.property.2⟩ 1 ∈ B.proj ⁻¹' U.U i := by
    change B.proj (A.point j _ 1) ∈ U.U i
    rw [A.proj_point]
    exact x.property.1
  have hr := smooth_to_open ((U.isOpen_U i).preimage B.continuous_proj) _ hp hmem
  have hg := smooth_comp hr (smooth_comp hZ
    (differential_product Wi L Z.coordinates Z.manifold Z.atlas_eq).2.1)
  convert hg using 1
  funext x
  rw [coords_apply]
  rfl

theorem smoothPresentation : smoothPresentationType := by
  intro I M G P _ _ _ _ U n d k S L H B A
  exact ⟨inducedCocycle A, induced_transition A, inducedCocycle_smooth B A⟩

private def transportedManifold {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {r : ℕ} {a : ModelKind} (SX : SmoothManifold r a X) (h : X ≃ₜ Y) :
    SmoothManifold r a Y :=
  let _ : T2Space X := SX.topologicalManifold.hausdorff
  let _ : SecondCountableTopology X := SX.topologicalManifold.secondCountable
  let A := transportAtlas h SX.smoothStructure.val
  let hA := transportAtlas_isContDiffAtlas (⊤ : ℕ∞) _ h SX.smoothStructure.property.1
  ⟨⟨h.t2Space, h.symm.secondCountableTopology, A, hA.1⟩,
    ⟨_, maximalExtension_isMaximal hA⟩⟩

private theorem transported_smooth {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {r : ℕ} {a : ModelKind} (SX : SmoothManifold r a X) (h : X ≃ₜ Y) :
    IsSmoothMap SX (transportedManifold SX h) h ∧ IsSmoothMap (transportedManifold SX h) SX h.symm := by
  have hm := transportAtlas_maps (⊤ : ℕ∞) _ h SX.smoothStructure.property.1
  have hmax : maximalExtension (⊤ : ℕ∞) SX.smoothStructure.val = SX.smoothStructure.val :=
    SX.smoothStructure.property.2 _ (maximalExtension_isContDiffAtlas SX.smoothStructure.property.1)
      (subset_maximalExtension SX.smoothStructure.property.1)
  have hA := transportAtlas_isContDiffAtlas (⊤ : ℕ∞) _ h SX.smoothStructure.property.1
  constructor
  · have hh := (manifoldContDiff_maximalExtension_iff _ _ _
      SX.smoothStructure.property.1 hA h).mpr hm.1
    rwa [hmax] at hh
  · have hh := (manifoldContDiff_maximalExtension_iff _ _ _
      hA SX.smoothStructure.property.1 h.symm).mpr hm.2
    rwa [hmax] at hh

private theorem smooth_chart_of_rebased {D : PrincipalBundle G M Q}
    (X : SmoothManifold (n + d) (productKind n k d .euclidean) Q)
    (c : PrincipalChart D.proj D.action) (V : Set M) (hV : IsOpen V) (h : c.baseSet = V)
    (R : PrincipalProduct (c := productKind n k d .euclidean) (openManifold S V hV) L)
    (hfront : IsSmoothMap (openManifold X (D.proj ⁻¹' V) (hV.preimage D.continuous_proj))
      R.manifold ((Homeomorph.setCongr (congrArg (D.proj ⁻¹' ·) h.symm)).trans
        (c.trivialization.trans ((Homeomorph.setCongr h).prodCongr (Homeomorph.refl G)))))
    (hback : IsSmoothMap R.manifold
      (openManifold X (D.proj ⁻¹' V) (hV.preimage D.continuous_proj))
      (((Homeomorph.setCongr (congrArg (D.proj ⁻¹' ·) h.symm)).trans
        (c.trivialization.trans ((Homeomorph.setCongr h).prodCongr (Homeomorph.refl G)))).symm)) :
    let base := openManifold S c.baseSet c.isOpen_baseSet
    let total := openManifold X (D.proj ⁻¹' c.baseSet)
      (c.isOpen_baseSet.preimage D.continuous_proj)
    ∃ R : PrincipalProduct (c := productKind n k d .euclidean) base L,
      IsSmoothMap total R.manifold c.trivialization ∧
        IsSmoothMap R.manifold total c.trivialization.symm := by
  subst V
  exact ⟨R, hfront, hback⟩

/-- If a principal homeomorphism identifies prescribed charts, the transported
atlas makes those charts smooth on the destination bundle. -/
private def transportBundle {H : LieGroupStructure L} (B : SmoothPrincipalBundle S L H P)
    {D : PrincipalBundle G M Q} (A : Charts U B.toPrincipalBundle) (F : Charts U D)
    (hall : D.charts = range F.chart) (φ : PrincipalIso B.toPrincipalBundle D)
    (hφ : ∀ i x v, φ.toHomeomorph (A.point i x v) = F.point i x v) :
    SmoothPrincipalBundle S L H Q := by
  let X := transportedManifold B.totalManifold φ.toHomeomorph
  have hh := transported_smooth B.totalManifold φ.toHomeomorph
  have hbase (q : Q) : B.proj (φ.toHomeomorph.symm q) = D.proj q := by
    rw [← φ.over_base, φ.toHomeomorph.apply_symm_apply]
  let Z := principalProduct X L
    (c := productKind (n + d) (productKind n k d .euclidean) d .euclidean)
    (exists_productCoordinates (Or.inr (Or.inl rfl))).some
  refine ⟨D, X, ?_, Z, ?_, ?_⟩
  · convert smooth_comp hh.2 B.smooth_proj using 1
    exact funext (fun q => (hbase q).symm)
  · have hprod := differential_product X L Z.coordinates Z.manifold Z.atlas_eq
    have hf : IsSmoothMap Z.manifold B.actionProduct.manifold
        (fun z => (φ.toHomeomorph.symm z.1, z.2)) :=
      smooth_pair B.actionProduct _ _ (smooth_comp hprod.1 hh.2) hprod.2.1
    have hs := smooth_comp hf (smooth_comp B.smooth_action hh.1)
    convert hs using 1
    funext z
    change D.action.act z.1 z.2 = φ.toHomeomorph (B.action.act (φ.toHomeomorph.symm z.1) z.2)
    rw [φ.equivariant, φ.toHomeomorph.apply_symm_apply]
  · intro c hc
    rw [hall] at hc
    obtain ⟨i, rfl⟩ := hc
    obtain ⟨R, hR, hR'⟩ := smooth_coords B A i
    let V := U.U i
    let hV := U.isOpen_U i
    let XP := openManifold B.totalManifold (B.proj ⁻¹' V) (hV.preimage B.continuous_proj)
    let XQ := openManifold X (D.proj ⁻¹' V) (hV.preimage D.continuous_proj)
    have hf : MapsTo φ.toHomeomorph (B.proj ⁻¹' V) (D.proj ⁻¹' V) :=
      fun p hp => by change D.proj (φ.toHomeomorph p) ∈ V; rw [φ.over_base]; exact hp
    have hg : MapsTo φ.toHomeomorph.symm (D.proj ⁻¹' V) (B.proj ⁻¹' V) :=
      fun q hq => by change B.proj (φ.toHomeomorph.symm q) ∈ V; rw [hbase]; exact hq
    have hff := smooth_restrict (hV.preimage B.continuous_proj) (hV.preimage D.continuous_proj)
      φ.toHomeomorph hh.1 hf
    have hgg := smooth_restrict (hV.preimage D.continuous_proj) (hV.preimage B.continuous_proj)
      φ.toHomeomorph.symm hh.2 hg
    have hback : IsSmoothMap R.manifold XQ (coords F i).symm := by
      convert smooth_comp hR' hff using 1
      funext ⟨x, v⟩
      apply Subtype.ext
      exact (hφ i x v).symm
    have hfront : IsSmoothMap XQ R.manifold (coords F i) := by
      convert smooth_comp hgg hR using 1
      funext q
      apply (coords F i).symm.injective
      apply Subtype.ext
      rw [(coords F i).symm_apply_apply]
      let p : B.proj ⁻¹' V := ⟨φ.toHomeomorph.symm q.val, hg q.property⟩
      let z := coords A i p
      have hz : A.point i z.1 z.2 = p.val := by
        change (((coords A i).symm (z.1, z.2)).val) = p.val
        rw [Prod.eta, (coords A i).symm_apply_apply]
      change q.val = F.point i z.1 z.2
      rw [← hφ, hz]
      exact (φ.toHomeomorph.apply_symm_apply q.val).symm
    exact smooth_chart_of_rebased X (F.chart i) (U.U i) (U.isOpen_U i)
      (F.baseSet_eq i) R hfront hback


open Specs.Geo0702.Core.Principal (PullbackTotal pullback pullbackChart SmoothPrincipalPullback)

private def bundleCover (B : PrincipalBundle G M P) : Cover B.charts M where
  U i := i.val.baseSet
  isOpen_U i := i.val.isOpen_baseSet
  covers x := by
    obtain ⟨i, hi, hx⟩ := B.covers x
    exact ⟨⟨i, hi⟩, hx⟩

private def bundleCharts (B : PrincipalBundle G M P) : Charts (bundleCover B) B where
  chart := Subtype.val
  mem_charts i := i.property
  baseSet_eq _ := rfl

private theorem smooth_pullback_second {H : LieGroupStructure L}
    (B : SmoothPrincipalBundle S L H P) (A : Charts U B.toPrincipalBundle)
    (f : N → M) (hf : Continuous f) (hs : IsSmoothMap T S f)
    (D : SmoothPrincipalBundle T L H (PullbackTotal B.toPrincipalBundle f))
    (hD : D.toPrincipalBundle = pullback B.toPrincipalBundle f hf) :
    IsSmoothMap D.totalManifold B.totalManifold (fun z => z.val.2) := by
  let B₀ := B.toPrincipalBundle
  let Q := PullbackTotal B₀ f
  let F : Charts (U.pull f hf) D.toPrincipalBundle :=
    hD.symm ▸ A.pull f hf
  let V (i : I) := D.proj ⁻¹' (U.pull f hf).U i
  let hV (i : I) : IsOpen (V i) := ((U.pull f hf).isOpen_U i).preimage D.continuous_proj
  have hF (i : I) (x : (U.pull f hf).U i) (v : G) :
      (F.point i x v).val.2 = A.point i ⟨f x.val, x.property⟩ v := by
    have transport_point (E : PrincipalBundle G N Q) (h : E = pullback B₀ f hf) :
        let Y : Charts (U.pull f hf) E := h.symm ▸ A.pull f hf
        (Y.point i x v).val.2 = A.point i ⟨f x.val, x.property⟩ v := by
      subst E
      rfl
    exact transport_point D.toPrincipalBundle hD
  apply smooth_of_restrictions V hV (fun p => (U.pull f hf).covers (D.proj p))
  intro i
  obtain ⟨Z, hZ, _⟩ := smooth_coords D F i
  obtain ⟨W, _, hW⟩ := smooth_coords B A i
  let Ti := openManifold T ((U.pull f hf).U i) ((U.pull f hf).isOpen_U i)
  let Si := openManifold S (U.U i) (U.isOpen_U i)
  let Fi : (U.pull f hf).U i → U.U i := fun x => ⟨f x.val, x.property⟩
  have hFi : IsSmoothMap Ti Si Fi :=
    smooth_restrict ((U.pull f hf).isOpen_U i) (U.isOpen_U i) f hs (fun _ h => h)
  have hpZ := differential_product Ti L Z.coordinates Z.manifold Z.atlas_eq
  have hsPair : IsSmoothMap Z.manifold W.manifold
      (fun z => (Fi z.1, z.2)) :=
    smooth_pair W _ _ (smooth_comp hpZ.1 hFi) hpZ.2.1
  have hincl : IsSmoothMap (openManifold B.totalManifold (B.proj ⁻¹' U.U i)
      ((U.isOpen_U i).preimage B.continuous_proj)) B.totalManifold Subtype.val :=
    (exists_openSubset_smoothManifold _ _ _).choose_spec.2.2
  have hsLocal : IsSmoothMap Z.manifold B.totalManifold
      (fun z : (U.pull f hf).U i × G => A.point i (Fi z.1) z.2) :=
    smooth_comp (g := fun z : U.U i × G => ((coords A i).symm z).val) hsPair
      (smooth_comp (f := (coords A i).symm) (g := Subtype.val) hW hincl)
  convert smooth_comp (f := coords F i) hZ hsLocal using 1
  funext p
  rw [coords_apply]
  change p.val.val.2 = A.point i ⟨f (D.proj p.val), _⟩ (F.coord i p.val p.property)
  exact (congrArg (fun q : Q => q.val.2) (point_coord F i p.val p.property)).symm.trans
    (hF i _ _)

private def smooth_pullback_bundle {H : LieGroupStructure L}
    (B : SmoothPrincipalBundle S L H P) (f : N → M) (hf : Continuous f)
    (hs : IsSmoothMap T S f) : SmoothPrincipalPullback B T f hf := by
  let B₀ := B.toPrincipalBundle
  let A := bundleCharts B₀
  let C := inducedCocycle A
  let U' := (bundleCover B₀).pull f hf
  let E := C.pull f hf
  let F := A.pull f hf
  have hE : E.IsSmooth T L := smooth_pull_cocycle C (inducedCocycle_smooth B A) f hf hs
  have hF : F.Realizes E := pullbackPresentation A C (induced_transition A) f hf
  let D := pullback B₀ f hf
  have hall : D.charts = range F.chart := by
    ext c
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c, hc⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact F.mem_charts i
  let := D.group_topology
  let R : ProductCoordinates m l d .euclidean (productKind m l d .euclidean) :=
    (exists_productCoordinates (Or.inr (Or.inl rfl))).some
  let K := smoothBundle E R H hE
  let Z := charts E
  let a : (i : B₀.charts) → U'.U i → G := fun _ _ => 1
  have ha : Compatible E E a := by simp [Compatible, a]
  have hex := (changeOfSections Z F E E (realizes E) hF a).mp
    ⟨fun _ => continuous_const, ha⟩
  let ψ := hex.choose
  have hψ (i : B₀.charts) (x : U'.U i) (v : G) :
      ψ.toHomeomorph (Z.point i x v) = F.point i x v := by
    simpa only [ψ, a, one_mul] using hex.choose_spec i x v
  let D' := transportBundle K Z F hall ψ hψ
  exact ⟨hs, D', rfl, smooth_pullback_second B A f hf hs D' rfl⟩

theorem smoothPullbackPresentation : smoothPullbackPresentationType := by
  intro I M N G P _ _ _ _ _ U n d m k l S T L H B A C hC hA f hf hs
  exact ⟨smooth_pull_cocycle C hC f hf hs, ⟨smooth_pullback_bundle B f hf hs⟩⟩

end Smooth

theorem prescribedPresentation : prescribedPresentationType := by
  intro I M G P _ _ _ _ U B c h
  exact arbitraryPresentation (prescribedCharts B U c h)

private theorem iso_localFormula {B : PrincipalBundle G M P} {D : PrincipalBundle G M Q}
    (A : Charts U B) (F : Charts U D) (φ : PrincipalIso B D) :
    ∃ a : (i : I) → U.U i → G,
      ∀ i x v, φ.toHomeomorph (A.point i x v) = F.point i x (a i x * v) := by
  have hp (i : I) (x : U.U i) :
      D.proj (φ.toHomeomorph (A.point i x 1)) = x.val :=
    (φ.over_base _).trans (A.proj_point i x 1)
  let a (i : I) (x : U.U i) : G :=
    F.coord i (φ.toHomeomorph (A.point i x 1)) (by rw [hp]; exact x.property)
  refine ⟨a, ?_⟩
  intro i x v
  have h₁ : A.point i x v = B.action.act (A.point i x 1) v := by
    rw [point_act, one_mul]
  have h₂ : φ.toHomeomorph (A.point i x 1) = F.point i x (a i x) := by
    have hmem : D.proj (φ.toHomeomorph (A.point i x 1)) ∈ U.U i := by
      rw [hp]
      exact x.property
    have he : (⟨D.proj (φ.toHomeomorph (A.point i x 1)), hmem⟩ : U.U i) = x :=
      Subtype.ext (hp i x)
    simpa only [he] using (point_coord F i _ hmem).symm
  rw [h₁, φ.equivariant, h₂, point_act]

theorem isoLocalFunctions : isoLocalFunctionsType := by
  intro I M G P Q _ _ _ _ _ U B D A F C E hA hF φ
  obtain ⟨a, ha⟩ := iso_localFormula A F φ
  have h := (changeOfSections A F C E hA hF a).mpr ⟨φ, ha⟩
  exact ⟨a, h.1, h.2, ha⟩

theorem smoothIsoLocalFunctions : smoothIsoLocalFunctionsType := by
  intro I M G P Q _ _ _ _ _ U n d k S L H B D A F C E hA hF φ
  obtain ⟨a, ha⟩ := iso_localFormula A F φ.toPrincipalIso
  have h := (smoothChangeOfSections A F C E hA hF a).mpr ⟨φ, ha⟩
  exact ⟨a, h.1, h.2, ha⟩

end Geo0702.PrincipalGluing
