import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CoverLift
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.MarkedLift
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace Geo0702.Spin.CoverLift

open Set Function Filter Topology
open Specs.Geo0702.Core.Principal Specs.Geo0702.Spin.Lifts Specs.Geo0702.Spin.CoverLift
open _root_.SmoothManifolds (ModelKind differential_product manifoldContDiffAt_comp
  manifoldContDiffAt_congr)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ProductData _root_.SmoothManifolds.LieBracketData
open private smoothComp open_incl_smooth smooth_into_open smooth_on_open
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.MarkedLift
open private smooth_pair smooth_open_inclusion from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

universe u v

section Coordinates
variable {K E Y : Type u} [Group K] [TopologicalSpace K] [TopologicalSpace E] [TopologicalSpace Y]
  {B : PrincipalBundle K Y E} (c : PrincipalChart B.proj B.action)
  {U : Set Y} (h : U ⊆ c.baseSet)

private def restrictChart : (B.proj ⁻¹' U) ≃ₜ U × K := by
  let toF (p : B.proj ⁻¹' U) : U × K :=
    (⟨B.proj p.val, p.property⟩, (c.trivialization ⟨p.val, h p.property⟩).2)
  let invF (z : U × K) : B.proj ⁻¹' U :=
    ⟨(c.trivialization.symm (inclusion h z.1, z.2)).val, by
      have hz := c.over_base (c.trivialization.symm (inclusion h z.1, z.2))
      rw [c.trivialization.apply_symm_apply] at hz
      change B.proj (c.trivialization.symm (inclusion h z.1, z.2)).val ∈ U
      rw [← hz]
      exact z.1.property⟩
  refine ⟨⟨toF, invF, ?_, ?_⟩, ?_, ?_⟩
  · intro p
    apply Subtype.ext
    have he : (inclusion h (toF p).1, (toF p).2) =
        c.trivialization ⟨p.val, h p.property⟩ :=
      Prod.ext (Subtype.ext (c.over_base ⟨p.val, h p.property⟩).symm) rfl
    change (c.trivialization.symm (inclusion h (toF p).1, (toF p).2)).val = p.val
    rw [he, c.trivialization.symm_apply_apply]
  · intro z
    have he : c.trivialization ⟨(invF z).val, h (invF z).property⟩ = (inclusion h z.1, z.2) :=
      c.trivialization.apply_symm_apply _
    apply Prod.ext
    · apply Subtype.ext
      exact (c.over_base ⟨(invF z).val, h (invF z).property⟩).symm.trans
        (congrArg (fun p : c.baseSet × K => p.1.val) he)
    · exact congrArg (fun p : c.baseSet × K => p.2) he
  · exact ((B.continuous_proj.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp (c.trivialization.continuous.comp (continuous_subtype_val.subtype_mk _)))
  · exact (continuous_subtype_val.comp (c.trivialization.symm.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd))).subtype_mk _

private theorem restrictChart_laws : CoordinateLaws B U (restrictChart c h) :=
  ⟨fun _ => rfl, fun p g => c.equivariant ⟨p.val, h p.property⟩ g _⟩

private theorem coordinate_action (e : (B.proj ⁻¹' U) ≃ₜ U × K)
    (he : CoordinateLaws B U e) (p : B.proj ⁻¹' U) (g : K) :
    B.action.act p.val g = (e.symm ((e p).1, (e p).2 * g)).val := by
  let p' : B.proj ⁻¹' U := ⟨B.action.act p.val g, by
    change B.proj (B.action.act p.val g) ∈ U
    rw [B.proj_act]
    exact p.property⟩
  have hp' : e p' = ((e p).1, (e p).2 * g) :=
    Prod.ext (Subtype.ext ((he.1 p').trans ((B.proj_act _ _).trans (he.1 p).symm))) (he.2 p g)
  exact congrArg Subtype.val (e.symm_apply_eq.mpr hp'.symm).symm

variable [IsTopologicalGroup K]

private def multiplyCoordinates (k : U → K) (hk : Continuous k) : U × K ≃ₜ U × K where
  toFun z := (z.1, k z.1 * z.2)
  invFun z := (z.1, (k z.1)⁻¹ * z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_fst.prodMk ((hk.comp continuous_fst).mul continuous_snd)
  continuous_invFun := continuous_fst.prodMk ((hk.comp continuous_fst).inv.mul continuous_snd)

private theorem multiplyCoordinates_laws (e : (B.proj ⁻¹' U) ≃ₜ U × K)
    (he : CoordinateLaws B U e) (k : U → K) (hk : Continuous k) :
    CoordinateLaws B U (e.trans (multiplyCoordinates k hk)) := by
  refine ⟨he.1, fun p g => ?_⟩
  let p' : B.proj ⁻¹' U := ⟨B.action.act p.val g, by
    change B.proj (B.action.act p.val g) ∈ U
    rw [B.proj_act]
    exact p.property⟩
  have hf : (e p').1 = (e p).1 :=
    Subtype.ext ((he.1 p').trans ((B.proj_act _ _).trans (he.1 p).symm))
  change k (e p').1 * (e p').2 = (k (e p).1 * (e p).2) * g
  rw [hf, he.2 p g, mul_assoc]
end Coordinates

section Marking
variable {G H Y P Q : Type u} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y] [TopologicalSpace P]
  [TopologicalSpace Q] {κ : G →* H} {P₀ : PrincipalBundle H Y P}
  (L : MarkedLift κ P₀ Q) {U : Set Y}

private def markOffset (e : (L.bundle.proj ⁻¹' U) ≃ₜ U × G)
    (f : (P₀.proj ⁻¹' U) ≃ₜ U × H) (x : U) : H :=
  (f (markInCoordinates L U (e.symm (x, 1)))).2

private theorem continuous_offset (e : (L.bundle.proj ⁻¹' U) ≃ₜ U × G)
    (f : (P₀.proj ⁻¹' U) ≃ₜ U × H) : Continuous (markOffset L e f) :=
  continuous_snd.comp (f.continuous.comp
    ((L.continuous_mark.comp
      (continuous_subtype_val.comp (e.symm.continuous.comp (continuous_id.prodMk continuous_const)))).subtype_mk _))

private theorem mark_formula (e : (L.bundle.proj ⁻¹' U) ≃ₜ U × G)
    (f : (P₀.proj ⁻¹' U) ≃ₜ U × H) (he : CoordinateLaws L.bundle U e)
    (hf : CoordinateLaws P₀ U f) (q : L.bundle.proj ⁻¹' U) :
    f (markInCoordinates L U q) = ((e q).1, markOffset L e f (e q).1 * κ (e q).2) := by
  apply Prod.ext
  · exact Subtype.ext ((hf.1 _).trans ((L.over_base _).trans (he.1 q).symm))
  · let w := e.symm ((e q).1, 1)
    have hw : L.bundle.action.act w.val (e q).2 = q.val := by
      rw [coordinate_action e he]
      simp [w]
    let p := markInCoordinates L U w
    have hp : P₀.action.act p.val (κ (e q).2) = L.mark q.val := by
      change P₀.action.act (L.mark w.val) _ = _
      rw [← L.equivariant, hw]
    have hsub : (⟨P₀.action.act p.val (κ (e q).2), by
        change P₀.proj (P₀.action.act p.val _) ∈ U
        rw [P₀.proj_act]
        exact p.property⟩ : P₀.proj ⁻¹' U) = markInCoordinates L U q := Subtype.ext hp
    exact (congrArg (fun z => (f z).2) hsub).symm.trans (hf.2 p _)

private def alignedCoordinates [IsTopologicalGroup H]
    (e : (L.bundle.proj ⁻¹' U) ≃ₜ U × G)
    (f : (P₀.proj ⁻¹' U) ≃ₜ U × H) : (P₀.proj ⁻¹' U) ≃ₜ U × H :=
  f.trans (multiplyCoordinates (fun x => (markOffset L e f x)⁻¹) (continuous_offset L e f).inv)

private theorem aligned_formula [IsTopologicalGroup H]
    (e : (L.bundle.proj ⁻¹' U) ≃ₜ U × G) (f : (P₀.proj ⁻¹' U) ≃ₜ U × H)
    (he : CoordinateLaws L.bundle U e) (hf : CoordinateLaws P₀ U f)
    (q : L.bundle.proj ⁻¹' U) :
    alignedCoordinates L e f (markInCoordinates L U q) = ((e q).1, κ (e q).2) := by
  unfold alignedCoordinates
  rw [Homeomorph.trans_apply]
  rw [mark_formula L e f he hf]
  simp [multiplyCoordinates]

theorem localProduct : localProductType.{u} := by
  intro G H Y P Q _ _ _ _ _ _ _ κ P₀ L y
  let := P₀.group_topology
  obtain ⟨c, _, hc⟩ := L.bundle.covers y
  obtain ⟨b, _, hb⟩ := P₀.covers y
  let e := restrictChart c (U := c.baseSet ∩ b.baseSet) inter_subset_left
  let f := restrictChart b (U := c.baseSet ∩ b.baseSet) inter_subset_right
  have he := restrictChart_laws c (U := c.baseSet ∩ b.baseSet) inter_subset_left
  have hf := restrictChart_laws b (U := c.baseSet ∩ b.baseSet) inter_subset_right
  exact ⟨_, c.isOpen_baseSet.inter b.isOpen_baseSet, ⟨hc, hb⟩, e, alignedCoordinates L e f,
    he, multiplyCoordinates_laws f hf _ _, aligned_formula L e f he hf⟩

private theorem product_evenlyCovered {X : Type u} {I : Type v} [TopologicalSpace X] [TopologicalSpace I]
    (x : X) {h : H} (hh : IsEvenlyCovered κ h I) :
    IsEvenlyCovered (Prod.map (id : X → X) κ) (x, h) I := by
  obtain ⟨hd, V, hV, hVo, hpV, e, he⟩ := hh
  let f := Prod.map (id : X → X) κ
  have hpre : f ⁻¹' ((univ : Set X) ×ˢ V) = (univ : Set X) ×ˢ (κ ⁻¹' V) := rfl
  let A := (Homeomorph.setCongr hpre).trans (Homeomorph.Set.prod _ _)
  let B := (Homeomorph.Set.prod (univ : Set X) V).symm
  let E := A.trans (((Homeomorph.refl (univ : Set X)).prodCongr e).trans
    ((Homeomorph.prodAssoc (univ : Set X) V I).symm.trans
      (B.prodCongr (Homeomorph.refl I))))
  refine ⟨hd, univ ×ˢ V, ⟨mem_univ x, hV⟩, isOpen_univ.prod hVo,
    hpre ▸ isOpen_univ.prod hpV, E, ?_⟩
  intro z
  exact Prod.ext rfl (he ⟨z.val.2, z.property.2⟩)

private theorem mark_surjective (hk : Surjective κ) : Surjective L.mark := by
  intro p
  obtain ⟨V, _, hy, e, f, _, hf, h⟩ := localProduct (κ := κ) L (P₀.proj p)
  let p' : P₀.proj ⁻¹' V := ⟨p, hy⟩
  obtain ⟨g, hg⟩ := hk (f p').2
  let q := e.symm ((f p').1, g)
  refine ⟨q.val, ?_⟩
  change (markInCoordinates L V q).val = p
  apply congrArg Subtype.val (f.injective (a₂ := p') ?_)
  rw [h, show e q = ((f p').1, g) from e.apply_symm_apply _]
  simp [hg]

theorem doubleCover : doubleCoverType.{u} := by
  intro G H Y P Q _ _ _ _ _ _ _ κ P₀ L hk
  have hs : Surjective κ := by
    intro h
    let : Nonempty (Fin 2) := ⟨0⟩
    let g := (hk h).fiberHomeomorph 0
    exact ⟨g.val, g.property⟩
  refine ⟨mark_surjective L hs, ?_⟩
  intro p
  obtain ⟨V, hV, hp, e, f, _, _, h⟩ := localProduct (κ := κ) L (P₀.proj p)
  let p' : P₀.proj ⁻¹' V := ⟨p, hp⟩
  have hprod := product_evenlyCovered (f p').1 (hk (f p').2)
  have hr : IsEvenlyCovered (markInCoordinates L V) p' (Fin 2) := by
    have hcomp : (markInCoordinates L V) = f.symm ∘ Prod.map id κ ∘ e := by
      funext q
      apply f.injective
      rw [comp_apply, f.apply_symm_apply]
      exact h q
    rw [hcomp]
    simpa only [f.symm_apply_apply] using (hprod.comp_homeomorph e).homeomorph_comp f.symm
  have hr' := hr.subtypeVal_comp _ (hV.preimage P₀.continuous_proj)
  have hsets : L.mark ⁻¹' (P₀.proj ⁻¹' V) = L.bundle.proj ⁻¹' V := by
    ext q
    simp [L.over_base]
  apply IsEvenlyCovered.comp_subtypeVal _ (hV.preimage P₀.continuous_proj)
    ((hV.preimage P₀.continuous_proj).preimage L.continuous_mark) hp
  have heq : (fun z : L.mark ⁻¹' (P₀.proj ⁻¹' V) => L.mark z.val) =
      (Subtype.val ∘ markInCoordinates L V) ∘ Homeomorph.setCongr hsets := rfl
  rw [heq]
  exact hr'.comp_homeomorph _

private theorem covering (hk : ∀ h : H, IsEvenlyCovered κ h (Fin 2)) :
    IsCoveringMap L.mark :=
  fun p => ((doubleCover (κ := κ) L hk).2 p).to_isEvenlyCovered_preimage

theorem localSectionLift : localSectionLiftType.{u} := by
  intro G H Y P Q _ _ _ _ _ _ _ κ P₀ L hk U hU s hs x q hq
  obtain ⟨e, hqe, he⟩ := (covering L hk).isLocalHomeomorph q
  let W : Set U := s ⁻¹' e.target
  have hW : IsOpen W := e.open_target.preimage s.continuous
  let V : Set Y := Subtype.val '' W
  have hV : IsOpen V := hU.isOpenMap_subtype_val W hW
  have hsub : V ⊆ U := fun _ ⟨w, _, hw⟩ => hw ▸ w.property
  have hx : x.val ∈ V := ⟨x, by change s x ∈ e.target; rw [← hq, he]; exact e.map_source hqe, rfl⟩
  have htarget (v : V) : s (inclusion hsub v) ∈ e.target := by
    obtain ⟨w, hw, hwv⟩ := v.property
    have h : w = inclusion hsub v := Subtype.ext hwv
    exact h ▸ hw
  have hc : Continuous (fun v : V => s (inclusion hsub v)) :=
    s.continuous.comp (continuous_subtype_val.subtype_mk _)
  let t : C(V, Q) := ⟨fun v => e.symm (s (inclusion hsub v)),
    e.continuousOn_symm.comp_continuous hc htarget⟩
  refine ⟨V, hV, hx, hsub, t, ?_, fun v => ?_⟩
  · change e.symm (s x) = q
    rw [← hq, he, e.left_inv hqe]
  · have hm : L.mark (t v) = s (inclusion hsub v) := by
      change L.mark (e.symm (s (inclusion hsub v))) = _
      rw [he, e.right_inv (htarget v)]
    exact ⟨hm, by rw [← L.over_base, hm]; exact hs _⟩

theorem contractibleSectionLift : contractibleSectionLiftType.{u} := by
  intro G H Y P Q _ _ _ _ _ _ _ κ P₀ L hk U _ _ _ s hs x q hq
  obtain ⟨t, ⟨ht, he⟩, hu⟩ := (covering L hk).existsUnique_continuousMap_lifts s x q hq
  refine ⟨t, ⟨ht, fun v => ?_⟩, fun z hz => hu z ⟨hz.1, funext fun v => (hz.2 v).1⟩⟩
  have hm := congrFun he v
  exact ⟨hm, (L.over_base _).symm.trans ((congrArg P₀.proj hm).trans (hs v))⟩

end Marking

section SmoothCoordinates
variable {K E Y : Type u} [Group K] [TopologicalSpace K] [TopologicalSpace E] [TopologicalSpace Y]
  {n d : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LK : SmoothManifold d .euclidean K} {KK : LieGroupStructure LK}

private theorem smooth_restrictedChart (B : SmoothPrincipalBundle S LK KK E)
    (c : PrincipalChart B.proj B.action) (hc : c ∈ B.charts)
    (U : Set Y) (hU : IsOpen U) (h : U ⊆ c.baseSet) :
    ∃ A : PrincipalProduct (c := productKind n a d .euclidean) (openManifold S U hU) LK,
      let E' := openManifold B.totalManifold _ (hU.preimage B.continuous_proj)
      IsSmoothMap E' A.manifold (restrictChart c h) ∧
      IsSmoothMap A.manifold E' (restrictChart c h).symm := by
  let SU := openManifold S U hU
  let SC := openManifold S c.baseSet c.isOpen_baseSet
  let hE := hU.preimage B.continuous_proj
  let hC := c.isOpen_baseSet.preimage B.continuous_proj
  let E' := openManifold B.totalManifold _ hE
  let EC := openManifold B.totalManifold _ hC
  obtain ⟨R, hR, hR'⟩ := B.smooth_charts c hc
  let A := principalProduct SU LK (c := productKind n a d .euclidean)
    (_root_.SmoothManifolds.exists_productCoordinates (Or.inr (Or.inl rfl))).some
  have hp := differential_product SC LK R.coordinates R.manifold R.atlas_eq
  have hA := differential_product SU LK A.coordinates A.manifold A.atlas_eq
  have hincl : IsSmoothMap E' EC
      (inclusion (fun (_ : E) hz => h hz)) := by
    apply smooth_open_inclusion (SX := B.totalManifold) hE hC
  have hbase : IsSmoothMap E' SU (fun p : B.proj ⁻¹' U => ⟨B.proj p.val, p.property⟩) :=
    smooth_into_open hU _ (smoothComp (g := B.proj) (open_incl_smooth B.totalManifold _ hE) B.smooth_proj)
  have hfirst : IsSmoothMap A.manifold SC (fun z : U × K => inclusion h z.1) :=
    smoothComp hA.1 (smooth_open_inclusion (SX := S) hU c.isOpen_baseSet h)
  have hpair := smooth_pair R _ _ hfirst hA.2.1
  have hfiber := smoothComp (f := ⇑c.trivialization) (g := Prod.snd) hR hp.2.1
  have hrestrict := smoothComp hincl hfiber
  refine ⟨A, smooth_pair A _ _ hbase hrestrict, ?_⟩
  apply smooth_into_open hE
  have hback := smoothComp hpair hR'
  have htotal := smoothComp hback (open_incl_smooth B.totalManifold _ hC)
  exact htotal

private theorem smooth_multiplyCoordinates (KK : LieGroupStructure LK) {U : Set Y} {hU : IsOpen U}
    (A : PrincipalProduct (c := productKind n a d .euclidean) (openManifold S U hU) LK)
    {k : U → K} (hk : IsSmoothMap (openManifold S U hU) LK k) :
    IsSmoothMap A.manifold A.manifold (fun z : U × K => (z.1, k z.1 * z.2)) := by
  obtain ⟨hfst, hsnd, _⟩ := differential_product _ _ A.coordinates A.manifold A.atlas_eq
  let B : PrincipalProduct (c := .euclidean) LK LK :=
    ⟨KK.productCoordinates, KK.productManifold, KK.productAtlas⟩
  exact smooth_pair A _ _ hfst
    (smoothComp (smooth_pair B _ _ (smoothComp hfst hk) hsnd) KK.multiplication_smooth)

end SmoothCoordinates

section SmoothMarking
variable {G H Y P Q : Type u} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y] [TopologicalSpace P]
  [TopologicalSpace Q] {κ : G →* H} {n d r : ℕ} {a : ModelKind}
  {S : SmoothManifold n a Y} {LG : SmoothManifold d .euclidean G}
  {LH : SmoothManifold r .euclidean H} {GG : LieGroupStructure LG}
  {HH : LieGroupStructure LH} {Pₛ : SmoothPrincipalBundle S LH HH P}

theorem smoothLocalProduct : smoothLocalProductType.{u} := by
  intro G H Y P Q _ _ _ _ _ _ _ κ n d r a S LG LH GG HH Pₛ L y
  let := Pₛ.group_topology
  let Lt := Specs.Geo0702.Spin.Lifts.SmoothMarkedLift.toMarkedLift L
  obtain ⟨c, hc, hyc⟩ := L.bundle.covers y
  obtain ⟨b, hb, hyb⟩ := Pₛ.covers y
  let U := c.baseSet ∩ b.baseSet
  let hU := c.isOpen_baseSet.inter b.isOpen_baseSet
  let SU := openManifold S U hU
  let e := restrictChart c (U := U) inter_subset_left
  let f := restrictChart b (U := U) inter_subset_right
  have he := restrictChart_laws c (U := U) inter_subset_left
  have hf := restrictChart_laws b (U := U) inter_subset_right
  obtain ⟨A, hAe, hAe'⟩ := smooth_restrictedChart L.bundle c hc U hU inter_subset_left
  obtain ⟨B, hBf, hBf'⟩ := smooth_restrictedChart Pₛ b hb U hU inter_subset_right
  let hQ := hU.preimage L.bundle.continuous_proj
  let hP := hU.preimage Pₛ.continuous_proj
  let Q' := openManifold L.bundle.totalManifold _ hQ
  let P' := openManifold Pₛ.totalManifold _ hP
  have hmark : IsSmoothMap Q' P' (markInCoordinates Lt U) :=
    smooth_into_open hP _ (smoothComp (g := L.mark) (open_incl_smooth L.bundle.totalManifold _ hQ) L.smooth_mark)
  have hone : IsSmoothMap SU LG (fun _ : U => (1 : G)) :=
    _root_.SmoothManifolds.LieBrackets.constant_smooth SU 1
  have hid : IsSmoothMap SU SU (id : U → U) :=
    _root_.SmoothManifolds.manifoldContDiff_id _ _ SU.smoothStructure.property.1
  have hsnd := (differential_product SU LH B.coordinates B.manifold B.atlas_eq).2.1
  have hfiber := smoothComp (f := ⇑f) (g := Prod.snd) hBf hsnd
  have hmarkedFiber := smoothComp hmark hfiber
  have hmarkedProd := smoothComp hAe' hmarkedFiber
  have hsection := smooth_pair A _ _ hid hone
  have hoffset := smoothComp hsection hmarkedProd
  have hk : IsSmoothMap SU LH (markOffset Lt e f) :=
    hoffset
  have hmul := smooth_multiplyCoordinates (KK := HH) B hk
  have hmul' := smooth_multiplyCoordinates (KK := HH) B (smoothComp hk HH.inversion_smooth)
  have halign := smoothComp hBf hmul'
  refine ⟨U, hU, ⟨hyc, hyb⟩, e, alignedCoordinates Lt e f, A, B,
    he, multiplyCoordinates_laws f hf _ _, hAe, hAe', halign,
    ?_, aligned_formula Lt e f he hf⟩
  change IsSmoothMap B.manifold P' (f.symm ∘
    (fun z : U × H => (z.1, ((markOffset Lt e f z.1)⁻¹)⁻¹ * z.2)))
  simpa only [inv_inv] using (smoothComp hmul hBf' :
    IsSmoothMap B.manifold P' (f.symm ∘ fun z : U × H => (z.1, markOffset Lt e f z.1 * z.2)))


/-- A continuous lift of a smooth map through a map with smooth inverse branches is smooth. -/
private theorem smooth_of_local_inverse
    {X E Z : Type u} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Z]
    {i j k : ℕ} {a b c : ModelKind} {A : SmoothManifold i a X}
    {B : SmoothManifold j b E} {D : SmoothManifold k c Z}
    {p : E → Z} (hp : SmoothLocalInverse B D p) {g : X → E} {f : X → Z}
    (hg : Continuous g) (hf : IsSmoothMap A D f) (h : ∀ x, p (g x) = f x) :
    IsSmoothMap A B g := by
  intro x
  obtain ⟨e, he, heq, hs⟩ := hp (g x)
  have hfx : f x ∈ e.target := by rw [← h x, ← heq he]; exact e.map_source he
  apply manifoldContDiffAt_congr
    (manifoldContDiffAt_comp D.smoothStructure.property.1.1 (hf x) (hs _ hfx))
  filter_upwards [hg.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he)] with y hy
  change e.symm (f y) = g y
  rw [← h y, ← heq hy, e.left_inv hy]

private theorem smooth_marked_lift
    (L : SmoothMarkedLift κ Pₛ LG GG Q) (hk : SmoothLocalInverse LG LH κ)
    {X : Type u} [TopologicalSpace X] {m : ℕ} {b : ModelKind} {T : SmoothManifold m b X}
    {g : X → Q} {f : X → P} (hg : Continuous g) (hf : IsSmoothMap T Pₛ.totalManifold f)
    (h : ∀ x, L.mark (g x) = f x) :
    IsSmoothMap T L.bundle.totalManifold g := by
  intro x
  obtain ⟨U, hU, hx, e, e', A, B, _, _, _, he', hf', _, hm⟩ :=
    smoothLocalProduct (κ := κ) L (L.bundle.proj (g x))
  let V := (L.bundle.proj ∘ g) ⁻¹' U
  let hV := hU.preimage (L.bundle.continuous_proj.comp hg)
  let TV := openManifold T V hV
  let hP := hU.preimage Pₛ.continuous_proj
  let hQ := hU.preimage L.bundle.continuous_proj
  let P' := openManifold Pₛ.totalManifold _ hP
  let Q' := openManifold L.bundle.totalManifold _ hQ
  let gu (z : V) : L.bundle.proj ⁻¹' U := ⟨g z.val, z.property⟩
  let fu (z : V) : Pₛ.proj ⁻¹' U := ⟨f z.val, by
    change Pₛ.proj (f z.val) ∈ U
    rw [← h z.val, L.over_base]
    exact z.property⟩
  have hfu : IsSmoothMap TV P' fu :=
    smooth_into_open hP _ (smoothComp (g := f) (open_incl_smooth T V hV) hf)
  have hcoord : IsSmoothMap TV B.manifold (e' ∘ fu) := smoothComp hfu hf'
  have hproj := differential_product _ _ B.coordinates B.manifold B.atlas_eq
  have hu : Continuous (fun z => (e (gu z)).2) :=
    continuous_snd.comp (e.continuous.comp ((hg.comp continuous_subtype_val).subtype_mk _))
  have hcoords (z : V) : e' (fu z) = ((e (gu z)).1, κ (e (gu z)).2) := by
    have hh : fu z = markInCoordinates (Specs.Geo0702.Spin.Lifts.SmoothMarkedLift.toMarkedLift L) U (gu z) := Subtype.ext (h z.val).symm
    exact (congrArg e' hh).trans (hm _)
  have hg₂ : IsSmoothMap TV LG (fun z => (e (gu z)).2) :=
    smooth_of_local_inverse hk hu (smoothComp hcoord hproj.2.1)
      (fun z => (congrArg Prod.snd (hcoords z)).symm)
  have hg₁ : IsSmoothMap TV (openManifold S U hU) (fun z => (e (gu z)).1) := by
    convert smoothComp hcoord hproj.1 using 1
    exact funext fun z => (congrArg Prod.fst (hcoords z)).symm
  have hback := smoothComp (smooth_pair A _ _ hg₁ hg₂)
    (smoothComp he' (open_incl_smooth L.bundle.totalManifold _ hQ))
  have hback' : IsSmoothMap TV L.bundle.totalManifold (fun z : V => g z.val) := by
    convert hback using 1
    exact funext fun z => (congrArg Subtype.val (e.symm_apply_apply (gu z))).symm
  exact smooth_on_open hV g hback' x hx

private theorem local_mark_branches
    (L : SmoothMarkedLift κ Pₛ LG GG Q) (hk : SmoothLocalInverse LG LH κ) (q : Q) :
    ∃ Z : OpenPartialHomeomorph Q P, q ∈ Z.source ∧ EqOn Z L.mark Z.source := by
  obtain ⟨U, hU, hq, e, f, _, _, _, _, _, _, _, _, hm⟩ :=
    smoothLocalProduct (κ := κ) L (L.bundle.proj q)
  let qu : L.bundle.proj ⁻¹' U := ⟨q, hq⟩
  have hp : Pₛ.proj (L.mark q) ∈ U := by rw [L.over_base]; exact hq
  let pu : Pₛ.proj ⁻¹' U := ⟨L.mark q, hp⟩
  let hQ := (hU.preimage L.bundle.continuous_proj).isOpenEmbedding_subtypeVal
  let hP := (hU.preimage Pₛ.continuous_proj).isOpenEmbedding_subtypeVal
  let : Nonempty (L.bundle.proj ⁻¹' U) := ⟨qu⟩
  let : Nonempty (Pₛ.proj ⁻¹' U) := ⟨pu⟩
  let iQ := hQ.toOpenPartialHomeomorph Subtype.val
  let iP := hP.toOpenPartialHomeomorph Subtype.val
  obtain ⟨k, hkq, hkκ, _⟩ := hk (e qu).2
  let K := (OpenPartialHomeomorph.refl U).prod k
  let F := iQ.symm.transHomeomorph e
  let D := f.symm.toOpenPartialHomeomorph.trans iP
  let Z := (F.trans K).trans D
  have hiQ : iQ.symm.source = L.bundle.proj ⁻¹' U := by
    change iQ.target = _
    simp [iQ, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    rfl
  have hiP : iP.source = univ := rfl
  have hD : D.source = univ := by
    simp [D, hiP]
  have hF : F.source = L.bundle.proj ⁻¹' U := hiQ
  have hfapply (q' : L.bundle.proj ⁻¹' U) : F q'.val = e q' := by
    change e (iQ.symm q'.val) = e q'
    rw [show iQ.symm q'.val = q' from hQ.toOpenPartialHomeomorph_left_inv _]
  have hZ : Z.source = F.source ∩ F ⁻¹' K.source := by
    simp [Z, hD]
  refine ⟨Z, ?_, ?_⟩
  · rw [hZ]
    refine ⟨hF.symm ▸ hq, ?_⟩
    change F q ∈ K.source
    rw [hfapply qu, OpenPartialHomeomorph.prod_source]
    exact ⟨mem_univ _, hkq⟩
  · intro q' hq'
    rw [hZ] at hq'
    let q₁ : L.bundle.proj ⁻¹' U := ⟨q', hF ▸ hq'.1⟩
    have hmem : (e q₁).2 ∈ k.source := by
      have ht : F q' ∈ K.source := hq'.2
      rw [hfapply q₁, OpenPartialHomeomorph.prod_source] at ht
      exact ht.2
    change (f.symm (K (F q'))).val = L.mark q'
    rw [hfapply q₁]
    change (f.symm ((e q₁).1, k (e q₁).2)).val = L.mark q'
    rw [hkκ hmem, ← hm q₁, f.symm_apply_apply]
    rfl

theorem smoothLocalInverse : smoothLocalInverseType.{u} := by
  intro G H Y P Q _ _ _ _ _ _ _ κ n d r a S LG LH GG HH Pₛ L hk q
  obtain ⟨e, he, heq⟩ := local_mark_branches L hk q
  refine ⟨e, he, heq, ?_⟩
  let V := e.target
  let hV := e.open_target
  have hg : Continuous (fun z : V => e.symm z.val) := e.continuousOn_symm.domRestrict
  have hf := open_incl_smooth Pₛ.totalManifold V hV
  have h (z : V) : L.mark (e.symm z.val) = z.val := by
    rw [← heq (e.map_target z.property), e.right_inv z.property]
  exact smooth_on_open hV e.symm (smooth_marked_lift L hk hg hf h)

theorem smoothLocalSectionLift :
    smoothLocalSectionLiftType.{u} := by
  intro G H Y P Q _ _ _ _ _ _ _ κ n d r a S LG LH GG HH Pₛ L hk hc U hU s hs hs' x q hq
  obtain ⟨V, hV, hx, h, t, ht, ht'⟩ :=
    localSectionLift (κ := κ) (Specs.Geo0702.Spin.Lifts.SmoothMarkedLift.toMarkedLift L) hc U hU s hs' x q hq
  have hsm := smoothComp (smooth_open_inclusion (SX := S) hV hU h) hs
  exact ⟨V, hV, hx, h, t, ht,
    smooth_marked_lift L hk t.continuous hsm (fun v => (ht' v).1), ht'⟩

theorem smoothContractibleSectionLift :
    smoothContractibleSectionLiftType.{u} := by
  intro G H Y P Q _ _ _ _ _ _ _ κ n d r a S LG LH GG HH Pₛ L hk hc U hU _ _ s hs hs' x q hq
  obtain ⟨t, ⟨ht, ht'⟩, hu⟩ :=
    contractibleSectionLift (κ := κ) (Specs.Geo0702.Spin.Lifts.SmoothMarkedLift.toMarkedLift L) hc U hU s hs' x q hq
  exact ⟨t, ⟨ht, smooth_marked_lift L hk t.continuous hs (fun v => (ht' v).1), ht'⟩,
    fun z hz => hu z ⟨hz.1, hz.2.2⟩⟩

end SmoothMarking
end Geo0702.Spin.CoverLift
