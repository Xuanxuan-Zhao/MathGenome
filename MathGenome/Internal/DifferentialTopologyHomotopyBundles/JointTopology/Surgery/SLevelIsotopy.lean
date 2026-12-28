import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SLevelIsotopy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Topology Set Filter
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}
def GermPlots {X : Type*} [TopologicalSpace X] (P : Plots X) : Prop :=
  ∀ {n} {s : Set (SmoothManifolds.ModelData.Euclidean n)} {f g : s → X} {z : s},
    P s f z → ContinuousAt f z ∧ (f =ᶠ[𝓝 z] g → P s g z)

theorem handleGerms : GermPlots (handlePlots k q) := by
  intro n s f g z h
  obtain ⟨U,op,hz,j,hj,e⟩ := h
  refine ⟨?_,fun eg => ⟨U,op,hz,j,hj,e.trans (eg.fun_comp _)⟩⟩
  have ct := ((hj.continuousOn.continuousAt (op.mem_nhds hz)).comp
    (continuousAt_subtype_val (x := z))).congr e
  exact (IsInducing.subtypeVal.continuousAt_iff.mpr ct.fst).prodMk_nhds
    (IsInducing.subtypeVal.continuousAt_iff.mpr ct.snd)

theorem chartGerms (W : Body.{u} (d+1)) : GermPlots (charts W.smooth) := by
  intro n s f g z h
  refine ⟨h.1,fun eg => ⟨h.1.congr eg,?_⟩⟩
  intro c hc hx
  obtain ⟨U,op,hz,j,hj,e⟩ := h.2 c hc (eg.eq_of_nhds.symm ▸ hx)
  exact ⟨U,op,hz,j,hj,e.trans (eg.fun_comp _)⟩

section ExtensionByIdentity
variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
  {P : Plots X} {Q : Plots B} {j : X → B}

open Classical in
def actIn (j : X → B) (h : X ≃ₜ X) (b : B) :=
  if p : b ∈ range j then j (h p.choose) else b

theorem actIn_apply (hj : IsOpenEmbedding j) (h : X ≃ₜ X) (x : X) :
    actIn j h (j x) = j (h x) := by
  unfold actIn
  rw [dite_eq_left (mem_range_self x),hj.injective (mem_range_self (f := j) x).choose_spec]

theorem actIn_out (h : X ≃ₜ X) (b : B) (hb : b ∉ range j) : actIn j h b = b := by
  unfold actIn
  rw [dite_eq_right hb]

theorem actInContinuous [T2Space B] (hj : IsOpenEmbedding j) (h : X ≃ₜ X)
    {K : Set X} (cp : IsCompact K) (fix : ∀ x, x ∉ K → h x = x) :
    Continuous (actIn j h) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  by_cases hb : b ∈ range j
  · obtain ⟨x,rfl⟩ := hb
    unfold ContinuousAt
    rw [← hj.map_nhds_eq,tendsto_map'_iff]
    rw [show actIn j h ∘ j = j ∘ h from funext (actIn_apply hj h)]
    rw [actIn_apply hj]
    exact (hj.continuous.comp h.continuous).continuousAt
  · apply continuousAt_id.congr
    have off : b ∉ j '' K := fun e => hb (image_subset_range _ _ e)
    filter_upwards [(cp.image hj.continuous).isClosed.isOpen_compl.mem_nhds off] with y hy
    by_cases hit : y ∈ range j
    · obtain ⟨x,rfl⟩ := hit
      rw [actIn_apply hj,fix x (fun hx => hy ⟨x,hx,rfl⟩)]
      rfl
    · exact (actIn_out h y hit).symm

theorem extendMotion [T2Space B] (germ : GermPlots Q) (hj : openProduct P Q j)
    (h : X ≃ₜ X) (hs : openProduct P P h)
    {K : Set X} (cp : IsCompact K) (fix : ∀ x, x ∉ K → h x = x) :
    ∃ e : B ≃ₜ B, openProduct Q Q e ∧ (∀ x, e (j x) = j (h x)) ∧
      ∀ y, y ∉ range j → e y = y := by
  have inv (h : X ≃ₜ X) : Function.LeftInverse (actIn j h.symm) (actIn j h) := by
    intro y
    by_cases hy : y ∈ range j
    · obtain ⟨x,rfl⟩ := hy
      rw [actIn_apply hj.1,actIn_apply hj.1,Homeomorph.symm_apply_apply]
    · rw [actIn_out _ _ hy,actIn_out _ _ hy]
  let e : B ≃ₜ B := {
    toFun := actIn j h
    invFun := actIn j h.symm
    left_inv := inv h
    right_inv := inv h.symm
    continuous_toFun := actInContinuous hj.1 h cp fix
    continuous_invFun := actInContinuous hj.1 h.symm cp
      (fun x hx => h.symm_apply_eq.mpr (fix x hx).symm) }
  have onJ : ∀ x, e (j x) = j (h x) := actIn_apply hj.1 h
  refine ⟨e,⟨e.isOpenEmbedding,?_⟩,onJ,actIn_out h⟩
  intro b n s f z hz
  by_cases hc : ContinuousAt f z
  · have eqv {f g : s → B} (eq : f =ᶠ[𝓝 z] g) : Q s f z ↔ Q s g z :=
      ⟨fun h => (germ h).2 eq,fun h => (germ h).2 eq.symm⟩
    by_cases hb : b ∈ range j
    · obtain ⟨x,rfl⟩ := hb
      letI : Nonempty X := ⟨x⟩
      let l := Function.invFun j ∘ f
      have eq : j ∘ l =ᶠ[𝓝 z] f := by
        have sub : range j ∈ 𝓝 (f z) := hz.symm ▸ hj.1.isOpen_range.mem_nhds (mem_range_self x)
        filter_upwards [hc.preimage_mem_nhds sub] with y hy
        exact Function.invFun_eq hy
      have em : j ∘ (h ∘ l) =ᶠ[𝓝 z] e ∘ f :=
        (eq.fun_comp e).mono fun t ht => (onJ (l t)).symm.trans ht
      exact (eqv eq).symm.trans ((hj.2 _ n s l z rfl).symm.trans
        ((hs.2 _ n s l z rfl).trans ((hj.2 _ n s (h ∘ l) z rfl).trans (eqv em))))
    · apply eqv
      have off : f z ∉ j '' K := fun ht => hb (hz ▸ image_subset_range _ _ ht)
      filter_upwards [hc.preimage_mem_nhds
        ((cp.image hj.1.continuous).isClosed.isOpen_compl.mem_nhds off)] with y hy
      change f y = e (f y)
      by_cases hit : f y ∈ range j
      · obtain ⟨x,hx⟩ := hit
        rw [← hx,onJ,fix x (fun h => hy ⟨x,h,hx⟩)]
      · exact (actIn_out h _ hit).symm
  · exact iff_of_false (fun h => hc (germ (g := f) h).1)
      (fun h => hc (e.isEmbedding.isInducing.continuousAt_iff.mpr (germ (g := f) h).1))

end ExtensionByIdentity

open private convertCollar from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
open DCollar

private def cut (r : ℝ) : ℝ := Real.smoothTransition (1 - 2*r)

private theorem cutSmooth : ContDiff ℝ (⊤ : ℕ∞) cut :=
  Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => 1 - 2*r) by fun_prop)

variable {w : ℝ}

private def slide (φ : LevelPath M) (w : ℝ) :
    (M.X × Ico (0 : ℝ) w) ≃ₜ (M.X × Ico (0 : ℝ) w) where
  toFun p := ((φ.track (cut p.2.val,p.1)).2,p.2)
  invFun p := ((φ.track.symm (cut p.2.val,p.1)).2,p.2)
  left_inv := by
    rintro ⟨x,t⟩
    have e := φ.track.symm_apply_apply (cut t.val,x)
    rw [φ.eval] at e
    simp only [φ.eval,e]
  right_inv := by
    rintro ⟨x,t⟩
    have e := φ.track.apply_symm_apply (cut t.val,x)
    have a := congrArg Prod.fst e
    rw [φ.eval] at a
    change (φ.track.symm (cut t.val,x)).1 = cut t.val at a
    rw [φ.eval,a] at e
    simp only [φ.eval]
    exact Prod.ext (congrArg Prod.snd e) rfl
  continuous_toFun := by
    have h := cutSmooth.continuous
    fun_prop
  continuous_invFun := by
    have h := cutSmooth.continuous
    fun_prop

private theorem slide_apply (φ : LevelPath M) (p : M.X × Ico (0 : ℝ) w) :
    slide φ w p = (φ.act (cut p.2.val) p.1,p.2) := by
  change ((φ.track _).2,_) = _
  rw [φ.eval]

private theorem slideProduct (φ : LevelPath M) (w : ℝ) :
    openProduct (pair (charts M.smooth) (ambient Subtype.val))
      (pair (charts M.smooth) (ambient Subtype.val)) (slide φ w) := by
  refine ⟨(slide φ w).isOpenEmbedding,?_⟩
  intro p n s f z _
  let g := fun y : s => (cut (f y).2.val,(f y).1)
  have equiv := φ.product.2 _ n s g z rfl
  have eq : φ.track ∘ g = fun y => (cut (f y).2.val, (slide φ w (f y)).1) := by
    funext y
    rw [Function.comp_apply,φ.eval,slide_apply]
  rw [eq] at equiv
  have time (h : ambient Subtype.val s (Prod.snd ∘ f) z) :
      ambient (id : ℝ → ℝ) s (Prod.fst ∘ g) z := by
    obtain ⟨U,op,hz,j,hj,e⟩ := h
    exact ⟨U,op,hz,cut ∘ j,cutSmooth.comp_contDiffOn hj,e.fun_comp cut⟩
  constructor
  · rintro ⟨a,b⟩
    exact ⟨(equiv.mp ⟨time b,a⟩).2,b⟩
  · rintro ⟨a,b⟩
    exact ⟨(equiv.mpr ⟨time b,a⟩).2,b⟩

theorem extendLevelPath : extendLevelPathType.{u} := by
  intro d M Y G φ
  let := M.closed.1
  let := Y.smooth.topologicalManifold.hausdorff
  obtain ⟨C⟩ := DCollar.allDimensions Y
  obtain ⟨J,hw,_⟩ := DCollar.restrict (convertCollar C G.induced) M.toBody
    G.incl G.embedding G.components.isOpen
  change J.width = 1 at hw
  let a : Ico (0 : ℝ) J.width := ⟨0,le_rfl,J.pos⟩
  let b : Ico (0 : ℝ) J.width := ⟨1/2,by norm_num,by rw [hw]; norm_num⟩
  have cp : IsCompact ((univ : Set M.X) ×ˢ Icc a b) := by
      apply isCompact_univ.prod
      rw [IsEmbedding.subtypeVal.isCompact_iff]
      have img : Subtype.val '' Icc a b = Icc a.val b.val := by
        ext t
        constructor
        · rintro ⟨x,hx,rfl⟩
          exact hx
        · intro ht
          exact ⟨⟨t,a.property.1.trans ht.1,ht.2.trans_lt b.property.2⟩,ht,rfl⟩
      rw [img]
      exact isCompact_Icc
  have fix : ∀ p, p ∉ (univ : Set M.X) ×ˢ Icc a b → slide φ J.width p = p := by
    rintro ⟨x,r⟩ h
    have lt : 1/2 < r.val := lt_of_not_ge fun le => h ⟨mem_univ _,r.property.1,le⟩
    have e : cut r.val = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [slide_apply]
    simp only [e,φ.zero,id_eq]
  obtain ⟨t,ht,onJ,off⟩ := extendMotion (chartGerms Y) J.product
    (slide φ J.width) (slideProduct φ J.width) cp fix
  have base (x : M.X) : J.j (x,a) = G.map x := J.base x
  refine ⟨t,ht,?_,?_⟩
  · intro x
    have e : cut a.val = 1 := by simp [cut,a,Real.smoothTransition.one]
    rw [← base,onJ,slide_apply]
    simp only [e,base]
  · intro x hx h
    apply off
    rintro ⟨⟨y,r⟩,rfl⟩
    have e : r = a := Subtype.ext ((J.inward _).mp hx)
    subst r
    exact h ⟨y,(base y).symm⟩

end JointTopology.ReorderData.Lower
