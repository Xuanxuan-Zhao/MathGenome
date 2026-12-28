import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DTimeFlow
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarCompare
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SAttachTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace JointTopology.Surgery
open AttachTransport HandleData SurgeryData Set Filter Topology
open scoped ContDiff
universe u
set_option maxHeartbeats 600000
namespace Scaling
variable {k q : ℕ} {f : ℝ → ℝ}
abbrev Valid := AttachTransport.Radial
def mix (f : ℝ → ℝ) (t : unitInterval) (s : ℝ) := 1-t.val+t.val*f s
def squareMap (f : ℝ → ℝ) (s : ℝ) := s * f s ^ 2

theorem mix_valid (h : Valid f) (t : unitInterval) : Valid (mix f t) := by
  obtain ⟨⟨U,ho,hu,hf⟩,he,hp⟩ := h
  refine ⟨⟨U,ho,hu,contDiffOn_const.add (contDiffOn_const.mul hf)⟩,?_,?_⟩
  · unfold mix
    nlinarith [t.property.1]
  intro s hs
  have hd := ((hf.contDiffAt (ho.mem_nhds (hu hs))).differentiableAt
    (by simp)).hasDerivAt
  have e : deriv (mix f t) s = t.val * deriv f s :=
    ((hd.const_mul t.val).const_add (1-t.val)).deriv
  rw [e]
  unfold mix
  have pos (x : ℝ) (hx : 0 < x) : 0 < 1-t.val+t.val*x := by
    rcases t.property.1.eq_or_lt with ht|ht
    · rw [← ht]; norm_num
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos ht hx)
  exact ⟨pos _ (hp s hs).1,by linarith [pos _ (hp s hs).2]⟩

theorem positive (h : Valid f) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    0 < deriv (squareMap f) s := by
  obtain ⟨⟨U,ho,hu,hf⟩,_,hp⟩ := h
  have hd := ((hf.contDiffAt (ho.mem_nhds (hu hs))).differentiableAt
    (by simp)).hasDerivAt
  rw [show deriv (squareMap f) s = _ from ((hasDerivAt_id' s).mul (hd.pow 2)).deriv]
  norm_num
  nlinarith only [mul_pos (hp s hs).1 (hp s hs).2]

theorem increasing (h : Valid f) : StrictMonoOn (squareMap f) (Icc 0 1) := by
  obtain ⟨U,ho,hu,hf⟩ := h.1
  exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuousOn_id.mul ((hf.continuousOn.mono hu).pow 2))
    fun _ hs => positive h (interior_subset hs)

def rad (p : Wall k q) := ‖p.2.val‖^2
lemma mem (p : Wall k q) : rad p ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) p.2.property⟩

def move (h : Valid f) (p : Wall k q) : Wall k q :=
  (p.1,⟨f (rad p) • p.2.val,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (h.2.2 _ (mem p)).1]
    have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
    have e := (increasing h).monotoneOn (mem p) h1 (mem p).2
    unfold squareMap at e
    have b : f 1 ^ 2 ≤ 1 := pow_le_one₀ (h.2.2 _ h1).1.le h.2.1
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, mul_comm]
    exact e.trans (by simpa using b)⟩)

lemma radius (h : Valid f) (p : Wall k q) :
    rad (move h p) = squareMap f (rad p) := by
  change ‖f (rad p) • p.2.val‖ ^ 2 = _
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]
  rfl

theorem embedding (h : Valid f) : IsEmbedding (move (k := k) (q := q) h) := by
  obtain ⟨U,ho,hu,hf⟩ := h.1
  have hc : Continuous (fun p : Wall k q => f (rad p)) :=
    hf.continuousOn.comp_continuous (by unfold rad; fun_prop) (fun p => hu (mem p))
  have hm : Continuous (move (k := k) (q := q) h) :=
    continuous_fst.prodMk ((hc.smul (by fun_prop : Continuous
      (fun p : Wall k q => p.2.val))).subtype_mk _)
  let : CompactSpace (HandleData.Sphere k) := Radial.sphereCompact
  let : CompactSpace (Disk q) := Radial.ballCompact
  apply (hm.isClosedEmbedding _).isEmbedding
  intro p z e
  have er := congrArg rad e
  rw [radius,radius] at er
  have eq := (increasing h).injOn (mem p) (mem z) er
  refine Prod.ext (by simpa only [move] using congrArg Prod.fst e) (Subtype.ext ?_)
  have ev : f (rad p) • p.2.val = f (rad z) • z.2.val :=
    congrArg (fun y : Wall k q => y.2.val) e
  rw [eq] at ev
  exact smul_right_injective _ (h.2.2 _ (mem z)).1.ne' ev

theorem recover (h : Valid f) {n} {s : Set (SmoothManifolds.ModelData.Euclidean n)}
    (p : s → Wall k q) (x : s) (hc : ContinuousAt p x)
    (hp : wallPlots k q s (move h ∘ p) x) : wallPlots k q s p x := by
  obtain ⟨U,ho,hu,hf⟩ := h.1
  have hd : ContDiffOn ℝ ∞ (squareMap f) U := contDiffOn_id.mul (hf.pow 2)
  have hi : Function.Injective (fderiv ℝ (squareMap f) (rad (p x))) := by
    intro a b e
    rw [fderiv_eq_smul_deriv,fderiv_eq_smul_deriv,smul_eq_mul,smul_eq_mul] at e
    exact mul_right_cancel₀ (positive h (mem (p x))).ne' e
  obtain ⟨j,hx,hj,hs⟩ := Radial.smoothInverse ho hd (hu (mem (p x))) hi
  obtain ⟨B,hB,hxb,G,hG,eg⟩ := hp
  let l (y : SmoothManifolds.ModelData.Euclidean n) := ‖(G y).2‖^2
  have hl : ContDiffOn ℝ ∞ l B := hG.snd.norm_sq ℝ
  have el : ∀ᶠ y in 𝓝 x, l y.val = j (rad (p y)) := by
    filter_upwards [eg] with y hy
    unfold l
    rw [hy,hj]
    exact radius h (p y)
  have hm : l x.val ∈ j.target := by rw [el.self_of_nhds]; exact j.map_source hx
  let B' := B ∩ l ⁻¹' j.target
  have ho' : IsOpen B' := hl.continuousOn.isOpen_inter_preimage hB j.open_target
  have hg : ContDiffOn ℝ ∞ (j.symm ∘ l) B' :=
    hs.comp (hl.mono inter_subset_left) (fun _ hy => hy.2)
  have hr : ContinuousAt (rad ∘ p) x :=
    (by unfold rad; fun_prop : Continuous (@rad k q)).continuousAt.comp hc
  have er : ∀ᶠ y in 𝓝 x, (j.symm ∘ l) y.val = rad (p y) := by
    filter_upwards [el,hr.preimage_mem_nhds (j.open_source.mem_nhds hx)] with y ey hy
    rw [Function.comp_apply,ey]; exact j.left_inv hy
  let B'' := B' ∩ (j.symm ∘ l) ⁻¹' U
  have hB'' : IsOpen B'' := hg.continuousOn.isOpen_inter_preimage ho' ho
  have hx'' : x.val ∈ B'' := ⟨⟨hxb,hm⟩,show (j.symm ∘ l) x.val ∈ U by
    rw [show (j.symm ∘ l) x.val = rad (p x) from er.self_of_nhds]; exact hu (mem _)⟩
  let w := f ∘ (j.symm ∘ l)
  have hw : ContDiffOn ℝ ∞ w B'' := hf.comp (hg.mono inter_subset_left) (fun _ hy => hy.2)
  let D := B'' ∩ w ⁻¹' ({0}ᶜ : Set ℝ)
  have hop : IsOpen D := hw.continuousOn.isOpen_inter_preimage hB'' isClosed_singleton.isOpen_compl
  have hxd : x.val ∈ D := ⟨hx'',show w x.val ≠ 0 by
    unfold w; rw [Function.comp_apply,show (j.symm ∘ l) x.val = rad (p x) from er.self_of_nhds]; exact (h.2.2 _ (mem _)).1.ne'⟩
  have hGD : ContDiffOn ℝ ∞ G D := hG.mono fun _ hy => hy.1.1.1
  refine ⟨D,hop,hxd,fun y => ((G y).1,(w y)⁻¹ • (G y).2),
    hGD.fst.prodMk (((hw.mono inter_subset_left).inv (fun _ hy => hy.2)).smul hGD.snd),?_⟩
  filter_upwards [eg,er] with y ey ry
  unfold w
  rw [show (f ∘ j.symm ∘ l) y.val = f (rad (p y)) from congrArg f ry,ey]
  exact Prod.ext rfl (inv_smul_smul₀ (h.2.2 _ (mem (p y))).1.ne' _)

theorem familyPlots (h : Valid f) {n} {s : Set (SmoothManifolds.ModelData.Euclidean n)}
    (p : s → unitInterval × Wall k q) (x : s)
    (hp : ambient (fun z => (z.1.val,z.2.1.val,z.2.2.val)) s p x) :
    wallPlots k q s (fun y => move (mix_valid h (p y).1) (p y).2) x := by
  obtain ⟨U,ho,hu,hf⟩ := h.1
  obtain ⟨B,hB,hxb,G,hG,eg⟩ := hp
  let l (y : SmoothManifolds.ModelData.Euclidean n) := ‖(G y).2.2‖^2
  have hl : ContDiffOn ℝ ∞ l B := hG.snd.snd.norm_sq ℝ
  let D := B ∩ l ⁻¹' U
  have hd : ContDiffOn ℝ ∞ G D := hG.mono inter_subset_left
  have hm : l x.val ∈ U := by unfold l; rw [eg.eq_of_nhds]; exact hu (mem (p x).2)
  have hw : ContDiffOn ℝ ∞ (f ∘ l) D := hf.comp (hl.mono inter_subset_left) (fun _ hy => hy.2)
  refine ⟨D,hl.continuousOn.isOpen_inter_preimage hB ho,⟨hxb,hm⟩,
    fun y => ((G y).2.1,(1-(G y).1+(G y).1*f (l y)) • (G y).2.2),
    hd.snd.fst.prodMk (((contDiffOn_const.sub hd.fst).add (hd.fst.mul hw)).smul hd.snd.snd),?_⟩
  filter_upwards [eg] with y hy
  unfold l
  rw [hy]
  rfl

end Scaling
open Scaling

theorem radialAttachment_conditional : radialType.{u} := by
  intro d k q L a f h
  let b : unitInterval → Framing L k q := fun t =>
    { dim := a.dim
      a := a.a ∘ move (mix_valid h t)
      emb := a.emb.comp (embedding _)
      smooth := by
        intro z n s p x _
        let m := move (k := k) (q := q) (mix_valid h t)
        refine Iff.trans ?_ (a.smooth _ n s (m ∘ p) x rfl)
        constructor
        · intro hp
          apply familyPlots h (fun y => (t,p y)) x
          obtain ⟨U,ho,hx,g,hg,eg⟩ := hp
          refine ⟨U,ho,hx,fun y => (t.val,g y),contDiffOn_const.prodMk hg,?_⟩
          exact eg.mono fun y hy => congrArg (Prod.mk t.val) hy
        · intro hp
          have hh := (a.smooth _ n s (m ∘ p) x rfl).mp hp
          exact recover _ p x ((a.emb.comp (embedding (mix_valid h t))).continuousAt_iff.mpr
            (show ContinuousAt ((a.a ∘ m) ∘ p) x from hh.1)) hp }
  refine ⟨b,?_,?_,fun t p => ⟨(move (mix_valid h t) p).2,rfl,rfl⟩⟩
  · intro n s p x hp
    exact (a.smooth _ n s (fun y => move (mix_valid h (p y).1) (p y).2) x rfl).mp
      (familyPlots h p x hp)
  · have e : move (k := k) (q := q) (mix_valid h 0) = id := by
      funext p
      exact Prod.ext rfl (Subtype.ext (by simp [move,mix]))
    have ea : (b 0).a = a.a := by change a.a ∘ move _ = _; rw [e]; rfl
    exact (show ∀ c : Framing L k q, c.a = a.a → c = a by
      cases a; rintro ⟨_,_,_,_⟩ h'; cases h'; rfl) _ ea

theorem shrinkAttachment_conditional : shrinkType.{u} := by
  intro d k q L a c hc h1
  apply radialAttachment_conditional a
  exact ⟨⟨univ,isOpen_univ,subset_univ _,contDiffOn_const⟩,h1,
    fun s _ => ⟨hc,by simpa using hc⟩⟩

namespace Track
open Radial
attribute [local instance] Radial.sphereCompact Radial.ballCompact
variable {d k q m : ℕ} {L : Closed.{u} d}

def graph (P : Presentation L m) (a : unitInterval → Framing L k q)
    (x : Block k q 1) := (x.1.val,P.j ((a x.1).a x.2))

/-- A smooth Euclidean left inverse of the entire parametrized track.
A spatial inverse at one time suffices locally by the parameter inverse theorem. -/
theorem inverse (P : Presentation L m) (a : unitInterval → Framing L k q)
    (ha : Isotopy a) :
    ∃ B : ℝ × Euc m → Space k q, ContDiff ℝ ∞ B ∧
      ∀ x, B (graph P a x) = coord x := by
  obtain ⟨H,hH,he,_⟩ := extension P a ha
  have hc : Continuous (graph P a) := by
    have e : graph P a = fun x => (x.1.val,H (coord x)) := by
      funext x; rw [he]; rfl
    rw [e]
    exact (continuous_subtype_val.comp continuous_fst).prodMk (hH.continuous.comp coord_cont)
  have hi : Function.Injective (graph P a) := by
    rintro ⟨t,p⟩ ⟨s,z⟩ e
    have et : t = s := Subtype.ext (congrArg Prod.fst e)
    subst s
    exact Prod.ext rfl ((a t).emb.injective (P.emb.injective (congrArg Prod.snd e)))
  have emb := (hc.isClosedEmbedding hi).isEmbedding
  apply extendPlot (graph P a) hc hi
  intro n s p x hp
  obtain ⟨G,hG,eg⟩ := inverseOnWall P (a (p x).1)
  obtain ⟨j,hx,hj,hs⟩ := adjust_inverse H hH G hG (p x) (fun y => by rw [he]; exact eg y)
  let A := fun z : ℝ × Euc m => (z.1,G z.2)
  have hA : ContDiff ℝ ∞ A := contDiff_fst.prodMk (hG.comp contDiff_snd)
  have ej (y : Block k q 1) : j (coord y) = A (graph P a y) := by
    rw [adjust_eq hj (show ‖(coord y).2.1‖ = 1 from y.2.1.property),he]
    rfl
  have ht : A (graph P a (p x)) ∈ j.target := (ej (p x)) ▸ j.map_source hx
  obtain ⟨V,ho,hv,l,hl,el⟩ :=
    ambient_comp (ambient_comp hp isOpen_univ (mem_univ _) hA.contDiffOn) j.open_target ht hs
  obtain ⟨U,hu,hy,g,hg,eq⟩ := hp
  have cp : ContinuousAt p x := emb.continuousAt_iff.mpr
    (((hg.continuousOn.continuousAt (hu.mem_nhds hy)).comp
      continuous_subtype_val.continuousAt).congr eq)
  have cm := coord_cont.continuousAt.comp cp
  refine ⟨V,ho,hv,l,hl,?_⟩
  filter_upwards [el,cm.preimage_mem_nhds (j.open_source.mem_nhds hx)] with y ey hm
  change l y.val = j.symm (A (graph P a (p y))) at ey
  rw [← ej,j.left_inv (show coord (p y) ∈ j.source from hm)] at ey
  exact ey


/-- The velocity in Whitney coordinates, with a uniform spatial cutoff.
Its values along the track are tangent since they are derivatives of the
displayed curves. Off the track a tangent projection is still needed. -/
theorem velocity (P : Presentation L m) (a : unitInterval → Framing L k q)
    (ha : Isotopy a) (U : Set L.X) (hu : IsOpen U) (haU : ∀ t p, (a t).a p ∈ U) :
    ∃ (X : ℝ × Euc m → Euc m) (K : Set L.X), ContDiff ℝ ∞ X ∧
      IsCompact K ∧ K ⊆ U ∧ (∀ t y, y ∉ K → X (t,P.j y) = 0) ∧
      ∀ p : Wall k q, ∃ γ : ℝ → Euc m, ContDiff ℝ ∞ γ ∧
        ∀ t : unitInterval, γ t.val = P.j ((a t).a p) ∧
          HasDerivAt γ (X (t.val,γ t.val)) t.val := by
  let : CompactSpace L.X := L.closed.1
  obtain ⟨H,hH,he,_⟩ := extension P a ha
  obtain ⟨B,hB,hb⟩ := inverse P a ha
  let A := range (H ∘ (@coord k q 1))
  have hA : IsCompact A := isCompact_range (hH.continuous.comp coord_cont)
  have hdis : A ⊆ (P.j '' Uᶜ)ᶜ := by
    rintro _ ⟨x,rfl⟩ ⟨y,hy,ey⟩
    rw [Function.comp_apply,he] at ey
    exact hy ((P.emb.injective ey).symm ▸ haU _ _)
  obtain ⟨C,hC,hi,hsub⟩ := exists_compact_between hA
    ((hu.isClosed_compl.isCompact.image P.emb.continuous).isClosed.isOpen_compl) hdis
  obtain ⟨χ,hχ,_,hs,hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hA.isClosed hi
  let v : Space k q := (1,0)
  let X := fun z : ℝ × Euc m => χ z.2 • fderiv ℝ H (B z) v
  have hd : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (by simp)
  refine ⟨X,P.j ⁻¹' C,(hχ.comp contDiff_snd).smul
    ((hd.comp hB).clm_apply contDiff_const),
    (hC.isClosed.preimage P.emb.continuous).isCompact,?_,?_,?_⟩
  · intro y hy
    by_contra hn
    exact hsub hy ⟨y,hn,rfl⟩
  · intro t y hy
    have ez : χ (P.j y) = 0 := by
      by_contra hn
      have hmem : P.j y ∈ Function.support χ := hn
      rw [hs] at hmem
      exact hy (show P.j y ∈ C from interior_subset hmem)
    simp [X,ez]
  intro p
  let c := fun s : ℝ => (s,p.1.val,p.2.val)
  refine ⟨H ∘ c,hH.comp (contDiff_id.prodMk contDiff_const),fun t => ⟨he (t,p),?_⟩⟩
  have e : X (t.val,(H ∘ c) t.val) = fderiv ℝ H (c t.val) v := by
    have eq : (t.val,(H ∘ c) t.val) = graph P a (t,p) := Prod.ext rfl (he (t,p))
    have hχ' : χ ((H ∘ c) t.val) = 1 := (hone _).mp ⟨(t,p),rfl⟩
    change χ ((H ∘ c) t.val) • fderiv ℝ H (B (t.val,(H ∘ c) t.val)) v = _
    rw [hχ',one_smul,eq,hb]
    rfl
  rw [e]
  have hc : HasDerivAt c v t.val :=
    (hasDerivAt_id' t.val).prodMk (hasDerivAt_const _ _)
  exact (hH.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hc

end Track

namespace CollarLift
variable {d : ℕ} {A L : Closed.{u} d} {C : Cobordism A L}

theorem cutoff {b : ℝ} (hb : 0 < b) :
    ∃ (χ : ℝ → unitInterval) (r δ : ℝ), ContDiff ℝ ∞ (fun s => (χ s).val) ∧
      0 < δ ∧ δ < r ∧ r < b ∧ (∀ s ≤ δ, χ s = 1) ∧ (∀ s ≥ r, χ s = 0) := by
  let χ := fun s : ℝ => Real.smoothTransition (2 - 4*s/b)
  refine ⟨fun s => ⟨χ s,Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,
    b/2,b/4,Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const _)),
    by linarith,by linarith,by linarith,?_,?_⟩
  · intro s hs
    apply Subtype.ext
    apply Real.smoothTransition.one_of_one_le
    rw [le_sub_comm,div_le_iff₀ hb]
    linarith
  · intro s hs
    apply Subtype.ext
    apply Real.smoothTransition.zero_of_nonpos
    rw [sub_nonpos,le_div_iff₀ hb]
    linarith

theorem strips (c : Collared C) :
    ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧
      ∀ x y s t, s.val < ε → t.val < r → c.left.j (x,s) ≠ c.right.j (y,t) := by
  let : CompactSpace A.X := A.closed.1
  let : CompactSpace L.X := L.closed.1
  let : T2Space C.W.X := C.W.smooth.topologicalManifold.hausdorff
  let l : Ico (0:ℝ) c.left.width := ⟨0,le_rfl,c.left.pos⟩
  let r : Ico (0:ℝ) c.right.width := ⟨0,le_rfl,c.right.pos⟩
  let D := (A.X × L.X) × Ico (0:ℝ) c.left.width × Ico (0:ℝ) c.right.width
  let f := fun p : D => c.left.j (p.1.1,p.2.1)
  let g := fun p : D => c.right.j (p.1.2,p.2.2)
  have hf : Continuous f := c.left.product.1.continuous.comp (by fun_prop)
  have hg : Continuous g := c.right.product.1.continuous.comp (by fun_prop)
  have hs : (univ : Set (A.X × L.X)) ×ˢ {(l,r)} ⊆ {p : D | f p ≠ g p} := by
    rintro ⟨⟨x,y⟩,z⟩ ⟨_,hz⟩
    change z = (l,r) at hz
    subst z
    change c.left.j (x,l) ≠ c.right.j (y,r)
    rw [show c.left.j (x,l) = _ from c.left.base x,show c.right.j (y,r) = _ from c.right.base y]
    intro e
    exact disjoint_left.mp C.separate (mem_range_self x) ⟨y,Subtype.ext e.symm⟩
  obtain ⟨U,V,_,hv,hu,hz,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (isOpen_ne_fun hf hg) hs
  obtain ⟨S,hS,T,hT,hh⟩ := mem_nhds_prod_iff.mp (hv.mem_nhds (hz (mem_singleton (l,r))))
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp hT
  refine ⟨ε,b,he,hb,fun x y s t hs ht => h (a := ((x,y),(s,t))) ⟨hu (mem_univ _),
    hh ⟨hε ?_,hb' ?_⟩⟩⟩
  · change dist s.val (0:ℝ) < ε
    simpa [Real.dist_eq,abs_of_nonneg s.property.1] using hs
  · change dist t.val (0:ℝ) < b
    simpa [Real.dist_eq,abs_of_nonneg t.property.1] using ht

theorem lift (c : Collared C) {H : unitInterval × L.X → L.X}
    (hH : IsAmbientIsotopy L.smooth H) :
    ∃ (F : Equiv.Perm C.W.X) (χ : ℝ → unitInterval) (r δ : ℝ),
      ContDiff ℝ ∞ (fun s => (χ s).val) ∧ 0 < δ ∧ δ < r ∧ r < c.right.width ∧
      (∀ s ≤ δ, χ s = 1) ∧ (∀ s ≥ r, χ s = 0) ∧
      (∀ x s, F (c.right.j (x,s)) = c.right.j (H (χ s.val,x),s)) ∧
      (∀ x, x ∉ range c.right.j → F x = x) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ x s, s.val < ε → F (c.left.j (x,s)) = c.left.j (x,s)) := by
  classical
  obtain ⟨ε,b,he,hb,hd⟩ := strips c
  obtain ⟨χ,r,δ,hχ,hδ,hdr,hr,h1,h0⟩ := cutoff (lt_min hb c.right.pos)
  choose G hG using fun t => (hH.2.1 t).2
  let e : Equiv.Perm (L.X × Ico (0:ℝ) c.right.width) :=
    { toFun := fun p => (H (χ p.2.val,p.1),p.2)
      invFun := fun p => (G (χ p.2.val) p.1,p.2)
      left_inv := fun p => Prod.ext ((hG _).2.1 p.1) rfl
      right_inv := fun p => Prod.ext ((hG _).2.2 p.1) rfl }
  let j := Equiv.ofInjective c.right.j c.right.product.1.injective
  let F := e.extendDomain j
  have hj (x s) : F (c.right.j (x,s)) = c.right.j (H (χ s.val,x),s) :=
    e.extendDomain_apply_image j (x,s)
  have hout (x) (hx : x ∉ range c.right.j) : F x = x := e.extendDomain_apply_not_subtype j hx
  refine ⟨F,χ,r,δ,hχ,hδ,hdr,(lt_min_iff.mp hr).2,h1,h0,hj,hout,ε,he,?_⟩
  intro x s hs
  by_cases hx : c.left.j (x,s) ∈ range c.right.j
  · obtain ⟨⟨y,t⟩,ht⟩ := hx
    have hrt : r ≤ t.val := le_of_not_gt fun h =>
      hd x y s t hs (h.trans (lt_min_iff.mp hr).1) ht.symm
    rw [← ht,hj,h0 _ hrt,hH.2.2]
  exact hout _ hx

end CollarLift

namespace Track
open SmoothManifolds TangentBundleData EvolutionData
open Radial
open private TimeFlow.Reg TimeFlow.Rep TimeFlow.realize TimeFlow.coord from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DTimeFlow

variable {d m : ℕ} {L : Closed.{u} d} {S : SmoothManifold d .euclidean L.X}

theorem pushChart {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {k n l : ℕ} {a b : ModelKind} {R : Manifold k a X} {T : Manifold l b Y}
    {f : X → Y} (hf : IsSmooth R T f) {s : Set (Euc n)} {p : s → X} {x : s}
    (hp : charts R s p x) : charts T s (f ∘ p) x := by
  refine ⟨(hf _).1.comp hp.1,fun c hc hx => ?_⟩
  obtain ⟨e,he,hy⟩ := R.smoothStructure.property.1.1 (p x)
  exact LocalCoordinateExtension.comp
    (LocalCoordinateExtension.precomp ((hf _).2 e he c hc hy hx) (f := fun z => (c (f z)).val) hp.1 rfl)
    (show LocalCoordinateExtension ⊤ Subtype.val (fun y => (e (p y)).val) x from hp.2 e he hy)

def proj (P : Presentation L m) (e : ModelChart d .euclidean L.X) (z : Euc m) : Euc d := by
  classical
  exact if h : z ∈ P.W then (e (P.r ⟨z,h⟩)).val else 0

lemma proj_eq (P : Presentation L m) (e : ModelChart d .euclidean L.X) (z : P.W) :
    proj P e z.val = (e (P.r z)).val := by simp [proj,z.property]

lemma proj_j (P : Presentation L m) (e : ModelChart d .euclidean L.X) (x : L.X) :
    proj P e (P.j x) = (e x).val := by
  rw [proj_eq P e ⟨_,P.mem x⟩,P.ret]

lemma proj_smooth (P : Presentation L m) (hLS : IsSmooth L.smooth S id)
    {e : ModelChart d .euclidean L.X} (he : e ∈ S.smoothStructure.val)
    {x : L.X} (hx : x ∈ e.source) :
    ∃ U, IsOpen U ∧ P.j x ∈ U ∧ ContDiffOn ℝ ∞ (proj P e) U := by
  let z : P.W := ⟨P.j x,P.mem x⟩
  have hp : charts L.smooth P.W P.r z := P.pull (f := id)
    ⟨univ,isOpen_univ,mem_univ _,id,contDiffOn_id,.rfl⟩
  have hz : P.r z ∈ e.source := by rwa [show P.r z = x from P.ret x]
  obtain ⟨U,ho,hu,G,hG,eq⟩ := (pushChart hLS hp).2 e he hz
  have hn : ∀ᶠ y in 𝓝 (P.j x), proj P e y = G y := by
    have h : ∀ᶠ y in 𝓝 z, proj P e y.val = G y.val :=
      eq.mono fun y hy => (proj_eq P e y).trans hy.symm
    have hh' : ∀ᶠ y in 𝓝[P.W] (P.j x), proj P e y = G y := by
      rw [← map_nhds_subtype_val z]
      exact h
    rwa [nhdsWithin_eq_nhds.mpr (P.ho.mem_nhds (P.mem x))] at hh'
  obtain ⟨V,hv,hvo,hxv⟩ := mem_nhds_iff.mp hn
  exact ⟨U ∩ V,ho.inter hvo,⟨hu,hxv⟩,(hG.mono inter_subset_left).congr (fun _ h => hv h.2)⟩

lemma embedding_chart (P : Presentation L m) (hSL : IsSmooth S L.smooth id)
    {e : ModelChart d .euclidean L.X} (he : e ∈ S.smoothStructure.val)
    {x : L.X} (hx : x ∈ e.source) :
    LocalCoordinateExtension ⊤ (fun y => (e y).val) P.j x := by
  have h := CollarComparison.chart_symm_identity_plot (R := S) he (e.map_source hx)
  obtain ⟨U,ho,hu,G,hG,eq⟩ := P.push (pushChart hSL h)
  refine ⟨U,ho,hu,G,hG,?_⟩
  filter_upwards [(e.continuousAt hx).eventually eq,e.open_source.mem_nhds hx] with y hy hy'
  change G (e y).val = P.j (e.symm (e y)) at hy
  rwa [e.left_inv hy'] at hy

lemma projectVector (P : Presentation L m) (hLS : IsSmooth L.smooth S id)
    (B : TangentBundleStructure S) (x : L.X) (w : Euc m) :
    ∃ v : TangentSpace S x, ∀ e he hx,
      B.fiberCoordinates.equiv e he x hx v = fderiv ℝ (proj P e) (P.j x) w := by
  obtain ⟨e,he,hx⟩ := S.smoothStructure.property.1.1 x
  refine ⟨(B.fiberCoordinates.equiv e he x hx).symm
    (fderiv ℝ (proj P e) (P.j x) w),fun c hc hy => ?_⟩
  obtain ⟨V,hv,hv₀,F,hF,hrep⟩ :=
    chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 e he c hc) hx hy
  rw [TangentBundle.transition_jacobian S B.fiberCoordinates e c he hc x hx hy
    V F hv hv₀ hF hrep, LinearEquiv.apply_symm_apply]
  have eq : proj P c =ᶠ[𝓝 (P.j x)] F ∘ proj P e := by
    let z : P.W := ⟨P.j x,P.mem x⟩
    have hh : ∀ᶠ y in 𝓝 z, proj P c y.val = F (proj P e y.val) := by
      have ht : Tendsto P.r (𝓝 z) (𝓝 x) := by
        simpa only [ContinuousAt,z,P.ret] using P.cr.continuousAt (x := z)
      filter_upwards [ht.eventually hrep] with y hy'
      rw [proj_eq,proj_eq]; exact hy'.symm
    have h : proj P c =ᶠ[𝓝[P.W] (P.j x)] F ∘ proj P e := by
      rw [← map_nhds_subtype_val z]; exact hh
    rwa [nhdsWithin_eq_nhds.mpr (P.ho.mem_nhds (P.mem x))] at h
  obtain ⟨U,ho,hu,hG⟩ := proj_smooth P hLS he hx
  have hd := (hF.contDiffAt (hv.mem_nhds hv₀)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ F (proj P e (P.j x)) := by rwa [proj_j]
  rw [eq.fderiv_eq,fderiv_comp _ hd' ((hG.contDiffAt (ho.mem_nhds hu)).differentiableAt
    (by simp)),ContinuousLinearMap.comp_apply,proj_j]

theorem projectField (P : Presentation L m) (hLS : IsSmooth L.smooth S id)
    (hSL : IsSmooth S L.smooth id) (B : TangentBundleStructure S)
    (X : ℝ × Euc m → Euc m) (hX : ContDiff ℝ ∞ X) :
    ∃ Y : SmoothTimeDependentField B univ, ∀ (z : (univ : Set (ℝ × L.X))) e he hx,
      B.fiberCoordinates.equiv e he z.val.2 hx (Y.val z) =
        fderiv ℝ (proj P e) (P.j z.val.2) (X (z.val.1,P.j z.val.2)) := by
  choose v hv using fun p : ℝ × L.X => projectVector P hLS B p.2 (X (p.1,P.j p.2))
  have reg : TimeFlow.Reg B v := by
    intro p e he hx
    obtain ⟨U,ho,hu,hG⟩ := proj_smooth P hLS he hx
    obtain ⟨V,hV,hy,A,hA,ha⟩ := embedding_chart P hSL he hx
    let W := V ∩ A ⁻¹' U
    have hw : IsOpen W := hA.continuousOn.isOpen_inter_preimage hV ho
    have hz : (e p.2).val ∈ W := ⟨hy,show A (e p.2).val ∈ U by rw [ha.eq_of_nhds]; exact hu⟩
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ (proj P e)) U := fun y h =>
      ((hG.contDiffAt (ho.mem_nhds h)).fderiv_right (by simp)).contDiffWithinAt
    have hA' : ContDiffOn ℝ ∞ (fun q : ℝ × Euc d => A q.2) (Prod.snd ⁻¹' W) :=
      hA.comp contDiffOn_snd (fun _ h => h.1)
    refine ⟨Prod.snd ⁻¹' W,hw.preimage continuous_snd,hz,
      fun q => fderiv ℝ (proj P e) (A q.2) (X (q.1,A q.2)),
      (hd.comp hA' (fun _ h => h.2)).clm_apply
        (hX.comp_contDiffOn (contDiffOn_fst.prodMk hA')),?_⟩
    filter_upwards [continuousAt_snd.eventually ha] with q hq
    intro h
    change A (e q.2).val = P.j q.2 at hq
    unfold TimeFlow.coord
    simp only [hq,hv q e he h]
  obtain ⟨Y,hY⟩ := TimeFlow.realize reg
  exact ⟨Y,fun z e he hx => by rw [hY]; exact hv _ _ _ _⟩

abbrev J := Icc (0:ℝ) 1

def curve {k q : ℕ} (a : unitInterval → Framing L k q) (p : Wall k q) (t : ℝ) :=
  (a (projIcc (0:ℝ) 1 zero_le_one t)).a p

lemma curve_val {k q : ℕ} (a : unitInterval → Framing L k q) (p : Wall k q)
    (t : ℝ) (ht : t ∈ J) : curve a p t = (a ⟨t,ht⟩).a p := by
  unfold curve
  rw [projIcc_of_mem _ ht]

theorem field {k q : ℕ} (a : unitInterval → Framing L k q) (ha : Isotopy a)
    (U : Set L.X) (hu : IsOpen U) (haU : ∀ t p, (a t).a p ∈ U)
    (hLS : IsSmooth L.smooth S id) (hSL : IsSmooth S L.smooth id)
    (B : TangentBundleStructure S) :
    ∃ (Y : SmoothTimeDependentField B univ) (K : Set L.X),
      IsCompact K ∧ K ⊆ U ∧
      (∀ t y, y ∉ K → Y.val ⟨(t,y),mem_univ _⟩ = 0) ∧
      ∀ p, TimeFlow.Solves Y J (curve a p) := by
  obtain ⟨P⟩ := presentation L
  obtain ⟨X,K,hX,hK,hKU,hz,ht⟩ := velocity P a ha U hu haU
  obtain ⟨Y,hY⟩ := projectField P hLS hSL B X hX
  refine ⟨Y,K,hK,hKU,?_,?_⟩
  · intro t y hy
    obtain ⟨e,he,hx⟩ := S.smoothStructure.property.1.1 y
    apply (B.fiberCoordinates.equiv e he y hx).injective
    erw [hY ⟨(t,y),mem_univ _⟩ e he hx]
    simp only [hz t y hy,map_zero]
  intro p
  obtain ⟨γ,hγ,hg⟩ := ht p
  have eg : EqOn γ (P.j ∘ curve a p) J := by
    intro t hm
    rw [Function.comp_apply,curve_val a p t hm]
    exact (hg ⟨t,hm⟩).1
  constructor
  · exact P.emb.continuousOn_iff.mpr (hγ.continuous.continuousOn.congr eg.symm)
  intro t hm
  refine ⟨mem_univ _,fun e he hx => ?_⟩
  obtain ⟨V,hv,hxv,hV⟩ := proj_smooth P hLS he hx
  have eq : γ t = P.j (curve a p t) := eg hm
  have hD := (hV.contDiffAt (hv.mem_nhds (eq.symm ▸ hxv : γ t ∈ V))).differentiableAt
    (by simp)
  have hd : HasDerivAt γ (X (t,γ t)) t := (hg ⟨t,hm⟩).2
  have hc := hD.hasFDerivAt.comp_hasDerivAt _ hd
  rw [eq] at hc
  erw [hY ⟨(t,curve a p t),mem_univ _⟩ e he hx]
  apply hc.hasDerivWithinAt.congr _ (by rw [Function.comp_apply,eq,proj_j])
  intro s hs
  rw [Function.comp_apply,show γ s = P.j (curve a p s) from eg hs,proj_j]

variable {F : EvolutionFamily (univ : Set (ℝ × L.X))}

theorem flowPath (hLS : IsSmooth L.smooth S id) (hSL : IsSmooth S L.smooth id)
    (s t : ℝ → ℝ) (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t)
    (h : ∀ r : unitInterval, ∀ x, EvolutionSmoothAt S F (t r.val,s r.val,x)) :
    IsSmoothPathFamily L.smooth L.smooth
      (fun z => evolution F (t z.1.val,s z.1.val,z.2)) := by
  let i := fun z : unitInterval × L.X => (t z.1.val,s z.1.val,z.2)
  have hi : Continuous i := by unfold i; fun_prop
  have hc : Continuous (evolution F ∘ i) := continuous_iff_continuousAt.mpr
    fun z => (h z.1 z.2).1.comp (f := i) (hi.continuousAt (x := z))
  refine ⟨hc,?_⟩
  intro z c hcm d' hdm hx hy
  obtain ⟨e,he,he'⟩ := S.smoothStructure.property.1.1 z.2
  obtain ⟨b,hb,hb'⟩ := S.smoothStructure.property.1.1 (evolution F (i z))
  obtain ⟨U,ho,hu,A,hA,ha⟩ := (hLS z.2).2 c hcm e he hx he'
  obtain ⟨V,hv,hv₀,G,hG,hg⟩ := (h z.1 z.2).2 e he b hb he' hb'
  obtain ⟨W,hw,hw₀,B,hB,hbq⟩ := (hSL _).2 b hb d' hdm hb' hy
  let a := fun q : ℝ × Euc d => (t q.1,s q.1,A q.2)
  let q := (z.1.val,(c z.2).val)
  have h₁ : ContDiffOn ℝ ∞ a (Prod.snd ⁻¹' U) :=
    (ht.comp_contDiffOn contDiffOn_fst).prodMk
      ((hs.comp_contDiffOn contDiffOn_fst).prodMk (hA.comp contDiffOn_snd (fun _ h => h)))
  let D := (Prod.snd ⁻¹' U) ∩ a ⁻¹' V
  have hD : IsOpen D := h₁.continuousOn.isOpen_inter_preimage (ho.preimage continuous_snd) hv
  have ea : ∀ᶠ w in 𝓝 z, a (w.1.val,(c w.2).val) =
      (t w.1.val,s w.1.val,(e w.2).val) := by
    filter_upwards [continuousAt_snd.eventually ha] with w h'
    exact Prod.ext rfl (Prod.ext rfl h')
  have hq : q ∈ D := ⟨hu,show a q ∈ V by
    unfold q; rw [ea.self_of_nhds]; exact hv₀⟩
  have h₂ : ContDiffOn ℝ ∞ (G ∘ a) D := hG.comp (h₁.mono inter_subset_left) (fun _ h => h.2)
  have eg : ∀ᶠ w in 𝓝 z, (G ∘ a) (w.1.val,(c w.2).val) = (b (evolution F (i w))).val := by
    filter_upwards [ea,hi.continuousAt.eventually hg] with w h1 h2
    rw [Function.comp_apply,h1]
    exact h2
  refine ⟨D ∩ (G ∘ a) ⁻¹' W,h₂.continuousOn.isOpen_inter_preimage hD hw,
    ⟨hq,show (G ∘ a) q ∈ W by unfold q; rw [eg.self_of_nhds]; exact hw₀⟩,
    B ∘ G ∘ a,hB.comp (h₂.mono inter_subset_left) (fun _ h => h.2),?_⟩
  filter_upwards [eg,hc.continuousAt.eventually hbq] with w h1 h2
  rw [Function.comp_apply,h1]
  exact h2

lemma slice {H : unitInterval × L.X → L.X} (h : IsSmoothPathFamily L.smooth L.smooth H)
    (t : unitInterval) : IsSmooth L.smooth L.smooth (fun x => H (t,x)) := by
  intro x
  have hi : Continuous (fun y : L.X => (t,y)) := continuous_const.prodMk continuous_id
  refine ⟨(h.1.comp hi).continuousAt,?_⟩
  intro c he b hb hx hy
  obtain ⟨U,ho,hu,G,hG,hg⟩ := h.2 (t,x) c he b hb hx hy
  let a : Euc d → ℝ × Euc d := fun y => (t.val,y)
  have ha : ContDiff ℝ ∞ a := contDiff_const.prodMk contDiff_id
  exact ⟨a ⁻¹' U,ho.preimage ha.continuous,hu,G ∘ a,
    hG.comp ha.contDiffOn (fun _ h => h),hi.continuousAt.eventually hg⟩

end Track

open Track SmoothManifolds EvolutionData

theorem extendAttachment_conditional : AttachTransport.extendType.{u} := by
  intro d k q L a ha U hu haU
  obtain ⟨S,hLS,hSL⟩ := exists_boundaryless_euclidean_smoothManifold L.smooth L.closed.2
  obtain ⟨B⟩ := TangentBundle.exists_bundle S
  obtain ⟨Y,K,hK,hKU,hz,hsol⟩ := Track.field a ha U hu haU hLS hSL B
  obtain ⟨F,hF,_,_,hsm,_⟩ := Evolution.evolution_exists S B univ isOpen_univ
    ordConnected_univ univ isOpen_univ (fun _ _ => mem_univ _) Y
  let z := fun (t : ℝ) (x : L.X) => (⟨(t,x),mem_univ _⟩ : (univ : Set (ℝ × L.X)))
  have hsup (s : unitInterval) (x : L.X) :=
    TimeFlow.support isOpen_univ Y F hF (z s.val x) J ordConnected_Icc s.property
  have htime (s t : unitInterval) (x : L.X) : x ∈ timeDomain F s.val t.val :=
    ⟨mem_univ _,(hsup s x).2 isCompact_Icc K hK (subset_univ _)
      (fun r _ y hy => ⟨mem_univ _,hz r y hy⟩) t.property⟩
  have hs (s t : unitInterval) (x : L.X) : EvolutionSmoothAt S F (t.val,s.val,x) :=
    hsm _ (htime s t x)
  let H := fun p : unitInterval × L.X => evolution F (p.1.val,0,p.2)
  have hH : IsSmoothPathFamily L.smooth L.smooth H :=
    flowPath (F := F) hLS hSL (fun _ => 0) id contDiff_const contDiff_id
      (fun t => hs 0 t)
  have hG : IsSmoothPathFamily L.smooth L.smooth
      (fun p => evolution F (0,p.1.val,p.2)) :=
    flowPath (F := F) hLS hSL id (fun _ => 0) contDiff_id contDiff_const
      (fun t => hs t 0)
  have eq (t : unitInterval) (x : L.X) : H (t,x) = F.curve (z 0 x) t.val :=
    Evolution.evolution_apply F (z 0 x) t.val
  refine ⟨H,K,⟨hH,fun t => ⟨slice hH t,_,slice hG t,
      fun x => (Evolution.timeMap_inverse hF (htime 0 t x)).2,
      fun x => (Evolution.timeMap_inverse hF (htime t 0 x)).2⟩,
    fun x => (eq 0 x).trans (hF (z 0 x)).2.1⟩,hK,hKU,?_,?_⟩
  · intro t x hx
    rw [eq]
    exact ((hsup 0 x).1 (fun r _ => ⟨mem_univ _,hz r x hx⟩)).2 _ t.property
  intro t p
  rw [eq]
  have hi : curve a p 0 = (a 0).a p := curve_val a p 0 (0 : unitInterval).property
  have h := TimeFlow.restriction isOpen_univ Y F hF (z 0 ((a 0).a p)) J
    ordConnected_Icc (0 : unitInterval).property _ (hsol p) hi
  exact (h.2 t.property).trans (curve_val a p t.val t.property)

namespace Remark
universe v w
variable {X : Type u} {Y : Type v} {Z : Type w}
  {P : Plots X} {Q : Plots Y} {T : Plots Z}
  {j : X → Y} {l : Y → Z}

def Preserves (P : Plots X) (Q : Plots Y) (j : X → Y) : Prop :=
  ∀ x, matchesAt P Q j x

theorem Preserves.comp (hl : Preserves Q T l) (hj : Preserves P Q j) :
    Preserves P T (l ∘ j) :=
  fun _ n s f x _ => (hj _ n s f x rfl).trans (hl _ n s (j ∘ f) x rfl)

theorem product_comp [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (hl : openProduct Q T l) (hj : openProduct P Q j) : openProduct P T (l ∘ j) :=
  ⟨hl.1.comp hj.1,Preserves.comp hl.2 hj.2⟩

theorem Preserves.inv [TopologicalSpace X] [TopologicalSpace Y] {e : X ≃ₜ Y}
    (he : Preserves P Q e) : Preserves Q P e.symm := by
  intro _ n s f x _
  have h := (he _ n s (e.symm ∘ f) x rfl).symm
  rwa [← Function.comp_assoc,Homeomorph.self_comp_symm,Function.id_comp] at h

theorem Preserves.prod [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {e : X ≃ₜ Y} (he : Preserves P Q e) (T : Plots Z) :
    openProduct (pair P T) (pair Q T) (e.prodCongr (Homeomorph.refl Z)) :=
  ⟨(e.prodCongr (Homeomorph.refl Z)).isOpenEmbedding,fun _ n s f x _ =>
    and_congr (he _ n s (Prod.fst ∘ f) x rfl) Iff.rfl⟩

variable {k q d : ℕ}
lemma footFree (R : Change k q) (p : Wall k q) :
    ‖(R.foot p).2.val‖ = 1 ↔ ‖p.2.val‖ = 1 := by
  have h := R.onFree (wall p)
  rw [R.onWall] at h
  exact h

lemma footInt (R : Change k q) (p : Wall k q) :
    ‖(R.foot p).2.val‖ < 1 ↔ ‖p.2.val‖ < 1 := by
  simp only [lt_iff_le_and_ne,(R.foot p).2.property,p.2.property,true_and,ne_eq,footFree]

lemma blockWall (R : Change k q) (p : Handle k q) :
    R.block p ∈ range wall ↔ p ∈ range wall := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨R.foot.symm z,R.block.injective (by rw [R.onWall,Homeomorph.apply_symm_apply,hz])⟩
  rintro ⟨z,rfl⟩
  exact ⟨_,(R.onWall z).symm⟩

def edge (R : Change k q) : Rim k q ≃ₜ Rim k q where
  toFun z := ((R.foot (rim z)).1,⟨_,(footFree R (rim z)).mpr z.2.property⟩)
  invFun z := ((R.foot.symm (rim z)).1,⟨(R.foot.symm (rim z)).2.val,
    (footFree R _).mp (by rw [Homeomorph.apply_symm_apply]; exact z.2.property)⟩)
  left_inv z := by
    have e := R.foot.symm_apply_apply (rim z)
    exact Prod.ext (congrArg (@Prod.fst (HandleData.Sphere k) (Disk q)) e) (Subtype.ext (congrArg (fun y => y.2.val) e))
  right_inv z := by
    have e := R.foot.apply_symm_apply (rim z)
    exact Prod.ext (congrArg (@Prod.fst (HandleData.Sphere k) (Disk q)) e) (Subtype.ext (congrArg (fun y => y.2.val) e))
  continuous_toFun := by unfold rim; fun_prop
  continuous_invFun := by unfold rim; fun_prop

lemma edge_eq (R : Change k q) (z : Rim k q) : rim (edge R z) = R.foot (rim z) := rfl
lemma edge_inv (R : Change k q) (z : Rim k q) :
    rim ((edge R).symm z) = R.foot.symm (rim z) := rfl

def outer (R : Change k q) : Wall q k ≃ₜ Wall q k where
  toFun z := (⟨(R.block (free z)).2.val,(R.onFree _).mpr z.1.property⟩,(R.block (free z)).1)
  invFun z := (⟨(R.block.symm (free z)).2.val,(R.onFree _).mp
    (by rw [Homeomorph.apply_symm_apply]; exact z.1.property)⟩,(R.block.symm (free z)).1)
  left_inv z := by
    have e := R.block.symm_apply_apply (free z)
    exact Prod.ext (Subtype.ext (congrArg (fun y => y.2.val) e)) (congrArg Prod.fst e)
  right_inv z := by
    have e := R.block.apply_symm_apply (free z)
    exact Prod.ext (Subtype.ext (congrArg (fun y => y.2.val) e)) (congrArg Prod.fst e)
  continuous_toFun := by unfold free wall; fun_prop
  continuous_invFun := by unfold free wall; fun_prop

lemma outer_eq (R : Change k q) (z : Wall q k) : free (outer R z) = R.block (free z) := rfl
lemma outer_inv (R : Change k q) (z : Wall q k) :
    free ((outer R).symm z) = R.block.symm (free z) := rfl

lemma outer_rim (R : Change k q) (z : Rim k q) :
    outer R (rim z.swap) = rim (edge R z).swap := by
  have e := R.onWall (rim z)
  exact Prod.ext (Subtype.ext (congrArg (fun y => y.2.val) e)) (congrArg Prod.fst e)

lemma free_plots : Preserves (wallPlots q k) (handlePlots k q) free := by
  intro _ n s f x _
  constructor <;> rintro ⟨U,ho,hx,g,hg,eg⟩
  · exact ⟨U,ho,hx,Prod.swap ∘ g,hg.snd.prodMk hg.fst,
      eg.mono (fun y hy => congrArg Prod.swap hy)⟩
  · exact ⟨U,ho,hx,Prod.swap ∘ g,hg.snd.prodMk hg.fst,
      eg.mono (fun y hy => congrArg Prod.swap hy)⟩

lemma outer_plots (R : Change k q) : Preserves (wallPlots q k) (wallPlots q k) (outer R) := by
  intro _ n s f x _
  exact ((Preserves.comp R.blockSmooth free_plots) _ n s f x rfl).trans
    (free_plots _ n s (outer R ∘ f) x rfl).symm

lemma triple {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {s : Set (Radial.Euc n)} (x : s) (a : s → V k) (b : s → V q) (c : s → E) :
    ambient id s (fun y => (a y,b y,c y)) x ↔
      ambient id s (fun y => (a y,b y)) x ∧ ambient id s c x := by
  constructor
  · rintro ⟨U,ho,hx,g,hg,eg⟩
    exact ⟨⟨U,ho,hx,fun y => ((g y).1,(g y).2.1),hg.fst.prodMk hg.snd.fst,
      eg.mono fun y hy => congrArg (fun z => (z.1,z.2.1)) hy⟩,
      ⟨U,ho,hx,fun y => (g y).2.2,hg.snd.snd,eg.mono fun y hy =>
        congrArg (fun z => z.2.2) hy⟩⟩
  rintro ⟨⟨U,ho,hx,g,hg,eg⟩,⟨V,hv,hy,l,hl,el⟩⟩
  have h := hg.mono (show U ∩ V ⊆ U from inter_subset_left)
  refine ⟨U ∩ V,ho.inter hv,⟨hx,hy⟩,fun y => ((g y).1,(g y).2,l y),
    h.fst.prodMk (h.snd.prodMk (hl.mono inter_subset_right)),?_⟩
  filter_upwards [eg,el] with y e e'
  rw [e,e']; rfl

abbrev parallel [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (Z : Type*) [TopologicalSpace Z] := e.prodCongr (Homeomorph.refl Z)

abbrev thick {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : X → Wall k q) (D : Set E) : Plots (X × D) :=
  ambient (fun p => ((i p.1).1.val,(i p.1).2.val,p.2.val))

theorem parallel_product [TopologicalSpace X] [TopologicalSpace Y]
    (R : Change k q) (i : X → Wall k q) (j : Y → Wall k q) (e : X ≃ₜ Y)
    (h : ∀ x, j (e x) = R.foot.symm (i x))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Set E) :
    openProduct (thick i D) (thick j D) (parallel e D) := by
  refine ⟨(parallel e D).isOpenEmbedding,?_⟩
  intro _ n s f x _
  refine (triple x (fun y => (i (f y).1).1.val) (fun y => (i (f y).1).2.val)
    (fun y => (f y).2.val)).trans ?_
  refine Iff.trans ?_ (triple x (fun y => (j (e (f y).1)).1.val)
    (fun y => (j (e (f y).1)).2.val) (fun y => (f y).2.val)).symm
  simp only [h]
  exact and_congr ((Preserves.inv R.footSmooth) _ n s (i ∘ Prod.fst ∘ f) x rfl) Iff.rfl

theorem quotient [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ X) (f : B ≃ₜ Y) {j : X → Z} {k : Y → Z}
    (h : IsQuotientMap (Sum.elim j k)) : IsQuotientMap (Sum.elim (j ∘ e) (k ∘ f)) := by
  rw [show Sum.elim (j ∘ e) (k ∘ f) = Sum.elim j k ∘ e.sumCongr f by
    funext z; cases z <;> rfl]
  exact h.comp (e.sumCongr f).isQuotientMap

variable {L M : Closed.{u} d} {a b : Framing L k q}

theorem comp_iff (R : Change k q) (e : L.X ≃ₜ L.X)
    (he : ∀ p, e (a.a p) = b.a (R.foot p)) (x : L.X) :
    x ∈ complement a ↔ e x ∈ complement b := by
  apply not_congr
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨R.foot p,(footInt R p).mpr hp,(he p).symm⟩
  rintro ⟨p,hp,hx⟩
  obtain ⟨z,rfl⟩ := R.foot.surjective p
  exact ⟨z,(footInt R z).mp hp,e.injective ((he z).trans hx)⟩

theorem replacement (R : Change k q) (e : L.X ≃ₜ L.X)
    (he : ∀ p, e (a.a p) = b.a (R.foot p)) (hs : Preserves (charts L.smooth) (charts L.smooth) e)
    (A : Replacement a M) :
    ∃ D : Replacement b M, (∀ x, D.keep x = A.keep ((e.subtype (comp_iff R e he)).symm x)) ∧
      ∀ p, D.insert p = A.insert ((outer R).symm p) := by
  let i : complement a ≃ₜ complement b := e.subtype (comp_iff R e he)
  let j := outer R
  let m := parallel (edge R).symm (Ioo (-A.width) A.width)
  refine ⟨{ keep := A.keep ∘ i.symm
            insert := A.insert ∘ j.symm
            kept := A.kept.comp i.symm.isEmbedding
            inserted := A.inserted.comp j.symm.isEmbedding
            keepSmooth := ?_
            insertSmooth := Preserves.comp A.insertSmooth (outer_plots R).inv
            meet := ?_
            quotientMap := quotient i.symm j.symm A.quotientMap
            width := A.width
            pos := A.pos
            seam := A.seam ∘ m
            product := product_comp A.product
              (parallel_product R rim rim (edge R).symm (edge_inv R) _)
            center := ?_
            sides := ?_ },fun _ => rfl,fun _ => rfl⟩
  · intro _ n s f x _
    exact (hs.inv _ n s (Subtype.val ∘ f) x rfl).trans
      (A.keepSmooth _ n s (i.symm ∘ f) x rfl)
  · intro x y
    rw [Function.comp_apply,Function.comp_apply,A.meet]
    constructor
    · rintro ⟨z,hx,hy⟩
      refine ⟨edge R z,?_,?_⟩
      · change e.symm x.val = _ at hx
        rw [edge_eq,← he,← hx,Homeomorph.apply_symm_apply]
      · rw [← outer_rim,← hy]; exact (j.apply_symm_apply y).symm
    rintro ⟨z,hx,rfl⟩
    obtain ⟨p,rfl⟩ := (edge R).surjective z
    refine ⟨p,?_,?_⟩
    · change e.symm x.val = _
      rw [hx,edge_eq,← he,Homeomorph.symm_apply_apply]
    · rw [← outer_rim]; exact j.symm_apply_apply _
  · intro p hp
    rw [Function.comp_apply,A.center (m p) hp,Function.comp_apply]
    apply congrArg A.insert
    apply j.injective
    rw [Homeomorph.apply_symm_apply]
    change outer R (rim ((edge R).symm p.1).swap) = _
    rw [outer_rim,Homeomorph.apply_symm_apply]
  · intro p
    rw [Function.comp_apply,i.symm.surjective.range_comp,j.symm.surjective.range_comp]
    exact A.sides (m p)

section Glue
variable {n : ℕ} {W Y : Body.{u} n} {f g : Wall k q → W.X}
    (R : Change k q) (E : W.X ≃ₜ W.X)
    (hE : Preserves (charts W.smooth) (charts W.smooth) E)
    (hbd : ∀ x, E x ∈ boundary W.smooth ↔ x ∈ boundary W.smooth)
    (he : ∀ p, E (f p) = g (R.foot p))

def push (A : Pushout W Y f) (h : ∀ p, E (f p) = g (R.foot p)) : Pushout W Y g where
  old := A.old ∘ E.symm
  block := A.block ∘ R.block.symm
  oldEmb := A.oldEmb.comp E.symm.isEmbedding
  blockEmb := A.blockEmb.comp R.block.symm.isEmbedding
  meet x p := by
    rw [Function.comp_apply,Function.comp_apply,A.meet]
    constructor
    · rintro ⟨z,hx,hp⟩
      refine ⟨R.foot z,?_,?_⟩
      · rw [← h,hx,Homeomorph.apply_symm_apply]
      · rw [← R.onWall,hp,Homeomorph.apply_symm_apply]
    rintro ⟨z,hx,hp⟩
    obtain ⟨w,rfl⟩ := R.foot.surjective z
    exact ⟨w,by rw [← hx,← h,Homeomorph.symm_apply_apply],
      by rw [← hp,← R.onWall,Homeomorph.symm_apply_apply]⟩
  quotientMap := quotient E.symm R.block.symm A.quotientMap

include hE hbd he in
theorem rounded {A : Pushout W Y f} (D : Rounding A) :
    ∃ B : Rounding (push R E A he), D.zone ⊆ B.zone := by
  let m := fun T : Set Plane => parallel (edge R).symm T
  have hp (T : Set Plane) : openProduct (seamPlots k q T) (seamPlots k q T) (m T) :=
    parallel_product R rim rim (edge R).symm (edge_inv R) T
  refine ⟨{ radius := D.radius
            support := D.support
            pos := D.pos
            small := D.small
            graph := D.graph
            smooth := D.smooth
            domain := D.domain
            shape := D.shape
            change := D.change
            fixed := D.fixed
            chart := D.chart ∘ m D.domain
            product := product_comp D.product (hp _)
            left := E ∘ D.left ∘ m _
            right := R.block ∘ D.right ∘ m _
            leftProduct := product_comp ⟨E.isOpenEmbedding,hE⟩ (product_comp D.leftProduct (hp _))
            rightProduct := product_comp ⟨R.block.isOpenEmbedding,R.blockSmooth⟩
              (product_comp D.rightProduct (hp _))
            leftFace := fun p => (hbd _).trans (D.leftFace _)
            rightWall := fun p => (blockWall R _).trans (D.rightWall _)
            rightFree := fun p => (R.onFree _).trans (D.rightFree _)
            center := ?_
            oldChart := ?_
            blockChart := ?_ },?_⟩
  · intro p h
    rw [Function.comp_apply,Function.comp_apply,D.center (m _ p) h,R.onWall]
    change wall (R.foot (rim ((edge R).symm p.1))) = _
    rw [edge_inv,Homeomorph.apply_symm_apply]
  · intro p
    change A.old (E.symm (E (D.left (m _ p)))) = _
    rw [Homeomorph.symm_apply_apply]
    exact D.oldChart _
  · intro p
    change A.block (R.block.symm (R.block (D.right (m _ p)))) = _
    rw [Homeomorph.symm_apply_apply]
    exact D.blockChart _
  rintro _ ⟨p,hp',rfl⟩
  exact ⟨(m D.domain).symm p,hp',congrArg D.chart ((m D.domain).apply_symm_apply p)⟩

include hE he in
theorem signed {A : Pushout W Y f} (z : Wall k q) (h : signedPatch A z) :
    signedPatch (push R E A he) (R.foot z) := by
  obtain ⟨U,r,ho,hz,hr,hs,j,l,b,hj,hl,hb,h₀,h⟩ := h
  let V := R.foot.symm ⁻¹' U
  let i : V ≃ₜ U := R.foot.symm.sets rfl
  have hi (D : Set ℝ) := parallel_product R (Subtype.val : V → Wall k q)
    (Subtype.val : U → Wall k q) i (fun _ => rfl) D
  refine ⟨V,r,ho.preimage R.foot.symm.continuous,?_,hr,?_,
    j ∘ parallel i _, E ∘ l ∘ parallel i _, R.block ∘ b ∘ parallel i _,
    product_comp hj (hi _),product_comp ⟨E.isOpenEmbedding,hE⟩ (product_comp hl (hi _)),
    product_comp ⟨R.block.isOpenEmbedding,R.blockSmooth⟩ (product_comp hb (hi _)),?_,?_⟩
  · change R.foot.symm (R.foot z) ∈ U
    rwa [Homeomorph.symm_apply_apply]
  · intro p h'
    obtain ⟨y,rfl⟩ := R.foot.surjective p
    change R.foot.symm (R.foot y) ∈ U at h'
    rw [Homeomorph.symm_apply_apply] at h'
    exact (footInt R y).mpr (hs h')
  · intro p ht
    obtain ⟨el,eb⟩ := h₀ (i p.1,p.2) ht
    have ei : R.foot (i p.1).val = p.1.val := R.foot.apply_symm_apply _
    change E (l (i p.1,p.2)) = _ ∧ R.block (b (i p.1,p.2)) = _
    rw [el,eb,he,R.onWall,ei]; exact ⟨rfl,rfl⟩
  intro p t ht
  obtain ⟨e1,e2⟩ := h (i p.1,p.2) t ht
  constructor
  · exact e1.trans (congrArg A.old (E.symm_apply_apply _).symm)
  intro s hst
  exact (e2 s hst).trans (congrArg A.block (R.block.symm_apply_apply _).symm)

include hE hbd he in
theorem attach (A : Attachment W Y f) :
    ∃ D : Attachment W Y g, D.old = A.old ∘ E.symm ∧ D.block = A.block ∘ R.block.symm := by
  obtain ⟨B,hB⟩ := rounded R E hE hbd he A.rounding
  have eg : g = E ∘ f ∘ R.foot.symm := by
    funext z; simp only [Function.comp_apply,he,Homeomorph.apply_symm_apply]
  refine ⟨{ toPushout := push R E A.toPushout he
            foot := ?_
            rounding := B
            original := ?_
            added := ?_
            glue := ?_ },rfl,rfl⟩
  · rw [eg]
    exact ⟨A.foot.1,by
      rintro _ ⟨z,rfl⟩
      exact (hbd _).mpr (A.foot.2.1 (mem_range_self _)),
      E.isEmbedding.comp (A.foot.2.2.1.comp R.foot.symm.isEmbedding),
      hE.comp (Preserves.comp A.foot.2.2.2 (Preserves.inv R.footSmooth))⟩
  · intro x hx hn n s p y hy
    have h : E.symm x ∉ range f := by
      rintro ⟨z,hz⟩
      exact hn ⟨R.foot z,by rw [← he,hz,Homeomorph.apply_symm_apply]⟩
    exact (hE.inv x n s p y hy).trans
      (A.original _ (fun h => hx (hB h)) h n s (E.symm ∘ p) y (congrArg E.symm hy))
  · intro x hx hn n s p y hy
    have h : R.block.symm x ∉ range wall := by
      intro h'
      have t := (blockWall R _).mpr h'
      rw [Homeomorph.apply_symm_apply] at t
      exact hn t
    exact ((Preserves.inv R.blockSmooth) x n s p y hy).trans
      (A.added _ (fun h => hx (hB h)) h n s (R.block.symm ∘ p) y (congrArg R.block.symm hy))
  intro z hz
  obtain ⟨p,rfl⟩ := R.foot.surjective z
  apply signed R E hE he p
  apply A.glue
  intro h
  apply hz
  change A.old (E.symm (g (R.foot p))) ∈ B.zone
  rw [← he,Homeomorph.symm_apply_apply]
  exact hB h

end Glue

theorem step {W Y : Body.{u} (d+1)} {F : Face W L} {G : Face Y M}
    (R : Change k q) (e : L.X ≃ₜ L.X)
    (he : ∀ p, e (a.a p) = b.a (R.foot p)) (hs : Preserves (charts L.smooth) (charts L.smooth) e)
    (E : W.X ≃ₜ W.X) (hE : Preserves (charts W.smooth) (charts W.smooth) E)
    (hbd : ∀ x, E x ∈ boundary W.smooth ↔ x ∈ boundary W.smooth)
    (hF : ∀ x, E (F.map x) = F.map (e x))
    (A : Step F G a) :
    ∃ D : Step F G b, D.glue.old = A.glue.old ∘ E.symm ∧
      D.glue.block = A.glue.block ∘ R.block.symm := by
  have h (p) : E ((F.map ∘ a.a) p) = (F.map ∘ b.a) (R.foot p) := by
    simp only [Function.comp_apply,hF,he]
  obtain ⟨B,hB,hB'⟩ := attach R E hE hbd h A.glue
  obtain ⟨D,hD,hD'⟩ := replacement R e he hs A.endMap
  refine ⟨⟨B,D,?_,?_⟩,hB,hB'⟩
  · intro x
    rw [hD,A.oldEnd,hB,Function.comp_apply]
    apply congrArg A.glue.old
    apply E.injective
    rw [hF,Homeomorph.apply_symm_apply]
    exact congrArg F.map (e.apply_symm_apply _)
  intro p
  rw [hD',A.newEnd,hB',Function.comp_apply,outer_inv]

end Remark

namespace CollarLift
open Remark
variable {d n : ℕ} {L : Closed.{u} d} {H : unitInterval × L.X → L.X}
  {s : Set (Euclidean n)} {x : s}

theorem variableTime (hH : IsAmbientIsotopy L.smooth H)
    {τ : s → unitInterval} (ht : ambient Subtype.val s τ x)
    {p : s → L.X} (cp : ContinuousAt p x) :
    charts L.smooth s p x ↔ charts L.smooth s (fun y => H (τ y,p y)) x := by
  obtain ⟨U,hu,hx,g,hg,eg⟩ := ht
  have ct : ContinuousAt τ x := IsEmbedding.subtypeVal.continuousAt_iff.mpr
    (((hg.continuousOn.continuousAt (hu.mem_nhds hx)).comp
      continuous_subtype_val.continuousAt).congr eg)
  let w := fun y => (τ y,p y)
  have cw : ContinuousAt w x := ct.prodMk cp
  have ch := hH.1.1.continuousAt.comp cw
  obtain ⟨e,he,he'⟩ := L.smooth.smoothStructure.property.1.1 (p x)
  obtain ⟨b,hb,hb'⟩ := L.smooth.smoothStructure.property.1.1 (H (w x))
  constructor
  · intro hp
    refine ⟨ch,fun c hc hc' => ?_⟩
    obtain ⟨V,hv,hy,A,hA,ea⟩ := hp.2 e he he'
    obtain ⟨W,hw,hz,B,hB,eb⟩ := hH.1.2 (w x) e he c hc he' hc'
    let l := fun y => (g y,A y)
    have hl : ContDiffOn ℝ ∞ l (U ∩ V) :=
      (hg.mono inter_subset_left).prodMk (hA.mono inter_subset_right)
    have el : ∀ᶠ y in 𝓝 x, l y.val = ((τ y).val,(e (p y)).val) := by
      filter_upwards [eg,ea] with y ey ey'
      exact Prod.ext ey ey'
    refine ⟨_,hl.continuousOn.isOpen_inter_preimage (hu.inter hv) hw,
      ⟨⟨hx,hy⟩,show l x.val ∈ W by rw [el.self_of_nhds]; exact hz⟩,B ∘ l,
      hB.comp (hl.mono inter_subset_left) (fun _ h => h.2),?_⟩
    filter_upwards [el,cw.eventually eb] with y ey ey'
    rw [Function.comp_apply,ey]
    exact ey'
  intro hp
  obtain ⟨G,hG,hleft,_⟩ := (hH.2.1 (τ x)).2
  have h0 : G (H (w x)) = p x := hleft _
  obtain ⟨V,hv,hy,A,hA,ea⟩ := hH.1.2 (w x) e he b hb he' hb'
  obtain ⟨W,hw,hz,B,hB,eb⟩ := (hG _).2 b hb e he hb' (h0.symm ▸ he')
  let D := V ∩ A ⁻¹' W
  have hd : IsOpen D := hA.continuousOn.isOpen_inter_preimage hv hw
  have hm : ((τ x).val,(e (p x)).val) ∈ D :=
    ⟨hy,show A ((w x).1.val,(e (w x).2).val) ∈ W by rw [ea.eq_of_nhds]; exact hz⟩
  have hf : ContDiffOn ℝ ∞ (B ∘ A) D :=
    hB.comp (hA.mono inter_subset_left) (fun _ h => h.2)
  have ee : (fun y => (B ∘ A) ((τ x).val,y)) =ᶠ[𝓝[modelSet d L.kind] (e (p x)).val] id := by
    rw [← map_nhds_subtype_val (e (p x))]
    apply eventually_map.mpr
    have hq : Tendsto e.symm (𝓝 (e (p x))) (𝓝 (p x)) := by
      simpa only [ContinuousAt,e.left_inv he'] using e.symm.continuousAt (e.map_source he')
    have hr : Tendsto (fun y => (τ x,e.symm y)) (𝓝 (e (p x))) (𝓝 (w x)) :=
      tendsto_const_nhds.prodMk_nhds hq
    filter_upwards [hr.eventually ea,(hH.1.1.continuousAt.tendsto.comp hr).eventually eb,
      e.open_target.mem_nhds (e.map_source he')] with y ay by' yy
    change A ((τ x).val,(e (e.symm y)).val) = (b (H (τ x,e.symm y))).val at ay
    rw [e.right_inv yy] at ay
    change B (b (H (τ x,e.symm y))).val = (e (G (H (τ x,e.symm y)))).val at by'
    change B (A ((τ x).val,y.val)) = y.val
    rw [ay,by',show G (H (τ x,e.symm y)) = e.symm y from hleft _,e.right_inv yy]
  obtain ⟨j,hj,ej,hj'⟩ := Radial.sliceInverse _ hd hf hm
    (uniqueDiffOn_modelSet _ _ _ (e (p x)).property) (e (p x)).property ee
  have hjp : ∀ᶠ y in 𝓝 x, j ((τ y).val,(e (p y)).val) =
      ((τ y).val,(e (G (H (w y)))).val) := by
    filter_upwards [cw.eventually ea,ch.eventually eb] with y ay by'
    rw [ej]
    exact Prod.ext rfl ((congrArg B ay).trans by')
  have hgp := Track.pushChart hG hp
  obtain ⟨T,hT,htx,C,hC,ec⟩ := hgp.2 e he (show G (H (w x)) ∈ e.source by rwa [h0])
  let l := fun y => (g y,C y)
  have hl : ContDiffOn ℝ ∞ l (U ∩ T) :=
    (hg.mono inter_subset_left).prodMk (hC.mono inter_subset_right)
  have el : ∀ᶠ y in 𝓝 x, l y.val = j ((τ y).val,(e (p y)).val) := by
    filter_upwards [eg,ec,hjp] with y ey ey' eh
    exact (Prod.ext ey ey').trans eh.symm
  have hce := continuous_subtype_val.continuousAt.comp ((e.continuousAt he').comp cp)
  have ht' := (continuous_subtype_val.continuousAt.comp ct).prodMk hce
  have hq : ambient Subtype.val s (e ∘ p) x := by
    refine ⟨_,hl.continuousOn.isOpen_inter_preimage (hu.inter hT) j.open_target,
      ⟨⟨hx,htx⟩,show l x.val ∈ j.target by rw [el.self_of_nhds]; exact j.map_source hj⟩,
      Prod.snd ∘ j.symm ∘ l,(hj'.comp (hl.mono inter_subset_left) (fun _ h => h.2)).snd,?_⟩
    filter_upwards [el,ht'.preimage_mem_nhds (j.open_source.mem_nhds hj)] with y ey hy'
    exact congrArg Prod.snd ((congrArg j.symm ey).trans (j.left_inv hy'))
  apply CollarComparison.charts_congr
    (CollarComparison.chart_symm_plot (R := L.smooth) he hq (e.map_source he'))
  filter_upwards [cp.preimage_mem_nhds (e.open_source.mem_nhds he')] with y hy'
  exact e.left_inv hy'

variable {m : ℕ} {W : Body.{u} m}

theorem smooth_of_preserves {e : W.X ≃ₜ W.X}
    (h : Preserves (charts W.smooth) (charts W.smooth) e) :
    IsSmooth W.smooth W.smooth e := by
  intro y
  refine ⟨e.continuous.continuousAt,?_⟩
  intro a ha b hb hy hz
  have hp := CollarComparison.chart_symm_identity_plot (R := W.smooth) ha (a.map_source hy)
  have hq := (h _ _ _ _ _ rfl).mp hp
  obtain ⟨U,ho,hu,G,hG,eg⟩ := hq.2 b hb (by rwa [Function.comp_apply,a.left_inv hy])
  refine ⟨U,ho,hu,G,hG,?_⟩
  filter_upwards [(a.continuousAt hy).eventually eg,a.open_source.mem_nhds hy] with z ez hz'
  change G (a z).val = (b (e (a.symm (a z)))).val at ez
  rwa [a.left_inv hz'] at ez

theorem smooth_equiv {e : W.X ≃ₜ W.X}
    (h : Preserves (charts W.smooth) (charts W.smooth) e) :
    IsDiffeomorphism W.smooth W.smooth e ∧
    ∀ x, e x ∈ boundary W.smooth ↔ x ∈ boundary W.smooth := by
  have h₁ := smooth_of_preserves h
  have h₂ := smooth_of_preserves h.inv
  exact ⟨⟨h₁,e.symm,h₂,e.symm_apply_apply,e.apply_symm_apply⟩,
    diffeomorph_boundary_iff W.smooth W.smooth ⟨e.toEquiv,h₁,h₂⟩⟩

theorem endMap (hH : IsAmbientIsotopy L.smooth H) :
    ∃ e : L.X ≃ₜ L.X, (∀ x, e x = H (1,x)) ∧
      Preserves (charts L.smooth) (charts L.smooth) e := by
  obtain ⟨hf,g,hg,hl,hr⟩ := hH.2.1 1
  let e : L.X ≃ₜ L.X :=
    { toFun := fun x => H (1,x)
      invFun := g
      left_inv := hl
      right_inv := hr
      continuous_toFun := continuous_iff_continuousAt.mpr fun x => (hf x).1
      continuous_invFun := continuous_iff_continuousAt.mpr fun x => (hg x).1 }
  refine ⟨e,fun _ => rfl,fun _ n s f x _ => ⟨fun h => Track.pushChart hf h,?_⟩⟩
  intro hp
  exact CollarComparison.charts_congr (Track.pushChart hg hp)
    (Eventually.of_forall (fun y => hl (f y)))

variable {I : Set ℝ} {j : L.X × I → W.X} {χ : ℝ → unitInterval}

theorem lift_preserves (hj : openProduct (pair (charts L.smooth) (ambient Subtype.val))
    (charts W.smooth) j) (hH : IsAmbientIsotopy L.smooth H)
    (hc : ContDiff ℝ ∞ (fun r => (χ r).val))
    (E : W.X ≃ₜ W.X)
    (he : ∀ y r, E (j (y,r)) = j (H (χ r.val,y),r))
    (ho : ∀ z, z ∉ range j → E =ᶠ[𝓝 z] id) :
    Preserves (charts W.smooth) (charts W.smooth) E := by
  classical
  intro z n s f x ex
  subst z
  have back : ContinuousAt (E ∘ f) x → ContinuousAt f x :=
    E.isEmbedding.continuousAt_iff.mpr
  by_cases hz : f x ∈ range j
  · obtain ⟨p,hp⟩ := hz
    let _ : Nonempty (L.X × I) := ⟨p⟩
    let a := Function.invFun j ∘ f
    let b := fun y => (H (χ (a y).2.val,(a y).1),(a y).2)
    have eq (cf : ContinuousAt f x) : j ∘ a =ᶠ[𝓝 x] f := by
      filter_upwards [cf.preimage_mem_nhds (hj.1.isOpen_range.mem_nhds
        (show f x ∈ range j from ⟨p,hp⟩))] with y hy
      exact Function.invFun_eq hy
    have aux (cf : ContinuousAt f x) :
        charts W.smooth s f x ↔ charts W.smooth s (E ∘ f) x := by
      have ca := hj.1.isEmbedding.continuousAt_iff.mpr (cf.congr (eq cf).symm)
      have eb : j ∘ b =ᶠ[𝓝 x] E ∘ f := by
        filter_upwards [eq cf] with y ey
        exact (he (a y).1 (a y).2).symm.trans (congrArg E ey)
      have iff' {l r : s → W.X} (e : l =ᶠ[𝓝 x] r) :
          charts W.smooth s l x ↔ charts W.smooth s r x :=
        ⟨fun h => CollarComparison.charts_congr h e,fun h => CollarComparison.charts_congr h e.symm⟩
      rw [← iff' (eq cf),← iff' eb]
      refine (hj.2 _ n s a x rfl).symm.trans (Iff.trans ?_ (hj.2 _ n s b x rfl))
      have step (h : ambient Subtype.val s (Prod.snd ∘ a) x) :
          charts L.smooth s (Prod.fst ∘ a) x ↔ charts L.smooth s (Prod.fst ∘ b) x :=
        variableTime hH (τ := fun y => χ (a y).2.val)
          (Radial.ambient_comp h isOpen_univ (mem_univ _) hc.contDiffOn) ca.fst
      exact ⟨fun h => ⟨(step h.2).mp h.1,h.2⟩,fun h => ⟨(step h.2).mpr h.1,h.2⟩⟩
    exact ⟨fun h => (aux h.1).mp h,fun h => (aux (back h.1)).mpr h⟩
  have eq (cf : ContinuousAt f x) : E ∘ f =ᶠ[𝓝 x] f := cf.eventually (ho _ hz)
  exact ⟨fun h => CollarComparison.charts_congr h (eq h.1).symm,
    fun h => CollarComparison.charts_congr h (eq (back h.1))⟩

theorem lift_homeo [CompactSpace W.X]
    (hj : openProduct (pair (charts L.smooth) (ambient Subtype.val)) (charts W.smooth) j)
    (hH : IsAmbientIsotopy L.smooth H) (hc : ContDiff ℝ ∞ (fun r => (χ r).val))
    (F : Equiv.Perm W.X)
    (he : ∀ y r, F (j (y,r)) = j (H (χ r.val,y),r))
    (ho : ∀ z, z ∉ range j → F =ᶠ[𝓝 z] id) :
    ∃ E : W.X ≃ₜ W.X, ⇑E = ⇑F ∧ Preserves (charts W.smooth) (charts W.smooth) E := by
  let : T2Space W.X := W.smooth.topologicalManifold.hausdorff
  have cf : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases h : z ∈ range j
    · obtain ⟨p,rfl⟩ := h
      apply hj.1.continuousAt_iff.mp
      have cχ : Continuous χ := IsEmbedding.subtypeVal.continuous_iff.mpr hc.continuous
      rw [show F ∘ j = fun p : L.X × I => j (H (χ p.2.val,p.1),p.2) from
        funext fun p => he p.1 p.2]
      exact (hj.1.continuous.comp ((hH.1.1.comp
        ((cχ.comp continuous_snd.subtype_val).prodMk continuous_fst)).prodMk
          continuous_snd)).continuousAt
    exact continuousAt_id.congr (ho _ h).symm
  exact ⟨cf.homeoOfEquivCompactToT2,rfl,lift_preserves hj hH hc cf.homeoOfEquivCompactToT2 he ho⟩

theorem off_collar {A : Closed.{u} d} {C : Cobordism A L} (c : Collared C)
    (hH : IsAmbientIsotopy L.smooth H) {r : ℝ} (hr : r < c.right.width)
    (h0 : ∀ s ≥ r, χ s = 0)
    {F : Equiv.Perm C.W.X}
    (he : ∀ y t, F (c.right.j (y,t)) = c.right.j (H (χ t.val,y),t))
    (ho : ∀ z, z ∉ range c.right.j → F z = z) :
    ∀ z, z ∉ range c.right.j → F =ᶠ[𝓝 z] id := by
  let : CompactSpace L.X := L.closed.1
  let : T2Space C.W.X := C.W.smooth.topologicalManifold.hausdorff
  let i := fun p : L.X × Icc (0:ℝ) r =>
    c.right.j (p.1,⟨p.2.val,p.2.property.1,p.2.property.2.trans_lt hr⟩)
  have ci : Continuous i := c.right.product.1.continuous.comp (by fun_prop)
  intro z hz
  have hn : z ∉ range i := fun ⟨p,hp⟩ => hz ⟨_,hp⟩
  filter_upwards [(isCompact_range ci).isClosed.isOpen_compl.mem_nhds hn] with w hw
  by_cases hm : w ∈ range c.right.j
  · obtain ⟨⟨y,t⟩,rfl⟩ := hm
    have ht : r ≤ t.val := le_of_not_gt fun h => hw ⟨(y,⟨t.val,t.property.1,h.le⟩),rfl⟩
    rw [he,h0 _ ht,hH.2.2]; rfl
  exact ho w hm

theorem identity (W : Body.{u} m) : IsDiffeomorphism W.smooth W.smooth id :=
  ⟨CollarComparison.smoothId W,id,CollarComparison.smoothId W,fun _ => rfl,fun _ => rfl⟩
end CollarLift

open CollarLift

theorem transportAttachment_conditional : transportType.{u} := by
  intro d k q A L M C D c a b S hi H hH R h
  let : CompactSpace C.W.X := C.compact
  obtain ⟨F,χ,r,δ,hχ,hδ,hdr,hr,h1,h0,hj,hout,hfix⟩ := lift c hH
  obtain ⟨E,hE,hp⟩ := lift_homeo c.right.product hH hχ F hj
    (off_collar c hH hr h0 hj hout)
  obtain ⟨e,ee,hs⟩ := endMap hH
  have top (x) : E (C.outgoing.map x) = C.outgoing.map (e x) := by
    have t := hj x ⟨0,le_rfl,c.right.pos⟩
    rw [c.right.base,show χ (0:ℝ) = 1 from h1 0 hδ.le,c.right.base] at t
    rw [hE,ee]; exact t
  obtain ⟨T,hT,hR⟩ := Remark.step R e (a := a) (b := b)
    (fun p => (ee _).trans (h p)) hs E hp (smooth_equiv hp).2 top S
  refine ⟨E,χ,r,δ,M,D,T,id,id,(smooth_equiv hp).1,hχ,hδ,hdr,hr,h1,h0,
    by rw [hE]; exact hj,by rw [hE]; exact hout,by rw [hE]; exact hfix,?_,
    identity D.W,identity M.toBody,rfl,?_,?_⟩
  · rw [← hi,hT]
    funext x
    obtain ⟨ε,hε,hx⟩ := hfix
    have t := hx x ⟨0,le_rfl,c.left.pos⟩ hε
    rw [c.left.base] at t
    have eq : E (C.incoming.map x) = C.incoming.map x := by rw [hE]; exact t
    exact congrArg S.glue.old (show E.symm (C.incoming.map x) = C.incoming.map x by
      apply E.injective; rw [Homeomorph.apply_symm_apply,eq])
  · rw [hT,Function.comp_assoc,Homeomorph.symm_comp_self]; rfl
  rw [hR,Function.comp_assoc,Homeomorph.symm_comp_self]; rfl

theorem traceAttachment_conditional : AttachTransport.traceType.{u} := by
  intro d k q L M C a ha T b R h
  obtain ⟨H,_,hH,_,_,_,he⟩ := extendAttachment_conditional a ha univ isOpen_univ
    (fun _ _ => mem_univ _)
  obtain ⟨e,ee,hs⟩ := endMap hH
  obtain ⟨χ,r,δ,hχ,hδ,hdr,hr,h1,h0⟩ := cutoff (show (0:ℝ) < 1 by norm_num)
  let ψ := fun s : ℝ => χ (1-s)
  have hψ : ContDiff ℝ ∞ (fun s => (ψ s).val) := hχ.comp (contDiff_const.sub contDiff_id)
  have hψ1 : ψ 1 = 1 := h1 _ (by linarith)
  have hψ0 (s : ℝ) (hs' : s < 1-r) : ψ s = 0 := h0 _ (by linarith)
  choose G hG using fun t => (hH.2.1 t).2
  let u : Equiv.Perm (L.X × unitInterval) :=
    { toFun := fun p => (H (ψ p.2.val,p.1),p.2)
      invFun := fun p => (G (ψ p.2.val) p.1,p.2)
      left_inv := fun p => Prod.ext ((hG _).2.1 p.1) rfl
      right_inv := fun p => Prod.ext ((hG _).2.2 p.1) rfl }
  let j := Equiv.ofBijective T.parametrization ⟨T.product.1.1.injective,T.product.2⟩
  let F := j.symm.trans (u.trans j)
  have hj (y : L.X) (s : unitInterval) :
      F (T.parametrization (y,s)) = T.parametrization (H (ψ s.val,y),s) :=
    congrArg (j ∘ u) (j.symm_apply_apply (y,s))
  let : CompactSpace L.X := L.closed.1
  let : CompactSpace T.cylinder.X :=
    T.product.2.compactSpace T.product.1.1.continuous
  obtain ⟨E,hE,hp⟩ := lift_homeo T.product.1 hH hψ F hj
    (fun z hz => (hz (T.product.2 z)).elim)
  have top (x) : E (T.top.map x) = T.top.map (e x) := by
    rw [hE,T.level,hj,T.level,ee,show ψ (1:unitInterval).val = 1 from hψ1]
  have eq (p) : e ((a 0).a p) = b.a (R.foot p) := (ee _).trans ((he 1 p).trans (h p))
  obtain ⟨B,hB,hR⟩ := Remark.step R e eq hs E hp (smooth_equiv hp).2 top T.step
  have bot (x) (s : unitInterval) (hx : s.val < 1-r) :
      B.glue.old (T.parametrization (x,s)) = T.step.glue.old (T.parametrization (x,s)) := by
    rw [hB,Function.comp_apply]
    apply congrArg T.step.glue.old
    apply E.injective
    rw [Homeomorph.apply_symm_apply,hE,hj,hψ0 _ hx,hH.2.2]
  refine ⟨M,C,{ T with step := B, bottom := fun x =>
      (bot x 0 (show (0:ℝ) < 1-r by linarith)).trans (T.bottom x) },
    id,id,identity C.W,identity M.toBody,rfl,?_,1-r,by linarith,
    fun x s hx => (bot x s hx).symm⟩
  change id ∘ T.step.glue.block = B.glue.block ∘ R.block
  rw [hR,Function.comp_assoc,Homeomorph.symm_comp_self]; rfl

end JointTopology.Surgery

theorem _root_.«JointTopology».«Surgery».«extendAttachment» : _root_.«JointTopology».«AttachTransport».«extendType» :=
  @_root_.«JointTopology».«Surgery».«extendAttachment_conditional»
theorem _root_.«JointTopology».«Surgery».«radialAttachment» : _root_.«JointTopology».«AttachTransport».«radialType» :=
  @_root_.«JointTopology».«Surgery».«radialAttachment_conditional»
theorem _root_.«JointTopology».«Surgery».«shrinkAttachment» : _root_.«JointTopology».«AttachTransport».«shrinkType» :=
  @_root_.«JointTopology».«Surgery».«shrinkAttachment_conditional»
theorem _root_.«JointTopology».«Surgery».«traceAttachment» : _root_.«JointTopology».«AttachTransport».«traceType» :=
  @_root_.«JointTopology».«Surgery».«traceAttachment_conditional»
theorem _root_.«JointTopology».«Surgery».«transportAttachment» : _root_.«JointTopology».«AttachTransport».«transportType» :=
  @_root_.«JointTopology».«Surgery».«transportAttachment_conditional»
