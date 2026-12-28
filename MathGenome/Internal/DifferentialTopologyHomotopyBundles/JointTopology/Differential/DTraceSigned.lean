import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceReduction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceSigned
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace JointTopology.TraceCompare
open HandleData SmoothManifolds Set Filter Topology Function
universe u v
variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
namespace FaceExtension
open CollarComparison
open scoped ContDiff

variable {d : ℕ}
abbrev E (d : ℕ) := ModelData.Euclidean (d+1)
abbrev last (d : ℕ) := Fin.last d
def inward (d : ℕ) : E d := Pi.single (last d) 1

/-- A full smooth germ fixing the face pointwise and taking inward
velocities to inward velocities. -/
def Positive (F : E d → E d) (p : E d) : Prop :=
  Nice F p ∧ p (last d) = 0 ∧
    (∀ᶠ x in 𝓝 p, x (last d) = 0 → F x = x) ∧
    0 < fderiv ℝ F p (inward d) (last d)

variable {F : E d → E d} {p : E d}

theorem Positive.fixed (h : Positive F p) : F p = p := h.2.2.1.self_of_nhds h.2.1

theorem Positive.bij (h : Positive F p) : Bijective (fderiv ℝ F p) := by
  let L : E d →L[ℝ] ℝ := ContinuousLinearMap.proj (last d)
  apply transverse_bijective h.1.diff.hasFDerivAt h.2.1 h.2.2.1
    L.hasFDerivAt (Eventually.of_forall fun _ hx => hx) (v := inward d)
  exact h.2.2.2.ne'

theorem Positive.near (h : Positive F p) :
    ∀ᶠ y in 𝓝 p, y (last d) = 0 → Positive F y := by
  obtain ⟨U,ho,hu,hf⟩ := h.1
  have c := ((hf.continuousOn_fderiv_of_isOpen ho (by simp)).continuousAt
    (ho.mem_nhds hu)).clm_apply (continuousAt_const (y := inward d))
  have c' := (continuous_apply (last d)).continuousAt.comp c
  filter_upwards [h.1.near,eventually_eventually_nhds.mpr h.2.2.1,
    c'.eventually (Ioi_mem_nhds h.2.2.2)] with y hy he hd
  exact fun hz => ⟨hy,hz,he,hd⟩

def blend (F : E d → E d) (ρ : E d → ℝ) (x : E d) := x + ρ x • (F x - x)

theorem Positive.blend {ρ : E d → ℝ} (h : Positive F p)
    (hs : Nice ρ p) (hb : ρ p ∈ Icc (0:ℝ) 1) :
    Positive (blend F ρ) p := by
  have dF := h.1.diff.hasFDerivAt
  have di := hasFDerivAt_id (𝕜 := ℝ) p
  have he := di.add (hs.diff.hasFDerivAt.smul (dF.sub di))
  change HasFDerivAt (FaceExtension.blend F ρ) _ p at he
  refine ⟨?_,h.2.1,?_,?_⟩
  · obtain ⟨U,ho,hu,hF⟩ := h.1
    obtain ⟨V,vo,hv,hρ⟩ := hs
    exact ⟨U ∩ V,ho.inter vo,⟨hu,hv⟩,contDiffOn_id.add
      ((hρ.mono inter_subset_right).smul ((hF.mono inter_subset_left).sub contDiffOn_id))⟩
  · filter_upwards [h.2.2.1] with y hy
    intro hz
    simp [FaceExtension.blend,hy hz]
  · rw [he.fderiv]
    simp [h.fixed,inward]
    have pos := h.2.2.2
    unfold inward at pos
    rcases eq_or_lt_of_le hb.1 with h0|h0
    · rw [← h0]; norm_num
    · nlinarith [mul_pos h0 pos,hb.2]

def deform (F : E d → E d) (z : ℝ × E d) := z.2 + z.1 • (F z.2 - z.2)

theorem Positive.path_nice (h : Positive F p) (t : ℝ) :
    Nice (deform F) (t,p) := by
  obtain ⟨U,ho,hu,hF⟩ := h.1
  exact ⟨Prod.snd ⁻¹' U,ho.preimage continuous_snd,hu,
    contDiffOn_snd.add (contDiffOn_fst.smul
      ((hF.comp contDiffOn_snd (fun _ h => h)).sub contDiffOn_snd))⟩

theorem sign_near {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (height g : X → ℝ) {z v : X} (ch : Continuous height) (hz : height z = 0)
    (line : ∀ y t, height (y + t • v) = height y + t)
    (hg : ∀ᶠ y in 𝓝 z, (height y = 0 → g y = 0) ∧
      ∃ b : ℝ, 0 < b ∧ HasDerivAt (fun t : ℝ => g (y + t • v)) b 0) :
    ∀ᶠ y in 𝓝 z, 0 ≤ g y ↔ 0 ≤ height y := by
  have c : Tendsto (fun a : X × ℝ => a.1 + a.2 • v) (𝓝 (z,0)) (𝓝 z) := by
    simpa using (show Continuous (fun a : X × ℝ => a.1 + a.2 • v) by fun_prop).tendsto (z,0)
  obtain ⟨A,ha,B,hb,sub⟩ := mem_nhds_prod_iff.mp (c.eventually hg)
  obtain ⟨r,hr,hb'⟩ := Metric.mem_nhds_iff.mp hb
  have h0 : (0:ℝ) ∈ Ioo (-r) r := ⟨by linarith,hr⟩
  have hn : ∀ᶠ y in 𝓝 z, -height y ∈ Ioo (-r) r :=
    ch.neg.continuousAt.eventually (isOpen_Ioo.eventually_mem (by simpa [hz] using h0))
  filter_upwards [ha,hn] with y hy ht
  have mem (t : ℝ) (h : t ∈ Ioo (-r) r) :=
    sub (show (y,t) ∈ A ×ˢ B from ⟨hy,hb' (by simpa [Metric.mem_ball,Real.dist_eq,abs_lt] using h)⟩)
  let l := fun t : ℝ => g (y + t • v)
  have der (t : ℝ) (h : t ∈ Ioo (-r) r) : ∃ b : ℝ, 0 < b ∧ HasDerivAt l b t := by
    obtain ⟨b,hp,hd⟩ := (mem t h).2
    change HasDerivAt (fun s : ℝ => g (y + t • v + s • v)) b 0 at hd
    rw [← sub_self t] at hd
    have he := hd.comp t (h := fun x => x - t) ((hasDerivAt_id' t).sub_const t)
    refine ⟨b,hp,?_⟩
    simpa [comp_def,l,add_assoc,← add_smul] using he
  have mono : StrictMonoOn l (Ioo (-r) r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · intro t h; obtain ⟨_,_,hd⟩ := der t h; exact hd.continuousAt.continuousWithinAt
    · intro t h; obtain ⟨_,hp,hd⟩ := der t (interior_subset h); rwa [hd.deriv]
  have he : l (-height y) = 0 := (mem _ ht).1 (by
    change height (y + (-height y) • v) = 0
    rw [line,add_neg_cancel])
  have H := mono.le_iff_le ht h0
  rw [he] at H
  simpa [l] using H

theorem Positive.path_sign (h : Positive F p) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ᶠ z in 𝓝 (t,p), 0 ≤ deform F z (last d) ↔ 0 ≤ z.2 (last d) := by
  obtain ⟨U,ho,hu,hf⟩ := h.path_nice t
  have pre : ∀ᶠ z in 𝓝 (t,p), 0 ≤ deform F z (last d) ↔ 0 ≤ z.2 (last d) := by
    have dpos : 0 < fderiv ℝ (fun x => deform F (t,x)) p (inward d) (last d) :=
      (h.blend (ρ := fun _ => t) (Nice.of_global contDiff_const) ht).2.2.2
    have c := ((hf.continuousOn_fderiv_of_isOpen ho (by simp)).continuousAt
      (ho.mem_nhds hu)).clm_apply (continuousAt_const (y := ((0:ℝ),inward d)))
    have c' := (continuous_apply (last d)).continuousAt.comp c
    have der := (h.path_nice t).diff.hasFDerivAt.comp p
      ((hasFDerivAt_const t p (𝕜 := ℝ)).prodMk (hasFDerivAt_id p))
    change 0 < fderiv ℝ (deform F ∘ Prod.mk t) p (inward d) (last d) at dpos
    rw [der.fderiv] at dpos
    change 0 < fderiv ℝ (deform F) (t,p) (0,inward d) (last d) at dpos
    apply sign_near (fun z : ℝ × E d => z.2 (last d)) (fun z => deform F z (last d))
      (v := ((0:ℝ),inward d)) (by fun_prop) h.2.1
    · intro z a
      simp [inward]
    · filter_upwards [(h.path_nice t).near,continuous_snd.continuousAt.eventually h.2.2.1,
        c'.eventually (Ioi_mem_nhds dpos)] with z hn hz hp
      refine ⟨fun he => ?_,_,hp,?_⟩
      · simp [deform,hz he,he]
      · have dl : HasDerivAt (fun a : ℝ => z + a • ((0:ℝ),inward d)) ((0:ℝ),inward d) 0 := by
          simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const ((0:ℝ),inward d)).const_add z)
        have df := hn.diff.hasFDerivAt
        have eq : (fun a : ℝ => z + a • ((0:ℝ),inward d)) 0 = z := by simp
        exact ((ContinuousLinearMap.proj (last d) : E d →L[ℝ] ℝ).hasFDerivAt.comp _
          (show HasFDerivAt (deform F) (fderiv ℝ (deform F) z)
            ((fun a : ℝ => z + a • ((0:ℝ),inward d)) 0) by rw [eq]; exact df)).comp_hasDerivAt 0 dl
  exact pre

variable {M : Body.{u} (d+1)}
  {j : ModelData.ModelChart (d+1) M.kind M.X}

open Classical in
def inChart (j : ModelData.ModelChart (d+1) M.kind M.X)
    (F : E d → E d) (x : M.X) : M.X :=
  if h : F (j x).val ∈ modelSet (d+1) M.kind then
    j.symm ⟨F (j x).val,h⟩
  else x

theorem inChart_id {y : M.X} (hy : y ∈ j.source) (he : F (j y).val = (j y).val) :
    inChart (M := M) j F y = y := by
  have hm : F (j y).val ∈ modelSet (d+1) M.kind := he.symm ▸ (j y).property
  unfold inChart
  rw [dite_eq_left hm,show (⟨F (j y).val,hm⟩ : ModelData.ModelSpace (d+1) M.kind)
    = j y from Subtype.ext he,j.left_inv hy]

theorem regular_fixed {H : ℝ → M.X → M.X} {t : ℝ} {y : M.X}
    (h : ∀ᶠ z in 𝓝 y, ∀ s, H s z = z) :
    ∀ᶠ z in 𝓝 y, RegularAt M H t z := by
  obtain ⟨e,he,hy⟩ := M.smooth.smoothStructure.property.1.1 y
  apply regular_near (F := Prod.snd) he
  · refine ⟨hy,Nice.of_global contDiff_snd,?_⟩
    filter_upwards [continuous_snd.continuousAt.eventually h,
      continuous_snd.continuousAt (e.open_source.mem_nhds hy)] with z hz hm
    rw [hz]
    exact ⟨hm,rfl⟩
  · change Bijective (fderiv ℝ id (e y).val)
    rw [fderiv_id]
    exact bijective_id
  · exact Eventually.of_forall fun _ => Iff.rfl

theorem represent_chart (hk : M.kind = ModelKind.halfSpace)
    {H : ℝ → M.X → M.X}
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {y : M.X} (hy : y ∈ j.source)
    (h : Positive F (j y).val)
    (eq : ∀ᶠ w in 𝓝 y, ∀ s, H s w = inChart (M := M) j (fun x => deform F (s,x)) w) :
    Represents j H (deform F) t y := by
  have hs : ∀ᶠ z in 𝓝 (t,(j y).val),
      deform F z ∈ modelSet (d+1) M.kind ↔ z.2 ∈ modelSet (d+1) M.kind := by
    have me : modelSet (d+1) M.kind = halfSpaceSet (d+1) := by rw [hk]; rfl
    simp only [me]
    exact h.path_sign ht
  refine ⟨hy,h.path_nice t,?_⟩
  obtain ⟨V,ho,hV⟩ := isOpen_induced_iff.mp j.open_target
  have hv : deform F (t,(j y).val) ∈ V := by
    have hm := j.map_source hy
    rw [← hV] at hm
    simpa [deform,h.fixed] using hm
  have cc := coord_cont (t := t) hy
  have hn := (h.path_nice t).diff.continuousAt.preimage_mem_nhds (ho.mem_nhds hv)
  filter_upwards [continuous_snd.continuousAt.eventually eq,
    cc.eventually hs,cc.preimage_mem_nhds hn] with z ez hz hu
  have hm := hz.mpr (j z.2).property
  let w : ModelData.ModelSpace (d+1) M.kind := ⟨deform F (CollarComparison.coord j z),hm⟩
  have hw : w ∈ j.target := by rw [← hV]; exact hu
  rw [ez]
  have ew : inChart (M := M) j (fun x => deform F (z.1,x)) z.2 = j.symm w :=
    dite_eq_left hm
  rw [ew,j.right_inv hw]
  exact ⟨j.map_target hw,rfl⟩

theorem regular_chart (hk : M.kind = ModelKind.halfSpace)
    (hj : j ∈ M.smooth.smoothStructure.val) {H : ℝ → M.X → M.X}
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {y : M.X} (hy : y ∈ j.source)
    (h : Positive F (j y).val)
    (eq : ∀ᶠ w in 𝓝 y, ∀ s, H s w = inChart (M := M) j (fun x => deform F (s,x)) w) :
    ∀ᶠ z in 𝓝 y, RegularAt M H t z := by
  have hs : ∀ᶠ z in 𝓝 (t,(j y).val),
      deform F z ∈ modelSet (d+1) M.kind ↔ z.2 ∈ modelSet (d+1) M.kind := by
    have me : modelSet (d+1) M.kind = halfSpaceSet (d+1) := by rw [hk]; rfl
    simp only [me]
    exact h.path_sign ht
  exact regular_near hj (represent_chart hk ht hy h eq)
    (h.blend (ρ := fun _ => t) (Nice.of_global contDiff_const) ht).bij hs

/-- Extend a face-fixing germ on a single patch, interpolating to the identity
on the rest of the face. On the protected compact set P we retain the identity
as a germ, including at interior points. -/
theorem extend [CompactSpace M.X] (hk : M.kind = ModelKind.halfSpace)
    (hj : j ∈ M.smooth.smoothStructure.val)
    {P U K : Set M.X} (hp : IsCompact P) (hu : IsOpen U) (hjU : U ⊆ j.source)
    (away : Disjoint P U) (hc : IsCompact K) (hku : K ⊆ U)
    (hF : ∀ y ∈ U, y ∈ boundary M.smooth → Positive F (j y).val) :
    ∃ G : M.X → M.X, IsDiffeomorphism M.smooth M.smooth G ∧
      EqOn G id (boundary M.smooth) ∧ (∀ p ∈ P, G =ᶠ[𝓝 p] id) ∧
      (∀ y ∈ boundary M.smooth, y ∉ U → G =ᶠ[𝓝 y] id) ∧
      (∀ y ∈ boundary M.smooth, y ∈ U → ∃ ρ : E d → ℝ,
        Nice ρ (j y).val ∧ ρ (j y).val ∈ Icc (0:ℝ) 1 ∧
          ∀ᶠ w in 𝓝 y, G w ∈ j.source ∧ (j (G w)).val = blend F ρ (j w).val) ∧
      (∀ y ∈ boundary M.smooth, y ∈ K →
          ∀ᶠ w in 𝓝 y, G w ∈ j.source ∧ (j (G w)).val = F (j w).val) := by
  classical
  let := M.smooth.topologicalManifold.hausdorff
  obtain ⟨η,hη,hcη,hs,V,vo,kv,hv⟩ := Differential.fixedCutoff M.smooth K U hc hu hku
  let χ := fun w => (η w).val
  let L := boundary M.smooth ∪ P
  have hL : IsCompact L := (isClosed_intrinsicBoundary M.smooth).isCompact.union hp
  let H : ℝ → M.X → M.X := fun s w =>
    if w ∈ j.source then inChart (M := M) j (fun x =>
      deform (blend F (fun _ => χ w)) (s,x)) w else w
  have eq (y : M.X) (hy : y ∈ U) : ∃ ρ : E d → ℝ,
      Nice ρ (j y).val ∧ (∀ᶠ w in 𝓝 y, ρ (j w).val = χ w) ∧
      ∀ᶠ w in 𝓝 y, ∀ s, H s w =
        inChart (M := M) j (fun x => deform (blend F ρ) (s,x)) w := by
    obtain ⟨ρ,hr,he⟩ := cutoff_nice hj hη (hjU hy)
    refine ⟨ρ,hr,he,?_⟩
    filter_upwards [he,j.open_source.mem_nhds (hjU hy)] with w hw hjs
    intro s
    unfold H
    rw [ite_eq_left hjs]
    let ψ : E d → M.X := fun v => inChart (M := M) j (fun _ => v) w
    exact congrArg ψ (show deform (blend F (fun _ => χ w)) (s,(j w).val) =
      deform (blend F ρ) (s,(j w).val) by simp only [deform,blend,hw,χ])
  have outside (y) (hy : y ∉ U) : ∀ᶠ w in 𝓝 y, ∀ s, H s w = w := by
    filter_upwards [hcη.isClosed.isOpen_compl.mem_nhds (show y ∉ tsupport χ from
      fun h => hy (hs h))] with w hw
    have hz : χ w = 0 := by
      by_contra h
      exact hw (subset_closure (show w ∈ support χ from h))
    intro s
    by_cases h : w ∈ j.source
    · rw [show H s w = _ from ite_eq_left h]
      apply inChart_id h
      simp [deform,blend,hz]
    · exact ite_eq_right h
  have H0 : H 0 = id := by
    funext w
    by_cases h : w ∈ j.source
    · unfold H
      rw [ite_eq_left h]
      exact inChart_id h (by simp [deform])
    · exact ite_eq_right h
  have bd (y) (hy : y ∈ L) (hu : y ∈ U) : y ∈ boundary M.smooth :=
    hy.resolve_right (fun h => disjoint_left.mp away h hu)
  have fixed (s) : EqOn (H s) id L := by
    intro y hy
    by_cases h : y ∈ U
    · obtain ⟨ρ,_,_,e⟩ := eq y h
      rw [e.self_of_nhds s]
      exact inChart_id (hjU h) (by simp [deform,blend,(hF y h (bd y hy h)).fixed])
    · exact (outside y h).self_of_nhds s
  have reg (t : unitInterval) (y) (hy : y ∈ L) : ∀ᶠ w in 𝓝 y, RegularAt M H t.val w := by
    by_cases h : y ∈ U
    · obtain ⟨ρ,hr,he,e⟩ := eq y h
      have hρ : ρ (j y).val ∈ Icc (0:ℝ) 1 := by rw [he.self_of_nhds]; exact (η y).property
      exact regular_chart hk hj t.property (hjU h) ((hF y h (bd y hy h)).blend hr hρ) e
    · exact regular_fixed (outside y h)
  obtain ⟨G,hG,_,gg⟩ := extendRegular H hL isOpen_univ
    (fun _ => subset_univ _) (fun t _ hx _ hy e => ((fixed t.val hx).symm.trans (e.trans (fixed t.val hy)))) reg
  rw [H0] at gg
  have near (y) (hy : y ∈ boundary M.smooth) (h : y ∈ U) :
      ∃ ρ : E d → ℝ, Nice ρ (j y).val ∧ ρ (j y).val ∈ Icc (0:ℝ) 1 ∧
        ∀ᶠ w in 𝓝 y, ρ (j w).val = χ w ∧ G w ∈ j.source ∧
          (j (G w)).val = blend F ρ (j w).val := by
    obtain ⟨ρ,hr,he,e⟩ := eq y h
    have hρ : ρ (j y).val ∈ Icc (0:ℝ) 1 := by rw [he.self_of_nhds]; exact (η y).property
    have hrep := represent_chart hk (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
      (hjU h) ((hF y h hy).blend hr hρ) e
    refine ⟨ρ,hr,hρ,?_⟩
    filter_upwards [he,gg y (.inl hy),hrep.slice] with w hw g h'
    change G w = H 1 w at g
    rw [g]
    exact ⟨hw,h'.1,by simpa [deform] using h'.2.symm⟩
  have unchanged (y) (hy : y ∈ L) (h : y ∉ U) : G =ᶠ[𝓝 y] id :=
    (gg y hy).trans ((outside y h).mono fun _ hw => hw 1)
  refine ⟨G,hG,fun y hy => (gg y (.inl hy)).eq_of_nhds.trans (fixed 1 (.inl hy)),
    fun y hy => unchanged y (.inr hy) (disjoint_left.mp away hy),
    fun y hy => unchanged y (.inl hy),?_,?_⟩
  · intro y hy h
    obtain ⟨ρ,hr,hρ,e⟩ := near y hy h
    exact ⟨ρ,hr,hρ,e.mono fun _ hw => hw.2⟩
  · intro y hy h
    obtain ⟨ρ,_,_,e⟩ := near y hy (hku h)
    filter_upwards [e,vo.mem_nhds (kv h)] with w hw hV
    exact ⟨hw.2.1,by rw [hw.2.2,blend,hw.1,show χ w = 1 from hv _ hV,one_smul,add_sub_cancel]⟩

end FaceExtension

namespace Resolution
open RimCollar
variable (S : Attachment W Y a)

namespace Signed
variable {X : Type} {T : Set ℝ}

def band (e : X → Wall k q) (T : Set ℝ) : Plots (X × T) :=
  ambient (fun p => ((e p.1).1.val,(e p.1).2.val,p.2.val))

/-- A single signed parameter and the two inward half parameters.
The test on the total space is needed only at height zero. -/
structure Patch (z : Wall k q) where
  X : Type
  [top : TopologicalSpace X]
  e : X → Wall k q
  emb : IsOpenEmbedding e
  hit : z ∈ range e
  r : ℝ
  hr : 0 < r
  j : X × Ioo (-r) r → Y.X
  l : X × Ico (0 : ℝ) r → W.X
  h : X × Ico (0 : ℝ) r → Handle k q
  je : IsOpenEmbedding j
  jm : ∀ p, p.2.val = 0 → matchesAt (band e (Ioo (-r) r)) (tests S.rounding id) j p
  le : openProduct (band e (Ico 0 r)) (charts W.smooth) l
  he : openProduct (band e (Ico 0 r)) (handlePlots k q) h
  zero : ∀ p, p.2.val = 0 → l p = a (e p.1) ∧ h p = wall (e p.1)
  glue : ∀ p t, p.2.val = t.val → j (p.1,t) = S.old (l p) ∧
        ∀ s, s.val = -t.val → j (p.1,s) = S.block (h p)

attribute [instance] Patch.top

theorem ordinary {z : Wall k q} (hz : S.old (a z) ∉ range (sharp S.rounding)) :
    Nonempty (Patch S z) := by
  have hn : S.old (a z) ∉ S.rounding.zone := by
    rw [sharp_range] at hz
    exact fun h => hz (image_subset_range _ _ h)
  obtain ⟨U,r,o,u,hr,_,j,l,h,hj,hl,hh,h0,g⟩ := S.glue z hn
  let := Y.smooth.topologicalManifold.hausdorff
  obtain ⟨b,hb,br⟩ := exists_between S.rounding.small
  let K := {p : angle S.rounding.radius | |p.val.1| ≤ b ∧ |p.val.2| ≤ b}
  let : CompactSpace (HandleData.Sphere k) := isCompact_iff_compactSpace.mp
    (by simpa [Metric.sphere] using! isCompact_sphere (0 : V k) 1)
  let : CompactSpace (HandleData.Sphere q) := isCompact_iff_compactSpace.mp
    (by simpa [Metric.sphere] using! isCompact_sphere (0 : V q) 1)
  have hc := (isCompact_univ.prod (Graph.compact_box br : IsCompact K)).image
    (sharp_open S.rounding).continuous
  let V := {w | S.old (a w) ∉ sharp S.rounding '' (univ ×ˢ K)}
  have hv : IsOpen V := hc.isClosed.isOpen_compl.preimage
    (S.oldEmb.continuous.comp S.foot.2.2.1.continuous)
  let i : ↥(U ∩ V) → U := fun w => ⟨w.val,w.property.1⟩
  have hi : IsOpenEmbedding i := (o.isOpenEmbedding_subtypeVal.of_comp_iff i).mp
    (o.inter hv).isOpenEmbedding_subtypeVal
  let m (T : Set ℝ) := Prod.map i (id : T → T)
  have hm (T : Set ℝ) : IsOpenEmbedding (m T) := hi.prodMap IsOpenEmbedding.id
  refine ⟨⟨↥(U ∩ V),Subtype.val,(o.inter hv).isOpenEmbedding_subtypeVal,
    ⟨⟨z,u,fun H => hz (image_subset_range _ _ H)⟩,rfl⟩,r,hr,
    j ∘ m _,l ∘ m _,h ∘ m _,hj.1.comp (hm _),?_,
    ⟨hl.1.comp (hm _),fun _ d D f x _ => hl.2 _ d D (m _ ∘ f) x rfl⟩,
    ⟨hh.1.comp (hm _),fun _ d D f x _ => hh.2 _ d D (m _ ∘ f) x rfl⟩,
    fun p => h0 (m _ p),fun p => g (m _ p)⟩⟩
  intro p hp d D f x ex
  refine (hj.2 _ d D (m _ ∘ f) x rfl).trans (off_support S.rounding hb ?_).symm
  let w : U × Ico (0:ℝ) r := (i p.1,⟨0,le_rfl,hr⟩)
  have eq : j (m _ p) = S.old (a p.1.val) :=
    (g w p.2 hp.symm).1.trans (congrArg S.old (h0 w rfl).1)
  simp only [comp_apply,ex,eq]
  rintro ⟨t,ht,et⟩
  exact p.1.property.2 ⟨t,⟨mem_univ _,ht.1.le,ht.2.le⟩,et⟩

abbrev Strip (k q : ℕ) (r : ℝ) := Rim k q × Ioo (0:ℝ) r
variable {r : ℝ}

def incl (p : Strip k q r) : Base k q r :=
  (p.1,⟨p.2.val,p.2.property.1.le,p.2.property.2⟩)

theorem incl_open : IsOpenEmbedding (@incl k q r) := by
  let i : Ioo (0:ℝ) r → Ico (0:ℝ) r := fun t => ⟨t.val,t.property.1.le,t.property.2⟩
  have h : IsOpenEmbedding i := by
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal,?_⟩
    rw [show range i = Subtype.val ⁻¹' Ioo (0:ℝ) r by
      ext t; exact ⟨by rintro ⟨x,rfl⟩; exact x.property, fun h => ⟨⟨t.val,h⟩,rfl⟩⟩]
    exact isOpen_Ioo.preimage continuous_subtype_val
  exact IsOpenEmbedding.id.prodMap h

def trace := foot S ∘ (incl (r := S.rounding.radius))

theorem split_plot {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {m : ℕ} {D : Set (ModelData.Euclidean m)} {x : D} (f : D → L) (g : D → M) :
    ambient id D (fun y => (f y,g y)) x ↔ ambient id D f x ∧ ambient id D g x := by
  constructor
  · rintro ⟨U,ho,hx,G,hG,he⟩
    exact ⟨⟨U,ho,hx,Prod.fst ∘ G,hG.fst,he.mono fun _ h => congrArg Prod.fst h⟩,
      ⟨U,ho,hx,Prod.snd ∘ G,hG.snd,he.mono fun _ h => congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨U,ho,hx,G,hG,e⟩,⟨V,vo,vx,H,hH,a⟩⟩
    refine ⟨U ∩ V,ho.inter vo,⟨hx,vx⟩,fun y => (G y,H y),
      (hG.mono inter_subset_left).prodMk (hH.mono inter_subset_right),?_⟩
    filter_upwards [e,a] with y hy ha
    exact Prod.ext hy ha

open scoped ContDiff

theorem strip_product {D : Set Plane} {σ : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ σ) (inv : Involutive σ)
    (hm : ∀ t ∈ T, ∀ v ∈ Ioo (0:ℝ) S.rounding.radius, (σ t,v) ∈ D)
    (hr : ∀ p ∈ D, 0 < p.2 → σ p.1 ∈ T ∧ p.2 < S.rounding.radius) :
    openProduct (band (trace S) T) (seamPlots k q D)
      (fun p => (p.1.1,⟨(σ p.2.val,p.1.2.val),hm _ p.2.property _ p.1.2.property⟩)) := by
  let J : Strip k q S.rounding.radius × T → Rim k q × D :=
    fun p => (p.1.1,⟨(σ p.2.val,p.1.2.val),hm _ p.2.property _ p.1.2.property⟩)
  constructor
  · let g : Rim k q × D → (Rim k q × ℝ) × ℝ :=
      fun p => ((p.1,p.2.val.2),σ p.2.val.1)
    have c := hs.continuous
    refine ⟨IsEmbedding.of_comp (g := g) (by fun_prop) (by unfold g; fun_prop) ?_,?_⟩
    · change IsEmbedding (g ∘ J)
      rw [show g ∘ J = Prod.map (Prod.map id Subtype.val) Subtype.val by
        ext p <;> simp [g,J,inv _]]
      exact (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).prodMap IsEmbedding.subtypeVal
    · change IsOpen (range J)
      rw [show range J = {p | 0 < p.2.val.2} by
        ext p
        constructor
        · rintro ⟨w,rfl⟩; exact w.1.2.property.1
        · intro h
          obtain ⟨ht,hv⟩ := hr _ p.2.property h
          exact ⟨((p.1,⟨_,h,hv⟩),⟨_,ht⟩),Prod.ext rfl (Subtype.ext (Prod.ext (inv _) rfl))⟩]
      exact isOpen_lt continuous_const (by fun_prop)
  intro _ m A f x _
  let b := fun y => incl (f y).1
  let t := fun y => (f y).2.val
  have ht : ambient id A (σ ∘ t) x ↔ ambient id A t x := by
    have go (l : A → ℝ) (h : ambient id A l x) : ambient id A (σ ∘ l) x := by
      obtain ⟨U,ho,hx,G,hG,e⟩ := h
      exact ⟨U,ho,hx,σ ∘ G,hs.comp_contDiffOn hG,e.mono fun _ he => congrArg σ he⟩
    exact ⟨fun h => by simpa only [← comp_assoc,inv.comp_self,id_comp] using go _ h,go _⟩
  have hb := (foot_product S).2 _ m A b x rfl
  let w := foot S ∘ b
  change ambient id A (fun y => ((w y).1.val,(w y).2.val,t y)) x ↔
    ambient id A (fun y => ((b y).1.1.val,(b y).1.2.val,σ (t y),(b y).2.val)) x
  change ambient id A (fun y => ((b y).1.1.val,(b y).1.2.val,(b y).2.val)) x ↔
    ambient id A (fun y => ((w y).1.val,(w y).2.val)) x at hb
  have hσ : ambient id A (fun y => σ (t y)) x ↔ ambient id A t x := ht
  simp only [split_plot] at hb ⊢
  rw [hσ]
  tauto

theorem composite {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {P : Plots X} {Q : Plots Y} {R : Plots Z} {i : X → Y} {j : Y → Z}
    (hi : openProduct P Q i) (hj : openProduct Q R j) : openProduct P R (j ∘ i) :=
  ⟨hj.1.comp hi.1,fun _ m D f x _ =>
    (hi.2 _ m D f x rfl).trans (hj.2 _ m D (i ∘ f) x rfl)⟩

theorem patch {δ : ℝ} (hd : 0 < δ) {z : Wall k q} (hz : z ∈ remaining S δ) :
    Nonempty (Patch S z) := by
  by_cases mem : S.old (a z) ∈ range (sharp S.rounding)
  case neg => exact ordinary S mem
  obtain ⟨p,hp⟩ := mem
  obtain ⟨b,eb,_,bv⟩ := foot_of_chart S p hp
  have hv := hd.trans_le (remaining_in_chart S hz hp).2
  have hit : z ∈ range (trace S) :=
    ⟨(b.1,⟨b.2.val,bv.symm ▸ hv,b.2.property.2⟩),eb⟩
  let r := S.rounding.radius
  have vabs (v : ℝ) (h : v ∈ Ioo 0 r) : |v| < r := by rw [abs_of_pos h.1]; exact h.2
  have j := composite (strip_product S (T := Ioo (-r) r) (D := angle r)
    contDiff_id (fun _ => rfl)
    (fun _ ht _ hv => ⟨⟨abs_lt.mpr ht,vabs _ hv⟩,.inr hv.1.le⟩)
    (fun _ hp _ => ⟨abs_lt.mp hp.1.1,(le_abs_self _).trans_lt hp.1.2⟩))
    (sharp_product S.rounding)
  have l := composite (strip_product S (T := Ico 0 r) (D := leftHalf r)
    contDiff_id (fun _ => rfl)
    (fun t ht _ hv => ⟨⟨by change |t| < r; rw [abs_of_nonneg ht.1]; exact ht.2,vabs _ hv⟩,ht.1⟩)
    (fun _ hp _ => ⟨⟨hp.2,(le_abs_self _).trans_lt hp.1.1⟩,(le_abs_self _).trans_lt hp.1.2⟩))
    S.rounding.leftProduct
  have h := composite (strip_product S (T := Ico 0 r) (D := quadrant r)
    (σ := fun t => -t) contDiff_id.neg neg_neg
    (fun t ht _ hv => ⟨⟨by rw [abs_neg,abs_of_nonneg ht.1]; exact ht.2,vabs _ hv⟩,
      neg_nonpos.mpr ht.1,hv.1.le⟩)
    (fun p hp _ => ⟨⟨neg_nonneg.mpr hp.2.1,by rw [← abs_of_nonpos hp.2.1]; exact hp.1.1⟩,
      (le_abs_self _).trans_lt hp.1.2⟩)) S.rounding.rightProduct
  refine ⟨⟨_,trace S,(foot_embedding S).comp incl_open,hit,r,
    S.rounding.pos.trans S.rounding.small,_,_,_,j.1,fun p _ => j.2 p,l,h,?_,?_⟩⟩
  · intro p hp
    constructor
    · refine Eq.trans ?_ (foot_left S (incl p.1)).symm
      apply congrArg S.rounding.left
      exact Prod.ext rfl (Subtype.ext (Prod.ext hp rfl))
    · refine Eq.trans ?_ (foot_right S (incl p.1)).symm
      apply congrArg S.rounding.right
      exact Prod.ext rfl (Subtype.ext (Prod.ext (show -p.2.val = 0 by rw [hp,neg_zero]) rfl))
  · intro p t ht
    constructor
    · refine Eq.trans ?_ (S.rounding.oldChart _).symm
      apply congrArg S.rounding.chart
      refine Prod.ext rfl ?_
      apply congrArg S.rounding.change
      exact Subtype.ext (Prod.ext ht.symm rfl)
    · intro s hs
      refine Eq.trans ?_ (S.rounding.blockChart _).symm
      apply congrArg S.rounding.chart
      refine Prod.ext rfl ?_
      apply congrArg S.rounding.change
      exact Subtype.ext (Prod.ext (hs.trans (congrArg Neg.neg ht.symm)) rfl)

def guardSet (β : ℝ) : Set W.X :=
  S.old ⁻¹' (sharp S.rounding '' (univ ×ˢ
    {p : angle S.rounding.radius | |p.val.1| ≤ β ∧ |p.val.2| ≤ β}))

theorem guard_compact [CompactSpace W.X] {β : ℝ} (hb : β < S.rounding.radius) :
    IsCompact (guardSet S β) := by
  let := Y.smooth.topologicalManifold.hausdorff
  have spheres (l : ℕ) : CompactSpace (HandleData.Sphere l) := isCompact_iff_compactSpace.mp
    (by simpa [Metric.sphere] using! isCompact_sphere (0 : V l) 1)
  let := spheres k
  let := spheres q
  exact (((isCompact_univ.prod (Graph.compact_box hb)).image
    (sharp_open S.rounding).continuous).isClosed.preimage S.oldEmb.continuous).isCompact

theorem guard_away {δ β : ℝ} (hb : β < δ) {z : Wall k q} (hz : z ∈ remaining S δ) :
    a z ∉ guardSet S β := by
  rintro ⟨p,⟨_,h₁,h₂⟩,he⟩
  exact hz ⟨p,⟨h₁.trans_lt hb,h₂.trans_lt hb⟩,he⟩

structure ChangeBase (W : Body.{u} n) where
  g : W.X ≃ₜ W.X
  smooth : ∀ y, matchesAt (charts W.smooth) (charts W.smooth) g y
  fixed : EqOn g id (boundary W.smooth)

theorem change_of_diffeo {G : W.X → W.X} (h : IsDiffeomorphism W.smooth W.smooth G)
    (hf : EqOn G id (boundary W.smooth)) : ∃ C : ChangeBase W, ⇑C.g = G := by
  obtain ⟨hg,H,hh,hl,hr⟩ := h
  let g : W.X ≃ₜ W.X := ⟨⟨G,H,hl,hr⟩,continuous_iff_continuousAt.mpr fun x => (hg x).1,
    continuous_iff_continuousAt.mpr fun x => (hh x).1⟩
  refine ⟨⟨g,?_,hf⟩,rfl⟩
  intro y m D f x hx
  refine ⟨Surgery.Track.pushChart hg,fun h => ?_⟩
  have e : H ∘ G ∘ f = f := funext fun w => hl _
  exact e ▸ (Surgery.Track.pushChart hh h : charts W.smooth D (H ∘ G ∘ f) x)

variable (A : Pieces W a) (C : ChangeBase W)

def modify : Pieces W a where
  base := C.g.trans A.base
  handle := A.handle
  smooth := fun _ m D f x _ =>
    (C.smooth _ m D f x rfl).trans (A.smooth _ m D (C.g ∘ f) x rfl)
  foot := fun p => (congrArg A.base (C.fixed (S.foot.2.1 (mem_range_self p)))).trans (A.foot p)

theorem modify_mark {B : Set W.X} (bd : B ⊆ boundary W.smooth) (mark : A.base '' B = B) :
    (modify S A C).base '' B = B := by
  change (A.base ∘ C.g) '' B = B
  rw [image_comp, (C.fixed.mono bd).image_eq, image_id,mark]

variable (U : Attachment W Z a)

theorem modify_fit {β : ℝ} (h : FitsRim S U A β) (fix : EqOn C.g id (guardSet S β)) :
    FitsRim S U (modify S A C) β := by
  refine ⟨h.1,h.2.1,?_,h.2.2.2⟩
  intro z p hp ht hs
  have mem : S.rounding.left (z,⟨p,hp⟩) ∈ guardSet S β :=
    ⟨(z,⟨p,hp.1,Or.inl hp.2⟩),⟨mem_univ _,hs.1.le,hs.2.le⟩,
      (S.rounding.oldChart (z,⟨p,hp⟩)).symm⟩
  exact (congrArg A.base (fix mem)).trans (h.2.2.1 z p hp ht hs)

theorem modify_outside {z : Wall k q} (fix : ⇑C.g =ᶠ[𝓝 (a z)] id)
    (h : Splices S U A z) : Splices S U (modify S A C) z := by
  obtain ⟨e,he⟩ := lift_pieces S U A
  obtain ⟨d,hd⟩ := lift_pieces S U (modify S A C)
  rw [S.oldEmb.isInducing.nhds_eq_comap] at fix
  obtain ⟨V,hv,sub⟩ := mem_comap.mp fix
  have eq : e =ᶠ[𝓝 (S.old (a z))] d := by
    filter_upwards [hv] with y hy
    rcases cover S.toPushout y with ⟨w,rfl⟩|⟨p,rfl⟩
    · exact (he.1 w).trans ((congrArg (U.old ∘ A.base)
        (show C.g w = w from sub (a := w) hy).symm).trans (hd.1 w).symm)
    · exact (he.2 p).trans (hd.2 p).symm
  apply (splices_iff S U hd z).mpr
  intro m D f x hx
  refine ((splices_iff S U he z).mp h _ _ _ _ hx).trans ?_
  by_cases cf : ContinuousAt f x
  · have ee := eq.comp_tendsto (show Tendsto f (𝓝 x) (𝓝 (S.old (a z))) by rw [← hx]; exact cf)
    exact ⟨fun h => test_congr _ h ee,fun h => test_congr _ h ee.symm⟩
  · exact ⟨fun h => (cf (e.isEmbedding.isInducing.continuousAt_iff.mpr h.1)).elim,
      fun h => (cf (d.isEmbedding.isInducing.continuousAt_iff.mpr h.1)).elim⟩

end Signed
end Resolution

namespace FaceExtension
open CollarComparison
variable {d : ℕ} {F H : E d → E d} {p : E d}

/-- A full extension of the interpolated old side has the same normal
derivative, even if its expression on the other side is different. -/
theorem Positive.of_right (h : Positive F p) (hn : Nice H p)
    (he : ∀ᶠ y in 𝓝 p, 0 ≤ y (last d) → H y = F y) : Positive H p := by
  refine ⟨hn,h.2.1,?_,?_⟩
  · filter_upwards [he,h.2.2.1] with y he' hf
    exact fun hy => (he' hy.ge).trans (hf hy)
  let l := fun t : ℝ => p + t • inward d
  have dl : HasDerivAt l (inward d) 0 := by
    simpa [l] using! (((hasDerivAt_id' (0:ℝ)).smul_const (inward d)).const_add p)
  have e : l 0 = p := by simp [l]
  have line {g : E d → E d} (hg : Nice g p) :
      HasDerivAt (g ∘ l) (fderiv ℝ g p (inward d)) 0 :=
    (show HasFDerivAt g (fderiv ℝ g p) (l 0) by rw [e]; exact hg.diff.hasFDerivAt).comp_hasDerivAt 0 dl
  have eq : H ∘ l =ᶠ[𝓝[≥] (0:ℝ)] F ∘ l := by
    rw [← e] at he
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (dl.continuousAt.eventually he)]
      with t ht hu
    exact hu (by simp [l,h.2.1,inward]; exact ht)
  have same := ((line hn).hasDerivWithinAt.congr_of_eventuallyEq eq.symm
    (by simpa [e] using (he.self_of_nhds h.2.1.ge).symm)).derivWithin (uniqueDiffWithinAt_Ici (0:ℝ))
  rw [(line h.1).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (0:ℝ))] at same
  symm at same
  rw [same]
  exact h.2.2.2

end FaceExtension

namespace Resolution.Signed
open FaceExtension CollarComparison
variable {d : ℕ}

structure Frame {X : Type u} [TopologicalSpace X] (P : Plots X) (x : X) (p : E d) where
  read : X → E d
  at_center : read x = p
  cont : ContinuousAt read x
  continuous_plot : ∀ {m} {D : Set (ModelData.Euclidean m)} {f : D → X} {t}, P D f t → ContinuousAt f t
  plot : ∀ {m} {D : Set (ModelData.Euclidean m)} {f : D → X} {t}, f t = x →
    ContinuousAt f t → (P D f t ↔ ambient read D f t)
  param : E d → X
  center : param p = x
  cp : ContinuousAt param p
  cn : ∀ᶠ t in 𝓝 p, ContinuousAt param t
  right : read ∘ param =ᶠ[𝓝 p] id
  left : param ∘ read =ᶠ[𝓝 x] id

variable {P : Plots Y.X} {Q : Plots Z.X} {y : Y.X} {z : Z.X} {p : E d}
  (L : Frame P y p) (R : Frame Q z p) {e : Y.X ≃ₜ Z.X}

theorem Frame.expression (he : e y = z) (h : matchesAt P Q e y) :
    ∃ H : E d → E d, Nice H p ∧ R.read ∘ e =ᶠ[𝓝 y] H ∘ L.read := by
  let D : Set (E d) := univ
  let t : D := ⟨p,mem_univ _⟩
  let f := L.param ∘ (Subtype.val : D → E d)
  have ct : Tendsto (Subtype.val : D → E d) (𝓝 t) (𝓝 p) := continuous_subtype_val.continuousAt
  have cf : ContinuousAt f t := L.cp.comp (continuous_subtype_val.continuousAt (x := t))
  have eq : f t = y := L.center
  have hf : P D f t := (L.plot eq cf).mpr
    ⟨univ,isOpen_univ,mem_univ _,id,contDiffOn_id,(L.right.comp_tendsto ct).symm⟩
  obtain ⟨U,ho,hx,H,hH,hh⟩ := (R.plot ((congrArg e eq).trans he)
    (e.continuous.continuousAt.comp cf)).mp ((h _ D f t eq).mp hf)
  let l : Y.X → D := fun w => ⟨L.read w,mem_univ _⟩
  have cl : Tendsto l (𝓝 y) (𝓝 t) :=
    IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr (by
      change Tendsto L.read (𝓝 y) (𝓝 p)
      simpa only [L.at_center] using L.cont.tendsto)
  refine ⟨H,⟨U,ho,hx,hH⟩,?_⟩
  filter_upwards [cl.eventually hh,L.left] with w hw hl
  exact (congrArg (R.read ∘ e) hl.symm).trans hw.symm

theorem Frame.matches (he : e y = z) {F : E d → E d} (hf : Positive F p)
    (eq : R.read ∘ e =ᶠ[𝓝 y] F ∘ L.read) : matchesAt P Q e y := by
  intro m D f t ht
  have ce : e (f t) = z := (congrArg e ht).trans he
  by_cases cf : ContinuousAt f t
  · refine (L.plot ht cf).trans (Iff.trans ?_ (R.plot ce (e.continuous.continuousAt.comp cf)).symm)
    have ct : Tendsto f (𝓝 t) (𝓝 y) := by rw [← ht]; exact cf
    have c : Tendsto (L.read ∘ f) (𝓝 t) (𝓝 p) := by
      simpa only [L.at_center] using L.cont.tendsto.comp ct
    obtain ⟨U,ho,hp,hF⟩ := hf.1
    obtain ⟨j,hj,ej,hj'⟩ := Surgery.Radial.smoothInverse ho hF hp hf.bij.1
    constructor
    · intro h
      have mem : L.read (f t) ∈ U := by rw [ht,L.at_center]; exact hp
      obtain ⟨V,vo,vx,G,hG,eg⟩ := Surgery.Radial.ambient_comp h ho mem hF
      exact ⟨V,vo,vx,G,hG,eg.trans (eq.comp_tendsto ct).symm⟩
    · intro h
      have mem : R.read (e (f t)) ∈ j.target := by
        rw [ce,R.at_center]
        have h := j.map_source hj
        rwa [ej,hf.fixed] at h
      obtain ⟨V,vo,vx,G,hG,eg⟩ := Surgery.Radial.ambient_comp h j.open_target mem hj'
      refine ⟨V,vo,vx,G,hG,eg.trans ?_⟩
      filter_upwards [ct.eventually eq,c.eventually (j.open_source.eventually_mem hj)] with w hw hm
      exact (congrArg j.symm (hw.trans (congrFun ej _).symm)).trans (j.left_inv hm)
  · exact ⟨fun h => (cf (L.continuous_plot h)).elim,
      fun h => (cf (e.isEmbedding.isInducing.continuousAt_iff.mpr (R.continuous_plot h))).elim⟩

section Correction
variable {M N O : Body.{u} (d+1)} {b : Wall k q → M.X}
  {S : Attachment M N b} {U : Attachment M O b} {A : Pieces M b}
  {i : ModelData.ModelChart (d+1) M.kind M.X} {F : E d → E d} {w : Wall k q}

def Normalized (S : Attachment M N b) (U : Attachment M O b) (A : Pieces M b)
    (i : ModelData.ModelChart (d+1) M.kind M.X) (F : E d → E d) (w : Wall k q) : Prop :=
  Positive F (i (b w)).val ∧
  ∃ (L : Frame (tests S.rounding id) (S.old (b w)) (i (b w)).val)
    (R : Frame (tests U.rounding id) (U.old (A.base (b w))) (i (b w)).val),
    (∀ᶠ x in 𝓝 (b w), L.read (S.old x) = (i x).val ∧
      R.read (U.old (A.base x)) = (i x).val) ∧
    ∀ᶠ x in 𝓝 (wall w), R.read (U.block (A.handle.block x)) = F (L.read (S.block x))

theorem near_both {P : N.X → Prop} (ho : ∀ᶠ x in 𝓝 (b w), P (S.old x))
    (hh : ∀ᶠ x in 𝓝 (wall w), P (S.block x)) : ∀ᶠ y in 𝓝 (S.old (b w)), P y := by
  rw [S.oldEmb.isInducing.nhds_eq_comap] at ho
  rw [S.blockEmb.isInducing.nhds_eq_comap,← (S.meet _ _).mpr ⟨w,rfl,rfl⟩] at hh
  obtain ⟨V,hv,v⟩ := mem_comap.mp ho
  obtain ⟨T,ht,t⟩ := mem_comap.mp hh
  filter_upwards [hv,ht] with y hy hy'
  rcases cover S.toPushout y with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact v (a := x) hy
  · exact t (a := x) hy'

theorem right_germ (hk : M.kind = ModelKind.halfSpace) {x : M.X} (hx : x ∈ i.source)
    {P : E d → Prop} (h : ∀ᶠ y in 𝓝 x, P (i y).val) :
    ∀ᶠ y in 𝓝 (i x).val, 0 ≤ y (last d) → P y := by
  have c := i.continuousAt_symm (i.map_source hx)
  have he : ∀ᶠ y in 𝓝 (i x), P y.val := by
    rw [← i.left_inv hx] at h
    filter_upwards [c.eventually h,i.open_target.eventually_mem (i.map_source hx)] with y hy ht
    rwa [i.right_inv ht] at hy
  rw [nhds_subtype_eq_comap] at he
  obtain ⟨V,hv,v⟩ := mem_comap.mp he
  filter_upwards [hv] with y hy h0
  have hm : y ∈ modelSet (d+1) M.kind := by rw [hk]; exact h0
  exact v (a := ⟨y,hm⟩) hy

def interpolate (H F : E d → E d) (ρ : E d → ℝ) (x : E d) :=
  H x + ρ x • (F x - H x)

theorem splice_change (hk : M.kind = ModelKind.halfSpace) (hx : b w ∈ i.source)
    (germ : Normalized S U A i F w) (C : ChangeBase M)
    (adj : ∃ ρ : E d → ℝ, Nice ρ (i (b w)).val ∧ ρ (i (b w)).val ∈ Icc (0:ℝ) 1 ∧
      (∀ᶠ x in 𝓝 (b w), (i (C.g x)).val = blend F ρ (i x).val) ∧
      (ρ = (fun _ => 1) ∨ Splices S U A w)) :
    Splices S U (modify S A C) w := by
  obtain ⟨hf,L,R,old,neg⟩ := germ
  obtain ⟨ρ,hρ,hr,eq,hprev⟩ := adj
  obtain ⟨e,he⟩ := lift_pieces S U A
  obtain ⟨g,hg⟩ := lift_pieces S U (modify S A C)
  have he0 := he.1 (b w)
  have fix : C.g (b w) = b w := C.fixed (S.foot.2.1 (mem_range_self w))
  have hg0 : g (S.old (b w)) = U.old (A.base (b w)) :=
    (hg.1 _).trans (congrArg (U.old ∘ A.base) fix)
  have aux : ∃ H : E d → E d, Nice H (i (b w)).val ∧
      (∀ᶠ x in 𝓝 (b w), H (i x).val = (i x).val) ∧
      (∀ᶠ x in 𝓝 (wall w), interpolate H F ρ (L.read (S.block x)) = F (L.read (S.block x))) := by
    rcases hprev with rfl|hp
    · exact ⟨id,Nice.of_global contDiff_id,Eventually.of_forall fun _ => rfl,
        Eventually.of_forall fun _ => by simp [interpolate]⟩
    obtain ⟨H,hH,eh⟩ := L.expression R he0 ((splices_iff S U he w).mp hp)
    refine ⟨H,hH,?_,?_⟩
    · filter_upwards [old,S.oldEmb.continuous.continuousAt.eventually eh] with x ho h
      simp only [comp_apply,he.1,ho.1,ho.2] at h
      exact h.symm
    · have ct : Tendsto S.block (𝓝 (wall w)) (𝓝 (S.old (b w))) := by
        rw [(S.meet _ _).mpr ⟨w,rfl,rfl⟩]; exact S.blockEmb.continuous.continuousAt
      filter_upwards [neg,ct.eventually eh] with x hn h
      simp only [comp_apply,he.2,hn] at h
      simp [interpolate,← h]
  obtain ⟨H,hH,hi,hneg⟩ := aux
  have nice : Nice (interpolate H F ρ) (i (b w)).val := by
    obtain ⟨V,vo,hv,h₁⟩ := hH
    obtain ⟨T,to',ht,h₂⟩ := hf.1
    obtain ⟨D,do',hd,h₃⟩ := hρ
    have h := h₁.mono (show V ∩ T ∩ D ⊆ V from fun _ x => x.1.1)
    exact ⟨V ∩ T ∩ D,(vo.inter to').inter do',⟨⟨hv,ht⟩,hd⟩,
      h.add ((h₃.mono inter_subset_right).smul ((h₂.mono (fun _ x => x.1.2)).sub h))⟩
  have pos : Positive (interpolate H F ρ) (i (b w)).val := by
    apply (hf.blend hρ hr).of_right nice
    filter_upwards [right_germ (M := M) hk hx (P := fun x => H x = x) hi] with y hy h
    simp [interpolate,blend,hy h]
  apply (splices_iff S U hg w).mpr
  apply L.matches R hg0 pos
  apply near_both (S := S) (w := w)
  · have ct : Tendsto C.g (𝓝 (b w)) (𝓝 (b w)) := by
      simpa only [fix] using C.g.continuous.tendsto (b w)
    filter_upwards [old,ct.eventually old,eq,hi] with x ox og ex ix
    change R.read (g (S.old x)) = interpolate H F ρ (L.read (S.old x))
    rw [hg.1]
    change R.read (U.old (A.base (C.g x))) = _
    rw [og.2,ex,ox.1,interpolate,ix]; rfl
  · filter_upwards [neg,hneg] with x hn hx
    change R.read (g (S.block x)) = interpolate H F ρ (L.read (S.block x))
    rw [hg.2,hx]
    exact hn

theorem correct_on [CompactSpace M.X] {B : Set M.X} (bd : B ⊆ boundary M.smooth)
    (hk : M.kind = ModelKind.halfSpace) (hi : i ∈ M.smooth.smoothStructure.val)
    {β : ℝ} {K : Set (Wall k q)} (hc : IsCompact K) (hs : MapsTo b K i.source)
    (ha : ∀ w ∈ K, b w ∉ guardSet S β)
    {μ : Wall k q ≃ₜ Wall k q}
    (localGerms : ∀ A : Pieces M b, A.handle.foot = μ →
      ∃ F, ∀ w ∈ K, ∀ᶠ z in 𝓝 w, Normalized S U A i F z) :
    Corrects S U μ B β K := by
  let := M.smooth.topologicalManifold.hausdorff
  intro A foot mark fit
  obtain ⟨F,hF⟩ := localGerms A foot
  have pg := guard_compact S fit.1
  let V := interior {x | x ∈ i.source ∧ x ∉ guardSet S β ∧
    (x ∈ boundary M.smooth → Positive F (i x).val) ∧
    ∀ w, b w = x → Normalized S U A i F w}
  have sub : b '' K ⊆ V := by
    rintro _ ⟨w,hw,rfl⟩
    have h := hF w hw
    have hn := h.self_of_nhds.1.near
    rw [S.foot.2.2.1.isInducing.nhds_eq_comap] at h
    obtain ⟨T,ht,t⟩ := mem_comap.mp h
    apply mem_interior_iff_mem_nhds.mpr
    have c := continuous_subtype_val.continuousAt.comp (i.continuousAt (hs hw))
    filter_upwards [ht,i.open_source.eventually_mem (hs hw),
      pg.isClosed.isOpen_compl.eventually_mem (ha w hw),c.eventually hn] with x hx hx' out pos
    refine ⟨hx',out,fun hb => pos ?_,?_⟩
    · have hf := (intrinsicBoundary_iff_chart M.smooth i hi x hx').mp hb
      rw [show modelFace (d+1) M.kind = ModelData.halfSpaceFace (d+1) by rw [hk]; rfl] at hf
      exact hf
    · rintro z rfl
      exact t (a := z) hx
  obtain ⟨G,dg,hg,fix,out,blendG,core⟩ := FaceExtension.extend (M := M) hk hi pg
    (U := V) isOpen_interior (fun _ h => (interior_subset h).1)
    (disjoint_left.mpr fun _ h v => (interior_subset v).2.1 h)
    (hc.image S.foot.2.2.1.continuous) sub (F := F)
    (fun _ h => (interior_subset h).2.2.1)
  obtain ⟨C,ec⟩ := change_of_diffeo (W := M) dg hg
  subst G
  refine ⟨modify S A C,foot,modify_mark S A C bd mark,
    modify_fit S A C U fit (fun x h => (fix x h).eq_of_nhds),?_⟩
  intro w hw
  have hb := S.foot.2.1 (mem_range_self w)
  by_cases hv : b w ∈ V
  · have mem := interior_subset hv
    apply splice_change hk mem.1 (mem.2.2.2 w rfl) C
    rcases hw with h|h
    · refine ⟨fun _ => 1,Nice.of_global contDiff_const,⟨zero_le_one,le_rfl⟩,?_,.inl rfl⟩
      filter_upwards [core _ hb (mem_image_of_mem b h)] with x hx
      simpa [blend] using hx.2
    · obtain ⟨ρ,hr,hρ,e⟩ := blendG _ hb hv
      exact ⟨ρ,hr,hρ,e.mono fun _ h => h.2,.inr h⟩
  · exact modify_outside S A C U (out _ hb hv)
      (hw.resolve_left (fun h => hv (sub (mem_image_of_mem b h))))

end Correction

variable {M N O : Body.{u} (d+1)} {b : Wall k q → M.X}
  (S : Attachment M N b) (U : Attachment M O b)

def PatchNormalization : Prop :=
  ∀ (μ : Wall k q ≃ₜ Wall k q) (z : Wall k q)
    (_ : Patch S z) (_ : Patch U (μ z))
    (i : ModelData.ModelChart (d+1) M.kind M.X),
    M.kind = ModelKind.halfSpace → i ∈ M.smooth.smoothStructure.val →
    b z ∈ i.source → ‖z.2.val‖ < 1 → ‖(μ z).2.val‖ < 1 →
    ∃ V ∈ 𝓝 z, ∀ A : Pieces M b, A.handle.foot = μ →
      ∃ F, ∀ w ∈ V, ∀ᶠ t in 𝓝 w, Normalized S U A i F t

theorem corrections_of_normalization [CompactSpace M.X] (normal : PatchNormalization S U)
    {B : Set M.X} (bd : B ⊆ boundary M.smooth)
    (A : Pieces M b) {δ : ℝ} (hd : 0 < δ) (fit : FitsRim S U A δ) :
    ∃ β > 0, β < δ ∧ ∀ z ∈ remaining S δ,
      ∃ V ∈ 𝓝 z, Corrects S U A.handle.foot B β V := by
  let := M.smooth.topologicalManifold.hausdorff
  obtain ⟨β,hb,hβ⟩ := exists_between hd
  refine ⟨β,hb,hβ,?_⟩
  intro z hz
  have hu := (fit.remaining_iff z).mpr hz
  obtain ⟨P⟩ := patch S hd hz
  obtain ⟨Q⟩ := patch U hd hu
  obtain ⟨i,hi,hx,hf⟩ := S.foot.2.1 (mem_range_self z)
  have hk : M.kind = ModelKind.halfSpace := by
    have hh : ∀ k, ∀ z ∈ BoundaryData.modelFace (d+1) k, k = ModelKind.halfSpace := by
      intro k z h
      cases k
      · rfl
      · exact False.elim h
    exact hh _ _ hf
  obtain ⟨V,hv,hG⟩ := normal A.handle.foot z P Q i hk hi hx
    (remaining_inside S hd z hz) (remaining_inside U hd _ hu)
  have ha := (guard_compact S (hβ.trans fit.1)).isClosed.isOpen_compl
  have c := S.foot.2.2.1.continuous
  have v : IsOpen (interior V ∩ b ⁻¹' (i.source ∩ (guardSet S β)ᶜ)) := (isOpen_interior.inter ((i.open_source.inter ha).preimage c))
  let : CompactSpace (HandleData.Sphere k) := isCompact_iff_compactSpace.mp
    (by simpa [Metric.sphere] using! isCompact_sphere (0 : HandleData.V k) 1)
  let : CompactSpace (Disk q) := isCompact_iff_compactSpace.mp
    (by simpa [Metric.closedBall] using! isCompact_closedBall (0 : HandleData.V q) 1)
  obtain ⟨K,hc,hz',sub⟩ := exists_compact_subset v
    (show z ∈ interior V ∩ b ⁻¹' (i.source ∩ (guardSet S β)ᶜ) from
      ⟨mem_interior_iff_mem_nhds.mpr hv,hx,guard_away S hβ hz⟩)
  refine ⟨K,mem_interior_iff_mem_nhds.mp hz',correct_on bd hk hi hc
    (fun _ h => (sub h).2.1) (fun _ h => (sub h).2.2) ?_⟩
  intro A' he
  obtain ⟨F,hF⟩ := hG A' he
  exact ⟨F,fun w hw => hF w (interior_subset (sub hw).1)⟩


/-- Positivity follows from the two smooth half germs, with no
transversality assumption on the chosen extension. -/
theorem positive_of_negative {F G : E d → E d} (hf : Nice F p) (hg : Nice G p)
    (hp : p (last d) = 0)
    (face : ∀ᶠ y in 𝓝 p, y (last d) = 0 → F y = y)
    (neg : ∀ᶠ y in 𝓝 p, y (last d) ≤ 0 → F y (last d) ≤ 0 ∧ G (F y) = y) :
    Positive F p := by
  have fp := face.self_of_nhds hp
  let l := fun t : ℝ => p + t • inward d
  have dl : HasDerivAt l (inward d) 0 := by
    simpa [l] using! (((hasDerivAt_id' (0:ℝ)).smul_const (inward d)).const_add p)
  have e : l 0 = p := by simp [l]
  have hn : ∀ᶠ t in 𝓝[≤] (0:ℝ), F (l t) (last d) ≤ 0 ∧ G (F (l t)) = l t := by
    rw [← e] at neg
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (dl.continuousAt.eventually neg)]
      with t ht h
    exact h (by simp [l,hp,inward]; exact ht)
  let v := fderiv ℝ F p (inward d)
  have df : HasDerivAt (F ∘ l) v 0 :=
    (show HasFDerivAt F (fderiv ℝ F p) (l 0) by rw [e]; exact hf.diff.hasFDerivAt).comp_hasDerivAt 0 dl
  let L : E d →L[ℝ] ℝ := ContinuousLinearMap.proj (last d)
  have ds : HasDerivAt (L ∘ F ∘ l) (v (last d)) 0 := L.hasFDerivAt.comp_hasDerivAt 0 df
  have h0 : (L ∘ F ∘ l) 0 = 0 := by simp [L,e,fp,hp]
  have nonneg : 0 ≤ v (last d) := by
    have lim := hasDerivWithinAt_iff_tendsto_slope.mp (ds.hasDerivWithinAt (s := Iic 0))
    change Tendsto _ (𝓝[Iic (0:ℝ) \ {0}] 0) _ at lim
    rw [Iic_sdiff_right] at lim
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin,hn.filter_mono (nhdsWithin_mono _ Iio_subset_Iic_self)]
      with t ht h
    rw [slope_def_field,h0,sub_zero,sub_zero]
    exact div_nonneg_of_nonpos h.1 (le_of_lt ht)
  refine ⟨hf,hp,face,nonneg.lt_of_ne ?_⟩
  intro h
  have dg := (show HasFDerivAt G (fderiv ℝ G p) ((F ∘ l) 0) by
    rw [comp_apply,e,fp]; exact hg.diff.hasFDerivAt).comp_hasDerivAt 0 df
  have same : G ∘ F ∘ l =ᶠ[𝓝[≤] (0:ℝ)] l := hn.mono fun _ h => h.2
  have dv := (dg.hasDerivWithinAt.congr_of_eventuallyEq same.symm
    (same.eq_of_nhdsWithin (mem_Iic.mpr le_rfl)).symm).derivWithin (uniqueDiffWithinAt_Iic (0:ℝ))
  rw [dl.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic (0:ℝ))] at dv
  have zero := face_derivative (hg.diff.hasFDerivAt.sub (hasFDerivAt_id (𝕜 := ℝ) p)) hp
    (by
      filter_upwards [face,neg] with y hy ny hz
      exact sub_eq_zero.mpr (by simpa [hy hz] using (ny hz.le).2)) v h.symm
  change fderiv ℝ G p v - v = 0 at zero
  have bad := congrFun (dv.trans (sub_eq_zero.mp zero)) (last d)
  simp [inward,← h] at bad

open scoped ContDiff
open Surgery.Radial
abbrev Space (k q : ℕ) := V k × V q × ℝ

theorem inverse_of_right {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (dim : Module.finrank ℝ X = Module.finrank ℝ Y)
    {F : X → Y} {G : Y → X} {x : X} {y : Y} (hf : Nice F x) (hg : Nice G y)
    (gx : G y = x) {C : Set Y} (uc : UniqueDiffWithinAt ℝ C y) (yc : y ∈ C)
    (eq : F ∘ G =ᶠ[𝓝[C] y] id) :
    ∃ H : Y → X, Nice H y ∧ H y = x ∧ F ∘ H =ᶠ[𝓝 y] id ∧ H ∘ F =ᶠ[𝓝 x] id := by
  subst x
  have fy : F (G y) = y := eq.eq_of_nhdsWithin yc
  have hd := hf.diff.hasFDerivAt.comp y hg.diff.hasFDerivAt
  have hI := uc.eq hd.hasFDerivWithinAt
    ((hasFDerivAt_id (𝕜 := ℝ) y).hasFDerivWithinAt.congr_of_eventuallyEq eq fy)
  have sur : Surjective (fderiv ℝ F (G y)) :=
    fun w => ⟨fderiv ℝ G y w,DFunLike.congr_fun hI w⟩
  have inj : Injective (fderiv ℝ F (G y)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim
      (f := (fderiv ℝ F (G y)).toLinearMap)).mpr sur
  let e := (LinearEquiv.ofBijective (fderiv ℝ F (G y)).toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  have de : HasFDerivAt F (e : X →L[ℝ] Y) (G y) := hf.diff.hasFDerivAt
  obtain ⟨U,ho,hx,hF⟩ := hf
  have h := hF.contDiffAt (ho.mem_nhds hx)
  let j := h.toOpenPartialHomeomorph F de (by simp)
  have jm : G y ∈ j.source := h.mem_toOpenPartialHomeomorph_source de (by simp)
  have jt : y ∈ j.target := fy ▸ (show F (G y) ∈ j.target from j.map_source jm)
  have je : j.symm y = G y := (congrArg j.symm fy.symm).trans (j.left_inv jm)
  let W := U ∩ fderiv ℝ F ⁻¹' range (fun l : X ≃L[ℝ] Y => (l : X →L[ℝ] Y))
  have wo : IsOpen W := (hF.continuousOn_fderiv_of_isOpen ho (by simp)).isOpen_inter_preimage
    ho ContinuousLinearEquiv.isOpen
  refine ⟨j.symm,?_,je,(j.open_target.eventually_mem jt).mono fun _ hx => j.right_inv hx,
    (j.open_source.eventually_mem jm).mono fun _ hx => j.left_inv hx⟩
  refine ⟨_,j.symm.continuousOn.isOpen_inter_preimage j.open_target wo,
    ⟨jt,by rw [mem_preimage,je]; exact ⟨hx,e,rfl⟩⟩,?_⟩
  rintro z ⟨hz,hu,l,hl⟩
  have hs := hF.contDiffAt (ho.mem_nhds hu)
  have hl' : HasFDerivAt j (l : X →L[ℝ] Y) (j.symm z) := by
    change (l : X →L[ℝ] Y) = fderiv ℝ F (j.symm z) at hl
    rw [hl]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  exact (j.contDiffAt_symm hz hl' hs).contDiffWithinAt

theorem band_inverse {T : Space k q → E d} {G : E d → Space k q}
    {x : Space k q} (dim : k+q = d+1) (ht : ContDiff ℝ ∞ T) (hg : Nice G p)
    (ge : G p = x) (hp : p (last d) = 0)
    (eq : ∀ᶠ y in 𝓝 p, 0 ≤ y (last d) → ‖(G y).1‖ = 1 ∧ T (G y) = y) :
    ∃ H : E d → Space k q, Nice H p ∧ H p = x ∧
      (∀ᶠ y in 𝓝 p, ‖(H y).1‖ = 1 ∧ T (H y) = y) ∧
      ∀ᶠ z in 𝓝 x, ‖z.1‖ = 1 → H (T z) = z := by
  have hx : ‖x.1‖ = 1 := ge ▸ (eq.self_of_nhds hp.ge).1
  let f : Space k q → ℝ × E d := fun z => (‖z.1‖, T (normalizeV z.1,z.2))
  let g : ℝ × E d → Space k q := fun z => (z.1 • (G z.2).1,(G z.2).2)
  have nf : Nice f x := by
    let D : Set (Space k q) := {z | z.1 ≠ 0}
    have hn := (contDiffOn_fst (𝕜 := ℝ) (s := D) (n := ∞)).norm ℝ (fun _ h => h)
    refine ⟨D,isOpen_ne_fun continuous_fst continuous_const,
      norm_ne_zero_iff.mp (by rw [hx]; norm_num),hn.prodMk ?_⟩
    exact ht.comp_contDiffOn (((hn.inv (fun _ h => norm_ne_zero_iff.mpr h)).smul
      contDiffOn_fst).prodMk contDiffOn_snd)
  have ng : Nice g (1,p) := by
    obtain ⟨D,ho,hm,hG⟩ := hg
    have hc := hG.comp (contDiffOn_snd (s := (Prod.snd : ℝ × E d → _) ⁻¹' D)) (fun _ h => h)
    exact ⟨_,ho.preimage continuous_snd,hm,(contDiffOn_fst.smul hc.fst).prodMk hc.snd⟩
  have rank : Module.finrank ℝ (Space k q) = Module.finrank ℝ (ℝ × E d) := by
    simp [Space,V,E,ModelData.Euclidean,Module.finrank_prod]; omega
  have hC : (1,p) ∈ (univ : Set ℝ) ×ˢ ModelData.halfSpaceSet (d+1) := ⟨mem_univ _,hp.ge⟩
  have eg : g (1,p) = x := by simp [g,ge]
  have right : f ∘ g =ᶠ[𝓝[univ ×ˢ ModelData.halfSpaceSet (d+1)] ((1:ℝ),p)] id := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt.eventually eq),mem_nhdsWithin_of_mem_nhds
      (continuous_fst.continuousAt.eventually (Ioi_mem_nhds (zero_lt_one' ℝ)))] with y hy h hy'
    obtain ⟨hn,he⟩ := h hy.2
    have hpos : 0 < y.1 := hy'
    have norm : ‖y.1 • (G y.2).1‖ = y.1 := by
      rw [norm_smul,hn,mul_one,Real.norm_of_nonneg hpos.le]
    simp [f,g,normalizeV,norm,inv_smul_smul₀ hpos.ne',he]
  obtain ⟨J,hJ,ej,rj,lj⟩ := inverse_of_right rank nf ng eg
    ((uniqueDiffOn_univ.prod (uniqueDiffOn_halfSpaceSet (d+1))) _ hC) hC right
  have c : Continuous (Prod.mk (1:ℝ) : E d → _) := by fun_prop
  refine ⟨J ∘ Prod.mk 1,hJ.comp (Nice.of_global (by fun_prop)),ej,?_,?_⟩
  · filter_upwards [(c.tendsto p).eventually rj] with y hy
    have hn : ‖(J (1,y)).1‖ = 1 := congrArg Prod.fst hy
    have he : T (normalizeV (J (1,y)).1,(J (1,y)).2) = y := congrArg Prod.snd hy
    rw [normalizeV_unit hn] at he
    exact ⟨hn,he⟩
  · filter_upwards [lj] with z hz hn
    simpa [f,normalizeV_unit hn,hn] using hz

theorem ambient_eq {X : Type*} {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {m : ℕ} {D : Set (ModelData.Euclidean m)} {g : D → X} {x : D}
    {Y : Type*} {a : D → Y} {i : X → L} {j : Y → L} (h : ambient i D g x) (e : i ∘ g =ᶠ[𝓝 x] j ∘ a) :
    ambient j D a x := by
  obtain ⟨U,ho,hx,F,hF,eq⟩ := h
  exact ⟨U,ho,hx,F,hF,eq.trans e⟩

theorem ambient_cont {X : Type*} {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {m : ℕ} {D : Set (ModelData.Euclidean m)} {g : D → X} {x : D}
    {i : X → L} (h : ambient i D g x) : ContinuousAt (i ∘ g) x := by
  obtain ⟨U,ho,hx,F,hF,eq⟩ := h
  exact ((hF.continuousOn.continuousAt (ho.mem_nhds hx)).comp
    (continuous_subtype_val.continuousAt (x := x))).congr eq

theorem extend_near {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    {L M : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {i : X → L} {f : X → M}
    {K : Set X} (hk : IsCompact K) {V : Set X} (ho : IsOpen V) (kv : K ⊆ V)
    (ci : ContinuousOn i V) (ii : InjOn i V)
    (test : ∀ m (D : Set (ModelData.Euclidean m)) (g : D → X) x,
      MapsTo g univ V → ContinuousAt g x → ambient i D g x → ambient f D g x) :
    ∃ F : L → M, ContDiff ℝ ∞ F ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, F (i y) = f y := by
  obtain ⟨D,hD,kd,dv⟩ := exists_compact_between hk ho kv
  let := isCompact_iff_compactSpace.mp hD
  have c : Continuous (i ∘ (Subtype.val : D → X)) :=
    continuousOn_iff_continuous_domRestrict.mp (ci.mono dv)
  have inj : Injective (i ∘ (Subtype.val : D → X)) :=
    fun a b h => Subtype.ext (ii (dv a.property) (dv b.property) h)
  have emb := c.isClosedEmbedding inj
  obtain ⟨F,hF,e⟩ := extendPlot _ c inj (f ∘ Subtype.val) (fun m s g x h =>
      test m s (Subtype.val ∘ g) x (fun t _ => dv (g t).property)
        (continuous_subtype_val.continuousAt.comp
          (emb.isEmbedding.isInducing.continuousAt_iff.mpr (ambient_cont h))) h)
  refine ⟨F,hF,fun x hx => ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp (kd hx)] with y hy
  exact e ⟨y,hy⟩


theorem inv_near {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X]
    {j : X → Y} (h : IsOpenEmbedding j) (x : X) :
    Tendsto (invFun j) (𝓝 (j x)) (𝓝 x) ∧ j ∘ invFun j =ᶠ[𝓝 (j x)] id := by
  have H : j ∘ invFun j =ᶠ[𝓝 (j x)] id :=
    (h.isOpen_range.eventually_mem (mem_range_self x)).mono fun _ => invFun_eq
  exact ⟨h.isEmbedding.tendsto_nhds_iff.mpr (tendsto_id.congr' H.symm),H⟩

variable {S U}
namespace Patch
variable {z : Wall k q} (P : Patch S z)
abbrev Half := P.X × Ico (0:ℝ) P.r
abbrev Full := P.X × Ioo (-P.r) P.r
def origin (x : P.X) : P.Half := (x,⟨0,le_rfl,P.hr⟩)
def mid (x : P.X) : P.Full := (x,⟨0,neg_lt_zero.mpr P.hr,P.hr⟩)
def plus (x : P.Half) : P.Full :=
  (x.1,⟨x.2.val,(neg_lt_zero.mpr P.hr).trans_le x.2.property.1,x.2.property.2⟩)
def minus (x : P.Half) : P.Full :=
  (x.1,⟨-x.2.val,neg_lt_neg x.2.property.2,(neg_nonpos.mpr x.2.property.1).trans_lt P.hr⟩)
def pack {I : Set ℝ} (x : P.X × I) : Space k q :=
  ((P.e x.1).1.val,(P.e x.1).2.val,x.2.val)

theorem pack_emb {I : Set ℝ} : IsEmbedding (P.pack (I := I)) := by
  let i : Wall k q → V k × V q := Prod.map Subtype.val Subtype.val
  have hi : IsEmbedding i := IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  let j : Space k q → (V k × V q) × ℝ := fun x => ((x.1,x.2.1),x.2.2)
  have c := P.emb.continuous
  exact IsEmbedding.of_comp (g := j) (by unfold pack; fun_prop) (by unfold j; fun_prop)
    ((hi.comp P.emb.isEmbedding).prodMap IsEmbedding.subtypeVal)

theorem plus_eq (x : P.Half) : P.j (P.plus x) = S.old (P.l x) :=
  (P.glue x (P.plus x).2 rfl).1

theorem minus_eq (x : P.Half) : P.j (P.minus x) = S.block (P.h x) :=
  (P.glue x (P.plus x).2 rfl).2 _ rfl

theorem mid_eq (x : P.X) : P.j (P.mid x) = S.old (b (P.e x)) :=
  (P.plus_eq (P.origin x)).trans (congrArg S.old (P.zero _ rfl).1)

theorem cyl {x : P.X} (hx : ‖(P.e x).2.val‖ < 1) :
    ∀ᶠ w in 𝓝 (P.pack (P.mid x)), ‖w.1‖ = 1 → w ∈ range (P.pack (I := Ioo (-P.r) P.r)) := by
  let i : Wall k q → V k × V q := Prod.map Subtype.val Subtype.val
  have hi : IsEmbedding i := IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  have h := P.emb.isOpen_range.mem_nhds (mem_range_self x)
  rw [hi.isInducing.nhds_eq_comap] at h
  obtain ⟨V,hv,sub⟩ := mem_comap.mp h
  let g : Space k q → HandleData.V k × HandleData.V q := fun w => (w.1,w.2.1)
  have c : Continuous g := by unfold g; fun_prop
  filter_upwards [(c.tendsto (P.pack (P.mid x))).eventually hv,
    (continuous_fst.comp continuous_snd).norm.continuousAt.eventually (Iio_mem_nhds hx),
    (continuous_snd.comp continuous_snd).continuousAt.eventually
      (isOpen_Ioo.eventually_mem (P.mid x).2.property)] with w hw hw' ht hn
  let a : Wall k q := (⟨_,hn⟩,⟨w.2.1,(show ‖w.2.1‖ < 1 from hw').le⟩)
  obtain ⟨u,hu⟩ := sub (a := a) hw
  exact ⟨(u,⟨w.2.2,ht⟩),by simp [pack,hu,a]⟩

def read [Nonempty P.Full] (T : Space k q → E d) : N.X → E d :=
  T ∘ P.pack ∘ invFun P.j

theorem read_eq [Nonempty P.Full] (T : Space k q → E d) (x : P.Full) :
    P.read T (P.j x) = T (P.pack x) := by simp [read,leftInverse_invFun P.je.injective x]

variable {i : ModelData.ModelChart (d+1) M.kind M.X} {D : M.X ≃ₜ M.X}

theorem extend_left [CompactSpace M.X] (hi : i ∈ M.smooth.smoothStructure.val)
    (hd : ∀ x, matchesAt (charts M.smooth) (charts M.smooth) D x)
    {K : Set P.X} (hc : IsCompact K) (hk : ∀ x ∈ K, D (b (P.e x)) ∈ i.source) :
    ∃ T : Space k q → E d, ContDiff ℝ ∞ T ∧ ∀ x ∈ K,
      ∀ᶠ y in 𝓝 (P.origin x), T (P.pack y) = (i (D (P.l y))).val := by
  let := M.smooth.topologicalManifold.hausdorff
  let := P.le.1.locallyCompactSpace
  let V := (D ∘ P.l) ⁻¹' i.source
  have ho : IsOpen V := i.open_source.preimage (D.continuous.comp P.le.1.continuous)
  have sub : P.origin '' K ⊆ V := by
    rintro _ ⟨x,hx,rfl⟩
    change D (P.l (P.origin x)) ∈ i.source
    rw [(P.zero (P.origin x) rfl).1]
    exact hk _ hx
  obtain ⟨T,hT,e⟩ := extend_near (i := P.pack) (f := fun y => (i (D (P.l y))).val)
    (hc.image (show Continuous P.origin by unfold origin; fun_prop)) ho sub
    P.pack_emb.continuous.continuousOn P.pack_emb.injective.injOn (by
      intro m A g x hm _ h
      exact ((hd _ m A (P.l ∘ g) x rfl).mp ((P.le.2 _ m A g x rfl).mp h)).2 i hi
        (hm (mem_univ x)))
  exact ⟨T,hT,fun x hx => e _ (mem_image_of_mem _ hx)⟩

variable {T : Space k q → E d} {x : P.X}

theorem inverse_data (hk : M.kind = ModelKind.halfSpace)
    (hi : i ∈ M.smooth.smoothStructure.val)
    (hd : ∀ x, matchesAt (charts M.smooth) (charts M.smooth) D x)
    (hx : D (b (P.e x)) ∈ i.source) (hb : D (b (P.e x)) ∈ boundary M.smooth)
    (ht : ContDiff ℝ ∞ T)
    (he : ∀ᶠ y in 𝓝 (P.origin x), T (P.pack y) = (i (D (P.l y))).val) :
    ∃ H : E d → Space k q, Nice H (i (D (b (P.e x)))).val ∧
      H (i (D (b (P.e x)))).val = P.pack (P.mid x) ∧
      (∀ᶠ y in 𝓝 (i (D (b (P.e x)))).val, ‖(H y).1‖ = 1 ∧ T (H y) = y) ∧
      ∀ᶠ z in 𝓝 (P.pack (P.mid x)), ‖z.1‖ = 1 → H (T z) = z := by
  let y := D (b (P.e x))
  let p := i y
  have h := chart_symm_identity_plot (R := M.smooth) hi (i.map_source hx)
  have h' := (Surgery.Remark.Preserves.inv (e := D) hd _ _ _ i.symm p rfl).mp h
  have eq : (D.symm ∘ i.symm) p = P.l (P.origin x) := by
    rw [comp_apply,show p = i (D (b (P.e x))) from rfl,i.left_inv hx,D.symm_apply_apply,
      (P.zero (P.origin x) rfl).1]; rfl
  obtain ⟨g,cg,eg⟩ := lift_germ P.le.1 h'.1 ⟨_,eq.symm⟩
  have gx : g p = P.origin x := P.le.1.injective (eg.eq_of_nhds.trans eq)
  have ag : ambient P.pack _ g p :=
    (P.le.2 _ _ _ g p rfl).mpr (charts_congr h' eg.symm)
  obtain ⟨V,vo,vp,G,hG,eG⟩ := ag
  have h0 := (intrinsicBoundary_iff_chart M.smooth i hi _ hx).mp hb
  rw [show modelFace (d+1) M.kind = ModelData.halfSpaceFace (d+1) by rw [hk]; rfl] at h0
  apply band_inverse S.foot.1 ht (show Nice G p.val from ⟨V,vo,vp,hG⟩)
    (eG.eq_of_nhds.trans (congrArg P.pack gx)) h0
  have ev : ∀ᶠ t in 𝓝 p, ‖(G t.val).1‖ = 1 ∧ T (G t.val) = t.val := by
    have ct : Tendsto g (𝓝 p) (𝓝 (P.origin x)) := gx ▸ cg.tendsto
    filter_upwards [eG,eg,ct.eventually he,i.open_target.eventually_mem (i.map_source hx)]
      with t hg hl ht hmem
    change G t.val = P.pack (g t) at hg
    change P.l (g t) = D.symm (i.symm t) at hl
    rw [hg,ht,hl,D.apply_symm_apply,i.right_inv hmem]
    exact ⟨(P.e (g t).1).1.property,rfl⟩
  rw [nhds_subtype_eq_comap] at ev
  obtain ⟨W,hw,w⟩ := mem_comap.mp ev
  filter_upwards [hw] with t ht h
  have hm : t ∈ modelSet (d+1) M.kind := by rw [hk]; exact h
  exact w (a := ⟨t,hm⟩) ht

end Patch

theorem ambient_iff {X : Type*} [TopologicalSpace X]
    {L M : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {m : ℕ} {D : Set (ModelData.Euclidean m)} {g : D → X} {x : D}
    {i : X → L} {T : L → M} {H : M → L}
    (ht : ContDiff ℝ ∞ T) (hh : Nice H (T (i (g x))))
    (inv : ∀ᶠ t in 𝓝 x, H (T (i (g t))) = i (g t)) :
    ambient i D g x ↔ ambient (T ∘ i) D g x := by
  refine ⟨fun h => ambient_comp h isOpen_univ (mem_univ _) ht.contDiffOn,fun h => ?_⟩
  obtain ⟨V,ho,hx,hH⟩ := hh
  exact ambient_eq (ambient_comp h ho hx hH) inv

namespace Patch
variable {z : Wall k q} (P : Patch S z) [Nonempty P.Full]
  {T : Space k q → E d} {H : E d → Space k q} {x : P.X}

theorem frame (hx : ‖(P.e x).2.val‖ < 1) (ht : ContDiff ℝ ∞ T)
    (et : T (P.pack (P.mid x)) = p)
    (hn : Nice H p) (eh : H p = P.pack (P.mid x))
    (right : ∀ᶠ y in 𝓝 p, ‖(H y).1‖ = 1 ∧ T (H y) = y)
    (left : ∀ᶠ z in 𝓝 (P.pack (P.mid x)), ‖z.1‖ = 1 → H (T z) = z) :
    ∃ L : Frame (tests S.rounding id) (S.old (b (P.e x))) p, L.read = P.read T := by
  rw [← P.mid_eq x]
  let j := (P.pack (I := Ioo (-P.r) P.r))
  let m := P.mid x
  have ej : IsEmbedding j := P.pack_emb
  let g := invFun j ∘ H
  have gm : g p = m := by unfold g; rw [comp_apply,eh]; exact leftInverse_invFun ej.injective _
  have ct : Tendsto H (𝓝 p) (𝓝 (j m)) := by simpa only [eh] using hn.diff.continuousAt.tendsto
  have ge : j ∘ g =ᶠ[𝓝 p] H := by
    filter_upwards [ct.eventually (P.cyl hx),right] with y hy hr
    exact invFun_eq (hy hr.1)
  have cg : Tendsto g (𝓝 p) (𝓝 m) := ej.tendsto_nhds_iff.mpr (ct.congr' ge.symm)
  obtain ⟨ci,ei⟩ := inv_near P.je m
  have hr : P.read T (P.j m) = p := (P.read_eq _ _).trans et
  have cr : Tendsto (P.read T) (𝓝 (P.j m)) (𝓝 p) := by
    have c := (ht.continuous.tendsto (j m)).comp ((ej.continuous.tendsto m).comp ci)
    exact et ▸ c
  refine ⟨⟨P.read T,hr,?_,fun h => h.1,?_,P.j ∘ g,congrArg P.j gm,?_,?_,?_,?_⟩,rfl⟩
  · exact show Tendsto _ _ _ from hr.symm ▸ cr
  · intro l D f t hf cf
    obtain ⟨a,ca,ea⟩ := lift_germ P.je cf ⟨m,hf.symm⟩
    have am := P.je.injective (ea.eq_of_nhds.trans hf)
    have c : Tendsto a (𝓝 t) (𝓝 m) := by simpa only [am] using ca.tendsto
    have h1 : tests S.rounding id D f t ↔ band P.e _ D a t :=
      Iff.trans ⟨fun h => test_congr _ h ea.symm,fun h => test_congr _ h ea⟩
        (P.jm m rfl l D a t am).symm
    have h2 : ambient j D a t ↔ ambient (T ∘ j) D a t := by
      apply ambient_iff (H := H) ht
      · rw [am,show T (j m) = p from et]; exact hn
      · filter_upwards [((ej.continuous.tendsto m).comp c).eventually left] with y hy
        exact hy (P.e (a y).1).1.property
    have eq : (T ∘ j) ∘ a =ᶠ[𝓝 t] P.read T ∘ f := by
      filter_upwards [ea] with y hy
      exact (P.read_eq T (a y)).symm.trans (congrArg _ hy)
    exact h1.trans (h2.trans ⟨fun h => ambient_eq h eq,fun h => ambient_eq h eq.symm⟩)
  · have t := (P.je.continuous.tendsto m).comp cg
    simpa only [ContinuousAt,comp_apply,gm] using t
  · filter_upwards [hn.near,eventually_eventually_nhds.mpr ge] with t ht hg
    have e : j ∘ g =ᶠ[𝓝 t] H := hg
    exact P.je.continuous.continuousAt.comp (ej.isInducing.continuousAt_iff.mpr
      (ht.diff.continuousAt.congr e.symm))
  · filter_upwards [ge,right] with y hy h
    exact (P.read_eq T (g y)).trans ((congrArg T hy).trans h.2)
  · filter_upwards [ei,((ej.continuous.tendsto m).comp ci).eventually left] with y hy h
    have eq : H (P.read T y) = j (invFun P.j y) := h (P.e _).1.property
    change P.j (invFun j (H (P.read T y))) = y
    rw [eq,leftInverse_invFun ej.injective]
    exact hy

end Patch

def BlockAt (r : Handle k q → E d) (x : Handle k q) : Prop :=
  ContinuousAt r x ∧ ∀ m (D : Set (ModelData.Euclidean m)) (f : D → Handle k q) t,
    f t = x → ContinuousAt f t → (handlePlots k q D f t ↔ ambient r D f t)

def BlockReg (r : Handle k q → E d) (x : Handle k q) : Prop :=
  (∃ V ∈ 𝓝 x, InjOn r V) ∧ ∀ᶠ y in 𝓝 x, BlockAt r y

namespace Patch
variable {z : Wall k q} (P : Patch S z) [Nonempty P.Full]
  {T : Space k q → E d} {H : E d → Space k q} {x : P.X}

def rev (v : Space k q) : Space k q := (v.1,v.2.1,-v.2.2)

omit [Nonempty P.Full] in
theorem rev_iff {m : ℕ} {D : Set (ModelData.Euclidean m)} (f : D → P.Half) (t : D) :
    ambient P.pack D f t ↔ ambient (rev ∘ P.pack) D f t := by
  have h : ContDiff ℝ ∞ (@rev k q) := by unfold rev; fun_prop
  exact ambient_iff (H := rev) h (Nice.of_global h)
    (Eventually.of_forall fun y => by simp [rev])

theorem block_reg (ht : ContDiff ℝ ∞ T)
    (et : T (P.pack (P.mid x)) = p)
    (hn : Nice H p)
    (left : ∀ᶠ z in 𝓝 (P.pack (P.mid x)), ‖z.1‖ = 1 → H (T z) = z) :
    BlockReg (P.read T ∘ S.block) (wall (P.e x)) := by
  let j : P.Half → Space k q := rev ∘ P.pack
  have c : Continuous j := by
    have h : Continuous (@rev k q) := by unfold rev; fun_prop
    exact h.comp P.pack_emb.continuous
  have eq (y : P.Half) : P.read T (S.block (P.h y)) = T (j y) := by
    rw [← P.minus_eq,P.read_eq]; rfl
  have e : j (P.origin x) = P.pack (P.mid x) := by simp [j,rev,pack,origin,mid]
  have ct : Tendsto j (𝓝 (P.origin x)) (𝓝 (P.pack (P.mid x))) := e ▸ c.tendsto _
  have ev : ∀ᶠ y in 𝓝 (P.origin x), Nice H (T (j y)) ∧ H (T (j y)) = j y := by
    have tc := (ht.continuous.tendsto _).comp ct
    rw [et] at tc
    filter_upwards [ct.eventually left,tc.eventually hn.near] with y hy hu
    exact ⟨hu,hy (P.e y.1).1.property⟩
  rw [show wall (P.e x) = P.h (P.origin x) from (P.zero (P.origin x) rfl).2.symm]
  constructor
  · refine ⟨_,P.he.1.isOpenMap.image_mem_nhds ev,?_⟩
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ h
    simp only [comp_apply,eq] at h
    have he : j a = j b := ha.2.symm.trans ((congrArg H h).trans hb.2)
    have hh := congrArg rev he
    simp only [j,comp_apply,rev,neg_neg,Prod.mk.eta] at hh
    exact congrArg P.h (P.pack_emb.injective hh)
  · filter_upwards [P.he.1.isOpenMap.image_mem_nhds (eventually_eventually_nhds.mpr ev)]
    rintro _ ⟨y,hy,rfl⟩
    have near : ∀ᶠ a in 𝓝 y, Nice H (T (j a)) ∧ H (T (j a)) = j a := hy
    constructor
    · let := (⟨y⟩ : Nonempty P.Half)
      obtain ⟨ci,ei⟩ := inv_near P.he.1 y
      have cc := (ht.continuous.tendsto _).comp ((c.tendsto y).comp ci)
      rw [ContinuousAt,comp_apply,eq]
      apply cc.congr'
      filter_upwards [ei] with a ha
      exact (eq _).symm.trans (congrArg (P.read T ∘ S.block) ha)
    · intro m D f t hf cf
      obtain ⟨a,ca,ea⟩ := lift_germ P.he.1 cf ⟨y,hf.symm⟩
      have am := P.he.1.injective (ea.eq_of_nhds.trans hf)
      have h1 : handlePlots k q D f t ↔ ambient P.pack D a t :=
        Iff.trans ⟨fun h => (block_local k q h).2 ea.symm,fun h => (block_local k q h).2 ea⟩
          (P.he.2 y m D a t am).symm
      have h2 : ambient j D a t ↔ ambient (T ∘ j) D a t := by
        apply ambient_iff (H := H) ht
        · rw [am]; exact near.self_of_nhds.1
        · have ct : Tendsto a (𝓝 t) (𝓝 y) := by simpa only [am] using ca.tendsto
          exact (ct.eventually near).mono fun _ h => h.2
      have ee : (T ∘ j) ∘ a =ᶠ[𝓝 t] (P.read T ∘ S.block) ∘ f :=
        ea.mono fun w hw => (eq (a w)).symm.trans (congrArg (P.read T ∘ S.block) hw)
      exact h1.trans ((P.rev_iff a t).trans (h2.trans
        ⟨fun h => ambient_eq h ee,fun h => ambient_eq h ee.symm⟩))

end Patch

def Adapted (S : Attachment M N b) (i : ModelData.ModelChart (d+1) M.kind M.X)
    (D : M.X ≃ₜ M.X) (r : N.X → E d) (w : Wall k q) : Prop :=
  D (b w) ∈ i.source ∧ D (b w) ∈ boundary M.smooth ∧
  BlockReg (r ∘ S.block) (wall w) ∧
  (∀ᶠ y in 𝓝 (b w), r (S.old y) = (i (D y)).val) ∧
  ∃ L : Frame (tests S.rounding id) (S.old (b w)) (i (D (b w))).val, L.read = r

namespace Patch
variable {z : Wall k q} (P : Patch S z) {i : ModelData.ModelChart (d+1) M.kind M.X}
    {D : M.X ≃ₜ M.X}

theorem adapt [CompactSpace M.X] (hk : M.kind = ModelKind.halfSpace)
    (hi : i ∈ M.smooth.smoothStructure.val)
    (hd : ∀ x, matchesAt (charts M.smooth) (charts M.smooth) D x)
    {K : Set (Wall k q)} (hc : IsCompact K)
    (sub : ∀ w ∈ K, w ∈ range P.e ∧ ‖w.2.val‖ < 1 ∧
      D (b w) ∈ i.source ∧ D (b w) ∈ boundary M.smooth) :
    ∃ r, ∀ w ∈ K, Adapted S i D r w := by
  let : Nonempty P.X := by obtain ⟨x,_⟩ := P.hit; exact ⟨x⟩
  let : Nonempty P.Full := ⟨P.mid (Classical.arbitrary _)⟩
  have hK : IsCompact (P.e ⁻¹' K) := by
    apply P.emb.isEmbedding.isCompact_iff.mpr
    rw [image_preimage_eq_of_subset (show K ⊆ range P.e from fun w hw => (sub w hw).1)]
    exact hc
  obtain ⟨T,ht,he⟩ := P.extend_left (D := D) hi hd hK (fun x h => (sub _ h).2.2.1)
  refine ⟨P.read T,?_⟩
  intro w hw
  obtain ⟨⟨x,rfl⟩,hx,hy,hb⟩ := sub w hw
  obtain ⟨H,hn,eh,hr,hl⟩ := P.inverse_data (D := D) hk hi hd hy hb ht (he x hw)
  have l0 : P.l (P.origin x) = b (P.e x) := (P.zero (P.origin x) rfl).1
  have et : T (P.pack (P.mid x)) = (i (D (b (P.e x)))).val :=
    (he x hw).self_of_nhds.trans (congrArg (fun y => (i (D y)).val) l0)
  refine ⟨hy,hb,P.block_reg ht et hn hl,?_,P.frame hx ht et hn eh hr hl⟩
  rw [← l0]
  filter_upwards [P.le.1.isOpenMap.image_mem_nhds (he x hw)]
  rintro _ ⟨y,hy,rfl⟩
  rw [← P.plus_eq,P.read_eq]
  exact hy

end Patch

variable {i : ModelData.ModelChart (d+1) M.kind M.X}
    {D : M.X ≃ₜ M.X} {w : Wall k q}

theorem nonpos_of_block (hk : M.kind = ModelKind.halfSpace)
    (hi : i ∈ M.smooth.smoothStructure.val) (hx : D (b w) ∈ i.source)
    (hd : ∀ z, D (b z) ∈ boundary M.smooth)
    (L : Frame (tests S.rounding id) (S.old (b w)) (i (D (b w))).val)
    (old : ∀ᶠ y in 𝓝 (b w), L.read (S.old y) = (i (D y)).val) :
    ∀ᶠ y in 𝓝 (wall w), L.read (S.block y) (last d) ≤ 0 := by
  have pos : ∀ᶠ y in 𝓝 (i (D (b w))).val, 0 ≤ y (last d) →
      ∃ x, D x ∈ i.source ∧ L.param y = S.old x ∧ (i (D x)).val = y := by
    apply right_germ (M := M) hk hx
    have c : Tendsto D.symm (𝓝 (D (b w))) (𝓝 (b w)) := by
      simpa using D.symm.continuous.tendsto (D (b w))
    filter_upwards [c.eventually old,(S.oldEmb.continuous.continuousAt.tendsto.comp c).eventually
      L.left,i.open_source.eventually_mem hx] with y ho he hy
    refine ⟨D.symm y,by simpa,?_,by simp⟩
    change L.param (L.read (S.old (D.symm y))) = S.old (D.symm y) at he
    rw [ho,D.apply_symm_apply] at he
    exact he
  have t : Tendsto S.block (𝓝 (wall w)) (𝓝 (S.old (b w))) := by
    rw [(S.meet _ _).mpr ⟨w,rfl,rfl⟩]; exact S.blockEmb.continuous.continuousAt
  have ct : Tendsto L.read (𝓝 (S.old (b w))) (𝓝 (i (D (b w))).val) := by
    simpa only [L.at_center] using L.cont.tendsto
  filter_upwards [(ct.comp t).eventually pos,t.eventually L.left] with y h e
  apply le_of_not_gt
  intro hy
  obtain ⟨x,hx,hp,eq⟩ := h hy.le
  obtain ⟨z,rfl,_⟩ := (S.meet x y).mp (hp.symm.trans e)
  have hf := (intrinsicBoundary_iff_chart M.smooth i hi _ hx).mp (hd z)
  rw [show modelFace (d+1) M.kind = ModelData.halfSpaceFace (d+1) by rw [hk]; rfl] at hf
  exact hy.ne ((show (i (D (b z))).val (last d) = 0 from hf).symm.trans (congrFun eq _))

theorem negative_param (hk : M.kind = ModelKind.halfSpace)
    (L : Frame (tests S.rounding id) (S.old (b w)) (i (D (b w))).val)
    (old : ∀ᶠ y in 𝓝 (b w), L.read (S.old y) = (i (D y)).val) :
    ∀ᶠ t in 𝓝 (i (D (b w))).val, t (last d) ≤ 0 → L.param t ∈ range S.block := by
  let := N.smooth.topologicalManifold.hausdorff
  have diskCompact (l : ℕ) : CompactSpace (Disk l) :=
    isCompact_iff_compactSpace.mp (by
      simpa [Metric.closedBall] using! isCompact_closedBall (0 : V l) 1)
  let := diskCompact k
  let := diskCompact q
  have closed := (isCompact_range S.blockEmb.continuous).isClosed
  have ct : Tendsto L.param (𝓝 (i (D (b w))).val) (𝓝 (S.old (b w))) := by
    simpa only [L.center] using L.cp.tendsto
  rw [S.oldEmb.isInducing.nhds_eq_comap] at old
  obtain ⟨V,hv,v⟩ := mem_comap.mp old
  have strict : ∀ᶠ t in 𝓝 (i (D (b w))).val, t (last d) < 0 → L.param t ∈ range S.block := by
    filter_upwards [ct.eventually hv,L.right] with t ht he hn
    rcases cover S.toPushout (L.param t) with ⟨y,hy⟩|h
    · have hm : 0 ≤ (i (D y)).val (last d) := by
        have a : ∀ v ∈ ModelData.modelSet (d+1) M.kind, 0 ≤ v (last d) := by
          rw [hk]; exact fun _ h => h
        exact a _ (i (D y)).property
      have eq : (i (D y)).val = t := (v (a := y) (by rw [mem_preimage,hy]; exact ht)).symm.trans
        ((congrArg L.read hy).trans he)
      exact (hn.not_ge (eq ▸ hm)).elim
    · exact h
  filter_upwards [L.cn,eventually_eventually_nhds.mpr strict] with t hc hs ht
  let l := fun a : ℝ => t - a • inward d
  have c : Tendsto l (𝓝[>] 0) (𝓝 t) := by
    have h := (show Continuous l by unfold l; fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0)
    simpa [ContinuousWithinAt,l] using h
  apply closed.mem_of_tendsto (hc.tendsto.comp c)
  filter_upwards [c.eventually hs,self_mem_nhdsWithin] with a ha ha'
  exact ha (by simp [l,inward]; exact ht.trans_lt ha')

theorem block_extend {r s : Handle k q → E d} {C : Handle k q ≃ₜ Handle k q}
    (hC : ∀ x, matchesAt (handlePlots k q) (handlePlots k q) C x)
    {K : Set (Handle k q)} (hc : IsCompact K)
    (h : ∀ x ∈ K, BlockReg r x ∧ BlockReg s (C x))
    {V : Set (Handle k q)} (hv : IsOpen V) (kv : K ⊆ V) (inj : InjOn r V) :
    ∃ F : E d → E d, ContDiff ℝ ∞ F ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, F (r y) = s (C y) := by
  have diskCompact (l : ℕ) : CompactSpace (Disk l) :=
    isCompact_iff_compactSpace.mp (by
      simpa [Metric.closedBall] using! isCompact_closedBall (0 : HandleData.V l) 1)
  let := diskCompact k
  let := diskCompact q
  let T := V ∩ interior {y | BlockAt r y ∧ BlockAt s (C y)}
  have sub : K ⊆ T := fun x hx => ⟨kv hx,mem_interior_iff_mem_nhds.mpr
    ((h x hx).1.2.and (C.continuous.continuousAt.eventually (h x hx).2.2))⟩
  apply extend_near (i := r) (f := s ∘ C) hc (hv.inter isOpen_interior) sub
    (fun _ h => (interior_subset h.2).1.1.continuousWithinAt) (inj.mono inter_subset_left)
  intro m D f t hf cf hr
  obtain ⟨ha,hb⟩ := interior_subset (hf (mem_univ t)).2
  exact (hb.2 m D (C ∘ f) t rfl (C.continuous.continuousAt.comp cf)).mp
    ((hC _ m D f t rfl).mp ((ha.2 m D f t rfl cf).mpr hr))

theorem foot_back (A : Pieces M b) (t : Wall k q) :
    A.base.symm (b t) = b (A.handle.foot.symm t) := by
  apply A.base.injective
  rw [A.base.apply_symm_apply,A.foot,A.handle.foot.apply_symm_apply]

theorem normalized_of_adapted (hk : M.kind = ModelKind.halfSpace)
    (hi : i ∈ M.smooth.smoothStructure.val) (A : Pieces M b)
    {r : N.X → E d} {s : O.X → E d}
    (hr : Adapted S i (Homeomorph.refl _) r w)
    (hs : Adapted U i A.base.symm s (A.handle.foot w))
    {F : E d → E d} (hf : ContDiff ℝ ∞ F)
    (ef : ∀ᶠ y in 𝓝 (wall w), F (r (S.block y)) = s (U.block (A.handle.block y))) :
    Normalized S U A i F w := by
  obtain ⟨hx,hb,br,old,L,rfl⟩ := hr
  change b w ∈ i.source at hx
  obtain ⟨hx',_,bs,old',R,er⟩ := hs
  have sign := nonpos_of_block (S := U) (D := A.base.symm) hk hi hx'
    (fun z => by rw [foot_back]; exact U.foot.2.1 (mem_range_self _))
    R (by rw [er]; exact old')
  rw [er] at sign
  have ne := negative_param (D := Homeomorph.refl _) hk L old
  have ex : ∃ R : Frame (tests U.rounding id) (U.old (A.base (b w))) (i (b w)).val, R.read = s := by
    have h := (show ∃ R : Frame (tests U.rounding id) (U.old (b (A.handle.foot w))) (i (A.base.symm (b (A.handle.foot w)))).val, R.read = s from ⟨R,er⟩)
    rwa [← A.foot,A.base.symm_apply_apply] at h
  obtain ⟨R,er⟩ := ex
  rw [← A.foot] at old'
  have both : ∀ᶠ x in 𝓝 (b w), L.read (S.old x) = (i x).val ∧
      s (U.old (A.base x)) = (i x).val := by
    filter_upwards [old,(A.base.continuous.tendsto _).eventually old'] with x h h'
    exact ⟨h,by simpa using h'⟩
  refine ⟨?_,L,R,by rwa [er],by rw [er]; exact ef.mono fun _ h => h.symm⟩
  rw [← A.handle.onWall] at bs sign
  obtain ⟨V,hv,hv'⟩ := bs.1
  obtain ⟨G,hg,eg⟩ := block_extend (r := s ∘ U.block) (s := L.read ∘ S.block)
    (C := A.handle.block.symm) (Surgery.Remark.Preserves.inv A.handle.blockSmooth)
    (isCompact_singleton (x := A.handle.block (wall w)))
    (by rintro _ rfl; rw [A.handle.block.symm_apply_apply]; exact ⟨bs,br⟩)
    isOpen_interior (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hv))
    (hv'.mono interior_subset)
  have good : ∀ᶠ x in 𝓝 (wall w), F (L.read (S.block x)) = s (U.block (A.handle.block x)) ∧
      F (L.read (S.block x)) (last d) ≤ 0 ∧ G (F (L.read (S.block x))) = L.read (S.block x) := by
    have c := A.handle.block.continuous.tendsto (wall w)
    filter_upwards [ef,c.eventually sign,c.eventually (eg _ (mem_singleton _))] with x h hn he
    rw [h]
    exact ⟨rfl,hn,by simpa using he⟩
  rw [S.blockEmb.isInducing.nhds_eq_comap,← (S.meet _ _).mpr ⟨w,rfl,rfl⟩] at good
  obtain ⟨W,hw,gw⟩ := mem_comap.mp good
  have ct : Tendsto L.param (𝓝 (i (b w)).val) (𝓝 (S.old (b w))) := by
    have h := L.cp.tendsto
    rw [L.center] at h
    exact h
  have hz := (intrinsicBoundary_iff_chart M.smooth i hi (b w) hx).mp hb
  rw [show modelFace (d+1) M.kind = ModelData.halfSpaceFace (d+1) by rw [hk]; rfl] at hz
  apply positive_of_negative (Nice.of_global hf) (Nice.of_global hg) hz
  · suffices h : ∀ᶠ x in 𝓝 (b w), (i x).val (last d) = 0 → F (i x).val = (i x).val by
      filter_upwards [right_germ (M := M) hk hx (P := fun y => y (last d) = 0 → F y = y) h] with y hy h0
      exact hy h0.ge h0
    have c := S.oldEmb.continuous.tendsto (b w)
    have ci := continuous_subtype_val.continuousAt.comp (i.continuousAt hx)
    filter_upwards [both,c.eventually hw,c.eventually L.left,ci.eventually ne] with x h ho he hn
    intro h0
    obtain ⟨y,hy⟩ := hn h0.le
    have eq : S.block y = S.old x :=
      hy.trans ((congrArg L.param h.1.symm).trans he)
    have val := (gw (a := y) (by rw [mem_preimage,eq]; exact ho)).1
    obtain ⟨z,rfl,rfl⟩ := (S.meet _ _).mp eq.symm
    rw [eq,h.1,A.handle.onWall,← (U.meet _ _).mpr ⟨A.handle.foot z,(A.foot z).symm,rfl⟩,h.2] at val
    exact val
  · filter_upwards [ne,L.right,ct.eventually hw] with y hn he hy h0
    obtain ⟨x,hx⟩ := hn h0
    have h := (gw (a := x) (by rw [mem_preimage,hx]; exact hy)).2
    have e : L.read (S.block x) = y := (congrArg L.read hx).trans he
    rwa [e] at h

theorem normalize_patches [CompactSpace M.X] : PatchNormalization S U := by
  intro μ z P Q i hk hi hx hz hu
  let : CompactSpace (HandleData.Sphere k) := isCompact_iff_compactSpace.mp
    (by simpa [Metric.sphere] using! isCompact_sphere (0 : V k) 1)
  let : CompactSpace (Disk q) := isCompact_iff_compactSpace.mp
    (by simpa [Metric.closedBall] using! isCompact_closedBall (0 : V q) 1)
  have c : Continuous (fun w : Wall k q => ‖w.2.val‖) := by fun_prop
  let J := {w | w ∈ range P.e ∧ ‖w.2.val‖ < 1 ∧ μ w ∈ range Q.e ∧
    ‖(μ w).2.val‖ < 1 ∧ b w ∈ i.source}
  have jo : IsOpen J := P.emb.isOpen_range.inter ((isOpen_lt c continuous_const).inter
    ((Q.emb.isOpen_range.preimage μ.continuous).inter
      ((isOpen_lt (c.comp μ.continuous) continuous_const).inter
        (i.open_source.preimage S.foot.2.2.1.continuous))))
  obtain ⟨K,hK,kz,kj⟩ := exists_compact_subset jo
    (show z ∈ J from ⟨P.hit,hz,Q.hit,hu,hx⟩)
  obtain ⟨r,hr⟩ := P.adapt (D := Homeomorph.refl _) hk hi
    (fun _ _ _ _ _ _ => Iff.rfl) hK (fun w hw =>
      ⟨(kj hw).1,(kj hw).2.1,(kj hw).2.2.2.2,S.foot.2.1 (mem_range_self w)⟩)
  obtain ⟨V,hv,inj⟩ := (hr z (interior_subset kz)).2.2.1.1
  have cw : Continuous (@wall k q) := RimCollar.wall_embedding.continuous
  obtain ⟨B,hB,bz,bv⟩ := exists_compact_subset
    (isOpen_interior.inter (isOpen_interior.preimage cw))
    (show z ∈ interior K ∩ wall ⁻¹' interior V from ⟨kz,mem_interior_iff_mem_nhds.mpr hv⟩)
  have bk : B ⊆ K := fun _ h => interior_subset (bv h).1
  refine ⟨interior B,isOpen_interior.mem_nhds bz,?_⟩
  intro A ha
  subst μ
  have hinv := Surgery.Remark.Preserves.inv (e := A.base) A.smooth
  obtain ⟨s,hs⟩ := Q.adapt (D := A.base.symm) hk hi hinv
    (hB.image A.handle.foot.continuous) (by
      rintro _ ⟨w,hw,rfl⟩
      have h := (kj (bk hw)).2.2
      rw [← A.foot,A.base.symm_apply_apply]
      exact ⟨h.1,h.2.1,h.2.2,U.foot.2.1 (mem_range_self w)⟩)
  have h (w) (hw : w ∈ B) := hs _ (mem_image_of_mem _ hw)
  obtain ⟨F,hF,e⟩ := block_extend (C := A.handle.block)
    (r := r ∘ S.block) (s := s ∘ U.block) A.handle.blockSmooth (hB.image cw)
    (by
      rintro _ ⟨w,hw,rfl⟩
      rw [A.handle.onWall]
      exact ⟨(hr w (bk hw)).2.2.1,(h w hw).2.2.1⟩)
    isOpen_interior (by rintro _ ⟨w,hw,rfl⟩; exact (bv hw).2) (inj.mono interior_subset)
  refine ⟨F,fun w hw => ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hw] with t ht
  exact normalized_of_adapted hk hi A (hr t (bk ht)) (h t ht) hF
    (e _ (mem_image_of_mem _ ht))

end Resolution.Signed

namespace Resolution

theorem signedCorrections {d k q : ℕ} {W Y Z : Body.{u} (d+1)} [CompactSpace W.X]
    {B : Set W.X} (bd : B ⊆ boundary W.smooth)
    (_cl : IsClopen ((Subtype.val : boundary W.smooth → W.X) ⁻¹' B))
    {a : Wall k q → W.X} (S : Attachment W Y a) (U : Attachment W Z a)
    (_ha : Disjoint B (range a)) (_hs : Disjoint (S.old '' B) S.rounding.zone)
    (_hu : Disjoint (U.old '' B) U.rounding.zone)
    (_hk : 0 < k) (A : Pieces W a) (_mark : A.base '' B = B)
    {δ : ℝ} (hd : 0 < δ) (fit : FitsRim S U A δ) :
    ∃ β > 0, β < δ ∧ ∀ z ∈ remaining S δ,
      ∃ V ∈ 𝓝 z, Corrects S U A.handle.foot B β V :=
  Signed.corrections_of_normalization S U Signed.normalize_patches bd A hd fit

end Resolution
end JointTopology.TraceCompare
