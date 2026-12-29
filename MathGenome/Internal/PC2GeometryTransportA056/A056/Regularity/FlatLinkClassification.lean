import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FlatLinkClassification
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue

open scoped InnerProductSpace ContDiff RealInnerProductSpace
open A056.SmoothLink Filter Topology Set Module
noncomputable section
namespace A056.FlatLinkClassification

variable {m : ℕ} {S : Set (E (m+1))} {T : E (m+1) → Submodule ℝ (E (m+1))}
  {ν : E (m+1) → E (m+1)}

private lemma inner_const {d n : ℕ} {f g : E d → E n} {a : E d} {c : ℝ}
    (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g a)
    (h : ∀ᶠ b in 𝓝 a, ⟪f b, g b⟫ = c) (u : E d) :
    ⟪f a, fderiv ℝ g a u⟫ + ⟪fderiv ℝ f a u, g a⟫ = 0 := by
  have he : (fun b => ⟪f b, g b⟫) =ᶠ[𝓝 a] (fun _ => c) := h
  rw [← fderiv_inner_apply ℝ hf hg, he.fderiv_eq]
  simp

private lemma radial {d n : ℕ} {f : E d → E n} {a : E d}
    (hf : DifferentiableAt ℝ f a) (h : ∀ᶠ b in 𝓝 a, ‖f b‖ = 1) (u : E d) :
    ⟪fderiv ℝ f a u, f a⟫ = 0 := by
  have e := inner_const (c := 1) hf hf (by
    filter_upwards [h] with b hb
    simp [hb]) u
  rw [real_inner_comm _ (f a)] at e
  linarith

variable (hm : 2 ≤ m) (hs : IsLink S T) (hn : LinkNormal S T ν)
include hs in
private lemma unit {x} (hx : x ∈ S) : ‖x‖ = 1 := by
  simpa [Metric.mem_sphere] using hs.2.1 hx

include hs in
private lemma tangent {x} (hx : x ∈ S) :
    x ∈ (T x)ᗮ ∧ finrank ℝ (T x) = m-1 := by
  obtain ⟨D,O,p,hD,_,ho,he,_,hp,hr⟩ := hs.2.2 x hx
  obtain ⟨a,ha,rfl⟩ := (show x ∈ p '' D by rw [he]; exact ⟨hx,ho⟩)
  rw [← (hr a ha).2]
  constructor
  · apply (Submodule.mem_orthogonal _ _).2
    rintro _ ⟨u,rfl⟩
    apply radial ((hp.differentiableOn (by simp)).differentiableAt (hD.mem_nhds ha))
    filter_upwards [hD.mem_nhds ha] with b hb
    exact unit hs (show p b ∈ S ∩ O by rw [← he]; exact ⟨b,hb,rfl⟩).1
  · exact (LinearMap.finrank_range_of_inj (f := (fderiv ℝ p a).toLinearMap)
      (hr a ha).1).trans finrank_euclideanSpace_fin

include hm hs hn in
private lemma decompose {x z} (hx : x ∈ S) (hz : z ∈ (T x)ᗮ) :
    z = ⟪x,z⟫ • x + ⟪ν x,z⟫ • ν x := by
  obtain ⟨hu,hv⟩ := hn.1.2 x hx
  obtain ⟨hr,hd⟩ := tangent hs hx
  have hx1 := unit hs hx
  have h0 := hn.2 x hx
  have h1 : ⟪x,ν x⟫ = 0 := (real_inner_comm _ _).trans h0
  have hi : LinearIndependent ℝ ![x, ν x] := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i
      fin_cases i <;> simp [← norm_ne_zero_iff, hx1, hu]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact h1
      · exact h0
      · exact (hij rfl).elim
  have hd' := finrank_span_eq_card hi
  have er : range ![x,ν x] = {x,ν x} := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl|h)
      · exact ⟨0,rfl⟩
      · exact ⟨1, show ν x = y from h.symm⟩
  rw [er,Fintype.card_fin] at hd'
  have he : Submodule.span ℝ {x, ν x} = (T x)ᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro y (rfl|hy)
      · exact hr
      · exact (show y = ν x from hy).symm ▸ hv
    · have ht := (T x).finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin] at ht
      omega
  rw [← he] at hz
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hz
  simp [inner_add_right, real_inner_smul_right, h0,h1,hx1,hu]

include hm hs hn in
private lemma proj_formula {x} (hx : x ∈ S) (w : E (m+1)) :
    project T x w = w - (⟪x,w⟫ • x + ⟪ν x,w⟫ • ν x) := by
  have hp : project T x w ∈ T x := ((T x).orthogonalProjectionOnto w).property
  have h := decompose hm hs hn hx (z := w - project T x w)
    (Submodule.sub_starProjection_mem_orthogonal w)
  rw [inner_sub_right, inner_sub_right,
    (Submodule.mem_orthogonal' _ _).mp (tangent hs hx).1 _ hp,
    (Submodule.mem_orthogonal' _ _).mp (hn.1.2 x hx).2 _ hp, sub_zero, sub_zero] at h
  rw [← h, sub_sub_cancel]

include hn in
private lemma diffNormal {x} (hx : x ∈ S) : DifferentiableWithinAt ℝ ν S x := by
  obtain ⟨g,hg,he⟩ := hn.1.1 x hx
  exact (hg.differentiableAt (by simp)).differentiableWithinAt.congr_of_eventuallyEq he
    (he.eq_of_nhdsWithin hx)

include hm hs hn in
private lemma diffProj {x} (hx : x ∈ S) (w : E (m+1)) :
    DifferentiableWithinAt ℝ (fun y => project T y w) S x := by
  have hd := diffNormal hn hx
  have hi : DifferentiableWithinAt ℝ id S x := differentiableWithinAt_id
  have hc : DifferentiableWithinAt ℝ (fun _ => w) S x := differentiableWithinAt_const _
  exact (hc.sub (((hi.inner ℝ hc).smul hi).add ((hd.inner ℝ hc).smul hd))).congr_of_eventuallyEq
    (eventually_mem_nhdsWithin.mono fun y hy => proj_formula hm hs hn hy w)
    (proj_formula hm hs hn hx w)

variable (flat : ∀ x ∈ S, ∀ a : Fin 2 → E (m+1), (∀ i, a i ∈ T x) →
  secondForm S T ν x a = 0)

include hm hs hn flat in
private lemma chart_zero {p : E (m-1) → E (m+1)} {a : E (m-1)}
    (hp : DifferentiableAt ℝ p a) (h : ∀ᶠ b in 𝓝 a, p b ∈ S)
    (hr : (fderiv ℝ p a).range = T (p a)) :
    DifferentiableAt ℝ (ν ∘ p) a ∧ fderiv ℝ (ν ∘ p) a = 0 := by
  have hx := h.self_of_nhds
  have hd := ((diffNormal hn hx).hasFDerivWithinAt.comp_hasFDerivAt a hp.hasFDerivAt h).differentiableAt
  refine ⟨hd, ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  have hu : fderiv ℝ p a u ∈ T (p a) := by rw [← hr]; exact ⟨u,rfl⟩
  have hnz := radial hd (h.mono fun b hb => (hn.1.2 _ hb).1) u
  have hrz := inner_const hd hp (h.mono fun b hb => hn.2 _ hb) u
  rw [show ⟪(ν ∘ p) a, fderiv ℝ p a u⟫ = 0 from
    (Submodule.mem_orthogonal' _ _).mp (hn.1.2 _ hx).2 _ hu, zero_add] at hrz
  have hz : fderiv ℝ (ν ∘ p) a u ∈ (T (p a))ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    let Y := fun y => project T y w
    have hy : HasFDerivAt (Y ∘ p) ((fderivWithin ℝ Y S (p a)).comp (fderiv ℝ p a)) a :=
      (diffProj hm hs hn hx w).hasFDerivWithinAt.comp_hasFDerivAt a hp.hasFDerivAt h
    have e := inner_const (c := 0) hy.differentiableAt hd (by
      filter_upwards [h] with b hb
      exact (Submodule.mem_orthogonal _ _).mp (hn.1.2 _ hb).2 _
        ((T (p b)).orthogonalProjectionOnto w).property) u
    have hf := flat _ hx ![fderiv ℝ p a u,w] (by
      intro i
      fin_cases i
      · exact hu
      · exact hw)
    change ⟪fderivWithin ℝ Y S (p a) ((T (p a)).starProjection (fderiv ℝ p a u)),ν (p a)⟫ = 0 at hf
    rw [Submodule.starProjection_eq_self_iff.mpr hu] at hf
    rw [hy.fderiv, ContinuousLinearMap.comp_apply, show (Y ∘ p) a = w from
      Submodule.starProjection_eq_self_iff.mpr hw] at e
    change ⟪w,_⟫ + ⟪_,ν (p a)⟫ = 0 at e
    rwa [hf,add_zero] at e
  have e := decompose hm hs hn hx hz
  rw [real_inner_comm _ (p a), hrz, real_inner_comm _ (ν (p a))] at e
  change ⟪_,ν (p a)⟫ = 0 at hnz
  simpa [hnz] using e

/- Maximize height in a prescribed equatorial direction on one normal fiber. -/
include hm hs hn flat in
private lemma fill (hc : IsCompact S) {x} (hx : x ∈ S) {y : E (m+1)}
    (hy : ‖y‖ = 1) (ho : ⟪ν x,y⟫ = 0) : y ∈ S ∧ ν y = ν x := by
  let K := S ∩ ν ⁻¹' {ν x}
  have hcont : ContinuousOn ν S := fun z hz => (diffNormal hn hz).continuousWithinAt
  have hk : IsCompact K := hc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed hc.isClosed isClosed_singleton) inter_subset_left
  obtain ⟨z,hz,hmax⟩ := hk.exists_isMaxOn (show K.Nonempty from ⟨x,hx,rfl⟩)
    (show ContinuousOn (fun t => ⟪t,y⟫) K from (continuous_id.inner continuous_const).continuousOn)
  have hzν : ν z = ν x := hz.2
  obtain ⟨D,O,p,hD,_,hO,he,_,hp,hr⟩ := hs.2.2 z hz.1
  obtain ⟨a,ha,rfl⟩ := (show z ∈ p '' D by rw [he]; exact ⟨hz.1,hO⟩)
  have hps : ∀ b ∈ D, p b ∈ S := fun b hb =>
    (show p b ∈ S ∩ O by rw [← he]; exact ⟨b,hb,rfl⟩).1
  have dp := (hp.differentiableOn (by simp)).differentiableAt (hD.mem_nhds ha)
  have hzero := fun b (hb : b ∈ D) => chart_zero hm hs hn flat
    ((hp.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hb))
    (Filter.Eventually.mono (hD.eventually_mem hb) fun c hc' => hps c hc') (hr b hb).2
  have hopen := hD.isOpen_inter_preimage_of_fderiv_eq_zero
    (f := ν ∘ p) (fun b hb => (hzero b hb).1.differentiableWithinAt)
    (fun b hb => (hzero b hb).2) {ν x}
  have hev : ∀ᶠ b in 𝓝 a, p b ∈ K := by
    filter_upwards [hopen.mem_nhds (show a ∈ D ∩ (ν ∘ p) ⁻¹' {ν x} from ⟨ha,hzν⟩)] with b hb
    exact ⟨hps b hb.1,hb.2⟩
  have hloc : IsLocalMax (fun b => ⟪p b,y⟫) a := hev.mono fun _ hb => hmax hb
  have hperp : y ∈ (T (p a))ᗮ := by
    rw [← (hr a ha).2]
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨u,rfl⟩
    have e := fderiv_inner_apply ℝ dp (differentiableAt_const y) u
    rw [hloc.fderiv_eq_zero] at e
    simpa using e.symm
  have e := decompose hm hs hn hz.1 hperp
  rw [hzν,ho,zero_smul,add_zero] at e
  have hpa := unit hs hz.1
  have habs : |⟪p a,y⟫| = 1 := by
    simpa [norm_smul,hpa,hy,Real.norm_eq_abs] using (congrArg norm e).symm
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp habs with hpos|hneg
  · rw [hpos,one_smul] at e
    rw [e]
    exact ⟨hz.1,hzν⟩
  · have ec : p =ᶠ[𝓝 a] fun _ => -y := by
      filter_upwards [hev] with b hb
      have hle : ⟪p b,y⟫ ≤ ⟪p a,y⟫ := hmax hb
      apply eq_neg_of_add_eq_zero_left
      apply norm_eq_zero.mp
      have heq := norm_add_sq_real (p b) y
      rw [unit hs hb.1,hy] at heq
      nlinarith [norm_nonneg (p b + y)]
    have hd := (tangent hs hz.1).2
    rw [← (hr a ha).2, ec.fderiv_eq] at hd
    rw [fderiv_const_apply] at hd
    change finrank ℝ (LinearMap.range (0 : E (m-1) →ₗ[ℝ] E (m+1))) = m-1 at hd
    rw [LinearMap.range_zero, finrank_bot] at hd
    omega

include hm in
private lemma meet (v w : E (m+1)) :
    ∃ y, ‖y‖ = 1 ∧ ⟪v,y⟫ = 0 ∧ ⟪w,y⟫ = 0 := by
  let L := Submodule.span ℝ (range ![v,w])
  have hle : finrank ℝ L ≤ 2 := by
    exact finrank_range_le_card (R := ℝ) ![v,w]
  have hne : Lᗮ ≠ ⊥ := by
    intro he
    have hd := L.finrank_add_finrank_orthogonal
    rw [he, finrank_euclideanSpace_fin] at hd
    simp at hd
    omega
  obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hy : NormedSpace.normalize z ∈ Lᗮ := Lᗮ.smul_mem _ hz
  have h := (Submodule.mem_orthogonal _ _).mp hy
  exact ⟨_,NormedSpace.norm_normalize_eq_one_iff.mpr hz0,
    h v (Submodule.subset_span ⟨0,rfl⟩),h w (Submodule.subset_span ⟨1,rfl⟩)⟩

include hm in
private lemma equator (v : E (m+1)) (hv : ‖v‖ = 1) :
    IsConnected {y | ‖y‖ = 1 ∧ ⟪v,y⟫ = 0} := by
  let L := (Submodule.span ℝ {v})ᗮ
  have : Fact (finrank ℝ (E (m+1)) = m+1) := ⟨finrank_euclideanSpace_fin⟩
  have hd : finrank ℝ L = m := Submodule.finrank_orthogonal_span_singleton
    (show v ≠ 0 by simp [← norm_ne_zero_iff,hv])
  have hh := isConnected_sphere (one_lt_rank_of_one_lt_finrank
    (show 1 < finrank ℝ L by omega)) (0 : L) (show (0:ℝ) ≤ 1 by norm_num)
  have he : L.subtype '' Metric.sphere 0 1 = {y | ‖y‖ = 1 ∧ ⟪v,y⟫ = 0} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨show ‖z‖ = 1 by simpa [Metric.mem_sphere] using hz,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property⟩
    · rintro ⟨hy,ho⟩
      refine ⟨⟨y,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ho⟩,?_,rfl⟩
      simpa [Metric.mem_sphere] using hy
  rw [← he]
  exact hh.image _ continuous_subtype_val.continuousOn

theorem classification :
  ∀ {m : ℕ} {S : Set (E (m+1))} {T : E (m+1) → Submodule ℝ (E (m+1))}
    {ν : E (m+1) → E (m+1)}, 2 ≤ m → IsLink S T → S.Nonempty → IsCompact S →
    LinkNormal S T ν →
    (∀ x ∈ S, ∀ a : Fin 2 → E (m+1), (∀ i, a i ∈ T x) → secondForm S T ν x a = 0) →
    IsConnected S ∧ ∀ x ∈ S, (∀ y ∈ S, ν y = ν x) ∧
      connectedComponentIn S x = {y | ‖y‖ = 1 ∧ ⟪ν x, y⟫_ℝ = 0} := by
  intro m S T ν hm hs hne hc hn flat
  have hconst : ∀ x ∈ S, ∀ y ∈ S, ν y = ν x := by
    intro x hx y hy
    obtain ⟨z,hz,hx',hy'⟩ := meet hm (ν x) (ν y)
    exact (fill hm hs hn flat hc hy hz hy').2.symm.trans (fill hm hs hn flat hc hx hz hx').2
  have heq : ∀ x ∈ S, S = {y | ‖y‖ = 1 ∧ ⟪ν x,y⟫ = 0} := by
    intro x hx
    ext y
    constructor
    · intro hy
      exact ⟨unit hs hy, by rw [← hconst x hx y hy]; exact hn.2 _ hy⟩
    · rintro ⟨hu,ho⟩
      exact (fill hm hs hn flat hc hx hu ho).1
  obtain ⟨x,hx⟩ := hne
  have hconn : IsConnected S := (heq x hx).symm ▸ equator hm (ν x) (hn.1.2 _ hx).1
  exact ⟨hconn, fun y hy => ⟨hconst y hy,
    (hconn.isPreconnected.connectedComponentIn hy).trans (heq y hy)⟩⟩

end A056.FlatLinkClassification
