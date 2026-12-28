import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveSmooth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_17
open Topology Filter SmoothManifolds.ModelData
open scoped ContDiff
noncomputable section
namespace JointTopology.Whitney.Branch
open Bundles.Projective
def G : Atlas := geometry (interleave 1)

lemma patch_line (i : Fin 2) (z : ℂ) :
    patch G i z = line (Bundles.Projective.insert i (fun _ : Fin 1 => z)) := by
  change line (Bundles.Projective.insert i ((interleave 1).symm (interleave 1 (fun _ => z)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

lemma emb (i : Fin 2) : IsOpenEmbedding (patch G i) := by
  let e : ℂ ≃ₜ (Fin 1 → ℂ) :=
    { toFun := fun z _ => z
      invFun := fun x => x 0
      left_inv := fun _ => rfl
      right_inv := fun x => funext fun j => congrArg x (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_apply _ }
  exact ((G.chart i).symm.isOpenEmbedding (G.target i)).comp
    ((Homeomorph.Set.univ (Euclidean 2)).symm.isOpenEmbedding.comp
    (G.coords.toHomeomorph.isOpenEmbedding.comp e.isOpenEmbedding))

local notation "Z" => patch G 0
local notation "W" => patch G 1

lemma overlap_eq (w : ℂ) (hw : w ≠ 0) : W w = Z w⁻¹ := by
  rw [patch_line, patch_line, line_minor]
  intro i j
  fin_cases i <;> fin_cases j
  · change w * 1 = 1 * w; ring
  · change w * w⁻¹ = 1 * 1; simp [hw]
  · change (1 : ℂ) * 1 = w⁻¹ * w; simp [hw]
  · change (1 : ℂ) * w⁻¹ = w⁻¹ * 1; ring

lemma sep (z : ℂ) : Z z ≠ W 0 := by
  rw [patch_line, patch_line, Ne, line_minor]
  intro h
  have e := h 0 1
  change (1 : ℂ) * 1 = 0 * z at e
  simp at e

lemma cover (p : SphereLine) : (∃ z, p = Z z) ∨ p = W 0 := by
  obtain ⟨i,hi⟩ := domain_cover p
  have e : p = patch G i (affine i p 0) := by
    rw [patch_line]
    have he : (fun _ : Fin 1 => affine i p 0) = affine i p :=
      funext fun j => congrArg (affine i p) (Subsingleton.elim _ _)
    rw [he, insert_affine i p hi]
  fin_cases i
  · exact Or.inl ⟨_,e⟩
  change p = W (affine 1 p 0) at e
  by_cases h : affine 1 p 0 = 0
  · exact Or.inr (e.trans (congrArg W h))
  exact Or.inl ⟨_,e.trans (overlap_eq _ h)⟩

variable {q : ℕ} {U : Set (Euclidean q)}
lemma tests (q : ℕ) : Tests q := by
  have bij (x : LocalModel q) :
      Function.Bijective (fderiv ℝ square x) ↔ x.2 ≠ 0 := by
    have de (v : LocalModel q) :
        fderiv ℝ square x v = (v.1, (x.2 + x.2) * v.2) := by
      have ds := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
      unfold square
      simp only [pow_two]
      have hd := (hasFDerivAt_fst.prodMk (ds.mul ds)).fderiv
      simp only [Pi.mul_apply] at hd
      rw [hd]
      simp [add_mul]
    constructor
    · intro h hz
      have hn := h.1 (a₁ := (0,0)) (a₂ := (0,1)) (by simp [de,hz])
      simp at hn
    intro h
    have hn : x.2 + x.2 ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero h
    constructor
    · intro a b he
      rw [de,de,Prod.mk.injEq] at he
      exact Prod.ext he.1 (mul_left_cancel₀ hn he.2)
    intro y
    exact ⟨(y.1,y.2 / (x.2 + x.2)), by simp [de, mul_div_cancel₀ _ hn]⟩
  refine ⟨fun x => ⟨by unfold square; fun_prop, bij x, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hasFDerivAt_fst.fderiv]
    exact fun y => ⟨(y,0),rfl⟩
  · intro t
    rw [fderiv_id]
    exact ⟨Function.bijective_id, LinearMap.ker_eq_bot.mpr Function.injective_id⟩
  · exact fun x h => LinearMap.ker_eq_bot.mpr ((bij x).mpr h).1
  · intro t
    refine ⟨by unfold axis; fun_prop,?_⟩
    change Function.Injective (fderiv ℝ (fun x => (id x,(0 : ℂ))) t)
    rw [((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (0 : ℂ) t)).fderiv]
    exact fun x y h => congrArg Prod.fst h
  · refine ⟨(LinearEquiv.ofFinrankEq _ _ ?_).toContinuousLinearEquiv⟩
    simp [LocalModel,Euclidean,Module.finrank_prod,Complex.finrank_real_complex]
  intro x t L M τ ℓ K ht
  have he : τ = ⊤ := by
    have e : τ.starProjection = (⊤ : Plane (q+2)).starProjection := by
      apply tendsto_nhds_unique ht
      apply tendsto_const_nhds.congr'
      filter_upwards with i
      apply congrArg (fun P : Plane (q+2) => P.starProjection)
      simp only [fderiv_id]
      have eq : LinearMap.range (ContinuousLinearMap.id ℝ (LocalModel q)).toLinearMap = ⊤ :=
        LinearMap.range_eq_top.mpr Function.surjective_id
      rw [eq,Submodule.map_top, LinearMap.range_eq_top.mpr (L i).surjective]
    apply top_unique
    intro v hv
    rw [← Submodule.starProjection_eq_self_iff,e,Submodule.starProjection_eq_self_iff]
    exact hv
  rw [he, fderiv_id, LinearMap.ker_eq_bot.mpr (show Function.Injective
    (ContinuousLinearMap.id ℝ (Euclidean q)).toLinearMap from Function.injective_id)]
  simp

lemma pieces (a : U → ℂ) (ha : Continuous a) :
    Pieces U (fun t => Z (a t)) (fun _ => W 0) := by
  let : T2Space SphereLine := lines_t2
  have h := (emb 0).continuous.comp ha
  have hc := isClosed_eq (continuous_snd (X := U) (Y := SphereLine)) (h.comp continuous_fst)
  have hd := isClosed_eq (continuous_snd (X := U) (Y := SphereLine))
    (continuous_const (y := W 0))
  refine ⟨h,continuous_const,hc,hd,Set.disjoint_left.mpr ?_,(hc.union hd).isOpen_compl,?_⟩
  · exact fun x hx hy => sep _ (Eq.trans (Eq.symm hx) hy)
  rintro ⟨t,p⟩
  let R := regular U (fun t => Z (a t)) (fun _ => W 0)
  have hf (z : ℂ) : (t,Z z) ∈ closure R := by
    have c : Continuous (fun y => (t,Z y)) := continuous_const.prodMk (emb 0).continuous
    apply c.closure_preimage_subset R
    refine closure_mono ?_ (dense_compl_singleton (a t) z)
    intro y hy
    exact fun h' => h'.elim (fun he => hy ((emb 0).injective he)) (sep y)
  rcases cover p with ⟨z,rfl⟩ | rfl
  · exact hf z
  have c : Continuous (fun y => (t,W y)) := continuous_const.prodMk (emb 1).continuous
  change (t,W 0) ∈ closure R
  rw [← closure_closure]
  apply c.closure_preimage_subset
  refine closure_mono ?_ (dense_compl_singleton (0 : ℂ) 0)
  intro w hw
  change (t,W w) ∈ closure R
  rw [overlap_eq w hw]
  exact hf _

def act (U : Set (Euclidean q)) (a : Euclidean q → ℂ) (n : ℕ) : MapOver U :=
  fun x => (x.1, Function.extend Z (fun z => Z (z^n + a x.1)) (fun _ => W 0) x.2)

@[simp] lemma finite_act (a : Euclidean q → ℂ) (n : ℕ) (t : U) (z : ℂ) :
    act U a n (t,Z z) = (t,Z (z^n + a t)) := by
  simp only [act,(emb 0).injective.extend_apply]

@[simp] lemma inf_act (a : Euclidean q → ℂ) (n : ℕ) (t : U) :
    act U a n (t,W 0) = (t,W 0) := by
  unfold act
  rw [Function.extend_apply' _ _ _ (by rintro ⟨z,h⟩; exact sep z h)]

lemma rec_act (a : Euclidean q → ℂ) (n : ℕ) (hn : n ≠ 0) (t : U) (w : ℂ)
    (h : 1 + a t * w^n ≠ 0) :
    act U a n (t,W w) = (t,W (reciprocal a n (t.val,w))) := by
  by_cases hw : w = 0
  · simp [hw,reciprocal, zero_pow hn]
  have hr : reciprocal a n (t.val,w) ≠ 0 := div_ne_zero (pow_ne_zero _ hw) h
  rw [overlap_eq w hw, finite_act, overlap_eq _ hr]
  congr 2
  simp only [reciprocal, inv_div, inv_pow]
  field_simp

lemma in_chart (F : MapOver U) (i : Fin 2) (t : U) (z : ℂ)
    (f : LocalModel q → ℂ) (hf : ContDiffAt ℝ ∞ f (t.val,z))
    (he : ∀ᶠ p : U × ℂ in 𝓝 (t,z),
      F (p.1, patch G i p.2) = (p.1, patch G i (f (p.1.val,p.2)))) :
    ContinuousAt F (t, patch G i z) := by
  apply ((IsOpenEmbedding.id.prodMap (emb i)).continuousAt_iff (g := F) (x := (t,z))).mp
  have c : Continuous (fun x : U × ℂ => (x.1.val,x.2)) := by fun_prop
  have cf : ContinuousAt (fun x : U × ℂ => f (x.1.val,x.2)) (t,z) :=
    hf.continuousAt.comp (f := fun x : U × ℂ => (x.1.val,x.2)) c.continuousAt
  exact (continuous_fst.continuousAt.prodMk ((emb i).continuous.continuousAt.comp cf)).congr
    (he.mono fun _ h => h.symm)

lemma smooth_act (hU : IsOpen U) {a : Euclidean q → ℂ} (ha : ContDiffOn ℝ ∞ a U)
    (n : ℕ) (hn : n ≠ 0) : SmoothFormula U G a n (act U a n) := by
  have ca (t : U) (z : ℂ) : ContDiffAt ℝ ∞ (a ∘ Prod.fst) (t.val,z) :=
    (ha.contDiffAt (hU.mem_nhds t.property)).comp (f := Prod.fst) (t.val,z) contDiffAt_fst
  have hf (t : U) (z : ℂ) : ContDiffAt ℝ ∞ (localFormula a n) (t.val,z) :=
    (contDiffAt_snd.pow n).add (ca t z)
  let d : LocalModel q → ℂ := fun x => 1 + a x.1 * x.2^n
  have hd (t : U) : ContDiffAt ℝ ∞ d (t.val,0) :=
    contDiffAt_const.add ((ca t 0).mul (contDiffAt_snd.pow n))
  have h0 (t : U) : d (t.val,0) ≠ 0 := by simp [d,zero_pow hn]
  have hr (t : U) : ContDiffAt ℝ ∞ (reciprocal a n) (t.val,0) := by
    unfold reciprocal; simp only [div_eq_mul_inv]
    exact (contDiffAt_snd.pow n).mul ((hd t).inv (h0 t))
  have he (t : U) : ∀ᶠ p : U × ℂ in 𝓝 (t,0),
      act U a n (p.1,W p.2) = (p.1,W (reciprocal a n (p.1.val,p.2))) := by
    have c : Continuous (fun x : U × ℂ => (x.1.val,x.2)) := by fun_prop
    filter_upwards [c.continuousAt.tendsto ((hd t).continuousAt.eventually_ne (h0 t))]
      with p hp using rec_act a n hn _ _ hp
  refine ⟨continuous_iff_continuousAt.mpr ?_, fun x => rfl, fun t z => ⟨finite_act ..,hf t z⟩,
    fun t => ⟨inf_act ..,hr t,he t⟩⟩
  rintro ⟨t,p⟩
  rcases cover p with ⟨z,rfl⟩ | rfl
  · exact in_chart _ 0 t z _ (hf t z) (Eventually.of_forall fun p => finite_act ..)
  exact in_chart _ 1 t 0 _ (hr t) (he t)

lemma proper_fst (U : Set (Euclidean q)) : IsProper (Prod.fst : Family U → U) := by
  let : CompactSpace SphereLine := G.closed.1
  intro K hK
  simpa only [Set.prod_univ] using hK.prod (isCompact_univ (X := SphereLine))

lemma proper_over {F : MapOver U} (hf : Continuous F) (h : ∀ x, (F x).1 = x.1) :
    IsProper F := by
  let : T2Space SphereLine := lines_t2
  intro K hK
  apply (proper_fst U _ (hK.image continuous_fst)).of_isClosed_subset
    (hK.isClosed.preimage hf)
  exact fun x hx => ⟨F x,hx,h x⟩

lemma cancel_act (a : Euclidean q → ℂ) (x : Family U) :
    act U (-a) 1 (act U a 1 x) = x := by
  obtain ⟨t,p⟩ := x
  rcases cover p with ⟨z,rfl⟩ | rfl <;> simp

lemma normalize (a : Euclidean q → ℂ) (x : Family U) :
    act U (-a) 1 (act U a 2 x) = act U 0 2 x := by
  obtain ⟨t,p⟩ := x
  rcases cover p with ⟨z,rfl⟩ | rfl <;> simp

lemma piece_preimages (a b c : Euclidean q → ℂ) (n : ℕ)
    (h : ∀ t : U, ∀ z : ℂ, z^n + a t = c t ↔ z = b t) (x : Family U) :
    let s := fun t : U => Z (b t)
    let r := fun _ : U => W 0
    let d := fun t : U => Z (c t)
    (act U a n x ∈ sectionAt U d ↔ x ∈ sectionAt U s) ∧
    (act U a n x ∈ sectionAt U r ↔ x ∈ sectionAt U r) ∧
    (act U a n x ∈ regular U d r ↔ x ∈ regular U s r) := by
  obtain ⟨t,p⟩ := x
  rcases cover p with ⟨z,rfl⟩ | rfl <;>
    simp [regular,sectionAt, (emb 0).injective.eq_iff, h t, sep, Ne.symm (sep _)]

theorem movingBranchValue : movingBranch := by
  refine ⟨G,emb,cover,overlap_eq,?_⟩
  intro q U hU _ a ha
  have hf := smooth_act hU ha 2 (by decide)
  have hm := smooth_act hU ha.neg 1 (by decide)
  have hp := smooth_act hU ha 1 (by decide)
  let H : Family U ≃ₜ Family U :=
    { toFun := act U (-a) 1
      invFun := act U a 1
      left_inv := by intro x; simpa using cancel_act (-a) x
      right_inv := cancel_act a
      continuous_toFun := hm.1
      continuous_invFun := hp.1 }
  refine ⟨pieces (fun _ : U => 0) continuous_const,
    pieces (fun t : U => a t) ha.continuousOn.domRestrict,tests q,proper_fst U,
    act U a 2,act U 0 2,H,hf,smooth_act hU contDiffOn_const 2 (by decide),
    hm,hp,?_,proper_over hf.1 hf.2.1,normalize a,?_,?_⟩
  · intro i
    have ho : IsOpenEmbedding (fun p : U × ℂ => (p.1,patch G i p.2)) :=
      IsOpenEmbedding.id.prodMap (emb i)
    refine ⟨ho,H.symm.isOpenEmbedding.comp ho,?_⟩
    intro t z
    change (t,patch G i 0) = _ ∧ act U a 1 (t,patch G i 0) = _ ∧
      ((t,patch G i z) ∈ _ ↔ _) ∧ (act U a 1 (t,patch G i z) ∈ _ ↔ _) ∧
      (act U a 1 (t,patch G i z)).1 = t ∧
      act U a 2 (t,patch G i z) = act U a 1 (t,patch G i (z^2))
    fin_cases i
    · simp [regular,sectionAt,sep,(emb 0).injective.eq_iff]
    · by_cases hz : z = 0
      · simp [hz,regular,sectionAt]
      · simp [overlap_eq z hz,overlap_eq (z^2) (pow_ne_zero _ hz),regular,sectionAt,
          sep,(emb 0).injective.eq_iff,hz,inv_pow]
  · exact piece_preimages a 0 a 2 (fun t z => by simp)
  · exact piece_preimages (-a) a 0 1 (fun t z => by simp [← sub_eq_add_neg,sub_eq_zero])
end JointTopology.Whitney.Branch
