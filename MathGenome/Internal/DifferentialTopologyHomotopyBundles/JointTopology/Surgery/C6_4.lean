import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SBirthOrbit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_7
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
namespace JointTopology.Birth
open SmoothManifolds ModelData InteriorInverse MorseData RegularSlab Set Filter Topology Module
open scoped ContDiff
universe u
variable {n k l : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]

theorem death : deathType.{u} := by
  intro n A B C f a b hab hf hc he hr p U k l g hi
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := hi
  rw [h]
  exact (cobordism C f a b he hab hf hc hr).1

private lemma cubic {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ℝ ≃ₜ ℝ, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      ∀ x, e x = x^3/3 + ε*x := by
  let f := fun x : ℝ => x^3/3 + ε*x
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have hd (x : ℝ) : HasDerivAt f (x^2 + ε) x := by
    convert (((hasDerivAt_id' x).pow 3).div_const 3).add
      ((hasDerivAt_id' x).const_mul ε) using 1
    ring
  have hm : StrictMono f := strictMono_of_deriv_pos fun x => by
    rw [(hd x).deriv]; positivity
  have hs : Function.Surjective f := by
    intro y
    let t := |y| / ε
    have ht : 0 ≤ t := by unfold t; positivity
    have he : ε*t = |y| := mul_div_cancel₀ _ hε.ne'
    apply intermediate_value_univ (-t) t hf.continuous
    unfold f
    constructor <;> nlinarith [pow_nonneg ht 3, le_abs_self y, neg_le_abs y]
  let e := (hm.orderIsoOfSurjective f hs).toHomeomorph
  exact ⟨e,hf,e.contDiff_symm_deriv (f' := fun x => x^2+ε)
    (fun x => by positivity) hd hf,fun _ => rfl⟩

theorem heightChange (χ : Space k l → ℝ) {ε : ℝ} (hε : 0 < ε) : HeightChange χ ε := by
  obtain ⟨e,he,hi,eq⟩ := cubic hε
  let F := fun z : Space k l => (z.1,z.2.1,quadraticModel z.1 z.2.1 + e z.2.2)
  let G := fun z : Space k l => (z.1,z.2.1,e.symm (z.2.2 - quadraticModel z.1 z.2.1))
  have hF : ContDiff ℝ ∞ F := by unfold F quadraticModel squareSum; fun_prop
  have hG : ContDiff ℝ ∞ G := by unfold G quadraticModel squareSum; fun_prop
  refine ⟨⟨⟨F,G,fun z => by simp [G,F],fun z => by simp [G,F]⟩,
    hF.continuous,hG.continuous⟩,hF,hG,?_⟩
  intro z
  change F z = _
  simp [F,eq,family,base,perturb,add_assoc]

local notation "E" => ModelData.Euclidean

private lemma heightGerm (dim : n = k+l+1) {x : E n} {U : Set (E n)}
    (ho : IsOpen U) (hx : x ∈ U) {G : E n → ℝ} (hg : ContDiffOn ℝ ∞ G U)
    (hn : fderiv ℝ G x ≠ 0) :
    ∃ j : OpenPartialHomeomorph (E n) (Space k l),
      ContDiffOn ℝ ∞ j j.source ∧ ContDiffOn ℝ ∞ j.symm j.target ∧
      x ∈ j.source ∧ j x = 0 ∧ ∀ y, (j y).2.2 = G y - G x := by
  let L := fderiv ℝ G x
  have sur : Function.Surjective L.toLinearMap :=
    LinearMap.surjective_iff_ne_zero.mpr (fun h => hn (ContinuousLinearMap.ext
      fun y => DFunLike.congr_fun h y))
  obtain ⟨v,hv⟩ := sur 1
  change L v = 1 at hv
  let i := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have ri : Function.RightInverse i L := fun t => by simp [i,hv]
  have dimK : finrank ℝ L.ker = finrank ℝ (E k × E l) := by
    have h := L.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top] at h
    simp [finrank_prod,ModelData.Euclidean] at h ⊢
    omega
  let A : L.ker ≃L[ℝ] E k × E l := ContinuousLinearEquiv.ofFinrankEq dimK
  let P := A.toContinuousLinearMap.comp (L.projKerOfRightInverse i ri)
  let X := (ContinuousLinearMap.fst ℝ (E k) (E l)).comp P
  let Y := (ContinuousLinearMap.snd ℝ (E k) (E l)).comp P
  let D := X.prod (Y.prod L)
  have inj : Function.Injective D.toLinearMap := by
    intro y z h
    change (X y,Y y,L y) = (X z,Y z,L z) at h
    have hP : P y = P z := by
      have hx : X y = X z := congrArg (fun t : Space k l => t.1) h
      have hy : Y y = Y z := congrArg (fun t => t.2.1) h
      exact Prod.ext hx hy
    have eq := congrArg Subtype.val (A.injective hP)
    change y - i (L y) = z - i (L z) at eq
    rw [show L y = L z from congrArg (fun t => t.2.2) h] at eq
    exact sub_left_inj.mp eq
  let B := (LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap inj
    (by simp [finrank_prod,ModelData.Euclidean,dim,add_assoc])).toContinuousLinearEquiv
  let F := fun y => (X y - X x,Y y - Y x,G y - G x)
  have hf : ContDiffOn ℝ ∞ F U := by
    unfold F
    exact (X.contDiff.contDiffOn.sub contDiffOn_const).prodMk
      ((Y.contDiff.contDiffOn.sub contDiffOn_const).prodMk (hg.sub contDiffOn_const))
  have hfx := hf.contDiffAt (ho.mem_nhds hx)
  have hd : HasFDerivAt F (B : E n →L[ℝ] Space k l) x := by
    exact (X.hasFDerivAt.sub_const _).prodMk
      ((Y.hasFDerivAt.sub_const _).prodMk
        (((hg.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.sub_const _))
  let j := hfx.toOpenPartialHomeomorph F hd (by simp)
  let W := U ∩ (fderiv ℝ F) ⁻¹' range
    (fun e : E n ≃L[ℝ] Space k l => (e : E n →L[ℝ] Space k l))
  have hw : IsOpen W := (hf.continuousOn_fderiv_of_isOpen ho (by simp)).isOpen_inter_preimage
    ho ContinuousLinearEquiv.isOpen
  let J := j.restrOpen W hw
  refine ⟨J,hf.mono (fun _ h => h.2.1),?_,⟨hfx.mem_toOpenPartialHomeomorph_source hd
    (by simp),hx,B,hd.fderiv.symm⟩,?_,fun _ => rfl⟩
  · intro y hy
    have hs := J.map_target hy
    obtain ⟨T,hT⟩ := hs.2.2
    have h := hf.contDiffAt (ho.mem_nhds hs.2.1)
    have ht : HasFDerivAt F (T : E n →L[ℝ] Space k l) (J.symm y) := by
      change (T : E n →L[ℝ] Space k l) = _ at hT
      rw [hT]
      exact (h.differentiableAt (by simp)).hasFDerivAt
    exact (J.contDiffAt_symm hy ht h).contDiffWithinAt
  · change F x = _
    simp [F]

private lemma regularBox (dim : n = k+l+1) {S : Manifold n a M} {f : M → ℝ} {p : M}
    (hf : IsSmoothReal S f) (hp : p ∉ boundary S) (hr : ¬ IsCritical S f p)
    {U : Set M} (hu : U ∈ 𝓝 p) :
    ∃ e : OpenPartialHomeomorph M (Space k l), Box S e ∧ p ∈ e.source ∧
      e p = 0 ∧ e.source ⊆ U ∧ ∀ q ∈ e.source, (e q).2.2 = f q - f p := by
  obtain ⟨c,G,h⟩ := scalarExtension hf p
  have hn := fun hz => hr ⟨c,G,h,hz⟩
  obtain ⟨hc,hpc,V,hV,hv,hG,eq⟩ := h
  have hpa : p ∈ (ambientChart c).source := by
    refine ⟨hpc,?_⟩
    by_contra hb
    exact hp ((intrinsicBoundary_iff_chart S c hc p hpc).mpr
      ((mem_modelFace_iff_not_mem_interior (c p)).mpr hb))
  obtain ⟨j,hj,hi,hx,h0,hh⟩ := heightGerm dim hV hv hG hn
  obtain ⟨W,hw,ho,hpw⟩ := mem_nhds_iff.mp (inter_mem hu eq)
  let e := ((ambientChart c).trans j).restrOpen W ho
  refine ⟨e,⟨c,hc,j,hj,hi,fun q hq => ⟨hq.1.1.1,hq.1.1.2,hq.1.2,rfl⟩⟩,
    ⟨⟨hpa,hx⟩,hpw⟩,h0,fun q hq => (hw hq.2).1,?_⟩
  intro q hq
  exact (hh (c q).val).trans (congrArg₂ (· - ·) (hw hq.2).2 eq.eq_of_nhds)

private lemma rescale {S : Manifold n a M} {e : OpenPartialHomeomorph M (Space k l)}
    (hb : Box S e) (T : Space k l ≃ₜ Space k l) (ht : ContDiff ℝ ∞ T)
    (hi : ContDiff ℝ ∞ T.symm) : Box S (e.trans T.symm.toOpenPartialHomeomorph) := by
  obtain ⟨c,hc,j,hj,hj',he⟩ := hb
  refine ⟨c,hc,j.trans T.symm.toOpenPartialHomeomorph,
    hi.comp_contDiffOn (hj.mono inter_subset_left),
    hj'.comp ht.contDiffOn (fun _ h => h.2),?_⟩
  intro q hq
  obtain ⟨hs,hm,hx,eq⟩ := he q hq.1
  exact ⟨hs,hm,⟨hx,mem_univ _⟩,congrArg T.symm eq⟩

private lemma smallScale {χ : Space k l → ℝ} {r δ C : ℝ} (hm : Model χ r δ C)
    (H : Space k l ≃ₜ Space k l) (ε : ℝ) {V : Set (Space k l)} (ho : IsOpen V)
    (hz : (0 : Space k l) ∈ V) {h A B : ℝ} (hh : h ∈ Ioo A B) :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ tsupport χ, d • H z ∈ V ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, h + d * family χ ε s z ∈ Ioo A B := by
  let P := fun w : ℝ × Space k l × ℝ => w.1 • H w.2.1
  let Q := fun w : ℝ × Space k l × ℝ => h + w.1 * family χ ε w.2.2 w.2.1
  have cp : Continuous P := by unfold P; fun_prop
  have cq : Continuous Q := by
    have hχ := hm.1.continuous
    unfold Q family base quadraticModel squareSum perturb
    fun_prop
  have hc : IsCompact (tsupport χ) := hm.2.1
  obtain ⟨u,v,hu,_,h0,hv,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (hc.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
    ((ho.preimage cp).inter (isOpen_Ioo.preimage cq)) (by
      rintro ⟨d,z,s⟩ ⟨hd,_⟩
      change d = 0 at hd
      subst d
      exact ⟨by simpa [P] using hz, by simpa [Q] using hh⟩)
  obtain ⟨d,hdu,hd⟩ := ((hu.eventually_mem (h0 (mem_singleton 0))).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin).exists
  refine ⟨d,hd,fun z hz => ⟨?_,fun s hs => (@sub (d,z,s) ⟨hdu,hv ⟨hz,hs⟩⟩).2⟩⟩
  exact (@sub (d,z,1) ⟨hdu,hv ⟨hz,by constructor <;> norm_num⟩⟩).1

private lemma paste {S : Manifold n a M} {f : M → ℝ} (hf : IsSmoothReal S f)
    {e : OpenPartialHomeomorph M (Space k l)} (hb : Box S e)
    {K : Set (Space k l)} (hc : IsCompact K) (ht : K ⊆ e.target)
    {g : M → ℝ} {G : Space k l → ℝ} (hs : ContDiff ℝ ∞ G)
    (he : ∀ q ∈ e.source, g q = G (e q)) (ho : ∀ q ∉ e.symm '' K, g q = f q) :
    IsSmoothReal S g := by
  let _ := S.topologicalManifold.hausdorff
  intro q
  by_cases hq : q ∈ e.source
  · obtain ⟨c,hc',j,hj,_,eq⟩ := hb
    obtain ⟨hx,_,hy,_⟩ := eq q hq
    refine scalarContDiffAt_of_chart (smoothAtlas_contDiff S _) hc' hx
      ⟨j.source,j.open_source,hy,G ∘ j,hs.comp_contDiffOn hj,?_⟩
    filter_upwards [e.open_source.eventually_mem hq] with x h
    exact (congrArg G (eq x h).2.2.2.symm).trans (he x h).symm
  · have hclosed := (hc.image_of_continuousOn (e.symm.continuousOn.mono ht)).isClosed
    have h : q ∉ e.symm '' K := by
      rintro ⟨z,hz,rfl⟩
      exact hq (e.map_target (ht hz))
    apply ScalarContDiffAt.congr (hf q)
    filter_upwards [hclosed.isOpen_compl.eventually_mem h] with x hx
    exact (ho x hx).symm

private lemma dynamics {χ : Space k l → ℝ} {r δ C : ℝ} (hm : Model χ r δ C)
    (h : ℝ) :
    ∃ ε R : ℝ, ε ∈ Ioo 0 δ ∧ 0 < R ∧ R < r ∧
      ∀ d : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1, Dynamics (family χ ε s) R (Real.sqrt (ε*s)) d h := by
  obtain ⟨R,η,D,hr,hr',hη,hδ,_,H⟩ := orbit hm
  obtain ⟨ε,hε,hε'⟩ := exists_between hη
  have hδ' : ε ∈ Ioo 0 δ := ⟨hε,hε'.trans_le hδ⟩
  refine ⟨ε,R,hδ',hr,hr',?_⟩
  intro d s hs
  obtain ⟨hb,hb',hD,hv,hp,hx,ho⟩ := H ε ⟨hε,hε'⟩ s hs
  refine ⟨hb,hb',?_,hp,?_,ho⟩
  · intro z hz v
    have hd := (hm.2.2.2.2.2.2.2.2 ε hδ' s
      ⟨by linarith [hs.1],hs.2⟩).1.differentiable (by simp) z
    rw [hv z hz v, fderiv_const_add, fderiv_const_mul hd]
    simp
  · intro γ hg ht T hT
    obtain ⟨t,hle,he,hlt⟩ := hx γ hg ht T hT
    exact ⟨t,hle,he,hlt.trans_lt hD⟩


private lemma scaledDerivative {F G : Space k l → ℝ} {h d : ℝ} {z : Space k l}
    (he : G =ᶠ[𝓝 z] fun y => h + d * F y) :
    fderiv ℝ G =ᶠ[𝓝 z] d • fderiv ℝ F := by
  apply (he.fderiv (𝕜 := ℝ)).trans
  rw [← fderiv_const_smul_field]
  exact Eventually.of_forall fun y => fderiv_const_add _

private lemma scaledHessian {F G : Space k l → ℝ} {h d : ℝ} {z : Space k l}
    {i : ℕ} (hd : 0 < d) (he : G =ᶠ[𝓝 z] fun y => h + d * F y)
    (hr : RegularHessian F z i) : RegularHessian G z i := by
  have hh := (scaledDerivative he).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ F) d] at hh
  unfold RegularHessian at hr ⊢
  dsimp only
  rw [hh]
  simpa only [Pi.smul_apply,smul_apply,smul_eq_zero,
    hd.ne',false_or,smul_neg_iff_of_pos_left hd] using hr

open private axisNorm waveAbs from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SBirthOrbit

theorem insertion : insertionType.{u} := by
  classical
  intro n a M _ S f p hf hp hr U hu k hk A B hh
  obtain ⟨χ,r,δ,C,hm⟩ := birth n k (by omega) hk
  obtain ⟨ε,R,hε,hR,hR',dyn⟩ := dynamics hm (f p)
  have hc := heightChange χ hε.1
  obtain ⟨H,hH,hI,hF⟩ := hc
  let l := n-k-1
  obtain ⟨e,hb,he,he0,heu,hef⟩ := regularBox (k := k) (l := l) (by unfold l; omega)
    hf hp hr hu
  obtain ⟨d,hd,hsmall⟩ := smallScale hm H ε e.open_target (he0 ▸ e.map_source he) hh
  let T := H.trans (Homeomorph.smulOfNeZero d hd.ne')
  have ht : ContDiff ℝ ∞ T := by
    change ContDiff ℝ ∞ (fun z => d • H z)
    fun_prop
  have hi : ContDiff ℝ ∞ T.symm := by
    change ContDiff ℝ ∞ (fun z => H.symm (d⁻¹ • z))
    fun_prop
  let E' := e.trans T.symm.toOpenPartialHomeomorph
  have hbox : Box S E' := rescale hb T ht hi
  have ht0 : T 0 = 0 := by
    change d • H 0 = _
    rw [hF]
    simp [family,base,quadraticModel,squareSum,perturb]
  have he' : p ∈ E'.source := ⟨he,mem_univ _⟩
  have he0' : E' p = 0 := by
    change T.symm (e p) = _
    apply T.injective; rw [T.apply_symm_apply,he0,ht0]
  have htarget : tsupport χ ⊆ E'.target :=
    fun z hz => ⟨mem_univ _,(hsmall z hz).1⟩
  let G := fun s z => f p + d * family χ ε s z
  let g := fun s q => if q ∈ E'.source then G s (E' q) else f q
  have inside (s) (q) (hq : q ∈ E'.source) : g s q = G s (E' q) := ite_eq_left hq
  have init : g (-1) = f := by
    funext q
    by_cases hq : q ∈ E'.source
    · have eq : T (E' q) = e q := T.apply_symm_apply _
      change d • H (E' q) = e q at eq
      rw [hF] at eq
      have h : d * family χ ε (-1) (E' q) = f q - f p :=
        (congrArg (fun t : Space k l => t.2.2) eq).trans (hef q hq.1)
      rw [inside _ q hq]
      unfold G
      rw [h]; ring
    · exact ite_eq_right hq
  have outside (s) (q) (hq : q ∉ E'.symm '' tsupport χ) : g s q = f q := by
    by_cases h : q ∈ E'.source
    · have hz : E' q ∉ tsupport χ := fun hz => hq ⟨E' q,hz,E'.left_inv h⟩
      have hx : χ (E' q) = 0 := (notMem_tsupport_iff_eventuallyEq.mp hz).eq_of_nhds
      calc
        g s q = g (-1) q := by rw [inside _ _ h,inside _ _ h]; simp [G,family,perturb,hx]
        _ = f q := congrFun init q
    · exact ite_eq_right h
  refine ⟨g,χ,r,δ,C,ε,R,d,E',hm,hε,hR,hR',hd,⟨H,hH,hI,hF⟩,
    hbox,he',he0',fun _ h => heu h.1,htarget,init,init,?_,?_,?_⟩
  case refine_2 =>
    intro s q
    by_cases hq : q ∈ E'.source
    · have eq : f q = G (-1) (E' q) := (congrFun init q).symm.trans (inside _ _ hq)
      rw [inside s q hq,inside 0 q hq,eq]
      unfold G family perturb
      ring
    · simp [g,hq]
  case refine_3 =>
    intro s hs
    have hD := dyn d s hs
    have hb := hD.1
    have hbr := hD.2.1
    have ball (z : Space k l) (hz : ‖z‖ ≤ R) : z ∈ E'.target := by
      apply htarget
      apply subset_closure
      change χ z ≠ 0
      rw [hm.2.2.2.2.2.2.1 _ (hz.trans_lt hR')]
      exact one_ne_zero
    have eq (z) (hz : z ∈ E'.target) : (g s ∘ E'.symm) z = G s z := by
      rw [Function.comp_apply,inside _ _ (E'.map_target hz),E'.right_inv hz]
    refine ⟨hD,?_,?_⟩
    · intro z hz
      have heq : g s ∘ E'.symm =ᶠ[𝓝 z] G s :=
        (E'.open_target.eventually_mem (ball z hz)).mono eq
      refine ⟨ball z hz,fun v => ?_⟩
      rw [heq.fderiv_eq]
      exact hD.2.2.1 z hz v
    · intro γ
      have equiv (hγ : ∀ t, γ t ∈ E'.target) :
          Connects (g s ∘ E'.symm) R (Real.sqrt (ε*s)) γ ↔
          Connects (family χ ε s) R (Real.sqrt (ε*s)) γ := by
        have ha : Antitone ((g s ∘ E'.symm) ∘ γ) ↔ Antitone (family χ ε s ∘ γ) := by
          unfold Antitone
          simp only [Function.comp_apply]
          have eq' (t) : g s (E'.symm (γ t)) = G s (γ t) := eq _ (hγ t)
          simp only [eq',G,add_le_add_iff_left,mul_le_mul_iff_right₀ hd]
        unfold Connects
        rw [ha]
      rw [← hD.2.2.2.2.2 γ]
      refine ⟨fun h => (equiv h.1).mp h.2,fun h => ?_⟩
      have hγ : ∀ t, γ t ∈ E'.target := by
        obtain ⟨c,rfl⟩ := (hD.2.2.2.2.2 γ).mp h
        intro t
        apply ball
        rw [axisNorm]
        exact ((waveAbs hb c t).trans hbr).le
      exact ⟨hγ,(equiv hγ).mpr h⟩
  intro s hs
  refine ⟨paste hf hbox hm.2.1 htarget ?_ (inside s) (outside s),inside s,outside s,?_,?_⟩
  · exact contDiff_const.add (contDiff_const.mul (hm.2.2.2.2.2.2.2.2 ε hε s hs).1)
  · rintro q ⟨z,hz,rfl⟩
    rw [inside _ _ (E'.map_target (htarget hz)),E'.right_inv (htarget hz)]
    exact (hsmall z hz).2 s hs

  · have hg (z) (hz : z ∈ E'.target) :
        g s ∘ E'.symm =ᶠ[𝓝 z] fun y => f p + d * family χ ε s y := by
      filter_upwards [E'.open_target.eventually_mem hz] with y hy
      rw [Function.comp_apply,inside _ _ (E'.map_target hy),E'.right_inv hy]
    obtain ⟨_,_,crit,hbr,_,hess⟩ := hm.2.2.2.2.2.2.2.2 ε hε s hs
    have ha (t : ℝ) (ht : |t| < r) : axis t ∈ E'.target := by
      apply htarget
      apply subset_closure
      change χ (axis t) ≠ 0
      rw [hm.2.2.2.2.2.2.1 _ (by rwa [axisNorm])]
      exact one_ne_zero
    constructor
    · intro z hz
      rw [(scaledDerivative (hg z hz)).eq_of_nhds,Pi.smul_apply,smul_eq_zero,
        or_iff_right hd.ne',crit]
    · intro hpos
      have hb := Real.sqrt_pos.2 (mul_pos hε.1 hpos)
      have hm' := ha (-Real.sqrt (ε*s)) (by rwa [abs_neg,abs_of_pos hb])
      have hp' := ha (Real.sqrt (ε*s)) (by rwa [abs_of_pos hb])
      exact ⟨hm',hp',scaledHessian hd (hg _ hm') (hess hpos).1,
        scaledHessian hd (hg _ hp') (hess hpos).2,
        fun c t => ha _ ((waveAbs hb c t).trans hbr)⟩

end JointTopology.Birth
