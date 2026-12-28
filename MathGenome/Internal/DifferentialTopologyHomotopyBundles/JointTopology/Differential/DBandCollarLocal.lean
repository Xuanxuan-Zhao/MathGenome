import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandCapCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandCollarLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRoundCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAttachTransport
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bands.CollarLocal
open HandleData GlueData Cap SmoothManifolds ModelData Set Filter Topology
open scoped ContDiff
open private Rising splice from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
open private rootSmooth from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRoundCompare
universe u

/-- Compress a closed half-box of depth s, with support below depth b.
The second coordinate is left unchanged, including along the entire face. -/
structure Squeeze (s b δ : ℝ) where
  f : ℝ → ℝ → ℝ
  smooth : ContDiff ℝ ∞ (fun p : Plane => f p.2 p.1)
  pos : ∀ v u, 0 < deriv (f v) u
  zero : ∀ v, f v 0 = 0
  off : ∀ v u, b ≤ |v| ∨ b ≤ u → f v u = u
  small : ∀ v u, |v| ≤ s → u ≤ s → f v u < δ
  onto : ∀ v, Function.Surjective (f v)

theorem squeeze {s b δ : ℝ} (hs : 0 < s) (hb : s < b) (hd : 0 < δ) :
    Nonempty (Squeeze s b δ) := by
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min one_pos (div_pos hd hs))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hc'
  obtain ⟨h,hl,hr,hm⟩ := splice (f := fun x => c*x) (g := id) hb (by
    intro x hx
    exact ⟨⟨by fun_prop, by simpa using hc⟩, ⟨by fun_prop, by simp⟩,
      mul_lt_of_lt_one_left (hs.trans_le hx.1) h1⟩)
  have hh (x) : Rising h x := by
    rcases le_total x s with hxs|hxs
    · exact ⟨(show ContDiffAt ℝ ∞ (fun t => c*t) x by fun_prop).congr_of_eventuallyEq
        (hl x hxs), by rw [(hl x hxs).deriv_eq]; simpa using hc⟩
    rcases le_total b x with hbx|hbx
    · exact ⟨contDiffAt_id.congr_of_eventuallyEq (hr x hbx), by rw [(hr x hbx).deriv_eq]; simp⟩
    exact hm x ⟨hxs,hbx⟩
  let w := fun v : ℝ => Real.smoothTransition ((b^2-v^2)/(b^2-s^2))
  have den : 0 < b^2-s^2 := by nlinarith
  have cw : ContDiff ℝ ∞ w := Real.smoothTransition.contDiff.comp (by fun_prop :
    ContDiff ℝ ∞ (fun v : ℝ => (b^2-v^2)/(b^2-s^2)))
  let f := fun v u : ℝ => (1-w v)*u + w v*h u
  have sm : ContDiff ℝ ∞ h := contDiff_iff_contDiffAt.mpr fun x => (hh x).1
  have sf : ContDiff ℝ ∞ (fun p : Plane => f p.2 p.1) := by unfold f; fun_prop
  have w0 (v) : 0 ≤ w v := Real.smoothTransition.nonneg _
  have w1 (v) : w v ≤ 1 := Real.smoothTransition.le_one _
  have pos (v x) : 0 < deriv (f v) x := by
    have dh := (sm.differentiable (by simp) x).hasDerivAt
    change 0 < deriv ((fun y => (1-w v)*y) + fun y => w v*h y) x
    rw [(((hasDerivAt_id' x).const_mul (1-w v)).add (dh.const_mul (w v))).deriv]
    rcases (w0 v).eq_or_lt with e|e
    · rw [← e]; norm_num
    nlinarith [mul_pos e (hh x).2,w1 v]
  have neg (v x) (hx : x ≤ 0) : f v x = (1-w v+w v*c)*x := by
    unfold f
    rw [(hl x (hx.trans hs.le)).self_of_nhds]; ring
  have off (v x) (hx : b ≤ |v| ∨ b ≤ x) : f v x = x := by
    unfold f
    rcases hx with hv|hx
    · have e : w v = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs v]) den.le)
      simp [e]
    rw [(hr x hx).self_of_nhds]; simp; ring
  refine ⟨f,sf,pos,fun v => by rw [neg v 0 le_rfl,mul_zero],off,?_,?_⟩
  · intro v x hv hx
    have e : w v = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div den).mpr (by nlinarith [sq_abs v,abs_nonneg v]))
    unfold f
    rw [e,(hl x hx).self_of_nhds]; simp
    exact (mul_le_mul_of_nonneg_left hx hc.le).trans_lt ((lt_div_iff₀ hs).mp h2)
  intro v y
  rcases le_total y 0 with hy|hy
  · have k : 0 < 1-w v+w v*c := by
      rcases (w0 v).eq_or_lt with e|e
      · rw [← e]; norm_num
      linarith [mul_pos e hc,w1 v]
    exact ⟨_,(neg v _ (div_nonpos_of_nonpos_of_nonneg hy k.le)).trans
      (mul_div_cancel₀ y k.ne')⟩
  rcases le_total b y with hyb|hyb
  · exact ⟨y,off v y (.inr hyb)⟩
  obtain ⟨x,_,he⟩ := intermediate_value_Icc (hs.trans hb).le
    (show ContinuousOn (f v) _ from (sf.continuous.comp (continuous_id.prodMk (continuous_const (y := v)))).continuousOn)
    (show y ∈ _ by rw [neg v 0 le_rfl,mul_zero,off v b (.inr le_rfl)]; exact ⟨hy,hyb⟩)
  exact ⟨x,he⟩

namespace Squeeze
variable {s b δ : ℝ} (D : Squeeze s b δ)

theorem invSmooth : ContDiff ℝ ∞ (fun p : Plane => Function.invFun (D.f p.2) p.1) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    let L := fun q : Plane × ℝ => D.f q.1.2 q.2 - q.1.1
    refine rootSmooth (L := L) isOpen_univ (mem_univ _)
      (sub_eq_zero.mpr (Function.rightInverse_invFun (D.onto p.2) p.1)) ?_ ?_ ?_
    · exact ((D.smooth.comp (by fun_prop : ContDiff ℝ ∞
        (fun q : Plane × ℝ => (q.2,q.1.2)))).sub (by fun_prop :
          ContDiff ℝ ∞ (fun q : Plane × ℝ => q.1.1))).contDiffAt
    · let y := Function.invFun (D.f p.2) p.1
      have diff : DifferentiableAt ℝ (D.f p.2) y :=
        differentiableAt_of_deriv_ne_zero (D.pos p.2 y).ne'
      exact (show 0 < deriv (fun x => D.f p.2 x - p.1) y by
        rw [(diff.hasDerivAt.sub_const p.1).deriv]; exact D.pos _ _)
    · exact Eventually.of_forall fun q y _ hy =>
        (strictMono_of_deriv_pos (D.pos q.2)).injective
          ((Function.rightInverse_invFun (D.onto q.2) q.1).trans (sub_eq_zero.mp hy).symm)

def move : Plane ≃ₜ Plane where
  toFun p := (D.f p.2 p.1,p.2)
  invFun p := (Function.invFun (D.f p.2) p.1,p.2)
  left_inv p := Prod.ext
    (Function.leftInverse_invFun (strictMono_of_deriv_pos (D.pos p.2)).injective p.1) rfl
  right_inv p := Prod.ext (Function.rightInverse_invFun (D.onto p.2) p.1) rfl
  continuous_toFun := D.smooth.continuous.prodMk continuous_snd
  continuous_invFun := D.invSmooth.continuous.prodMk continuous_snd

lemma maps {r : ℝ} (h : b ≤ r) (p : Plane) :
    D.move p ∈ leftHalf r ↔ p ∈ leftHalf r := by
  have m := strictMono_of_deriv_pos (D.pos p.2)
  have nn : 0 ≤ D.f p.2 p.1 ↔ 0 ≤ p.1 := by
    simpa only [D.zero] using m.le_iff_le (a := 0) (b := p.1)
  have lt : D.f p.2 p.1 < r ↔ p.1 < r := by
    simpa only [D.off p.2 r (.inr h)] using m.lt_iff_lt (a := p.1) (b := r)
  change (|D.f p.2 p.1| < r ∧ |p.2| < r) ∧ 0 ≤ D.f p.2 p.1 ↔
    (|p.1| < r ∧ |p.2| < r) ∧ 0 ≤ p.1
  rw [nn]
  by_cases hp : 0 ≤ p.1
  · rw [abs_of_nonneg hp,abs_of_nonneg (nn.mpr hp),lt]
  simp [hp]

def patchMove {r : ℝ} (h : b ≤ r) :
    (Rim 1 1 × leftHalf r) ≃ₜ (Rim 1 1 × leftHalf r) :=
  (Homeomorph.refl _).prodCongr (D.move.subtype (fun p => (D.maps h p).symm))

lemma plots {r : ℝ} (h : b ≤ r) (p : Rim 1 1 × leftHalf r) :
    matchesAt (seamPlots 1 1 _) (seamPlots 1 1 _) (D.patchMove h) p := by
  intro d t g x _
  let F := fun z : V 1 × V 1 × Plane => (z.1,z.2.1,D.move z.2.2)
  let G := fun z : V 1 × V 1 × Plane => (z.1,z.2.1,D.move.symm z.2.2)
  have sf : ContDiff ℝ ∞ F :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((D.smooth.prodMk contDiff_snd).comp (contDiff_snd.comp contDiff_snd)))
  have sg : ContDiff ℝ ∞ G :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((D.invSmooth.prodMk contDiff_snd).comp (contDiff_snd.comp contDiff_snd)))
  constructor
  · rintro ⟨U,ho,hx,f,hf,he⟩
    exact ⟨U,ho,hx,F ∘ f,sf.comp_contDiffOn hf,he.fun_comp F⟩
  · rintro ⟨U,ho,hx,f,hf,he⟩
    refine ⟨U,ho,hx,G ∘ f,sg.comp_contDiffOn hf,?_⟩
    filter_upwards [he] with y hy
    change f y.val = ((g y).1.1.val,(g y).1.2.val,D.move (g y).2.val) at hy
    change G (f y.val) = _
    rw [hy]
    simp only [G,Homeomorph.symm_apply_apply]
    rfl
end Squeeze

open DGlue
variable {W Y : Body.{u} 2} {a : Wall 1 1 → W.X} {P : Pushout W Y a}

/-- Extend a smooth change of coordinates supported inside an open patch. -/
theorem extendPatch {X : Type} [TopologicalSpace X] {T : Plots X}
    {j : X → W.X} (hj : openProduct T (charts W.smooth) j)
    (e : X ≃ₜ X) (he : ∀ x, matchesAt T T e x)
    {K : Set W.X} (hk : IsClosed K) (ks : K ⊆ range j)
    (fix : ∀ x, j x ∉ K → e x = x) :
    ∃ F : W.X ≃ₜ W.X, IsDiffeomorphism W.smooth W.smooth F ∧
      (∀ x, F (j x) = j (e x)) ∧ ∀ y ∉ range j, F y = y := by
  classical
  let f := fun y : W.X => if h : y ∈ range j then j (e h.choose) else y
  have onJ (x) : f (j x) = j (e x) := by
    unfold f
    rw [dite_eq_left (mem_range_self x)]
    exact congrArg (j ∘ e) (hj.1.injective (mem_range_self (f := j) x).choose_spec)
  have offJ (y) (hy : y ∉ range j) : f y = y := dite_eq_right hy
  have off (y) (hy : y ∉ K) : f =ᶠ[𝓝 y] id := by
    filter_upwards [hk.isOpen_compl.eventually_mem hy] with z hz
    by_cases h : z ∈ range j
    · obtain ⟨x,rfl⟩ := h
      exact (onJ x).trans (congrArg j (fix x hz))
    exact offJ z h
  have maps (y) : f y ∈ range j ↔ y ∈ range j := by
    by_cases h : y ∈ range j
    · obtain ⟨x,rfl⟩ := h
      rw [onJ]
      exact iff_of_true (mem_range_self _) (mem_range_self _)
    rw [offJ y h]
  have inj : Function.Injective f := by
    intro y z h
    have iff := (maps y).symm.trans ((congrArg (· ∈ range j) h).to_iff.trans (maps z))
    by_cases hy : y ∈ range j
    · obtain ⟨x,rfl⟩ := hy
      obtain ⟨w,rfl⟩ := iff.mp (mem_range_self _)
      rw [onJ,onJ] at h
      exact congrArg j (e.injective (hj.1.injective h))
    rwa [offJ y hy,offJ z (mt iff.mpr hy)] at h
  have sur : Function.Surjective f := by
    intro y
    by_cases hy : y ∈ range j
    · obtain ⟨x,rfl⟩ := hy
      exact ⟨j (e.symm x), by rw [onJ,e.apply_symm_apply]⟩
    exact ⟨y,offJ _ hy⟩
  have mn (y) : map f (𝓝 y) = 𝓝 (f y) := by
    by_cases h : y ∈ range j
    · obtain ⟨x,rfl⟩ := h
      rw [← hj.1.map_nhds_eq x,map_map,show f ∘ j = j ∘ e from funext onJ,
        ← map_map,e.map_nhds_eq,hj.1.map_nhds_eq,onJ]
    rw [map_congr (off y (mt (@ks y) h)),map_id,offJ y h]
  let F : W.X ≃ₜ W.X := {
    toEquiv := Equiv.ofBijective f ⟨inj,sur⟩
    continuous_toFun := continuous_iff_continuousAt.mpr fun y => (mn y).le
    continuous_invFun := by
      let E := Equiv.ofBijective f ⟨inj,sur⟩
      change Continuous E.symm
      apply continuous_iff_continuousAt.mpr
      intro y
      obtain ⟨x,rfl⟩ := E.surjective y
      change map E.symm (𝓝 (f x)) ≤ 𝓝 (E.symm (E x))
      rw [← mn,map_map,show E.symm ∘ f = id from funext E.symm_apply_apply,
        map_id,E.symm_apply_apply] }
  have hm (y) : matchesAt (charts W.smooth) (charts W.smooth) F y := by
    rintro d s g z rfl
    have ct : ContinuousAt (F ∘ g) z ↔ ContinuousAt g z :=
      F.isEmbedding.isInducing.continuousAt_iff.symm
    by_cases c : ContinuousAt g z
    · by_cases h : g z ∈ range j
      · let : Nonempty X := ⟨h.choose⟩
        let l := Function.invFun j ∘ g
        have eq : j ∘ l =ᶠ[𝓝 z] g :=
          (c.eventually (hj.1.isOpen_range.eventually_mem h)).mono fun _ ht =>
            Function.invFun_eq ht
        have eq' : j ∘ (e ∘ l) =ᶠ[𝓝 z] F ∘ g := by
          filter_upwards [eq] with t ht
          exact (onJ (l t)).symm.trans (congrArg F ht)
        exact (chartsCongr _ eq).symm.trans ((hj.2 _ d s l z rfl).symm.trans
          ((he _ d s l z rfl).trans ((hj.2 _ d s (e ∘ l) z rfl).trans (chartsCongr _ eq'))))
      exact (chartsCongr _ ((off _ (mt (@ks _) h)).comp_tendsto c)).symm
    exact iff_of_false (fun H => c H.1) (fun H => c (ct.mp H.1))
  refine ⟨F,⟨smoothOfMatches F.continuous hm,F.symm,smoothOfMatches F.symm.continuous ?_,
    F.symm_apply_apply,F.apply_symm_apply⟩,onJ,offJ⟩
  intro y d s g x _
  have r := hm _ d s (F.symm ∘ g) x rfl
  rw [← Function.comp_assoc,Homeomorph.self_comp_symm,Function.id_comp] at r
  exact r.symm

variable (R : Rounding P)

abbrev Base (b : ℝ) := Rim 1 1 × Icc (-b) b

def box {b : ℝ} (hb : b < R.radius) (p : Base b × Icc (0:ℝ) b) :
    Rim 1 1 × leftHalf R.radius :=
  (p.1.1,⟨(p.2.val,p.1.2.val),
    ⟨by rw [abs_of_nonneg p.2.property.1]; exact p.2.property.2.trans_lt hb,
      (abs_le.mpr p.1.2.property).trans_lt hb⟩,p.2.property.1⟩)

lemma box_cont {b : ℝ} (hb : b < R.radius) :
    Continuous (R.left ∘ box R hb) := by
  apply R.leftProduct.1.continuous.comp
  unfold box
  fun_prop

/-- No estimate on the graph defining the rounded side is needed. -/
theorem compress {U : Set W.X} (hu : IsOpen U) (hs : boundary W.smooth ⊆ U)
    {s : ℝ} (h0 : 0 < s) (hr : s < R.radius) :
    ∃ F : W.X ≃ₜ W.X, IsDiffeomorphism W.smooth W.smooth F ∧
      (∀ x ∈ boundary W.smooth, F x = x) ∧
      ∀ p : Rim 1 1 × leftHalf R.radius, p.2.val.1 ≤ s → |p.2.val.2| ≤ s →
        F (R.left p) ∈ U := by
  let := W.smooth.topologicalManifold.hausdorff
  let : CompactSpace (HandleData.Sphere 1) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : HandleData.V 1) 1
  let z : Icc (0:ℝ) s := ⟨0,le_rfl,h0.le⟩
  have sub : (univ : Set (Base s)) ×ˢ {z} ⊆ (R.left ∘ box R hr) ⁻¹' U := by
    rintro ⟨p,t⟩ ⟨_,ht⟩
    change t = z at ht
    subst t
    exact hs ((R.leftFace (box R hr (p,z))).mpr rfl)
  obtain ⟨V,L,_,hl,hv,hz,hprod⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hu.preimage (box_cont R hr)) sub
  obtain ⟨G,hG,rfl⟩ := isOpen_induced_iff.mp hl
  have hz' : (0:ℝ) ∈ G := hz (mem_singleton z)
  obtain ⟨δ,hd,hδ⟩ : ∃ δ, 0 < δ ∧ Ico 0 δ ⊆ G :=
    exists_Ico_subset_of_mem_nhds (hG.mem_nhds hz') ⟨s,h0⟩
  obtain ⟨b,sb,br⟩ := exists_between hr
  obtain ⟨D⟩ := squeeze h0 sb (lt_min hd h0)
  let K := range (R.left ∘ box R br)
  have hk : IsClosed K := (isCompact_range (box_cont R br)).isClosed
  have ks : K ⊆ range R.left := range_comp_subset_range _ _
  have fix (p : Rim 1 1 × leftHalf R.radius) (hp : R.left p ∉ K) :
      D.patchMove br.le p = p := by
    have far : b ≤ |p.2.val.2| ∨ b ≤ p.2.val.1 := by
      by_contra! h
      exact hp ⟨((p.1,⟨p.2.val.2,abs_le.mp h.1.le⟩),⟨p.2.val.1,p.2.property.2,h.2.le⟩),rfl⟩
    exact Prod.ext rfl (Subtype.ext (Prod.ext (D.off _ _ far) rfl))
  obtain ⟨F,df,onJ,offJ⟩ := extendPatch R.leftProduct (D.patchMove br.le) (D.plots br.le)
    hk ks fix
  refine ⟨F,df,?_,?_⟩
  · intro x hx
    by_cases h : x ∈ range R.left
    · obtain ⟨p,rfl⟩ := h
      rw [onJ]
      apply congrArg R.left
      have ez := (R.leftFace p).mp hx
      exact Prod.ext rfl (Subtype.ext (Prod.ext
        (show D.f p.2.val.2 p.2.val.1 = p.2.val.1 by rw [ez,D.zero]) rfl))
    exact offJ x h
  intro p h1 h2
  rw [onJ]
  have lt := D.small _ _ h2 h1
  have nn : 0 ≤ D.f p.2.val.2 p.2.val.1 := (D.patchMove br.le p).2.property.2
  let q : Base s × Icc (0:ℝ) s :=
    ((p.1,⟨p.2.val.2,abs_le.mp h2⟩),⟨_,nn,(lt_min_iff.mp lt).2.le⟩)
  exact hprod (a := q) ⟨hv (mem_univ _),hδ ⟨nn,(lt_min_iff.mp lt).1⟩⟩

lemma square_mono {r t : ℝ} (h : r ≤ t) : square r ⊆ square t :=
  fun _ hp => ⟨hp.1.trans_le h,hp.2.trans_le h⟩

/-- Compactness controls both the original support and its image even if
the graph bulges outside the support square. -/
theorem smaller :
    ∃ r, R.support < r ∧ r < R.radius ∧
      ∀ p : angle R.radius, p.val ∈ square r ↔ (R.change p).val ∈ square r := by
  let I := Icc (-R.support) R.support
  let K := (I ×ˢ I) ∩ {p : Plane | 0 ≤ p.1 ∨ 0 ≤ p.2}
  have kc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const continuous_fst).union
      (isClosed_le continuous_const continuous_snd))
  have kn : K.Nonempty := by
    have h : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr R.pos.le,R.pos.le⟩
    exact ⟨(0,0),⟨h,h⟩,Or.inl le_rfl⟩
  have sub : K ⊆ angle R.radius := fun _ hp =>
    ⟨⟨(abs_le.mpr hp.1.1).trans_lt R.small,(abs_le.mpr hp.1.2).trans_lt R.small⟩,hp.2⟩
  let m := fun p : K => (R.change (inclusion sub p)).val
  have cm : Continuous m := continuous_subtype_val.comp
    (R.change.continuous.comp (continuous_inclusion sub))
  let d := fun p : K => max |(m p).1| |(m p).2|
  let : CompactSpace K := isCompact_iff_compactSpace.mp kc
  let : Nonempty K := kn.to_subtype
  obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (show Continuous d from cm.fst.abs.max cm.snd.abs).continuousOn
  have hx : m x ∈ R.domain := (R.change (inclusion sub x)).property
  rw [R.shape] at hx
  obtain ⟨r,lo,hi⟩ := exists_between (max_lt R.small
    (show d x < R.radius from max_lt hx.1.1 hx.1.2))
  refine ⟨r,(max_lt_iff.mp lo).1,hi,fun p => ?_⟩
  by_cases hp : p.val ∈ square R.support
  · let q : K := ⟨p.val,⟨abs_le.mp hp.1.le,abs_le.mp hp.2.le⟩,p.property.2⟩
    have h := max_lt_iff.mp (show d q < r from
      (hm (mem_univ q)).trans_lt (max_lt_iff.mp lo).2)
    exact iff_of_true (square_mono (max_lt_iff.mp lo).1.le hp) h
  rw [R.fixed p hp]

open Surgery.Remark

lemma restrictSeam {D E : Set Plane} {r : ℝ} (sub : D ⊆ E)
    (hd : ∀ p ∈ E, p ∈ D ↔ p ∈ square r) :
    openProduct (seamPlots 1 1 D) (seamPlots 1 1 E)
      (Prod.map id (inclusion sub)) := by
  have op : IsOpenEmbedding (inclusion sub) := by
    apply IsOpenEmbedding.inclusion
    rw [show (Subtype.val : E → Plane) ⁻¹' D = Subtype.val ⁻¹' square r from
      Set.ext fun p => hd p.val p.property]
    exact ((isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)).preimage continuous_subtype_val
  exact ⟨IsOpenEmbedding.id.prodMap op, fun _ _ _ _ _ _ => Iff.rfl⟩

def noChange : AttachTransport.Change 1 1 :=
  ⟨Homeomorph.refl _,Homeomorph.refl _,fun _ _ _ _ _ _ => Iff.rfl,
    fun _ _ _ _ _ _ => Iff.rfl,fun _ => rfl,fun _ => Iff.rfl⟩

set_option maxHeartbeats 900000 in
theorem moveRounding {U : Set W.X} (hu : IsOpen U) (hs : boundary W.smooth ⊆ U)
    (ha : range a ⊆ boundary W.smooth) :
    ∃ (F : W.X ≃ₜ W.X) (hf : ∀ p, F (a p) = a (noChange.foot p))
      (T : Rounding (push noChange F P hf)),
      IsDiffeomorphism W.smooth W.smooth F ∧ (∀ x ∈ boundary W.smooth, F x = x) ∧
      R.zone ⊆ T.zone ∧ range T.left ⊆ U := by
  obtain ⟨r,sr,hr,both⟩ := smaller R
  obtain ⟨F,df,fix,inside⟩ := compress R hu hs (R.pos.trans sr) hr
  have hf (p) : F (a p) = a (noChange.foot p) := fix _ (ha (mem_range_self _))
  have hF : Preserves (charts W.smooth) (charts W.smooth) F :=
    fun _ _ _ f x _ => diffeoPlots df f x
  have hbd (x) : F x ∈ boundary W.smooth ↔ x ∈ boundary W.smooth := by
    constructor
    · intro h
      rwa [F.injective (fix _ h)] at h
    intro h
    rwa [fix _ h]
  have sa : angle r ⊆ angle R.radius := fun _ h => ⟨square_mono hr.le h.1,h.2⟩
  have sl : leftHalf r ⊆ leftHalf R.radius := fun _ h => ⟨square_mono hr.le h.1,h.2⟩
  have sq : quadrant r ⊆ quadrant R.radius := fun _ h => ⟨square_mono hr.le h.1,h.2⟩
  let D := R.domain ∩ square r
  have sd : D ⊆ R.domain := inter_subset_left
  let C : angle r ≃ₜ D := {
    toFun p := ⟨(R.change (inclusion sa p)).val,(R.change (inclusion sa p)).property,
      (both _).mp p.property.1⟩
    invFun q := ⟨(R.change.symm (inclusion sd q)).val,
      (both _).mpr (by rw [Homeomorph.apply_symm_apply]; exact q.property.2),
      (R.change.symm (inclusion sd q)).property.2⟩
    left_inv p := Subtype.ext (congrArg (Subtype.val : angle R.radius → Plane) (R.change.symm_apply_apply (inclusion sa p)))
    right_inv q := Subtype.ext (congrArg (Subtype.val : R.domain → Plane) (R.change.apply_symm_apply (inclusion sd q)))
    continuous_toFun := (continuous_subtype_val.comp (R.change.continuous.comp
      (continuous_inclusion sa))).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp (R.change.symm.continuous.comp
      (continuous_inclusion sd))).subtype_mk _ }
  let l := Prod.map (id : Rim 1 1 → _) (inclusion sl)
  let q := Prod.map (id : Rim 1 1 → _) (inclusion sq)
  let d := Prod.map (id : Rim 1 1 → _) (inclusion sd)
  refine ⟨F,hf,{ radius := r
                 support := R.support
                 pos := R.pos
                 small := sr
                 graph := R.graph
                 smooth := R.smooth
                 domain := D
                 shape := ?_
                 change := C
                 fixed := fun p h => R.fixed (inclusion sa p) h
                 chart := R.chart ∘ d
                 product := product_comp R.product (restrictSeam (r := r) sd
                   (fun _ h => and_iff_right h))
                 left := F ∘ R.left ∘ l
                 right := R.right ∘ q
                 leftProduct := product_comp ⟨F.isOpenEmbedding,hF⟩ (product_comp R.leftProduct
                   (restrictSeam (r := r) sl fun _ h => and_iff_left h.2))
                 rightProduct := product_comp R.rightProduct
                   (restrictSeam (r := r) sq fun _ h => and_iff_left h.2)
                 leftFace := fun p => (hbd _).trans (R.leftFace (l p))
                 rightWall := fun p => R.rightWall (q p)
                 rightFree := fun p => R.rightFree (q p)
                 center := fun p h => R.center (q p) h
                 oldChart := ?_
                 blockChart := fun p => R.blockChart (q p) },df,fix,?_,?_⟩
  · unfold D
    rw [R.shape]
    ext p
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨square_mono hr.le h.1,h.2⟩,h.1⟩⟩
  · intro p
    change P.old (F.symm (F (R.left (l p)))) = _
    rw [F.symm_apply_apply]
    exact R.oldChart (l p)
  · rintro _ ⟨p,hp,rfl⟩
    have h := (both (R.change.symm p.2)).mp (square_mono sr.le hp)
    rw [Homeomorph.apply_symm_apply] at h
    exact ⟨(p.1,⟨p.2.val,p.2.property,h⟩),hp,rfl⟩
  rintro _ ⟨p,rfl⟩
  exact inside (l p) ((le_abs_self _).trans p.2.property.1.1.le) p.2.property.1.2.le

lemma oldZone {x : W.X} (hx : P.old x ∈ R.zone) : x ∈ range R.left ∪ range a := by
  obtain ⟨⟨z,v⟩,_,he⟩ := hx
  let p := R.change.symm v
  have eq : R.chart (z,R.change p) = P.old x := by simpa [p] using he
  by_cases h : 0 ≤ p.val.1
  · exact Or.inl ⟨(z,⟨p.val,p.property.1,h⟩),P.oldEmb.injective
      ((R.oldChart (z,⟨p.val,p.property.1,h⟩)).trans eq)⟩
  let q : Rim 1 1 × quadrant R.radius :=
    (z,⟨p.val,p.property.1,(not_le.mp h).le,p.property.2.resolve_left h⟩)
  obtain ⟨w,hw,_⟩ := (P.meet x (R.right q)).mp (eq.symm.trans (R.blockChart q).symm)
  exact Or.inr ⟨w,hw⟩

/-- Re-present the very same attachment on the same bodies and with the same
framed feet. All old-side rounding coordinates now lie in U. -/
theorem fitAttachment (A : Attachment W Y a) {U : Set W.X}
    (hu : IsOpen U) (hs : boundary W.smooth ⊆ U) :
    ∃ B : Attachment W Y a, range B.rounding.left ⊆ U ∧ B.old ⁻¹' B.rounding.zone ⊆ U ∧
      B.block = A.block ∧ ∀ x ∈ boundary W.smooth, B.old x = A.old x := by
  obtain ⟨F,hf,T,df,fix,hz,sub⟩ := moveRounding A.rounding hu hs A.foot.2.1
  have hF : Preserves (charts W.smooth) (charts W.smooth) F :=
    fun _ _ _ f x _ => diffeoPlots df f x
  have inv (x) (hx : x ∈ boundary W.smooth) : F.symm x = x :=
    F.symm_apply_eq.mpr (fix x hx).symm
  have foot (z) : (push noChange F A.toPushout hf).old (a z) = A.old (a z) :=
    congrArg A.old (inv _ (A.foot.2.1 (mem_range_self z)))
  refine ⟨{ toPushout := push noChange F A.toPushout hf
            foot := A.foot
            rounding := T
            original := ?_
            added := fun p hp => A.added p (mt (fun h => hz h) hp)
            glue := ?_ },sub,?_,rfl,fun x hx => congrArg A.old (inv x hx)⟩
  · intro x hx hn n s p y hy
    have ne : F.symm x ∉ range a := by
      rintro ⟨z,hz'⟩
      exact hn ⟨z,by rw [← fix _ (A.foot.2.1 (mem_range_self z)),hz',F.apply_symm_apply]⟩
    exact (hF.inv x n s p y hy).trans
      (A.original _ (fun h => hx (hz h)) ne n s (F.symm ∘ p) y (congrArg F.symm hy))
  · intro z h
    rw [foot] at h
    exact Surgery.Remark.signed noChange F hF hf z (A.glue z (fun k => h (hz k)))
  exact fun x hx => (oldZone T hx).elim (fun h => sub h) (fun h => hs (A.foot.2.1 h))

/-- For an embedded closed collar the height distinguishes its two ends.
Projection to the original boundary also detects separation in the whole
detached collar, even if the original surface is connected. -/
theorem collarTests {b : Wall 1 1 → Y.X} (ha : framed W a)
    (allHit : ∀ x ∈ boundary W.smooth, ∃ s, IsPreconnected s ∧ s ⊆ boundary W.smooth ∧
      x ∈ s ∧ (s ∩ range a).Nonempty)
    {i r : Y.X → W.X} (hi : IsEmbedding i) (cov : boundary W.smooth ⊆ range i)
    (foot : ∀ z, i (b z) = a z) (hr : Continuous r) (rb : range r ⊆ boundary W.smooth)
    (rf : ∀ z, r (b z) = a z)
    {t : Y.X → ℝ} (ht : Continuous t)
    (old : ∀ x, i x ∈ boundary W.smooth ↔ t x = 0)
    (ends : ∀ x, x ∈ boundary Y.smooth ↔ t x = 0 ∨ t x = 1) :
    (Same (W := Y) b ↔ Same (W := W) a) ∧
    (Untwisted (W := Y) b ↔ Untwisted (W := W) a) ∧
    (¬ Same (W := W) a → ¬ ∃ s, IsPreconnected s ∧ range b ⊆ s) ∧
    {x | x ∈ boundary Y.smooth ∧
      ¬ ∃ s, IsPreconnected s ∧ s ⊆ boundary Y.smooth ∧ x ∈ s ∧ (s ∩ range b).Nonempty} =
      {x | t x = 1} := by
  let e : HandleData.Sphere 1 := ⟨EuclideanSpace.single 0 (1:ℝ),by simp⟩
  let : Nonempty Y.X := ⟨b (e,⟨0,by simp⟩)⟩
  let j := Function.invFun i
  have li : Function.LeftInverse j i := Function.leftInverse_invFun hi.injective
  have ij (x) (hx : x ∈ boundary W.smooth) : i (j x) = x := Function.invFun_eq (cov hx)
  have cj : ContinuousOn j (boundary W.smooth) :=
    hi.isInducing.continuousOn_iff.mpr (continuousOn_id.congr ij)
  have jf (z) : j (a z) = b z := by rw [← foot]; exact li _
  have jb (x) (hx : x ∈ boundary W.smooth) : j x ∈ boundary Y.smooth :=
    (ends _).mpr (.inl ((old _).mp (by rwa [ij x hx])))
  have proj {s} (hs : IsPreconnected s) (sub : range b ⊆ s) : Same (W := W) a := by
    refine ⟨r '' s,hs.image _ hr.continuousOn,(image_subset_range _ _).trans rb,?_⟩
    rintro _ ⟨z,rfl⟩
    exact ⟨_,sub (mem_range_self z),rf z⟩
  have zero {s} (hs : IsPreconnected s) (bd : s ⊆ boundary Y.smooth)
      (hit : (s ∩ range b).Nonempty) (x) (hx : x ∈ s) : t x = 0 := by
    obtain ⟨_,hz,z,rfl⟩ := hit
    have ez := (old _).mp (show i (b z) ∈ boundary W.smooth by
      rw [foot]; exact ha.2.1 (mem_range_self _))
    rcases (ends x).mp (bd hx) with h|h
    · exact h
    obtain ⟨y,hy,ey⟩ := hs.intermediate_value hz hx ht.continuousOn
      (show (1:ℝ)/2 ∈ Icc (t (b z)) (t x) by rw [ez,h]; constructor <;> norm_num)
    rcases (ends y).mp (bd hy) with h'|h' <;> linarith
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨s,hs,_,sub⟩
    exact proj hs sub
  · rintro ⟨s,hs,bd,sub⟩
    refine ⟨j '' s,hs.image _ (cj.mono bd),image_subset_iff.mpr (fun x hx => jb x (bd hx)),?_⟩
    rintro _ ⟨z,rfl⟩
    exact ⟨_,sub (mem_range_self z),jf z⟩
  · rintro ⟨y,s,hs,bd,edge⟩
    have z := zero hs (fun _ hx => (bd hx).1) ⟨_,edge e,mem_range_self _⟩
    refine ⟨y,i '' s,hs.image _ hi.continuous.continuousOn,?_,fun x => ⟨_,edge x,foot _⟩⟩
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨(old _).mpr (z _ hx),?_⟩
    rintro ⟨w,hw,eq⟩
    exact (bd hx).2 ⟨w,hw,hi.injective ((foot w).trans eq)⟩
  · rintro ⟨y,s,hs,bd,edge⟩
    refine ⟨y,j '' s,hs.image _ (cj.mono fun _ hx => (bd hx).1),?_,
      fun x => ⟨_,edge x,jf _⟩⟩
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨jb x (bd hx).1,?_⟩
    rintro ⟨w,hw,eq⟩
    exact (bd hx).2 ⟨w,hw,(foot w).symm.trans ((congrArg i eq).trans (ij _ (bd hx).1))⟩
  · rintro hn ⟨s,hs,sub⟩
    exact hn (proj hs sub)
  ext x
  constructor
  · rintro ⟨hx,miss⟩
    refine ((ends _).mp hx).resolve_left fun h => miss ?_
    obtain ⟨s,hs,bd,hx',_,hw,w,rfl⟩ := allHit _ ((old x).mpr h)
    exact ⟨j '' s,hs.image _ (cj.mono bd),image_subset_iff.mpr (fun y hy => jb y (bd hy)),
      ⟨_,hx',li _⟩,_,⟨_,hw,jf w⟩,mem_range_self _⟩
  intro h
  refine ⟨(ends _).mpr (.inr h),?_⟩
  rintro ⟨s,hs,bd,hx,hit⟩
  exact zero_ne_one ((zero hs bd hit _ hx).symm.trans h)

/-- The face left exposed by any of the permitted partial fillings. -/
theorem fillingBoundary (A : Attachment W Y a) {L : Set W.X}
    (untouched : {x | x ∈ boundary W.smooth ∧ ¬ ∃ s, IsPreconnected s ∧
      s ⊆ boundary W.smooth ∧ x ∈ s ∧ (s ∩ range a).Nonempty} = L)
    (away : ∀ x ∈ L, A.old x ∈ boundary Y.smooth)
    {D : Input.{u} 1} (e : Y.X ≃ₜ D.M.X)
    (de : IsDiffeomorphism Y.smooth D.M.smooth e)
    (face : range D.F.map = boundary D.M.smooth \ e '' (A.old '' {x | x ∈ boundary W.smooth ∧
      ¬ ∃ s, IsPreconnected s ∧ s ⊆ boundary W.smooth ∧ x ∈ s ∧ (s ∩ range a).Nonempty}))
    {Z : Space D} {k : ModelKind} {S : Manifold 2 k Z.Y} (cap : PartialCap D Z S) :
    boundary S = (Z.i ∘ e ∘ A.old) '' L := by
  obtain ⟨d,g,dg,hl,hr⟩ := de
  have eq : g = e.symm := funext fun y => e.injective ((hr y).trans (e.apply_symm_apply y).symm)
  subst g
  have sub : e '' (A.old '' L) ⊆ boundary D.M.smooth := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact (diffeomorph_boundary_iff Y.smooth D.M.smooth ⟨e.toEquiv,d,dg⟩ _).mpr (away x hx)
  rw [untouched] at face
  rw [cap.2.2.2.2.2,face,image_comp,image_comp]
  congr 1
  exact Set.ext fun x => ⟨fun h => by
    by_contra hn
    exact h.2 ⟨h.1,hn⟩,fun h => ⟨sub h,fun hh => hh.2 h⟩⟩


/-! ### The closed product strip and its parametrization by circles -/

open C3_1.Time TransverseHomotopy TransverseHomotopyData ProductData
open Cap.Polar

set_option maxHeartbeats 800000 in
theorem cylinderPlots {X : Type u} [TopologicalSpace X] {E : C3_1.Time.Base 1 X} {S : Bulk 1 X}
    (h : Covers E S) {d : ℕ} (s : Set (ModelData.Euclidean d))
    (f : s → X × unitInterval) (z : s) :
    charts S s f z ↔ pair (charts E) (ambient Subtype.val) s f z := by
  obtain ⟨c,hc,b,hp⟩ := patches E (f z)
  refine (testChart S (h c hc b) s f z hp).trans (Iff.trans ?_ (and_congr
    (testChart E hc s (Prod.fst ∘ f) z ((patch_source _ _ _).mp hp).1).symm Iff.rfl))
  constructor
  · rintro ⟨ct,U,hu,hz,g,hg,eg⟩
    constructor
    · refine ⟨ct.fst,U,hu,hz,fun x i => g x i.castSucc,?_,?_⟩
      · fun_prop
      filter_upwards [eg] with y hy
      ext i
      exact (congrFun hy i.castSucc).trans (first c b (f y) i)
    · refine ⟨U,hu,hz,fun x => if b then 1 - g x (Fin.last 1) else g x (Fin.last 1),?_,?_⟩
      · cases b <;> simp <;> fun_prop
      filter_upwards [eg] with y hy
      change g y.val = (patch c b (f y)).val at hy
      simp only [Function.comp_apply,hy,C3_1.Time.last]
      cases b <;> simp
  rintro ⟨⟨ct,U,hu,hz,g,hg,eg⟩,V,hv,hw,k,hk,ek⟩
  refine ⟨ct.prodMk_nhds (IsInducing.subtypeVal.continuousAt_iff.mpr
    (((hk.contDiffAt (hv.mem_nhds hw)).continuousAt.comp continuousAt_subtype_val).congr ek)),
    U ∩ V,hu.inter hv,⟨hz,hw⟩,fun x => (block 1).linearEquiv
      (g x,fun _ => if b then 1 - k x else k x),?_,?_⟩
  · apply (block 1).linearEquiv.contDiff.comp_contDiffOn
    have hg' := hg.mono (inter_subset_left (t := V))
    have hk' := hk.mono (inter_subset_right (s := U))
    cases b <;> simp <;> fun_prop
  filter_upwards [eg,ek] with y hy he
  change g y.val = (c (f y).1).val at hy
  change k y.val = (f y).2.val at he
  rw [hy,he]
  simp only [Function.comp_apply,patch,productChart_val]
  congr 2
  ext i
  fin_cases i; cases b <;> rfl

def sphereCircle : HandleData.Sphere 2 ≃ₜ U where
  toFun x := ⟨plane.symm x.val,by change dist (plane.symm x.val) 0 = 1; rw [dist_zero_right]; exact ((plane.symm.norm_map _).trans x.property)⟩
  invFun x := ⟨plane x,(plane.norm_map _).trans x.norm_coe⟩
  left_inv x := Subtype.ext (plane.apply_symm_apply _)
  right_inv x := Subtype.ext (plane.symm_apply_apply _)
  continuous_toFun := continuous_induced_rng.mpr (plane.symm.continuous.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr (plane.continuous.comp continuous_subtype_val)

set_option maxHeartbeats 400000 in
theorem circles (C : Input.{u} 1) (full : Full C) {n : ℕ} (disks : Disks C.N n) :
    ∃ e : Fin n × HandleData.Sphere 2 ≃ₜ C.A.X, ∀ i p,
      matchesAt (ambient Subtype.val) (charts C.A.smooth)
        (fun z : HandleData.Sphere 2 => e (i,z)) p := by
  obtain ⟨d,p,b⟩ := disks
  let m : Family C.N n := ⟨d,p,b⟩
  obtain ⟨w,hw⟩ := rimEquiv C.G full.2 m
  obtain ⟨e,he⟩ := CapComparison.homeo C.diffeo
  have de : IsDiffeomorphism C.A.smooth C.B.smooth e := he.symm ▸ C.diffeo
  refine ⟨((Homeomorph.prodCongr (Homeomorph.refl _) sphereCircle).trans w).trans e.symm,?_⟩
  intro i z k s f x _
  let g := fun y => w (i,sphereCircle (f y))
  have t := rimPlots C.G m w hw i _ k s (sphereCircle ∘ f) x rfl
  have pre : ambient Subtype.val s f x ↔ ambient (fun z : U => plane z) s (sphereCircle ∘ f) x := by
    have h : (fun z : U => plane z) ∘ (sphereCircle ∘ f) = Subtype.val ∘ f :=
      funext fun y => plane.apply_symm_apply _
    unfold ambient
    rw [h]
  have r := diffeoPlots de (e.symm ∘ g) x
  rw [show e ∘ e.symm ∘ g = g from funext fun y => e.apply_symm_apply _] at r
  exact pre.trans (t.trans r.symm)


structure Cylinder (A : Closed.{u} 1) where
  S : Bulk 1 A.X
  plots : ∀ {d : ℕ} (s : Set (ModelData.Euclidean d)) (f : s → A.X × unitInterval) (z : s),
    charts S s f z ↔ pair (charts A.smooth) (ambient Subtype.val) s f z
  ends : ∀ p, p ∈ boundary S ↔ p.2 = 0 ∨ p.2 = 1

theorem cylinderExists (A : Closed.{u} 1) : Nonempty (Cylinder A) := by
  obtain ⟨E,h,g⟩ := exists_boundaryless_euclidean_smoothManifold A.smooth A.closed.2
  obtain ⟨S,c⟩ := covers_exists E
  refine ⟨S,?_,?_⟩
  · intro d s f z
    exact (cylinderPlots c s f z).trans (and_congr
      ⟨smoothPlots g,smoothPlots h⟩ Iff.rfl)
  · intro p
    rw [C3_1.Time.boundary_eq c]
    constructor
    · rintro (⟨x,rfl⟩|⟨x,rfl⟩)
      · exact .inl rfl
      · exact .inr rfl
    rintro (h|h)
    · exact .inl ⟨p.1,Prod.ext rfl h.symm⟩
    · exact .inr ⟨p.1,Prod.ext rfl h.symm⟩

def Cylinder.body {A : Closed.{u} 1} (H : Cylinder A) : Body 2 :=
  ⟨A.X × unitInterval,.halfSpace,H.S⟩

theorem annuli (C : Input.{u} 1) (full : Full C) {n : ℕ} (disks : Disks C.N n)
    (H : Cylinder C.A) : Annuli H.body n := by
  obtain ⟨e,h⟩ := circles C full disks
  refine ⟨(Homeomorph.prodAssoc _ _ _).symm.trans
    (e.prodCongr (Homeomorph.refl _)),?_,fun i p => H.ends (e (i,p.1),p.2)⟩
  intro i p d s f z _
  exact (and_congr (h i _ d s (Prod.fst ∘ f) z rfl) Iff.rfl).trans
    (H.plots s (fun y => (e (i,(f y).1),(f y).2)) z).symm

variable (C : Input.{u} 1) {r : ℝ} (hr : 0 < r) (hw : r < C.L.width)

def heightMap (hr : 0 < r) (hw : r < C.L.width) (t : unitInterval) : Ico (0:ℝ) C.L.width :=
  ⟨r*t.val,mul_nonneg hr.le t.property.1,
    lt_of_le_of_lt (mul_le_of_le_one_right hr.le t.property.2) hw⟩

def stripMap (hr : 0 < r) (hw : r < C.L.width) (p : C.A.X × unitInterval) :=
  C.L.j (p.1,heightMap C hr hw p.2)

include hr hw in
theorem stripEmbedding : IsEmbedding (stripMap C hr hw) := by
  have emb : IsEmbedding (heightMap C hr hw) := by
    have ct : Continuous (heightMap C hr hw) :=
      (continuous_const.mul continuous_subtype_val).subtype_mk _
    exact (ct.isClosedEmbedding (fun x y e => Subtype.ext
      (mul_left_cancel₀ hr.ne' (congrArg Subtype.val e)))).isEmbedding
  exact C.L.product.1.isEmbedding.comp (IsEmbedding.id.prodMap emb)

include hr hw in
theorem stripBoundary (p : C.A.X × unitInterval) :
    stripMap C hr hw p ∈ boundary C.M.smooth ↔ p.2.val = 0 := by
  unfold stripMap
  rw [C.L.inward]
  exact mul_eq_zero.trans (or_iff_right hr.ne')

include hr hw in
theorem stripPlotsMatch (H : Cylinder C.A) (p : C.A.X × unitInterval) :
    matchesAt (charts H.S) (charts C.M.smooth) (stripMap C hr hw) p := by
  intro d s f x _
  refine (H.plots s f x).trans (Iff.trans (and_congr Iff.rfl ?_)
    (C.L.product.2 _ d s (fun y => ((f y).1,heightMap C hr hw (f y).2)) x rfl))
  constructor
  · rintro ⟨U,hU,hx,g,hg,eg⟩
    refine ⟨U,hU,hx,fun y => r*g y,contDiffOn_const.mul hg,?_⟩
    filter_upwards [eg] with y hy
    exact congrArg (r * ·) hy
  rintro ⟨U,hU,hx,g,hg,eg⟩
  refine ⟨U,hU,hx,fun y => g y / r,hg.div_const _,?_⟩
  filter_upwards [eg] with y hy
  change g y.val = r*(f y).2.val at hy
  exact (div_eq_iff hr.ne').mpr (hy.trans (mul_comm _ _))

include hr hw in
theorem stripZero (x : C.A.X) : stripMap C hr hw (x,0) = C.F.map x := by
  have e : heightMap C hr hw 0 = ⟨0,le_rfl,C.L.pos⟩ := Subtype.ext (mul_zero r)
  change C.L.j (x,heightMap C hr hw 0) = _
  rw [e,C.L.base]

include hr hw in
theorem stripFeet (H : Cylinder C.A) (full : Full C) {a : Wall 1 1 → C.M.X}
    (ha : framed C.M a)
    (hit : ∀ x ∈ boundary C.M.smooth, ∃ s, IsPreconnected s ∧ s ⊆ boundary C.M.smooth ∧
      x ∈ s ∧ (s ∩ range a).Nonempty) :
    ∃ b : Wall 1 1 → C.A.X × unitInterval, framed H.body b ∧
      stripMap C hr hw ∘ b = a ∧
      (Same (W := H.body) b ↔ Same (W := C.M) a) ∧
      (Untwisted (W := H.body) b ↔ Untwisted (W := C.M) a) ∧
      (¬ Same (W := C.M) a → ¬ ∃ s, IsPreconnected s ∧ range b ⊆ s) ∧
      {x : C.A.X × unitInterval | x ∈ boundary H.S ∧
        ¬ ∃ s, IsPreconnected s ∧ s ⊆ boundary H.S ∧ x ∈ s ∧ (s ∩ range b).Nonempty} =
        {x | x.2.val = 1} := by
  choose g hg using fun z => full.1.symm.subset (ha.2.1 (mem_range_self z))
  let b := fun z => (g z,(0 : unitInterval))
  have eb : stripMap C hr hw ∘ b = a := funext fun z =>
    (stripZero C hr hw (g z)).trans (hg z)
  have emb := stripEmbedding C hr hw
  refine ⟨b,⟨rfl,?_,emb.of_comp_iff.mp (eb.symm ▸ ha.2.2.1),?_⟩,eb,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact (H.ends _).mpr (.inl rfl)
  · intro z d s f x hx
    refine (ha.2.2.2 z d s f x hx).trans (Iff.trans ?_
      (stripPlotsMatch C hr hw H _ d s (b ∘ f) x rfl).symm)
    rw [← Function.comp_assoc,eb]
  refine collarTests (Y := H.body) (b := b) ha hit emb ?_ (congrFun eb)
    ((CapComparison.faceEmb C.F).continuous.comp continuous_fst) ?_
    (fun z => hg z) (t := fun x : C.A.X × unitInterval => x.2.val)
    (continuous_subtype_val.comp continuous_snd) (stripBoundary C hr hw) ?_
  · intro x hx
    obtain ⟨y,rfl⟩ := full.1.symm.subset hx
    exact ⟨(y,0),stripZero C hr hw y⟩
  · rintro _ ⟨p,rfl⟩
    exact full.1.subset (mem_range_self _)
  · intro x
    exact (H.ends x).trans (or_congr Subtype.ext_iff Subtype.ext_iff)

include hr hw in
theorem stripOpen :
    IsOpen (stripMap C hr hw '' {p | p.2.val < 1}) := by
  have eq : stripMap C hr hw '' {p | p.2.val < 1} =
      C.L.j '' {p | p.2.val < r} := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨(p.1,heightMap C hr hw p.2),mul_lt_of_lt_one_right hr hp,rfl⟩
    rintro ⟨p,hp,rfl⟩
    have lt : p.2.val / r < 1 := (div_lt_one hr).mpr hp
    let t : unitInterval := ⟨p.2.val / r,div_nonneg p.2.property.1 hr.le,lt.le⟩
    have e : heightMap C hr hw t = p.2 := Subtype.ext (mul_div_cancel₀ _ hr.ne')
    refine ⟨(p.1,t),lt,?_⟩
    change C.L.j (p.1,heightMap C hr hw t) = _
    rw [e]
  rw [eq]
  exact C.L.product.1.isOpenMap _ (isOpen_lt (continuous_subtype_val.comp continuous_snd)
    continuous_const)

/-! ### Restriction of the handle presentation to a cut surface -/

section Cut
variable {V Z : Body.{u} 2} {b : Wall 1 1 → V.X}
  {i : V.X → W.X} {j : Z.X → Y.X}

theorem cutPushout (P : Pushout W Y a) (compact : CompactSpace V.X)
    (hi : IsEmbedding i) (hj : IsEmbedding j) (foot : i ∘ b = a)
    (cover : range j = range (P.old ∘ i) ∪ range P.block) :
    ∃ Q : Pushout V Z b, j ∘ Q.old = P.old ∘ i ∧ j ∘ Q.block = P.block := by
  choose l hl using fun x => cover.symm.subset (Or.inl (mem_range_self (f := P.old ∘ i) x))
  choose k hk using fun y => cover.symm.subset (Or.inr (mem_range_self (f := P.block) y))
  have L : j ∘ l = P.old ∘ i := funext hl
  have K : j ∘ k = P.block := funext hk
  have el : IsEmbedding l := hj.of_comp_iff.mp (L.symm ▸ P.oldEmb.comp hi)
  have ek : IsEmbedding k := hj.of_comp_iff.mp (K.symm ▸ P.blockEmb)
  refine ⟨⟨l,k,el,ek,?_,?_⟩,L,K⟩
  · intro x y
    rw [← hj.injective.eq_iff,hl,hk,Function.comp_apply,P.meet,← foot]
    simp only [Function.comp_apply,hi.injective.eq_iff]
  have : CompactSpace (Disk 1) := isCompact_iff_compactSpace.mp (by
    have h := isCompact_closedBall (0 : HandleData.V 1) 1
    simp only [Metric.closedBall,dist_zero_right] at h
    exact h)
  have := Z.smooth.topologicalManifold.hausdorff
  have ct : Continuous (Sum.elim l k) := continuous_sum_dom.mpr ⟨el.continuous,ek.continuous⟩
  apply ct.isClosedMap.isQuotientMap ct
  intro z
  rcases cover.subset (mem_range_self z) with ⟨x,hx⟩|⟨y,hy⟩
  · exact ⟨.inl x,hj.injective ((hl x).trans hx)⟩
  · exact ⟨.inr y,hj.injective ((hk y).trans hy)⟩

theorem liftProduct {X : Type} [TopologicalSpace X] {T : Plots X}
    {l : X → V.X} {k : X → W.X} (hi : IsEmbedding i)
    (mi : ∀ p, matchesAt (charts V.smooth) (charts W.smooth) i p)
    (hk : openProduct T (charts W.smooth) k) (eq : i ∘ l = k) :
    openProduct T (charts V.smooth) l := by
  subst k
  refine ⟨⟨hi.of_comp_iff.mp hk.1.isEmbedding,?_⟩,?_⟩
  · rw [show range l = i ⁻¹' range (i ∘ l) by
      rw [range_comp,preimage_image_eq _ hi.injective]]
    exact hk.1.isOpen_range.preimage hi.continuous
  intro z d s f x hx
  exact (hk.2 z d s f x hx).trans (mi _ d s (l ∘ f) x rfl).symm


theorem cutRounding (P : Pushout W Y a) (Q : Pushout V Z b) (R : Rounding P)
    (hi : IsEmbedding i) (hj : IsEmbedding j)
    (mi : ∀ p, matchesAt (charts V.smooth) (charts W.smooth) i p)
    (mj : ∀ p, matchesAt (charts Z.smooth) (charts Y.smooth) j p)
    (old : j ∘ Q.old = P.old ∘ i) (block : j ∘ Q.block = P.block)
    (sub : range R.left ⊆ range i)
    (bd : ∀ x, i x ∈ range R.left → (x ∈ boundary V.smooth ↔ i x ∈ boundary W.smooth)) :
    ∃ T : Rounding Q, T.zone = j ⁻¹' R.zone := by
  choose l hl using fun x => sub (mem_range_self x)
  have L (x) : j (Q.old (l x)) = P.old (R.left x) :=
    (congrFun old (l x)).trans (congrArg P.old (hl x))
  have inside (x : Rim 1 1 × R.domain) : R.chart x ∈ range j := by
    obtain ⟨z,v⟩ := x
    let p := R.change.symm v
    have e : R.change p = v := R.change.apply_symm_apply v
    by_cases h : 0 ≤ p.val.1
    · let q : Rim 1 1 × leftHalf R.radius := (z,⟨p.val,p.property.1,h⟩)
      exact ⟨_,(L q).trans ((R.oldChart q).trans (congrArg (fun t => R.chart (z,t)) e))⟩
    let q : Rim 1 1 × quadrant R.radius :=
      (z,⟨p.val,p.property.1,(not_le.mp h).le,p.property.2.resolve_left h⟩)
    exact ⟨_,(congrFun block (R.right q)).trans
      ((R.blockChart q).trans (congrArg (fun t => R.chart (z,t)) e))⟩
  choose c hc using inside
  refine ⟨{ radius := R.radius
            support := R.support
            pos := R.pos
            small := R.small
            graph := R.graph
            smooth := R.smooth
            domain := R.domain
            shape := R.shape
            change := R.change
            fixed := R.fixed
            chart := c
            product := liftProduct hj mj R.product (funext hc)
            left := l
            right := R.right
            leftProduct := liftProduct hi mi R.leftProduct (funext hl)
            rightProduct := R.rightProduct
            leftFace := ?_
            rightWall := R.rightWall
            rightFree := R.rightFree
            center := R.center
            oldChart := fun p => hj.injective ((L p).trans ((R.oldChart p).trans (hc _).symm))
            blockChart := fun p => hj.injective ((congrFun block (R.right p)).trans
              ((R.blockChart p).trans (hc _).symm)) },?_⟩
  · intro p
    refine (bd _ ⟨p,(hl p).symm⟩).trans ?_
    rw [hl]
    exact R.leftFace p
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,(hc p).symm⟩
  rintro ⟨p,hp,he⟩
  exact ⟨p,hp,hj.injective ((hc p).trans he)⟩

set_option maxHeartbeats 600000 in
theorem cutSigned (P : Pushout W Y a) (Q : Pushout V Z b)
    (hi : IsEmbedding i) (hj : IsEmbedding j)
    (mi : ∀ p, matchesAt (charts V.smooth) (charts W.smooth) i p)
    (mj : ∀ p, matchesAt (charts Z.smooth) (charts Y.smooth) j p)
    (old : j ∘ Q.old = P.old ∘ i) (block : j ∘ Q.block = P.block)
    (foot : i ∘ b = a) (z : Wall 1 1) (near : range i ∈ 𝓝 (a z))
    (h : signedPatch P z) : signedPatch Q z := by
  obtain ⟨U,r,ho,hz,hr,sub,k,l,m,hk,hl,hm,base,side⟩ := h
  let o : U × Ico (0:ℝ) r := (⟨z,hz⟩,⟨0,le_rfl,hr⟩)
  have nh : l ⁻¹' range i ∈ 𝓝 o := hl.1.continuous.continuousAt.preimage_mem_nhds
    (by rw [(base o rfl).1]; exact near)
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp nh
  let D := U ∩ Metric.ball z δ
  let t := min r δ
  have ht : 0 < t := lt_min hr hd
  have tr : t ≤ r := min_le_left _ _
  have du : D ⊆ U := inter_subset_left
  have st : Ico (0:ℝ) t ⊆ Ico 0 r := Ico_subset_Ico_right tr
  have dt : Ioo (-t) t ⊆ Ioo (-r) r := Ioo_subset_Ioo (neg_le_neg tr) tr
  let F := Prod.map (inclusion du) (inclusion st)
  let G := Prod.map (inclusion du) (inclusion dt)
  have od : IsOpen D := ho.inter Metric.isOpen_ball
  have uo := IsOpenEmbedding.inclusion du (od.preimage continuous_subtype_val)
  have fo : IsOpenEmbedding F := by
    apply uo.prodMap
    apply IsOpenEmbedding.inclusion
    rw [show (Subtype.val : Ico (0:ℝ) r → ℝ) ⁻¹' Ico 0 t =
      Subtype.val ⁻¹' Iio t from Set.ext fun p => and_iff_right p.property.1]
    exact isOpen_Iio.preimage continuous_subtype_val
  have go : IsOpenEmbedding G :=
    uo.prodMap (IsOpenEmbedding.inclusion dt (isOpen_Ioo.preimage continuous_subtype_val))
  have inL (p : D × Ico (0:ℝ) t) : l (F p) ∈ range i := by
    apply hδ
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨p.1.property.2,?_⟩
    change dist p.2.val (0:ℝ) < δ
    rw [Real.dist_eq,sub_zero,abs_of_nonneg p.2.property.1]
    exact p.2.property.2.trans_le (min_le_right _ _)
  choose L eL using inL
  have inK (p : Band D t) : k (G p) ∈ range j := by
    rcases le_total 0 p.2.val with hp|hp
    · let q : D × Ico (0:ℝ) t := (p.1,⟨p.2.val,hp,p.2.property.2⟩)
      exact ⟨Q.old (L q),(congrFun old _).trans ((congrArg P.old (eL q)).trans
        (side (F q) (G p).2 rfl).1.symm)⟩
    let q : D × Ico (0:ℝ) t :=
      (p.1,⟨-p.2.val,neg_nonneg.mpr hp,neg_lt.mp p.2.property.1⟩)
    let s : Ioo (-r) r := ⟨-p.2.val,(neg_lt_zero.mpr hr).trans_le (neg_nonneg.mpr hp),
      q.2.property.2.trans_le tr⟩
    exact ⟨Q.block (m (F q)),(congrFun block _).trans
      ((side (F q) s rfl).2 (G p).2 (neg_neg _).symm).symm⟩
  choose K eK using inK
  refine ⟨D,t,od,⟨hz,Metric.mem_ball_self hd⟩,ht,du.trans sub,K,L,m ∘ F,
    liftProduct hj mj (k := k ∘ G) ⟨hk.1.comp go,fun _ d s f x _ =>
      hk.2 _ d s (G ∘ f) x rfl⟩ (funext eK),
    liftProduct hi mi (k := l ∘ F) ⟨hl.1.comp fo,fun _ d s f x _ =>
      hl.2 _ d s (F ∘ f) x rfl⟩ (funext eL),
    ⟨hm.1.comp fo,fun _ d s f x _ => hm.2 _ d s (F ∘ f) x rfl⟩,?_,?_⟩
  · intro p e
    exact ⟨hi.injective ((eL p).trans ((base (F p) e).1.trans
      (congrFun foot _).symm)),(base (F p) e).2⟩
  intro p v e
  have hs := side (F p) (inclusion dt v) e
  refine ⟨hj.injective ((eK _).trans (hs.1.trans ((congrArg P.old (eL p)).symm.trans
    (congrFun old _).symm))),fun w ew => ?_⟩
  exact hj.injective ((eK _).trans ((hs.2 (inclusion dt w) ew).trans (congrFun block _).symm))


theorem cutAttachment (A : Attachment W Y a) (compact : CompactSpace V.X)
    (hi : IsEmbedding i) (hj : IsEmbedding j)
    (mi : ∀ p, matchesAt (charts V.smooth) (charts W.smooth) i p)
    (mj : ∀ p, matchesAt (charts Z.smooth) (charts Y.smooth) j p)
    (fr : framed V b) (foot : i ∘ b = a)
    (cover : range j = range (A.old ∘ i) ∪ range A.block)
    (near : ∀ z, range i ∈ 𝓝 (a z))
    (sub : range A.rounding.left ⊆ range i)
    (bd : ∀ x, i x ∈ range A.rounding.left → (x ∈ boundary V.smooth ↔ i x ∈ boundary W.smooth)) :
    ∃ B : Attachment V Z b, j ∘ B.old = A.old ∘ i ∧ j ∘ B.block = A.block := by
  obtain ⟨Q,old,block⟩ := cutPushout A.toPushout compact hi hj foot cover
  obtain ⟨T,e⟩ := cutRounding _ Q A.rounding hi hj mi mj old block sub bd
  refine ⟨⟨Q,fr,T,?_,?_,?_⟩,old,block⟩
  · intro x hx hn d s f y hy
    have out : A.old (i x) ∉ A.rounding.zone := by
      rw [e] at hx
      exact fun h => hx (show (j ∘ Q.old) x ∈ A.rounding.zone by rw [old]; exact h)
    have miss : i x ∉ range a := by
      rw [← foot,range_comp]
      rintro ⟨w,hw,he⟩
      exact hn (hi.injective he ▸ hw)
    refine (mi x d s f y hy).trans ((A.original _ out miss d s (i ∘ f) y
      (congrArg i hy)).trans (Iff.trans ?_ (mj _ d s (Q.old ∘ f) y rfl).symm))
    rw [← Function.comp_assoc,← Function.comp_assoc,old]
  · intro p hp hn d s f y hy
    have out : A.block p ∉ A.rounding.zone := by
      rw [e] at hp
      exact fun h => hp (show (j ∘ Q.block) p ∈ A.rounding.zone by rw [block]; exact h)
    refine (A.added p out hn d s f y hy).trans (Iff.trans ?_
      (mj _ d s (Q.block ∘ f) y rfl).symm)
    rw [← Function.comp_assoc,block]
  intro z hz
  apply cutSigned A.toPushout Q hi hj mi mj old block foot z (near z)
  apply A.glue
  rw [e,mem_preimage,← Function.comp_apply (f := j),old,Function.comp_apply,
    ← Function.comp_apply (f := i),foot] at hz
  exact hz
end Cut

open InteriorInverse

section Atlas
variable {X : Type u} [TopologicalSpace X] {T : Plots X}

/-- Use the entire model set as the domain of a test plot, including its face. -/
theorem transitionHalf {a b : ModelKind} {c : ModelData.ModelChart 2 a X} {d : ModelData.ModelChart 2 b X} (hc : Tests T c) (hd : Tests T d)
    {x : X} (hx : x ∈ c.source) (hy : x ∈ d.source) :
    MapData.ChartContDiffAt (⊤ : ℕ∞) c d id x := by
  let s := ModelData.modelSet 2 a
  have he : c x ∈ c.target := c.map_source hx
  have h : T s c.symm (c x) := by
    apply (hc s c.symm (c x) (by rw [c.left_inv hx]; exact hx)).mpr
    refine ⟨c.symm.continuousAt he,univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,?_⟩
    filter_upwards [c.open_target.eventually_mem he] with y hy'
    exact congrArg Subtype.val (c.right_inv hy').symm
  obtain ⟨U,ho,hu,g,hg,eg⟩ :=
    ((hd s c.symm (c x) (by rw [c.left_inv hx]; exact hy)).mp h).2
  refine ⟨U,ho,hu,g,hg,?_⟩
  filter_upwards [(c.continuousAt hx).eventually eg,c.open_source.eventually_mem hx] with y ha hb
  exact ha.trans (congrArg (fun p => (d p).val) (c.left_inv hb))

theorem plotAtlas [T2Space X] [SecondCountableTopology X]
    (cov : ∀ x, ∃ c : HalfChart 1 X, Tests T c ∧ x ∈ c.source) :
    ∃ S : Manifold 2 .halfSpace X,
      (∀ c : HalfChart 1 X, Tests T c → c ∈ S.smoothStructure.val) ∧
      ∀ {k : ℕ} (s : Set (ModelData.Euclidean k)) (f : s → X) (z : s),
        charts S s f z ↔ T s f z := by
  let A := {c : HalfChart 1 X | Tests T c}
  have atlas : AtlasData.IsContDiffAtlas (⊤ : ℕ∞) A :=
    ⟨cov,fun c hc d hd => contDiffCompatible_of_germs
      (fun _ => transitionHalf hc hd) (fun _ => transitionHalf hd hc)⟩
  let S : Manifold 2 .halfSpace X :=
    ⟨⟨inferInstance,inferInstance,A,cov⟩,_,maximalExtension_isMaximal atlas⟩
  have sub : A ⊆ S.smoothStructure.val := subset_maximalExtension atlas
  refine ⟨S,fun _ h => sub h,?_⟩
  intro k s f z
  obtain ⟨c,hc,hx⟩ := cov (f z)
  exact (testChart S (sub hc) s f z hx).trans (hc s f z hx).symm

theorem localHomeo {D : Type u} [TopologicalSpace D] {i : D → X} (hi : IsEmbedding i)
    {x : D} (h : range i ∈ 𝓝 (i x)) :
    ∃ e : OpenPartialHomeomorph D X, ⇑e = i ∧ x ∈ e.source := by
  let : Nonempty D := ⟨x⟩
  let s := i ⁻¹' interior (range i)
  have ho : IsOpen s := isOpen_interior.preimage hi.continuous
  have op : IsOpenMap (s.domRestrict i) := by
    apply isOpenMap_iff_nhds_le.mpr
    intro z
    change 𝓝 (i z.val) ≤ Filter.map (i ∘ Subtype.val) (𝓝 z)
    rw [← Filter.map_map,ho.isOpenEmbedding_subtypeVal.map_nhds_eq,
      hi.map_nhds_of_mem z.val (mem_interior_iff_mem_nhds.mp z.property)]
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hi.injective.injOn.toPartialEquiv i s) hi.continuous.continuousOn op ho,
    rfl,mem_interior_iff_mem_nhds.mpr h⟩

def inducedPlots (Y : Body.{u} 2) (j : X → Y.X) : Plots X :=
  fun s f z => charts Y.smooth s (j ∘ f) z

theorem inducedChart {j : X → Y.X} (hj : IsEmbedding j) {x : X}
    (h : range j ∈ 𝓝 (j x)) :
    ∃ c : HalfChart 1 X, Tests (inducedPlots Y j) c ∧ x ∈ c.source := by
  obtain ⟨e,he,hx⟩ := localHomeo hj h
  obtain ⟨d,hd,td,_⟩ := standard Y.smooth (j x)
  refine ⟨e.trans d,?_,hx,by change e x ∈ d.source; rwa [he]⟩
  intro k s f z hz
  have hd' : (j ∘ f) z ∈ d.source := by rw [← he]; exact hz.2
  refine (td s (j ∘ f) z hd').trans (and_congr hj.isInducing.continuousAt_iff.symm ?_)
  change ambient (fun y => (d y).val) s (j ∘ f) z ↔ ambient (fun y => (d (e y)).val) s f z
  rw [he]
  rfl


theorem cutChart {j : X → Y.X} (hj : IsEmbedding j)
    {l : W.X → X} (hl : IsEmbedding l) {x : W.X}
    {O : Set W.X} (ho : IsOpen O) (hx : x ∈ O)
    (near : range l ∈ 𝓝 (l x))
    (matchOn : ∀ p ∈ O, matchesAt (charts W.smooth) (charts Y.smooth) (j ∘ l) p) :
    ∃ c : HalfChart 1 X, Tests (inducedPlots Y j) c ∧ l x ∈ c.source ∧
      (x ∈ boundary W.smooth → (c (l x)).val ∈ BoundaryData.modelFace 2 .halfSpace) := by
  obtain ⟨e,he,hs⟩ := localHomeo hl near
  have ht : l x ∈ e.target := he ▸ e.map_source hs
  have ex : e.symm (l x) = x := by rw [← he]; exact e.left_inv hs
  obtain ⟨d,hd,td,bd,_⟩ := standard W.smooth x
  let c := e.symm.trans (d.restr O)
  have src : l x ∈ c.source := by
    refine ⟨ht,?_⟩
    change e.symm (l x) ∈ (d.restr O).source
    rw [ex,OpenPartialHomeomorph.restr_source,ho.interior_eq]
    exact ⟨hd,hx⟩
  refine ⟨c,?_,src,?_⟩
  · intro k s f z hz
    have ht' : f z ∈ e.target := hz.1
    have h' : e.symm (f z) ∈ (d.restr O).source := hz.2
    rw [OpenPartialHomeomorph.restr_source,ho.interior_eq] at h'
    let g := e.symm ∘ f
    have eq (hf : ContinuousAt f z) :
        charts Y.smooth s (j ∘ f) z ↔ charts W.smooth s g z := by
      have a : (j ∘ l) ∘ g =ᶠ[𝓝 z] j ∘ f := by
        filter_upwards [hf.eventually (e.open_target.eventually_mem ht')] with y hy
        rw [← he]
        exact congrArg j (e.right_inv hy)
      exact (chartsCongr _ a).symm.trans (matchOn _ h'.2 k s g z rfl).symm
    constructor
    · intro h
      have hf := hj.isInducing.continuousAt_iff.mpr h.1
      exact ⟨hf,((td s g z h'.1).mp ((eq hf).mp h)).2⟩
    rintro ⟨hf,ha⟩
    exact (eq hf).mpr ((td s g z h'.1).mpr ⟨(e.symm.continuousAt ht').comp hf,ha⟩)
  · change x ∈ boundary W.smooth → (d (e.symm (l x))).val ∈ _
    rw [ex]
    exact (bd x hd).mp
end Atlas

set_option maxHeartbeats 800000 in
theorem detach {V : Body.{u} 2} {b : Wall 1 1 → V.X} {i : V.X → W.X}
    (A : Attachment W Y a) (cw : CompactSpace W.X) (cv : CompactSpace V.X)
    (hi : IsEmbedding i) (mi : ∀ p, matchesAt (charts V.smooth) (charts W.smooth) i p)
    (fr : framed V b) (foot : i ∘ b = a) (L : Set V.X)
    (ends : L ⊆ boundary V.smooth)
    (op : IsOpen (i '' Lᶜ)) (cov : boundary W.smooth ⊆ i '' Lᶜ)
    (bd : ∀ x ∉ L, x ∈ boundary V.smooth ↔ i x ∈ boundary W.smooth)
    (cb : IsCompact (boundary W.smooth)) :
    ∃ (P : Attachment W Y a) (Z : Body.{u} 2) (B : Attachment V Z b) (j : Z.X → Y.X),
      IsEmbedding j ∧ (∀ p, matchesAt (charts Z.smooth) (charts Y.smooth) j p) ∧
      range j = range (P.old ∘ i) ∪ range P.block ∧ j ∘ B.old = P.old ∘ i ∧
      j ∘ B.block = P.block ∧ (∀ x ∈ L, B.old x ∈ boundary Z.smooth) ∧
      closure (P.old ⁻¹' P.rounding.zone) ⊆ i '' Lᶜ := by
  have := W.smooth.topologicalManifold.hausdorff
  have := Y.smooth.topologicalManifold.hausdorff
  have := Y.smooth.topologicalManifold.secondCountable
  obtain ⟨U,hu,su,cu,_⟩ := exists_open_between_and_isCompact_closure cb op cov
  obtain ⟨P,pl,pz,_⟩ := fitAttachment A hu su
  let D := range (P.old ∘ i) ∪ range P.block
  let j : D → Y.X := Subtype.val
  have hj : IsEmbedding j := IsEmbedding.subtypeVal
  let l : V.X → D := fun x => ⟨P.old (i x),Or.inl (mem_range_self (f := P.old ∘ i) x)⟩
  have hl : IsEmbedding l := hj.of_comp_iff.mp (P.oldEmb.comp hi)
  have edge (x : V.X) (hx : x ∈ L) :
      ∃ c : HalfChart 1 D, Tests (inducedPlots Y j) c ∧ l x ∈ c.source ∧
        (c (l x)).val ∈ BoundaryData.modelFace 2 .halfSpace := by
    have out : i x ∉ closure U := by
      intro h
      obtain ⟨y,hy,e⟩ := cu h
      exact hy (hi.injective e ▸ hx)
    have near : range l ∈ 𝓝 (l x) := by
      have : CompactSpace (Disk 1) := isCompact_iff_compactSpace.mp (by
        have h := isCompact_closedBall (0 : HandleData.V 1) 1
        simp only [Metric.closedBall,dist_zero_right] at h
        exact h)
      have openD := (isCompact_range P.blockEmb.continuous).isClosed.isOpen_compl.preimage hj.continuous
      apply mem_of_superset (openD.mem_nhds (x := l x) ?_)
      · intro y hy
        obtain ⟨w,hw⟩ := y.property.resolve_right hy
        exact ⟨w,Subtype.ext hw⟩
      rintro ⟨p,hp⟩
      obtain ⟨z,hz,_⟩ := (P.meet _ p).mp hp.symm
      exact out (subset_closure (su (P.foot.2.1 ⟨z,hz⟩)))
    obtain ⟨c,hc,hs,hf⟩ := cutChart (W := V) (Y := Y) hj hl
      (isClosed_closure.isOpen_compl.preimage hi.continuous) out near (by
        intro p hp d s f z he
        exact (mi p d s f z he).trans (P.original _
          (fun h => hp (subset_closure (pz h)))
          (fun h => hp (subset_closure (su (P.foot.2.1 h))))
          d s (i ∘ f) z (congrArg i he)))
    exact ⟨c,hc,hs,hf (ends hx)⟩
  have interiorD : IsOpen (P.old '' (i '' Lᶜ) ∪ range P.block) := by
    have eq : P.old '' (i '' Lᶜ) ∪ range P.block = (P.old '' (i '' Lᶜ)ᶜ)ᶜ := by
      ext y
      constructor
      · rintro (⟨x,hx,rfl⟩|⟨p,rfl⟩) ⟨w,hw,e⟩
        · exact hw (P.oldEmb.injective e ▸ hx)
        obtain ⟨z,hz,_⟩ := (P.meet w p).mp e
        exact hw (cov (P.foot.2.1 ⟨z,hz⟩))
      intro h
      obtain ⟨x|p,rfl⟩ := P.quotientMap.surjective y
      · exact Or.inl ⟨x,Classical.byContradiction fun hn => h ⟨x,hn,rfl⟩,rfl⟩
      exact Or.inr (mem_range_self p)
    rw [eq]
    exact (op.isClosed_compl.isCompact.image P.oldEmb.continuous).isClosed.isOpen_compl
  have cover : range j = D := Subtype.range_val
  obtain ⟨S,mem,plots⟩ := plotAtlas (T := inducedPlots Y j) (by
    intro x
    by_cases h : x.val ∈ P.old '' (i '' Lᶜ) ∪ range P.block
    · apply inducedChart hj
      rw [cover]
      exact mem_of_superset (interiorD.mem_nhds h) (union_subset_union_left _
        (by rw [range_comp]; exact image_mono (image_subset_range _ _)))
    obtain ⟨p,hp⟩ := x.property.resolve_right (fun h' => h (.inr h'))
    have e : l p = x := Subtype.ext hp
    have ha : p ∈ L := by
      by_contra hn
      exact h (.inl ⟨_,⟨p,hn,rfl⟩,hp⟩)
    obtain ⟨c,hc,hs,_⟩ := edge p ha
    exact ⟨c,hc,e ▸ hs⟩)
  let Z : Body 2 := ⟨D,.halfSpace,S⟩
  have mj : ∀ p, matchesAt (charts Z.smooth) (charts Y.smooth) j p :=
    fun _ _ s f z _ => plots s f z
  obtain ⟨B,hB,hk⟩ := cutAttachment P cv hi hj mi mj fr foot cover
    (fun z => mem_of_superset (op.mem_nhds (cov (P.foot.2.1 (mem_range_self z))))
      (image_subset_range _ _))
    (pl.trans (subset_closure.trans (cu.trans (image_subset_range _ _)))) (by
      intro x hx
      obtain ⟨p,hp,e⟩ := cu (subset_closure (pl hx))
      exact bd x (hi.injective e ▸ hp))
  refine ⟨P,Z,B,j,hj,mj,cover,hB,hk,?_,(closure_mono pz).trans cu⟩
  intro x hx
  have eq : B.old x = l x := hj.injective (congrFun hB x)
  obtain ⟨c,hc,hs,hf⟩ := edge x hx
  rw [eq]
  exact (intrinsicBoundary_iff_chart S c (mem c hc) _ hs).mpr hf


/-- The strip carries the original feet and the entire rounding. Its end at
height one is exactly what the outgoing disk filling leaves untouched. -/
structure Detached (C : Input.{u} 1) (Y : Body.{u} 2) (a : Wall 1 1 → C.M.X)
    (r : ℝ) (hr : 0 < r) (hw : r < C.L.width) where
  P : Attachment C.M Y a
  H : Cylinder C.A
  Z : Body.{u} 2
  b : Wall 1 1 → C.A.X × unitInterval
  B : Attachment H.body Z b
  j : Z.X → Y.X
  emb : IsEmbedding j
  plots : ∀ p, matchesAt (charts Z.smooth) (charts Y.smooth) j p
  cover : range j = range (P.old ∘ stripMap C hr hw) ∪ range P.block
  old : j ∘ B.old = P.old ∘ stripMap C hr hw
  block : j ∘ B.block = P.block
  same : Same (W := H.body) b ↔ Same (W := C.M) a
  twist : Untwisted (W := H.body) b ↔ Untwisted (W := C.M) a
  separate : ¬ Same (W := C.M) a → ¬ ∃ s, IsPreconnected s ∧ range b ⊆ s
  untouched : {x : C.A.X × unitInterval | x ∈ boundary H.S ∧
    ¬ ∃ s, IsPreconnected s ∧ s ⊆ boundary H.S ∧ x ∈ s ∧ (s ∩ range b).Nonempty} =
    {x | x.2.val = 1}
  edge : ∀ x : C.A.X × unitInterval, x.2.val = 1 → B.old x ∈ boundary Z.smooth
  zone : closure (P.old ⁻¹' P.rounding.zone) ⊆ stripMap C hr hw '' {x | x.2.val < 1}

include hr hw in
theorem detachStrip {a : Wall 1 1 → C.M.X} (A : Attachment C.M Y a) (full : Full C)
    (hit : ∀ x ∈ boundary C.M.smooth, ∃ s, IsPreconnected s ∧ s ⊆ boundary C.M.smooth ∧
      x ∈ s ∧ (s ∩ range a).Nonempty) : Nonempty (Detached C Y a r hr hw) := by
  obtain ⟨H⟩ := cylinderExists C.A
  obtain ⟨b,fr,foot,same,twist,sep,unt⟩ := stripFeet C hr hw H full A.foot hit
  have := C.A.closed.1
  let L := {x : C.A.X × unitInterval | x.2.val = 1}
  have eq : Lᶜ = {x | x.2.val < 1} := by
    ext x
    exact (lt_iff_le_and_ne.trans (and_iff_right x.2.property.2)).symm
  have cov : boundary C.M.smooth ⊆ stripMap C hr hw '' Lᶜ := by
    rw [eq,← full.1]
    rintro _ ⟨x,rfl⟩
    exact ⟨(x,0),(zero_lt_one : (0:ℝ) < 1),stripZero C hr hw x⟩
  have cb : IsCompact (boundary C.M.smooth) := by
    rw [← full.1]
    exact isCompact_range (CapComparison.faceEmb C.F).continuous
  obtain ⟨P,Z,B,j,emb,mj,cover,old,block,edge,zone⟩ :=
    detach (V := H.body) A C.cm (inferInstanceAs (CompactSpace (C.A.X × unitInterval)))
      (stripEmbedding C hr hw) (stripPlotsMatch C hr hw H) fr foot L
      (fun p hp => (H.ends p).mpr (.inr (Subtype.ext hp)))
      (by change IsOpen (stripMap C hr hw '' Lᶜ); rw [eq]; exact stripOpen C hr hw) cov (by
        intro x hx
        exact (H.ends x).trans ((or_iff_left (fun h : x.2 = 1 => hx (congrArg (fun t : unitInterval => t.val) h))).trans
          (Subtype.ext_iff.trans (stripBoundary C hr hw x).symm))) cb
  change closure (P.old ⁻¹' P.rounding.zone) ⊆ stripMap C hr hw '' Lᶜ at zone
  rw [eq] at zone
  exact ⟨P,H,Z,b,B,j,emb,mj,cover,old,block,same,twist,sep,unt,edge,zone⟩

open private recoverPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap

theorem makeFace {A : Closed.{u} 1} {f : A.X → W.X} (hf : IsEmbedding f)
    (pf : ∀ p, matchesAt (charts A.smooth) (charts W.smooth) f p)
    (full : range f = boundary W.smooth) :
    ∃ F : Face W A, F.map = f ∧ Nonempty (Collar A.smooth W F.map) := by
  obtain ⟨T,hT,R,_⟩ := DCollar.full W
  let g : A.X → boundary W.smooth := fun x => ⟨f x,full.subset (mem_range_self x)⟩
  have eg : IsEmbedding g := IsEmbedding.subtypeVal.of_comp_iff.mp hf
  have mg : ∀ p, matchesAt (charts A.smooth) (charts T) g p := by
    intro p d s u x hx
    have E := TransversePreimage.natural_boundary_embedding W.smooth T hT
    exact (pf p d s u x hx).trans
      ⟨recoverPlot (g := g ∘ u) (x := x) IsEmbedding.subtypeVal E,smoothPlots E.1⟩
  have rg : range g = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x,hx⟩ := full.symm.subset y.property
    exact ⟨x,Subtype.ext hx⟩
  have eg' := embeddingOfMatches eg (smoothOfMatches eg.continuous mg) mg
  have cl : IsClopen (range g) := by rw [rg]; exact isClopen_univ
  obtain ⟨K,_⟩ := DCollar.restrict (W := W) R A.toBody g eg' cl.2
  exact ⟨⟨g,T,hT,eg',cl⟩,rfl,⟨K⟩⟩

variable {C hr hw} {feet : Wall 1 1 → C.M.X}

theorem Detached.endPlots (T : Detached C Y feet r hr hw) (p : C.A.X) :
    matchesAt (charts C.A.smooth) (charts T.Z.smooth) (fun x => T.B.old (x,1)) p := by
  intro d s f x hx
  let g := fun z => (f z,(1 : unitInterval))
  have eq : T.j ∘ T.B.old ∘ g = T.P.old ∘ stripMap C hr hw ∘ g := by
    exact funext fun y => congrFun T.old (g y)
  have out : stripMap C hr hw (g x) ∉ closure (T.P.old ⁻¹' T.P.rounding.zone) := by
    intro h
    obtain ⟨q,hq,e⟩ := T.zone h
    obtain rfl := (stripEmbedding C hr hw).injective e
    exact lt_irrefl (1:ℝ) hq
  have miss : stripMap C hr hw (g x) ∉ range feet := by
    intro h
    exact one_ne_zero ((stripBoundary C hr hw _).mp (T.P.foot.2.1 h))
  have k := T.plots _ d s (T.B.old ∘ g) x rfl
  rw [eq] at k
  refine Iff.trans ?_ ((T.H.plots s g x).symm.trans
    ((stripPlotsMatch C hr hw T.H _ d s g x rfl).trans
      ((T.P.original _ (fun h => out (subset_closure h)) miss d s
        (stripMap C hr hw ∘ g) x rfl).trans k.symm)))
  exact ⟨fun h => ⟨h,univ,isOpen_univ,mem_univ _,fun _ => (1:ℝ),
    contDiffOn_const,.rfl⟩,And.left⟩


/-! ### Moving the retained surface inward to the cut -/

open private bridge from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap

/-- Reparametrize depth so the retained surface starts at the cut.
The map is exactly translation near zero and identity near the upper end. -/
theorem shiftDepth {r w : ℝ} (hr : 0 < r) (hw : r < w) :
    ∃ (f : ℝ → ℝ) (b : ℝ), r < b ∧ b < w ∧ StrictMono f ∧
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ (Function.invFun f) ∧
      (∀ᶠ t in 𝓝 0, f t = t + r) ∧ (∀ t ≥ b, f t = t) := by
  obtain ⟨b,hb,bw⟩ := exists_between hw
  have F (x : ℝ) : Rising (fun t => t + r) x := ⟨by fun_prop,by simp⟩
  have G (x : ℝ) : Rising id x := ⟨by fun_prop,by simp⟩
  obtain ⟨f,hl,hf,hm⟩ := bridge (f := fun t => t + r) (g := id)
    (hr.trans hb) (by simpa using hb) (Eventually.of_forall F) (Eventually.of_forall G)
  have rise (x) : Rising f x := by
    rcases le_total x 0 with hx|hx
    · have e := hl x hx
      exact ⟨(F x).1.congr_of_eventuallyEq e,e.deriv_eq.symm ▸ (F x).2⟩
    rcases le_total b x with h|h
    · have e := hf x h
      exact ⟨(G x).1.congr_of_eventuallyEq e,e.deriv_eq.symm ▸ (G x).2⟩
    exact hm x ⟨hx,h⟩
  have sm : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr fun x => (rise x).1
  have mono := strictMono_of_deriv_pos (f := f) (fun x => (rise x).2)
  have sur : Function.Surjective f := by
    intro y
    rcases le_total y r with h|h
    · exact ⟨y-r,((hl _ (sub_nonpos.mpr h)).eq_of_nhds).trans (sub_add_cancel _ _)⟩
    rcases le_total b y with k|k
    · exact ⟨y,(hf _ k).eq_of_nhds⟩
    exact (intermediate_value_Icc (hr.trans hb).le sm.continuous.continuousOn
      (show y ∈ _ by rw [(hl 0 le_rfl).eq_of_nhds,(hf b le_rfl).eq_of_nhds,zero_add]; exact ⟨h,k⟩)).imp
        (fun _ h => h.2)
  refine ⟨f,b,hb,bw,mono,sm,?_,hl _ le_rfl,fun t ht => (hf t ht).eq_of_nhds⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  refine rootSmooth (L := fun p : ℝ × ℝ => f p.2 - p.1) isOpen_univ (mem_univ _)
    (sub_eq_zero.mpr (Function.rightInverse_invFun sur x)) (by fun_prop) ?_ ?_
  · have hd := (sm.differentiable (by simp) (Function.invFun f x)).hasDerivAt
    rw [(hd.sub_const x).deriv]
    exact (rise _).2
  exact Eventually.of_forall fun p _ _ e => mono.injective
    ((Function.rightInverse_invFun sur p).trans (sub_eq_zero.mp e).symm)


theorem extendInto {X : Type u} [TopologicalSpace X] {T : Plots X}
    {j : X → W.X} (hj : openProduct T (charts W.smooth) j)
    {e : X → X} (ei : Function.Injective e) (ce : Continuous e)
    (he : ∀ x, matchesAt T T e x) (cw : CompactSpace W.X)
    {K : Set W.X} (hk : IsClosed K) (ks : K ⊆ range j)
    (fix : ∀ x, j x ∉ K → e x = x) :
    ∃ F : W.X → W.X, IsEmbedding F ∧
      (∀ x, matchesAt (charts W.smooth) (charts W.smooth) F x) ∧
      (∀ x, F (j x) = j (e x)) ∧ ∀ y ∉ range j, F y = y := by
  classical
  let f := fun y : W.X => if h : y ∈ range j then j (e h.choose) else y
  have onJ (x) : f (j x) = j (e x) := by
    unfold f
    rw [dite_eq_left (mem_range_self x)]
    exact congrArg (j ∘ e) (hj.1.injective (mem_range_self (f := j) x).choose_spec)
  have offJ (y) (hy : y ∉ range j) : f y = y := dite_eq_right hy
  have off (y) (hy : y ∉ K) : f =ᶠ[𝓝 y] id := by
    filter_upwards [hk.isOpen_compl.eventually_mem hy] with z hz
    by_cases h : z ∈ range j
    · obtain ⟨x,rfl⟩ := h
      exact (onJ x).trans (congrArg j (fix x hz))
    exact offJ z h
  have maps (y) : f y ∈ range j ↔ y ∈ range j := by
    by_cases h : y ∈ range j
    · obtain ⟨x,rfl⟩ := h
      rw [onJ]
      exact iff_of_true (mem_range_self _) (mem_range_self _)
    rw [offJ y h]
  have inj : Function.Injective f := by
    intro y z h
    have iff := (maps y).symm.trans ((congrArg (· ∈ range j) h).to_iff.trans (maps z))
    by_cases hy : y ∈ range j
    · obtain ⟨x,rfl⟩ := hy
      obtain ⟨w,rfl⟩ := iff.mp (mem_range_self _)
      rw [onJ,onJ] at h
      exact congrArg j (ei (hj.1.injective h))
    rwa [offJ y hy,offJ z (mt iff.mpr hy)] at h

  have := W.smooth.topologicalManifold.hausdorff
  have ct : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases h : y ∈ range j
    · obtain ⟨x,rfl⟩ := h
      change map f (𝓝 (j x)) ≤ 𝓝 (f (j x))
      rw [← hj.1.map_nhds_eq x,map_map,show f ∘ j = j ∘ e from funext onJ,onJ]
      exact (hj.1.continuous.comp ce).continuousAt
    exact continuousAt_id.congr (off _ (mt (@ks _) h)).symm
  have emb := (ct.isClosedEmbedding inj).isEmbedding
  have hm (y) : matchesAt (charts W.smooth) (charts W.smooth) f y := by
    rintro d s g z rfl
    have ct : ContinuousAt (f ∘ g) z ↔ ContinuousAt g z :=
      emb.isInducing.continuousAt_iff.symm
    by_cases c : ContinuousAt g z
    · by_cases h : g z ∈ range j
      · let : Nonempty X := ⟨h.choose⟩
        let l := Function.invFun j ∘ g
        have eq : j ∘ l =ᶠ[𝓝 z] g :=
          (c.eventually (hj.1.isOpen_range.eventually_mem h)).mono fun _ ht =>
            Function.invFun_eq ht
        have eq' : j ∘ (e ∘ l) =ᶠ[𝓝 z] f ∘ g := by
          filter_upwards [eq] with t ht
          exact (onJ (l t)).symm.trans (congrArg f ht)
        exact (chartsCongr _ eq).symm.trans ((hj.2 _ d s l z rfl).symm.trans
          ((he _ d s l z rfl).trans ((hj.2 _ d s (e ∘ l) z rfl).trans (chartsCongr _ eq'))))
      exact (chartsCongr _ ((off _ (mt (@ks _) h)).comp_tendsto c)).symm
    exact iff_of_false (fun H => c H.1) (fun H => c (ct.mp H.1))
  exact ⟨f,emb,hm,onJ,offJ⟩

structure Retained (C : Input.{u} 1) (r : ℝ) (hr : 0 < r) (hw : r < C.L.width) where
  f : C.M.X → C.M.X
  emb : IsEmbedding f
  plots : ∀ x, matchesAt (charts C.M.smooth) (charts C.M.smooth) f x
  image : range f = (stripMap C hr hw '' {p | p.2.val < 1})ᶜ
  near : ∀ᶠ t in 𝓝 (0:ℝ), ∀ (x : C.A.X) (s v : Ico (0:ℝ) C.L.width),
    s.val = t → v.val = t + r → f (C.L.j (x,s)) = C.L.j (x,v)

theorem retained (C : Input.{u} 1) {r : ℝ} (hr : 0 < r) (hw : r < C.L.width) :
    Nonempty (Retained C r hr hw) := by
  obtain ⟨f,b,hb,bw,mono,sf,sg,near,off⟩ := shiftDepth hr hw
  have z : f 0 = r := (show f 0 = 0 + r from near.self_of_nhds).trans (zero_add _)
  have w : f C.L.width = C.L.width := off _ bw.le
  let I := Ico (0:ℝ) C.L.width
  have lo (t : I) : r ≤ f t.val := z ▸ mono.monotone t.property.1
  let v : I → I := fun t => ⟨f t.val,hr.le.trans (lo t),(mono t.property.2).trans_eq w⟩
  let e : C.A.X × I → C.A.X × I := Prod.map id v
  have ei : Function.Injective e := fun p q h =>
    Prod.ext (show (e p).1 = (e q).1 from congrArg Prod.fst h) (Subtype.ext (mono.injective
      (congrArg (fun p : C.A.X × I => p.2.val) h)))
  have ce : Continuous e := continuous_fst.prodMk
    ((sf.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have me : ∀ p, matchesAt (pair (charts C.A.smooth) (ambient Subtype.val))
      (pair (charts C.A.smooth) (ambient Subtype.val)) e p := by
    intro p d s g x _
    refine and_congr Iff.rfl ?_
    constructor
    · rintro ⟨U,ho,hx,G,hG,h⟩
      refine ⟨U,ho,hx,f ∘ G,sf.comp_contDiffOn hG,?_⟩
      exact h.mono fun _ eq => congrArg f eq
    rintro ⟨U,ho,hx,G,hG,h⟩
    refine ⟨U,ho,hx,Function.invFun f ∘ G,sg.comp_contDiffOn hG,?_⟩
    exact h.mono fun y eq => (congrArg (Function.invFun f) eq).trans
      (Function.leftInverse_invFun mono.injective (g y).2.val)
  have := C.A.closed.1
  have := C.M.smooth.topologicalManifold.hausdorff
  have K := (isCompact_range (stripEmbedding C (hr.trans hb) bw).continuous).isClosed
  obtain ⟨F,ef,mF,onJ,out⟩ := extendInto C.L.product ei ce me C.cm K
    (by rintro _ ⟨p,rfl⟩; exact mem_range_self _) (by
      intro p hp
      have h : b ≤ p.2.val := by
        by_contra! hn
        let t : unitInterval := ⟨p.2.val/b,div_nonneg p.2.property.1 (hr.trans hb).le,
          (div_le_one (hr.trans hb)).mpr hn.le⟩
        exact hp ⟨(p.1,t),congrArg C.L.j (Prod.ext rfl
          (Subtype.ext (mul_div_cancel₀ _ (hr.trans hb).ne')))⟩
      exact Prod.ext rfl (Subtype.ext (off _ h)))
  refine ⟨F,ef,mF,?_,?_⟩
  · ext y
    constructor
    · rintro ⟨x,rfl⟩ ⟨p,hp,h⟩
      by_cases hx : x ∈ range C.L.j
      · obtain ⟨q,rfl⟩ := hx
        rw [onJ] at h
        have eq : r*p.2.val = f q.2.val :=
          congrArg (fun p : C.A.X × I => p.2.val) (C.L.product.1.injective h)
        exact (not_lt.mpr (lo q.2)) (eq ▸ mul_lt_of_lt_one_right hr hp)
      rw [out _ hx] at h
      exact hx ⟨_,h⟩
    intro hy
    by_cases h : y ∈ range C.L.j
    · obtain ⟨q,rfl⟩ := h
      have hq : r ≤ q.2.val := by
        by_contra! hn
        let t : unitInterval := ⟨q.2.val/r,div_nonneg q.2.property.1 hr.le,
          (div_le_one hr).mpr hn.le⟩
        exact hy ⟨(q.1,t),(div_lt_one hr).mpr hn,congrArg C.L.j
          (Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ hr.ne')))⟩
      obtain ⟨x,hx,hf⟩ := intermediate_value_Icc C.L.pos.le sf.continuous.continuousOn
        (show q.2.val ∈ _ by rw [z,w]; exact ⟨hq,q.2.property.2.le⟩)
      have lt : x < C.L.width := mono.lt_iff_lt.mp (by rw [hf,w]; exact q.2.property.2)
      exact ⟨_,(onJ (q.1,⟨x,hx.1,lt⟩)).trans (congrArg C.L.j (Prod.ext rfl (Subtype.ext hf)))⟩
    exact ⟨_,out _ h⟩
  filter_upwards [near] with t ht
  intro x s v hs hv
  exact (onJ (x,s)).trans (congrArg C.L.j (Prod.ext rfl
    (Subtype.ext ((congrArg f hs).trans (ht.trans hv.symm)))))


theorem Retained.base (R : Retained C r hr hw) (x : C.A.X) :
    R.f (C.F.map x) = stripMap C hr hw (x,1) := by
  rw [← C.L.base x]
  exact R.near.self_of_nhds x _ (heightMap C hr hw 1) rfl
    ((mul_one r).trans (zero_add _).symm)

theorem Retained.avoid (R : Retained C r hr hw) (full : Full C) (x : C.M.X) :
    R.f x ∉ boundary C.M.smooth := by
  rw [← full.1]
  rintro ⟨p,hp⟩
  have h := R.image.subset (mem_range_self x)
  exact h ⟨(p,0),(zero_lt_one : (0:ℝ) < 1),(stripZero C hr hw p).trans hp⟩

theorem Detached.kept (T : Detached C Y feet r hr hw) (R : Retained C r hr hw)
    (full : Full C) (x : C.M.X) :
    matchesAt (charts C.M.smooth) (charts Y.smooth) (T.P.old ∘ R.f) x := by
  intro d s f z hx
  exact (R.plots x d s f z hx).trans (T.P.original _
    (fun h => R.image.subset (mem_range_self x) (T.zone (subset_closure h)))
    (fun h => R.avoid full x (T.P.foot.2.1 h)) d s (R.f ∘ f) z (congrArg R.f hx))

theorem Detached.coverKept (T : Detached C Y feet r hr hw) (R : Retained C r hr hw) :
    range (T.P.old ∘ R.f) ∪ range T.j = univ := by
  rw [T.cover]
  apply eq_univ_of_forall
  intro y
  obtain ⟨x|p,rfl⟩ := T.P.quotientMap.surjective y
  · by_cases h : x ∈ range R.f
    · obtain ⟨w,rfl⟩ := h
      exact .inl ⟨w,rfl⟩
    rw [R.image,mem_compl_iff,not_not] at h
    obtain ⟨w,_,rfl⟩ := h
    exact .inr (.inl ⟨w,rfl⟩)
  exact .inr (.inr ⟨p,rfl⟩)

theorem Detached.meetKept (T : Detached C Y feet r hr hw) (R : Retained C r hr hw)
    (full : Full C) (x : C.M.X) (y : T.Z.X) :
    T.P.old (R.f x) = T.j y ↔ ∃ p, C.F.map p = x ∧ T.B.old (p,1) = y := by
  constructor
  · intro h
    rcases T.cover.subset (mem_range_self y) with ⟨p,hp⟩|⟨p,hp⟩
    · have eq : stripMap C hr hw p = R.f x := T.P.oldEmb.injective (hp.trans h.symm)
      have he : p.2 = 1 := Subtype.ext (le_antisymm p.2.property.2 (not_lt.mp fun hn =>
        R.image.subset (mem_range_self x) ⟨p,hn,eq⟩))
      have a : (p.1,(1:unitInterval)) = p := Prod.ext rfl he.symm
      refine ⟨p.1,R.emb.injective ((R.base p.1).trans ((congrArg _ a).trans eq)),?_⟩
      exact T.emb.injective ((congrFun T.old _).trans
        ((congrArg (T.P.old ∘ stripMap C hr hw) a).trans hp))
    obtain ⟨z,hz,_⟩ := (T.P.meet _ _).mp (h.trans hp.symm)
    exact (R.avoid full x (T.P.foot.2.1 ⟨z,hz⟩)).elim
  rintro ⟨p,rfl,rfl⟩
  rw [R.base]
  exact (congrFun T.old (p,1)).symm


theorem localBoundaryOn {O : Set W.X} (ho : IsOpen O) {j : W.X → Y.X} (hj : IsEmbedding j)
    (mj : ∀ p ∈ O, matchesAt (charts W.smooth) (charts Y.smooth) j p)
    {x : W.X} (xo : x ∈ O) (h : range j ∈ 𝓝 (j x)) :
    j x ∈ boundary Y.smooth ↔ x ∈ boundary W.smooth := by
  obtain ⟨e,he,hx⟩ := localHomeo hj h
  obtain ⟨c,hc,hs⟩ := W.smooth.smoothStructure.property.1.1 x
  obtain ⟨d,hd,ht⟩ := Y.smooth.smoothStructure.property.1.1 (j x)
  have hh : x ∈ ((e.trans d).restr O).source := by
    rw [OpenPartialHomeomorph.restr_source,ho.interior_eq]
    exact ⟨⟨hx,by change e x ∈ d.source; rwa [he]⟩,xo⟩
  have td : Tests (charts W.smooth) ((e.trans d).restr O) := by
    intro k s f z hz
    rw [OpenPartialHomeomorph.restr_source,ho.interior_eq] at hz
    have h' : (j ∘ f) z ∈ d.source := by rw [← he]; exact hz.1.2
    refine (mj _ hz.2 k s f z rfl).trans ((testChart Y.smooth hd s _ z h').trans
      (and_congr hj.isInducing.continuousAt_iff.symm ?_))
    change ambient (fun y => (d y).val) s (j ∘ f) z ↔ ambient (fun y => (d (e y)).val) s f z
    rw [he]
    rfl
  have tc : Tests (charts W.smooth) c := testChart W.smooth hc
  have eq := modelFace_chart_independent ((e.trans d).restr O) c x hh hs
    (transitionHalf td tc hh hs) (transitionHalf tc td hs hh)
  rw [intrinsicBoundary_iff_chart Y.smooth d hd _ ht,
    intrinsicBoundary_iff_chart W.smooth c hc _ hs,← he]
  exact eq

theorem localBoundary {j : W.X → Y.X} (hj : IsEmbedding j)
    (mj : ∀ p, matchesAt (charts W.smooth) (charts Y.smooth) j p)
    {x : W.X} (h : range j ∈ 𝓝 (j x)) :
    j x ∈ boundary Y.smooth ↔ x ∈ boundary W.smooth :=
  localBoundaryOn isOpen_univ hj (fun p _ => mj p) (mem_univ _) h

theorem Detached.outerBoundary (T : Detached C Y feet r hr hw) (R : Retained C r hr hw)
    (full : Full C) :
    boundary Y.smooth = T.j '' (boundary T.Z.smooth \ range (fun p => T.B.old (p,1))) := by
  have := C.cm
  have := Y.smooth.topologicalManifold.hausdorff
  let k := T.P.old ∘ R.f
  have ek : IsEmbedding k := T.P.oldEmb.comp R.emb
  have ck := (isCompact_range ek.continuous).isClosed
  have cj : IsClosed (range T.j) := by
    have := C.A.closed.1
    have : CompactSpace (Disk 1) := isCompact_iff_compactSpace.mp (by
      have q := isCompact_closedBall (0 : HandleData.V 1) 1
      simp only [Metric.closedBall,dist_zero_right] at q
      exact q)
    rw [T.cover]
    exact ((isCompact_range (T.P.oldEmb.continuous.comp (stripEmbedding C hr hw).continuous)).union
      (isCompact_range T.P.blockEmb.continuous)).isClosed
  have cov (y) : y ∈ range k ∨ y ∈ range T.j := (T.coverKept R).symm.subset (mem_univ y)
  have iff (y) : T.j y ∈ range k ↔ y ∈ range (fun p => T.B.old (p,1)) := by
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨p,_,hp⟩ := (T.meetKept R full x y).mp hx
      exact ⟨p,hp⟩
    rintro ⟨p,rfl⟩
    exact ⟨_,(T.meetKept R full _ _).mpr ⟨p,rfl,rfl⟩⟩
  have near (y) (h : T.j y ∉ range k) : range T.j ∈ 𝓝 (T.j y) :=
    mem_of_superset (ck.isOpen_compl.mem_nhds h) (fun x hx => (cov x).resolve_left hx)
  ext y
  constructor
  · intro hy
    by_cases h : y ∈ range T.j
    · obtain ⟨z,rfl⟩ := h
      have miss : T.j z ∉ range k := by
        rintro ⟨x,hx⟩
        obtain ⟨p,rfl,rfl⟩ := (T.meetKept R full x z).mp hx
        have m : T.P.old (stripMap C hr hw (p,1)) ∈ boundary Y.smooth := by
          rw [← R.base]
          exact (show k (C.F.map p) ∈ boundary Y.smooth by rw [hx]; exact hy)
        have away : stripMap C hr hw (p,1) ∉ closure (T.P.old ⁻¹' T.P.rounding.zone) := by
          intro h
          obtain ⟨q,hq,e⟩ := T.zone h
          obtain rfl := (stripEmbedding C hr hw).injective e
          exact lt_irrefl (1:ℝ) hq
        have miss := R.avoid full (C.F.map p)
        rw [R.base] at miss
        have n : range T.P.old ∈ 𝓝 (T.P.old (stripMap C hr hw (p,1))) := by
          have : CompactSpace (Disk 1) := isCompact_iff_compactSpace.mp (by
            have q := isCompact_closedBall (0 : HandleData.V 1) 1
            simp only [Metric.closedBall,dist_zero_right] at q
            exact q)
          apply mem_of_superset ((isCompact_range T.P.blockEmb.continuous).isClosed.isOpen_compl.mem_nhds ?_)
          · intro t ht
            obtain ⟨w|w,rfl⟩ := T.P.quotientMap.surjective t
            · exact ⟨w,rfl⟩
            exact (ht ⟨w,rfl⟩).elim
          rintro ⟨q,hq⟩
          obtain ⟨w,hw,_⟩ := (T.P.meet _ q).mp hq.symm
          exact miss (T.P.foot.2.1 ⟨w,hw⟩)
        exact miss ((localBoundaryOn (W := C.M) (Y := Y)
          (isClosed_closure.isOpen_compl.inter (isClosed_intrinsicBoundary C.M.smooth).isOpen_compl)
          T.P.oldEmb (fun t ht => T.P.original t (fun h => ht.1 (subset_closure h))
            (fun h => ht.2 (T.P.foot.2.1 h))) ⟨away,miss⟩ n).mp m)
      exact ⟨z,⟨(localBoundary T.emb T.plots (near z miss)).mp hy,mt (iff z).mpr miss⟩,rfl⟩
    obtain ⟨x,rfl⟩ := (cov y).resolve_right h
    have nh : range k ∈ 𝓝 (k x) := mem_of_superset (cj.isOpen_compl.mem_nhds h)
      (fun y hy => (cov y).resolve_right hy)
    have hx := (localBoundary ek (T.kept R full) nh).mp hy
    obtain ⟨p,rfl⟩ := full.1.symm.subset hx
    exact (h ⟨_,((T.meetKept R full _ _).mpr ⟨p,rfl,rfl⟩).symm⟩).elim
  rintro ⟨x,⟨hx,hn⟩,rfl⟩
  exact (localBoundary T.emb T.plots (near x (mt (iff x).mp hn))).mpr hx


/-! ### Extending the outgoing filling across the retained surface -/

structure Enlargement (D : Input.{u} 1) (Y : Body.{u} 2) (u : D.M.X → Y.X) where
  F : Face Y D.A
  L : Collar D.A.smooth Y F.map
  cy : CompactSpace Y.X
  eq : F.map = u ∘ D.F.map
  full : range F.map = boundary Y.smooth
  width : L.width ≤ D.L.width
  onL : ∀ p, ∃ q : Ico (0:ℝ) D.L.width, q.val = p.2.val ∧ L.j p = u (D.L.j (p.1,q))

variable {D : Input.{u} 1}

def Enlargement.input {u : D.M.X → Y.X} (E : Enlargement D Y u) : Input 1 :=
  ⟨Y,D.N,E.cy,D.cn,D.A,D.B,E.F,D.G,E.L,D.R,D.h,D.diffeo⟩

theorem enlarge (D : Input.{u} 1) (Y : Body.{u} 2) (cy : CompactSpace Y.X)
    {u : D.M.X → Y.X} (eu : IsEmbedding u)
    (mu : ∀ p, matchesAt (charts D.M.smooth) (charts Y.smooth) u p)
    (bd : range (u ∘ D.F.map) = boundary Y.smooth)
    (near : ∀ x, range u ∈ 𝓝 (u (D.F.map x))) :
    Nonempty (Enlargement D Y u) := by
  have := D.A.closed.1
  have := D.M.smooth.topologicalManifold.hausdorff
  have e := CapComparison.faceEmb D.F
  have m : ∀ p, matchesAt (charts D.A.smooth) (charts Y.smooth) (u ∘ D.F.map) p := by
    intro p d s f x _
    have E := (C3_1.faceParam D.F).embedding
    exact Iff.trans ⟨smoothPlots E.1,recoverPlot e E⟩ (mu _ d s (D.F.map ∘ f) x rfl)
  obtain ⟨F,hF,_⟩ := makeFace (A := D.A) (W := Y) (eu.comp e) m bd
  have sub : range D.F.map ⊆ u ⁻¹' interior (range u) := by
    rintro _ ⟨x,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (near x)
  obtain ⟨b,hb,h⟩ := DCollar.shorten (X := D.A.toBody) D.L
    (isOpen_interior.preimage eu.continuous) sub
  obtain ⟨K,ke,inside,agree⟩ := h (min b D.L.width) (lt_min hb D.L.pos) (min_le_left _ _)
  have op : IsOpen (range (u ∘ K.j)) := by
    rw [range_comp]
    obtain ⟨V,hv,eq⟩ := eu.isInducing.isOpen_iff.mp K.product.1.isOpen_range
    rw [← eq,image_preimage_eq_inter_range]
    have h : V ∩ range u = V ∩ interior (range u) := by
      refine le_antisymm ?_ (inter_subset_inter_right _ interior_subset)
      rintro _ ⟨hx,x,rfl⟩
      exact ⟨hx,inside (eq ▸ (show x ∈ u ⁻¹' V from hx))⟩
    rw [h]
    exact hv.inter isOpen_interior
  let L : Collar D.A.smooth Y F.map := {
    width := K.width
    pos := K.pos
    j := u ∘ K.j
    base := fun x => by rw [Function.comp_apply,K.base,hF]; rfl
    inward := fun p => (localBoundary eu mu (mem_interior_iff_mem_nhds.mp
      (inside (mem_range_self p)))).trans (K.inward p)
    product := ⟨⟨eu.comp K.product.1.isEmbedding,op⟩,
      fun p d s f x hx => (K.product.2 p d s f x hx).trans (mu _ d s (K.j ∘ f) x rfl)⟩ }
  refine ⟨F,L,cy,hF,by rw [hF]; exact bd,?_,?_⟩
  · change K.width ≤ D.L.width
    rw [ke]
    exact min_le_right _ _
  intro p
  obtain ⟨q,hq,hp⟩ := agree p
  exact ⟨q,hq,congrArg u hp⟩


theorem spaceEmbedding (Z : Space D) {X : Type u} [TopologicalSpace X] [T2Space X]
    {i : D.M.X → X} {j : D.N.X → X} (hi : IsEmbedding i) (hj : IsEmbedding j)
    (meet : ∀ x y, i x = j y ↔ ∃ a, D.F.map a = x ∧ D.G.map (D.h a) = y) :
    ∃ v : Z.Y → X, IsEmbedding v ∧ (∀ x, v (Z.i x) = i x) ∧ (∀ y, v (Z.j y) = j y) := by
  obtain ⟨v,l,r⟩ := pasteDependent Z (F := fun _ => X) i j (by
    intro x y e
    exact heq_of_eq ((meet x y).mpr ((Z.meet x y).mp e)))
  have ct : Continuous v := by
    apply Z.quotient.continuous_iff.mpr
    rw [show v ∘ Sum.elim Z.i Z.j = Sum.elim i j from
      funext fun x => by cases x with | inl a => exact l a | inr b => exact r b]
    exact continuous_sum_dom.mpr ⟨hi.continuous,hj.continuous⟩
  have := Z.compact
  refine ⟨v,(ct.isClosedEmbedding ?_).isEmbedding,l,r⟩
  intro x y h
  rcases allSides Z x with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases allSides Z y with ⟨y,rfl⟩|⟨y,rfl⟩
  · rw [l,l] at h
    exact congrArg Z.i (hi.injective h)
  · rw [l,r] at h
    exact (Z.meet _ _).mpr ((meet _ _).mp h)
  · rw [r,l] at h
    exact ((Z.meet _ _).mpr ((meet _ _).mp h.symm)).symm
  rw [r,r] at h
  exact congrArg Z.j (hj.injective h)

open private pullLocal from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap

theorem localMatches {X X' : Type u} [TopologicalSpace X] [TopologicalSpace X']
    {k k' : ModelKind} {S : Manifold 2 k X} {S' : Manifold 2 k' X'}
    {v : X → X'} (ev : IsEmbedding v)
    {P : Type u} {B : Plots P} {i : P → X} {x : X} (h : range i ∈ 𝓝 x)
    (m : ∀ p, matchesAt B (charts S) i p)
    (n : ∀ p, matchesAt B (charts S') (v ∘ i) p) :
    matchesAt (charts S) (charts S') v x := by
  rintro d s f z rfl
  by_cases c : ContinuousAt f z
  · obtain ⟨g,e⟩ := pullLocal c h
    exact (chartsCongr S e).symm.trans ((m _ d s g z rfl).symm.trans
      ((n _ d s g z rfl).trans (chartsCongr S' (e.fun_comp v))))
  exact iff_of_false (fun h => c h.1) (fun h => c (ev.isInducing.continuousAt_iff.mpr h.1))

theorem embeddingMatches {X X' : Type u} [TopologicalSpace X] [TopologicalSpace X']
    {k k' : ModelKind} {S : Manifold 2 k X} {S' : Manifold 2 k' X'}
    {v : X → X'} (ev : IsEmbedding v) (mv : IsSmoothEmbedding S S' v) :
    ∀ x, matchesAt (charts S) (charts S') v x :=
  fun _ _ _ _ _ _ => ⟨smoothPlots mv.1,recoverPlot ev mv⟩

variable {u : D.M.X → Y.X}

theorem Enlargement.embed (E : Enlargement D Y u) (Q : Joined E.input)
    (eu : IsEmbedding u) (mu : ∀ p, matchesAt (charts D.M.smooth) (charts Y.smooth) u p)
    (Z : Space D) {k : ModelKind} (S : Manifold 2 k Z.Y) (cap : PartialCap D Z S) :
    ∃ v : Z.Y → Q.space.Y, IsEmbedding v ∧ (∀ p, matchesAt (charts S) (charts Q.smooth) v p) ∧
      (∀ x, v (Z.i x) = Q.space.i (u x)) ∧ (∀ y, v (Z.j y) = Q.space.j y) := by
  have := Q.space.hausdorff
  obtain ⟨v,ev,l,r⟩ := spaceEmbedding Z (Q.space.left.comp eu) Q.space.right (by
    intro x y
    refine (Q.space.meet (u x) y).trans ?_
    change (∃ a, E.F.map a = u x ∧ D.G.map (D.h a) = y) ↔ _
    simp only [E.eq,Function.comp_apply,eu.injective.eq_iff])
  refine ⟨v,ev,?_,l,r⟩
  have le := E.width
  have sub : Ioo (-E.L.width) D.R.width ⊆ Ioo (-D.L.width) D.R.width :=
    Ioo_subset_Ioo (neg_le_neg le) le_rfl
  let g : Strip E.input → Strip D := Prod.map id (inclusion sub)
  have eg : IsOpenEmbedding g := IsOpenEmbedding.id.prodMap
    (IsOpenEmbedding.inclusion sub (isOpen_Ioo.preimage continuous_subtype_val))
  have eq : v ∘ (Z.seam ∘ g) = Q.space.seam := by
    funext p
    change v (Z.seam (g p)) = _
    rcases le_total p.2.val 0 with h|h
    · rw [Z.minus _ h,Q.space.minus _ h,l]
      obtain ⟨q,hq,he⟩ := E.onL (p.1,⟨-p.2.val,neg_nonneg.mpr h,
        neg_lt.mp p.2.property.1⟩)
      apply congrArg Q.space.i
      exact (congrArg (fun t => u (D.L.j (p.1,t))) (Subtype.ext hq.symm)).trans he.symm
    rw [Z.plus _ h,Q.space.plus _ h,r]
    rfl
  intro x
  by_cases h : x ∈ range Z.i
  · by_cases j : x ∈ range Z.j
    · obtain ⟨a,rfl⟩ := h
      obtain ⟨b,hb⟩ := j
      obtain ⟨p,rfl,_⟩ := (Z.meet a b).mp hb.symm
      let z : Strip E.input := (p,⟨0,neg_lt_zero.mpr E.L.pos,D.R.pos⟩)
      have ez : Z.seam (g z) = Z.i (D.F.map p) := by
        rw [Z.minus _ (show (g z).2.val ≤ 0 from le_rfl)]
        exact congrArg Z.i ((congrArg (fun t => D.L.j (p,t)) (Subtype.ext (neg_zero : -(0:ℝ) = 0))).trans
          (D.L.base p))
      refine localMatches ev ((Z.patch.comp eg).isOpen_range.mem_nhds ⟨z,ez⟩)
        (B := stripPlots E.input) (fun _ d s f y _ => cap.2.2.2.2.1.2 _ d s (g ∘ f) y rfl) ?_
      rw [eq]
      exact Q.seam.2
    refine localMatches ev (mem_of_superset ((openLeft Z).mem_nhds j)
      (fun y hy => (allSides Z y).resolve_right hy)) (embeddingMatches Z.left cap.2.2.1) ?_
    rw [show v ∘ Z.i = Q.space.i ∘ u from funext l]
    exact Preserves.comp (embeddingMatches Q.space.left Q.left) mu
  refine localMatches ev (mem_of_superset ((openRight Z).mem_nhds h)
    (fun y hy => (allSides Z y).resolve_left hy)) (embeddingMatches Z.right cap.2.2.2.1) ?_
  rw [show v ∘ Z.j = Q.space.j from funext r]
  exact embeddingMatches Q.space.right Q.right


/-! ### Splitting a closed gluing along a signed collar -/

abbrev Window (A : Closed.{u} 1) (b : ℝ) := A.X × Ioo (-b) b
abbrev windowPlots (A : Closed.{u} 1) (b : ℝ) : Plots (Window A b) :=
  pair (charts A.smooth) (ambient Subtype.val)

def posHalf (A : Closed.{u} 1) {b : ℝ} (hb : 0 < b) (p : A.X × Ico (0:ℝ) b) :
    Window A b := (p.1,⟨p.2.val,(neg_lt_zero.mpr hb).trans_le p.2.property.1,p.2.property.2⟩)

theorem halfCollar {A : Closed.{u} 1} {b : ℝ} (hb : 0 < b)
    {i : W.X → Y.X} (ei : IsEmbedding i)
    (mi : ∀ x, matchesAt (charts W.smooth) (charts Y.smooth) i x)
    {q : Window A b → Y.X} (mq : openProduct (windowPlots A b) (charts Y.smooth) q)
    (sg : ∀ p, q p ∈ range i ↔ 0 ≤ p.2.val)
    {f : A.X → W.X} (bd : range f = boundary W.smooth)
    (zero : ∀ x, q (x,⟨0,neg_lt_zero.mpr hb,hb⟩) = i (f x)) :
    ∃ L : Collar A.smooth W f, L.width = b ∧
      ∀ p (t : Ioo (-b) b), p.2.val = t.val → i (L.j p) = q (p.1,t) := by
  choose l hl using fun p : A.X × Ico (0:ℝ) b =>
    (sg (posHalf A hb p)).mpr p.2.property.1
  have ep : IsEmbedding (posHalf A hb) := by
    have h : Ico (0:ℝ) b ⊆ Ioo (-b) b :=
      fun t ht => ⟨(neg_lt_zero.mpr hb).trans_le ht.1,ht.2⟩
    exact IsEmbedding.id.prodMap (IsEmbedding.inclusion h)
  have eq : i ∘ l = q ∘ posHalf A hb := funext hl
  have el := ei.of_comp_iff.mp (show IsEmbedding (i ∘ l) by rw [eq]; exact mq.1.isEmbedding.comp ep)
  have op : range l = i ⁻¹' range q := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,(hl p).symm⟩
    rintro ⟨p,hp⟩
    have a := (sg p).mp ⟨x,hp.symm⟩
    exact ⟨(p.1,⟨p.2.val,a,p.2.property.2⟩),ei.injective ((hl _).trans hp)⟩
  refine ⟨{ width := b
            pos := hb
            j := l
            base := fun x => ei.injective ((hl _).trans (zero x))
            inward := ?_
            product := ⟨⟨el,by rw [op]; exact mq.1.isOpen_range.preimage ei.continuous⟩,?_⟩ },
    rfl,fun p t h => (hl p).trans (congrArg q (Prod.ext rfl (Subtype.ext h)))⟩
  · intro p
    rw [← bd]
    constructor
    · rintro ⟨x,hx⟩
      have h := mq.1.injective ((hl p).symm.trans
        ((congrArg i hx.symm).trans (zero x).symm))
      exact congrArg (fun z : Window A b => z.2.val) h
    intro h
    refine ⟨p.1,ei.injective ((zero _).symm.trans (Eq.trans ?_ (hl p).symm))⟩
    exact congrArg q (Prod.ext rfl (Subtype.ext h.symm))
  intro p d s g x hx
  have h := mi _ d s (l ∘ g) x rfl
  rw [← Function.comp_assoc,eq,Function.comp_assoc] at h
  exact (mq.2 _ d s (posHalf A hb ∘ g) x rfl).trans h.symm

open private negPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue

def flipWindow (A : Closed.{u} 1) (b : ℝ) : Window A b ≃ₜ Window A b where
  toFun p := (p.1,⟨-p.2.val,neg_lt_neg p.2.property.2,neg_lt.mp p.2.property.1⟩)
  invFun p := (p.1,⟨-p.2.val,neg_lt_neg p.2.property.2,neg_lt.mp p.2.property.1⟩)
  left_inv _ := Prod.ext rfl (Subtype.ext (neg_neg _))
  right_inv _ := Prod.ext rfl (Subtype.ext (neg_neg _))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

set_option maxHeartbeats 800000 in
theorem splitClosed {V : Body.{u} 2} {A : Closed.{u} 1} {b : ℝ} (hb : 0 < b)
    (cw : CompactSpace W.X) (cv : CompactSpace V.X) (cy : IsClosedManifold Y.smooth)
    {i : W.X → Y.X} {j : V.X → Y.X} (ei : IsEmbedding i) (ej : IsEmbedding j)
    (mi : ∀ x, matchesAt (charts W.smooth) (charts Y.smooth) i x)
    (mj : ∀ x, matchesAt (charts V.smooth) (charts Y.smooth) j x)
    (F : Face W A) (G : Face V A)
    (lf : range F.map = boundary W.smooth) (rg : range G.map = boundary V.smooth)
    (cover : ∀ y, y ∈ range i ∨ y ∈ range j)
    (meet : ∀ x y, i x = j y ↔ ∃ a, F.map a = x ∧ G.map a = y)
    {q : Window A b → Y.X} (mq : openProduct (windowPlots A b) (charts Y.smooth) q)
    (left : ∀ p, q p ∈ range i ↔ p.2.val ≤ 0)
    (right : ∀ p, q p ∈ range j ↔ 0 ≤ p.2.val)
    (zero : ∀ x, q (x,⟨0,neg_lt_zero.mpr hb,hb⟩) = i (F.map x)) :
    ∃ (J : Input.{u} 1) (M : Joined J), Full J ∧ J.M = W ∧ J.N = V ∧ resultBody M = Y := by
  have fl : openProduct (windowPlots A b) (charts Y.smooth) (q ∘ flipWindow A b) := by
    refine ⟨mq.1.comp (flipWindow A b).isOpenEmbedding,?_⟩
    intro p d s f z _
    exact (and_congr Iff.rfl (negPlot Subtype.val (Prod.snd ∘ f) z)).trans
      (mq.2 _ d s (flipWindow A b ∘ f) z rfl)
  obtain ⟨L,wl,l⟩ := halfCollar (W := W) (Y := Y) hb ei mi fl
    (fun p => (left _).trans neg_nonpos) lf (by
      intro x
      refine Eq.trans ?_ (zero x)
      exact congrArg q (Prod.ext rfl (Subtype.ext (neg_zero : -(0:ℝ) = 0))))
  obtain ⟨R,wr,r⟩ := halfCollar (W := V) (Y := Y) hb ej mj mq right rg
    (fun x => (zero x).trans ((meet _ _).mpr ⟨x,rfl,rfl⟩))
  let J : Input 1 := ⟨W,V,cw,cv,A,A,F,G,L,R,id,
    ⟨C3_1.identitySmooth _,id,C3_1.identitySmooth _,fun _ => rfl,fun _ => rfl⟩⟩
  have := Y.smooth.topologicalManifold.hausdorff
  have ct : Continuous (Sum.elim i j) := continuous_sum_dom.mpr ⟨ei.continuous,ej.continuous⟩
  have hq : IsQuotientMap (Sum.elim i j) := by
    apply ct.isClosedMap.isQuotientMap ct
    intro y
    rcases cover y with ⟨x,hx⟩|⟨x,hx⟩
    · exact ⟨.inl x,hx⟩
    exact ⟨.inr x,hx⟩
  have e : Ioo (-J.L.width) J.R.width = Ioo (-b) b := by
    change Ioo (-L.width) R.width = _
    rw [wl,wr]
  let g : Strip J ≃ₜ Window A b :=
    (Homeomorph.refl A.X).prodCongr (Homeomorph.setCongr e)
  let Z : Space J := {
    Y := Y.X
    compact := cy.1
    hausdorff := inferInstanceAs (T2Space Y.X)
    countable := Y.smooth.topologicalManifold.secondCountable
    i := i
    j := j
    left := ei
    right := ej
    meet := meet
    quotient := hq
    seam := q ∘ g
    patch := mq.1.comp g.isOpenEmbedding
    minus := by
      intro p h
      let t : Ioo (-b) b := (flipWindow A b (g p)).2
      refine Eq.trans ?_ (l (p.1,⟨-p.2.val,neg_nonneg.mpr h,neg_lt.mp p.2.property.1⟩) t rfl).symm
      exact congrArg q (Prod.ext rfl (Subtype.ext (neg_neg _).symm))
    plus := fun p h => (r (p.1,⟨p.2.val,h,p.2.property.2⟩) (g p).2 rfl).symm }
  let M : Joined J := ⟨Z,Y.kind,Y.smooth,cy,
    embeddingOfMatches ei (smoothOfMatches ei.continuous mi) mi,
    embeddingOfMatches ej (smoothOfMatches ej.continuous mj) mj,
    ⟨Z.patch,fun _ d s f x _ => mq.2 _ d s (g ∘ f) x rfl⟩⟩
  exact ⟨J,M,⟨lf,rg⟩,rfl,rfl,rfl⟩

theorem openThrough {X X' P : Type u} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace P] {i : X → X'} {q : P → X}
    (ei : IsEmbedding i) (eq : IsOpenEmbedding q)
    (nh : ∀ p, range i ∈ 𝓝 (i (q p))) : IsOpenEmbedding (i ∘ q) := by
  refine ⟨ei.comp eq.isEmbedding,isOpen_iff_mem_nhds.mpr ?_⟩
  rintro _ ⟨p,rfl⟩
  rw [Function.comp_apply,← ei.map_nhds_of_mem _ (nh p),range_comp]
  exact image_mem_map (eq.isOpen_range.mem_nhds (mem_range_self p))

def atCut (C : Input.{u} 1) {b r : ℝ} (br : b < r) (bw : r+b < C.L.width)
    (p : Window C.A b) : Ico (0:ℝ) C.L.width :=
  ⟨r-p.2.val,sub_nonneg.mpr (p.2.property.2.trans br).le,by linarith [p.2.property.1]⟩

theorem cutWindow (C : Input.{u} 1) {b r : ℝ} (br : b < r) (bw : r+b < C.L.width) :
    openProduct (windowPlots C.A b) (charts C.M.smooth)
      (fun p => C.L.j (p.1,atCut C br bw p)) := by
  let v := fun t : Ioo (-b) b => (⟨r-t.val,sub_nonneg.mpr (t.property.2.trans br).le,
    by linarith [t.property.1]⟩ : Ico (0:ℝ) C.L.width)
  have ev : IsOpenEmbedding v := by
    have e : IsEmbedding v := by
      apply IsEmbedding.of_comp (by unfold v; fun_prop) continuous_subtype_val
      exact (Homeomorph.subLeft r).isEmbedding.comp IsEmbedding.subtypeVal
    refine ⟨e,?_⟩
    have h : range v = (fun t : Ico (0:ℝ) C.L.width => r-t.val) ⁻¹' Ioo (-b) b := by
      ext t
      constructor
      · rintro ⟨w,rfl⟩
        change r-(r-w.val) ∈ Ioo (-b) b
        rw [sub_sub_cancel]
        exact w.property
      intro ht
      exact ⟨⟨_,ht⟩,Subtype.ext (sub_sub_cancel _ _)⟩
    rw [h]
    exact isOpen_Ioo.preimage (continuous_const.sub continuous_subtype_val)
  refine ⟨C.L.product.1.comp (IsOpenEmbedding.id.prodMap ev),?_⟩
  intro p d s g x _
  let G := Prod.map (id : C.A.X → C.A.X) v ∘ g
  refine Iff.trans (and_congr Iff.rfl ?_) (C.L.product.2 _ d s G x rfl)
  constructor
  · rintro ⟨U,ho,hx,F,hF,h⟩
    exact ⟨U,ho,hx,fun y => r-F y,contDiffOn_const.sub hF,h.mono fun _ hy => congrArg (r-·) hy⟩
  rintro ⟨U,ho,hx,F,hF,h⟩
  exact ⟨U,ho,hx,fun y => r-F y,contDiffOn_const.sub hF,
    h.mono fun y hy => (congrArg (r-·) hy).trans (sub_sub_cancel r (g y).2.val)⟩
set_option maxHeartbeats 1000000 in

theorem Detached.window (T : Detached C Y feet r hr hw) (R : Retained C r hr hw) :
    ∃ (b : ℝ) (_ : 0 < b) (q : Window C.A b → Y.X),
      openProduct (windowPlots C.A b) (charts Y.smooth) q ∧
      (∀ p, q p ∉ boundary Y.smooth) ∧
      (∀ p, q p ∈ range (T.P.old ∘ R.f) ↔ p.2.val ≤ 0) ∧
      (∀ p, q p ∈ range T.j ↔ 0 ≤ p.2.val) ∧
      ∀ x (t : Ioo (-b) b), t.val = 0 → q (x,t) = T.P.old (R.f (C.F.map x)) := by
  have := C.A.closed.1
  have := Y.smooth.topologicalManifold.hausdorff
  let I := Ico (0:ℝ) C.L.width
  let t : I := ⟨r,hr.le,hw⟩
  let O := (closure (T.P.old ⁻¹' T.P.rounding.zone))ᶜ ∩ (boundary C.M.smooth)ᶜ
  have ho : IsOpen O :=
    isClosed_closure.isOpen_compl.inter (isClosed_intrinsicBoundary C.M.smooth).isOpen_compl
  have sub : (univ : Set C.A.X) ×ˢ {t} ⊆ C.L.j ⁻¹' O := by
    rintro ⟨x,s⟩ ⟨_,hs⟩
    change s = t at hs
    subst s
    refine ⟨fun h => ?_,fun h => hr.ne' ((C.L.inward _).mp h)⟩
    obtain ⟨p,hp,e⟩ := T.zone h
    have eq : r*p.2.val = r := congrArg (fun p : C.A.X × I => p.2.val)
      (C.L.product.1.injective e)
    exact (mul_lt_of_lt_one_right hr hp).ne eq
  obtain ⟨U,V,_,hv,hu,ht,hs⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (ho.preimage C.L.product.1.continuous) sub
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (ht (mem_singleton t)))
  obtain ⟨b,hb,h⟩ := exists_between (lt_min hr (lt_min (sub_pos.mpr hw) hd))
  obtain ⟨br,bw,bδ⟩ := show b < r ∧ b < C.L.width-r ∧ b < δ by simpa only [lt_min_iff] using h
  have bw' : r+b < C.L.width := by linarith
  let g := fun p : Window C.A b => C.L.j (p.1,atCut C br bw' p)
  have gm := cutWindow C br bw'
  have inside (p : Window C.A b) : g p ∈ O := by
    apply hs (a := (p.1,atCut C br bw' p))
    refine ⟨hu (mem_univ _),hδ ?_⟩
    change dist (r-p.2.val) r < δ
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [p.2.property.1,p.2.property.2]
  have miss (p) : g p ∉ range feet := fun h => (inside p).2 (T.P.foot.2.1 h)
  have mp (x) (hx : x ∈ O) := T.P.original x (fun h => hx.1 (subset_closure h))
    (fun h => hx.2 (T.P.foot.2.1 h))
  have near (p) : range T.P.old ∈ 𝓝 (T.P.old (g p)) := by
    have : CompactSpace (Disk 1) := isCompact_iff_compactSpace.mp (by
      have h := isCompact_closedBall (0 : HandleData.V 1) 1
      simp only [Metric.closedBall,dist_zero_right] at h
      exact h)
    apply mem_of_superset ((isCompact_range T.P.blockEmb.continuous).isClosed.isOpen_compl.mem_nhds ?_)
    · intro y hy
      obtain ⟨w|w,rfl⟩ := T.P.quotientMap.surjective y
      · exact ⟨w,rfl⟩
      exact (hy ⟨w,rfl⟩).elim
    rintro ⟨w,e⟩
    obtain ⟨z,hz,_⟩ := (T.P.meet _ _).mp e.symm
    exact miss p ⟨z,hz⟩
  refine ⟨b,hb,T.P.old ∘ g,⟨openThrough T.P.oldEmb gm.1 near,?_⟩,
    fun p h => (inside p).2 ((localBoundaryOn (W := C.M) (Y := Y) ho T.P.oldEmb mp
      (inside p) (near p)).mp h),?_,?_,?_⟩
  · intro p d s f x hx
    exact (gm.2 p d s f x hx).trans (mp _ (inside p) d s (g ∘ f) x (congrArg g hx))
  · intro p
    rw [Function.comp_apply,range_comp,T.P.oldEmb.injective.mem_set_image,R.image]
    constructor
    · intro h
      by_contra! hp
      let v : unitInterval := ⟨(r-p.2.val)/r,div_nonneg (atCut C br bw' p).property.1 hr.le,
        (div_le_one hr).mpr (sub_le_self _ hp.le)⟩
      exact h ⟨(p.1,v),(div_lt_one hr).mpr (sub_lt_self _ hp),
        congrArg C.L.j (Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ hr.ne')))⟩
    rintro h ⟨w,hw,e⟩
    have eq : r*w.2.val = r-p.2.val := congrArg (fun p : C.A.X × I => p.2.val)
      (C.L.product.1.injective e)
    linarith [mul_lt_of_lt_one_right hr (show w.2.val < 1 from hw)]
  · intro p
    rw [T.cover]
    constructor
    · rintro (⟨w,e⟩|⟨w,e⟩)
      · have eq : r*w.2.val = r-p.2.val := congrArg (fun p : C.A.X × I => p.2.val)
          (C.L.product.1.injective (T.P.oldEmb.injective e))
        linarith [mul_le_of_le_one_right hr.le w.2.property.2]
      obtain ⟨z,hz,_⟩ := (T.P.meet _ _).mp e.symm
      exact (miss p ⟨z,hz⟩).elim
    intro hp
    let v : unitInterval := ⟨(r-p.2.val)/r,div_nonneg (atCut C br bw' p).property.1 hr.le,
      (div_le_one hr).mpr (sub_le_self _ hp)⟩
    exact .inl ⟨(p.1,v),congrArg T.P.old (congrArg C.L.j
      (Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ hr.ne'))))⟩
  intro x t ht
  rw [R.base]
  exact congrArg T.P.old (congrArg C.L.j (Prod.ext rfl
    (Subtype.ext (show r-t.val = r*1 by rw [ht,sub_zero,mul_one]))))

set_option maxHeartbeats 1000000 in
theorem Enlargement.regroup (E : Enlargement D Y u) (Q : Joined E.input)
    (eu : IsEmbedding u) (mu : ∀ p, matchesAt (charts D.M.smooth) (charts Y.smooth) u p)
    (Z : Space D) {k : ModelKind} (S : Manifold 2 k Z.Y) (cap : PartialCap D Z S)
    {a : C.M.X → Y.X} (ea : IsEmbedding a)
    (ma : ∀ p, matchesAt (charts C.M.smooth) (charts Y.smooth) a p)
    (cf : Full C) {f : C.A.X → D.M.X}
    (ef : IsEmbedding (Z.i ∘ f))
    (mf : ∀ p, matchesAt (charts C.A.smooth) (charts S) (Z.i ∘ f) p)
    (bf : range (Z.i ∘ f) = boundary S)
    (cov : range a ∪ range u = univ)
    (meet : ∀ x y, a x = u y ↔ ∃ p, C.F.map p = x ∧ f p = y)
    {b : ℝ} (hb : 0 < b) {q : Window C.A b → Y.X}
    (mq : openProduct (windowPlots C.A b) (charts Y.smooth) q)
    (away : ∀ p, q p ∉ boundary Y.smooth)
    (left : ∀ p, q p ∈ range a ↔ p.2.val ≤ 0)
    (right : ∀ p, q p ∈ range u ↔ 0 ≤ p.2.val)
    (zero : ∀ x (t : Ioo (-b) b), t.val = 0 → q (x,t) = a (C.F.map x)) :
    ∃ (J : Input.{u} 1) (M : Joined J), Full J ∧ J.M = C.M ∧ J.N = ⟨Z.Y,k,S⟩ ∧
      resultBody M = resultBody Q := by
  obtain ⟨v,ev,mv,l,r⟩ := E.embed Q eu mu Z S cap
  obtain ⟨G,hg,_⟩ := makeFace (A := C.A) (W := ⟨Z.Y,k,S⟩) ef mf bf
  let i : Y.X → Q.space.Y := Q.space.i
  have ei : IsEmbedding i := Q.space.left
  have mi : ∀ p, matchesAt (charts Y.smooth) (charts Q.smooth) i p :=
    embeddingMatches Q.space.left Q.left
  have meetDisk (x : Y.X) y : i x = Q.space.j y ↔
      ∃ p, u (D.F.map p) = x ∧ D.G.map (D.h p) = y := by
    refine (Q.space.meet x y).trans ?_
    change (∃ p, E.F.map p = x ∧ D.G.map (D.h p) = y) ↔ _
    rw [E.eq]
    rfl
  have n (p) : range i ∈ 𝓝 (i (q p)) := by
    apply mem_of_superset ((openLeft Q.space).mem_nhds ?_)
    · exact fun y hy => (allSides Q.space y).resolve_right hy
    rintro ⟨w,h⟩
    obtain ⟨t,ht,_⟩ := (meetDisk _ w).mp h.symm
    exact away p (E.full.subset ⟨t,(congrFun E.eq t).trans ht⟩)
  refine splitClosed (Y := resultBody Q) (W := C.M) (V := ⟨Z.Y,k,S⟩)
    hb C.cm Z.compact Q.closed (ei.comp ea) ev (Preserves.comp mi ma) mv C.F G cf.1
    (hg.symm ▸ bf) ?_ ?_ (q := i ∘ q)
    ⟨openThrough ei mq.1 n,Preserves.comp mi mq.2⟩ ?_ ?_
    (fun x => congrArg i (zero x _ rfl))
  · intro y
    rcases allSides Q.space y with ⟨x,rfl⟩|⟨w,rfl⟩
    · rcases cov.symm.subset (mem_univ (show Y.X from x)) with ⟨z,hz⟩|⟨z,hz⟩
      · exact .inl ⟨z,congrArg i hz⟩
      exact .inr ⟨Z.i z,(l z).trans (congrArg i hz)⟩
    exact .inr ⟨Z.j w,r w⟩
  · intro x y
    rw [hg]
    constructor
    · intro h
      rcases allSides Z y with ⟨z,rfl⟩|⟨w,rfl⟩
      · obtain ⟨p,hp,hz⟩ := (meet x z).mp (ei.injective (h.trans (l z)))
        exact ⟨p,hp,congrArg Z.i hz⟩
      obtain ⟨p,hp,hw⟩ := (meetDisk (a x) w).mp (h.trans (r w))
      obtain ⟨t,ht,he⟩ := (meet x _).mp hp.symm
      exact ⟨t,ht,(Z.meet _ _).mpr ⟨p,he.symm,hw⟩⟩
    rintro ⟨p,rfl,rfl⟩
    exact (congrArg i ((meet _ _).mpr ⟨p,rfl,rfl⟩)).trans (l _).symm
  · intro p
    change i (q p) ∈ range (i ∘ a) ↔ _
    rw [range_comp,ei.injective.mem_set_image,left]
  intro p
  refine Iff.trans ?_ (right p)
  constructor
  · rintro ⟨y,hy⟩
    rcases allSides Z y with ⟨x,rfl⟩|⟨w,rfl⟩
    · exact ⟨x,ei.injective ((l x).symm.trans hy)⟩
    obtain ⟨t,ht,_⟩ := (meetDisk (q p) w).mp (hy.symm.trans (r w))
    exact ⟨_,ht⟩
  rintro ⟨x,hx⟩
  exact ⟨Z.i x,(l x).trans (congrArg i hx)⟩

set_option maxHeartbeats 1200000 in
theorem Detached.compare (T : Detached C Y feet r hr hw) (R : Retained C r hr hw)
    (cf : Full C) (E : Input.{u} 1) (Q : Joined E) (ey : E.M = Y) (caps : Caps E)
    (D : Input.{u} 1) (e : T.Z.X ≃ₜ D.M.X)
    (de : IsDiffeomorphism T.Z.smooth D.M.smooth e)
    (face : range D.F.map = boundary D.M.smooth \ e '' (T.B.old '' {x | x ∈ boundary T.H.S ∧
      ¬ ∃ s, IsPreconnected s ∧ s ⊆ boundary T.H.S ∧ x ∈ s ∧ (s ∩ range T.b).Nonempty}))
    (Z : Space D) (k : ModelKind) (S : Manifold 2 k Z.Y) (cap : PartialCap D Z S) :
    ∃ (J : Input.{u} 1) (M : Joined J), Full J ∧ J.M = C.M ∧ J.N = ⟨Z.Y,k,S⟩ ∧
      Unchanged (resultBody Q) (resultBody M) := by
  let t := fun x : C.A.X => (x,(1:unitInterval))
  let f := e ∘ T.B.old ∘ t
  let u := T.j ∘ e.symm
  let a := T.P.old ∘ R.f
  have ea : IsEmbedding a := T.P.oldEmb.comp R.emb
  have eu : IsEmbedding u := T.emb.comp e.symm.isEmbedding
  have mu : ∀ p, matchesAt (charts D.M.smooth) (charts Y.smooth) u p :=
    Preserves.comp T.plots (Preserves.inv (e := e) (fun _ _ _ g x _ => diffeoPlots de g x))
  have meet (x y) : a x = u y ↔ ∃ p, C.F.map p = x ∧ f p = y := by
    refine (T.meetKept R cf x (e.symm y)).trans ?_
    exact exists_congr fun p => and_congr Iff.rfl e.eq_symm_apply
  have ru : range u = range T.j := by
    rw [show u = T.j ∘ e.symm from rfl,range_comp,e.symm.surjective.range_eq,image_univ]
  have cov : range a ∪ range u = univ := by rw [ru]; exact T.coverKept R
  have ht : IsEmbedding t :=
    IsEmbedding.of_comp (continuous_id.prodMk continuous_const) continuous_fst IsEmbedding.id
  have fin : range f = e '' (T.B.old '' {x : C.A.X × unitInterval | x.2.val = 1}) := by
    have et : range t = {x : C.A.X × unitInterval | x.2.val = 1} := by
      ext x
      constructor
      · rintro ⟨p,rfl⟩; rfl
      exact fun h => ⟨x.1,Prod.ext rfl (Subtype.ext (Eq.symm h))⟩
    exact (range_comp e (T.B.old ∘ t)).trans (congrArg (e '' ·)
      ((range_comp T.B.old t).trans (congrArg (T.B.old '' ·) et)))
  have bf : range (Z.i ∘ f) = boundary S := by
    refine (range_comp _ _).trans ?_
    rw [fin]
    exact (show _ = (Z.i ∘ e ∘ T.B.old) '' {x : C.A.X × unitInterval | x.2.val = 1} by
      rw [image_comp,image_comp]).trans (fillingBoundary T.B T.untouched T.edge e de face cap).symm
  have mf : ∀ p, matchesAt (charts C.A.smooth) (charts S) (Z.i ∘ f) p := by
    intro p d s g x hx
    exact (T.endPlots p d s g x hx).trans ((diffeoPlots de (T.B.old ∘ t ∘ g) x).trans
      ⟨smoothPlots cap.2.2.1.1,recoverPlot Z.left cap.2.2.1⟩)
  have face' : range D.F.map = boundary D.M.smooth \ range f := by
    rw [fin]
    exact face.trans (congrArg (fun L : Set T.H.body.X =>
      boundary D.M.smooth \ e '' (T.B.old '' L)) T.untouched)
  have bd : range (u ∘ D.F.map) = boundary Y.smooth := by
    rw [range_comp,face',T.outerBoundary R cf]
    ext y
    constructor
    · rintro ⟨x,⟨hx,hn⟩,rfl⟩
      refine ⟨e.symm x,⟨(CapComparison.bd de _).mp (by rw [e.apply_symm_apply]; exact hx),?_⟩,rfl⟩
      rintro ⟨p,hp⟩
      exact hn ⟨p,e.eq_symm_apply.mp hp⟩
    rintro ⟨x,⟨hx,hn⟩,rfl⟩
    refine ⟨e x,⟨(CapComparison.bd de _).mpr hx,?_⟩,congrArg T.j (e.symm_apply_apply _)⟩
    rintro ⟨p,hp⟩
    exact hn ⟨p,e.injective hp⟩
  have near (x) : range u ∈ 𝓝 (u (D.F.map x)) := by
    have := C.cm
    have := Y.smooth.topologicalManifold.hausdorff
    apply mem_of_superset ((isCompact_range ea.continuous).isClosed.isOpen_compl.mem_nhds ?_)
    · exact fun y h => (show y ∈ range a ∨ y ∈ range u from cov.symm.subset (mem_univ y)).resolve_left h
    rintro ⟨y,hy⟩
    obtain ⟨p,_,hp⟩ := (meet _ _).mp hy
    exact (face'.subset (mem_range_self x)).2 ⟨p,hp⟩
  have cy : CompactSpace Y.X := by rw [← ey]; exact E.cm
  obtain ⟨H⟩ := enlarge D Y cy eu mu bd near
  have hc : Caps H.input := ⟨⟨H.full,cap.2.1⟩,cap.1⟩
  obtain ⟨N⟩ := Cap.join H.input hc.1
  obtain ⟨b,hb,q,mq,away,left,right,zero⟩ := T.window R
  obtain ⟨J,M,fj,hj,gj,eq⟩ := H.regroup N eu mu Z S cap ea (T.kept R cf) cf
    (f := f) (Z.left.comp (e.isEmbedding.comp (T.B.oldEmb.comp ht))) mf bf cov meet
    hb mq away left (fun p => by rw [ru]; exact right p) zero
  refine ⟨J,M,fj,hj,gj,?_⟩
  rw [eq]
  apply compareFullCaps E H.input Q N caps hc
  change Unchanged E.M Y
  rw [ey]
  exact ⟨id,C3_1.identitySmooth _,id,C3_1.identitySmooth _,fun _ => rfl,fun _ => rfl⟩

end JointTopology.Bands.CollarLocal

namespace JointTopology.Bands
universe u
open CollarLocal

theorem localizeBand : localizeBandType.{u} := by
  intro W Y a A hit C _ eq cf disks E Q ey caps
  subst W
  obtain ⟨r,hr,hw⟩ := exists_between C.L.pos
  obtain ⟨T⟩ := detachStrip C hr hw A cf hit
  obtain ⟨R⟩ := retained C hr hw
  exact ⟨T.H.body,T.Z,T.b,T.B,annuli C cf disks T.H,T.same,T.twist,T.separate,
    T.compare R cf E Q ey caps⟩

end JointTopology.Bands
