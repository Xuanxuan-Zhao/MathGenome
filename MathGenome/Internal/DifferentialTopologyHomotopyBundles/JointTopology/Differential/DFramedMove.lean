import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DFramedMove
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DProductChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DStraighten
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace JointTopology.FramedMove
open SmoothManifolds ModelData PairData DiskCollar DiskFill FrameBoundary Set Filter Topology RegularLevelData ProductChart
open DWhitneyChart.Model (ProductSpace NormalBlock times region HasMarkedSheets NoOtherBranches IsProfile)
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {d : ℕ} {M : Type} [TopologicalSpace M]

theorem reparam {I : Set ℝ} (hI : I ∈ 𝓝ˢ (Icc (0:ℝ) 1)) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ StrictMono τ ∧ (∀ x, 0 < deriv τ x) ∧
      τ (-1/2) = 0 ∧ τ (1/2) = 1 ∧ MapsTo τ times I ∧
      IsProfile (height ∘ τ) (-1/2) (1/2) := by
  obtain ⟨a,ha,ma⟩ := Metric.mem_nhds_iff.mp
    (mem_nhdsSet_iff_forall.mp hI 0 (by simp))
  obtain ⟨b,hb,mb⟩ := Metric.mem_nhds_iff.mp
    (mem_nhdsSet_iff_forall.mp hI 1 (by simp))
  let ε := min a (min b 1) / 4
  have ep : 0 < ε := by unfold ε; positivity
  have ea : 4*ε ≤ a := by unfold ε; linarith [min_le_left a (min b 1)]
  have eb : 4*ε ≤ b := by unfold ε; linarith [(min_le_right a (min b 1)).trans (min_le_left b 1)]
  have ec : 4*ε ≤ 1 := by unfold ε; linarith [(min_le_right a (min b 1)).trans (min_le_right b 1)]
  let τ := fun x : ℝ => ε * (x+1/2) + (1-ε) * Real.smoothTransition (x+1/2)
  have st : ContDiff ℝ ∞ τ := by
    unfold τ
    have s : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    fun_prop
  have dt (x : ℝ) : 0 < deriv τ x := by
    have s : Differentiable ℝ Real.smoothTransition :=
      (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
    have l := (hasDerivAt_id' x).add_const (1/2 : ℝ)
    rw [show deriv τ x = _ from ((l.const_mul ε).add
      (((s _).hasDerivAt.comp x l).const_mul (1-ε))).deriv]
    have m : 0 ≤ deriv Real.smoothTransition (x+1/2) := Real.smoothTransition.monotone.deriv_nonneg
    simp only [mul_one]
    exact add_pos_of_pos_of_nonneg ep (mul_nonneg (by linarith) m)
  have mt := strictMono_of_deriv_pos dt
  have e0 : τ (-1/2) = 0 := by norm_num [τ]
  have e1 : τ (1/2) = 1 := by norm_num [τ]
  refine ⟨τ,st,mt,dt,e0,e1,?_,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    change -2 < x ∧ x < 2 at hx
    have l := mul_lt_mul_of_pos_left hx.1 ep
    have u := mul_lt_mul_of_pos_left hx.2 ep
    have p := mul_nonneg (show 0 ≤ 1-ε by linarith) (Real.smoothTransition.nonneg (x+1/2))
    have q := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (x+1/2))
      (show 0 ≤ 1-ε by linarith)
    by_cases h : τ x < 0
    · apply ma
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      unfold τ at *
      constructor <;> linarith
    by_cases k : 1 < τ x
    · apply mb
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      unfold τ at *
      constructor <;> linarith
    exact subset_of_mem_nhdsSet hI ⟨le_of_not_gt h,le_of_not_gt k⟩
  · exact (show ContDiff ℝ ∞ (height ∘ τ) by unfold height; fun_prop).contDiffOn
  · simp [height,e0]
  · rw [Function.comp_apply,e1]; simp [height]
  · have l := ((st.differentiable (by simp)) (-1/2)).hasDerivAt
    change deriv (τ * fun x => τ x - 1) _ ≠ 0
    rw [(l.mul (l.sub_const 1)).deriv,e0]
    simpa using (dt (-1/2)).ne'
  · have l := ((st.differentiable (by simp)) (1/2)).hasDerivAt
    change deriv (τ * fun x => τ x - 1) _ ≠ 0
    rw [(l.mul (l.sub_const 1)).deriv,e1]
    simpa using (dt (1/2)).ne'
  · intro x hx
    exact mul_neg_of_pos_of_neg (e0 ▸ mt hx.1) (sub_neg.mpr (e1 ▸ mt hx.2))
  · rintro x _ (h|h)
    · have l := (mt h).trans_eq e0
      exact mul_pos_of_neg_of_neg l (by linarith)
    · have l := e1.symm.trans_lt (mt h)
      exact mul_pos (by linarith) (sub_pos.mpr l)


def baseProj (d : ℕ) : Box d →L[ℝ] Box d :=
  (ContinuousLinearMap.fst ℝ Plane (N d × N d)).prod 0

variable {R : Set (Row d)} {P G : Row d → Box d} {π : Box d → Row d}

def Matches (P G : Row d → Box d) (R : Set (Row d)) : Prop :=
  ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), (t,0) ∈ R ∧ G (t,0) = P (t,0) ∧
    fderiv ℝ G (t,0) = fderiv ℝ P (t,0)

theorem correct (hp : ContDiff ℝ ∞ P) (hπ : ContDiff ℝ ∞ π)
    (hid : Function.LeftInverse π P) (hp0 : ∀ t, (P (t,0)).2 = 0)
    (hπ0 : ∀ x, π (x,0) = (x.1,0))
    (hr : IsOpen R) (sg : ContDiffOn ℝ ∞ G R) (hm : Matches P G R)
    (he : ∀ r : ℝ, r = 0 ∨ r = 1 → G =ᶠ[𝓝 (r,0)] P)
    {H : Set (Box d)} (ho : IsOpen H)
    (mh : ∀ t ∈ Icc (0:ℝ) 1, t ≠ 0 → t ≠ 1 → P (t,0) ∈ H) :
    ∃ D : Box d ≃ₜ Box d, ContDiff ℝ ∞ D ∧ ContDiff ℝ ∞ D.symm ∧
      (∀ x : Plane, D (x,0) = (x,0)) ∧ (∀ x ∉ H, D =ᶠ[𝓝 x] id) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ z in 𝓝 (t,0), D (P z) = G z := by
  let I := interior {t : ℝ | (t,0) ∈ R ∧ G (t,0) = P (t,0) ∧
    fderiv ℝ G (t,0) = fderiv ℝ P (t,0)}
  have mi : Icc (0:ℝ) 1 ⊆ I := subset_interior_iff_mem_nhdsSet.mpr hm
  let K := (fun t : ℝ => P (t,0)) '' Icc 0 1 \ (π ⁻¹' interior {z | G z = P z})
  let W := H ∩ π ⁻¹' R ∩ (fun x => (π x).1) ⁻¹' I
  have ck : IsCompact K := (isCompact_Icc.image
    (hp.continuous.comp (continuous_id.prodMk continuous_const))).diff
      (isOpen_interior.preimage hπ.continuous)
  have ow : IsOpen W := (ho.inter (hr.preimage hπ.continuous)).inter
    (isOpen_interior.preimage hπ.continuous.fst)
  have kw : K ⊆ W := by
    rintro _ ⟨⟨t,ht,rfl⟩,hn⟩
    rw [mem_preimage,hid _] at hn
    have ne (h : t = 0 ∨ t = 1) := hn (mem_interior_iff_mem_nhds.mpr (he t h))
    exact ⟨⟨mh t ht (fun e => ne (.inl e)) (fun e => ne (.inr e)),
      by rw [mem_preimage,hid _]; exact (subset_of_mem_nhdsSet hm ht).1⟩,
      by simp only [mem_preimage,hid _]; exact mi ht⟩
  have fixed : ∀ x ∈ K, baseProj d x = x := by
    rintro _ ⟨⟨t,_,rfl⟩,_⟩
    exact Prod.ext rfl (hp0 t).symm
  let F := fun x => G (π x) - P (π x)
  have sf : ContDiffOn ℝ ∞ F W := (sg.comp hπ.contDiffOn
    (fun _ h => h.1.2)).sub (hp.comp hπ).contDiffOn
  have zero (x : Box d) (hx : x ∈ W) (ex : baseProj d x = x) :
      F x = 0 ∧ ∀ v, baseProj d v = 0 → fderiv ℝ F x v = 0 := by
    have ez : π x = ((π x).1,0) := by
      rw [← ex]; change π (x.1,0) = ((π (x.1,0)).1,0); rw [hπ0]
    have m := interior_subset (s := {t : ℝ | (t,0) ∈ R ∧ G (t,0) = P (t,0) ∧
      fderiv ℝ G (t,0) = fderiv ℝ P (t,0)}) (show (π x).1 ∈ I from hx.2)
    have eg : G (π x) = P (π x) := by rw [ez]; exact m.2.1
    have ed : fderiv ℝ G (π x) = fderiv ℝ P (π x) := by rw [ez]; exact m.2.2
    have dg := (sg.contDiffAt (hr.mem_nhds (show π x ∈ R from hx.1.2))).differentiableAt (by simp)
    have dp := hp.differentiable (by simp) (π x)
    have dq := hπ.differentiable (by simp) x
    refine ⟨sub_eq_zero.mpr eg,fun v _ => ?_⟩
    change fderiv ℝ ((G ∘ π) - (P ∘ π)) x v = 0
    rw [fderiv_sub (dg.comp x dq) (dp.comp x dq),fderiv_comp x dg dq,
      fderiv_comp x dp dq,ed,sub_self]; rfl
  obtain ⟨V,_,δ,ov,kv,_,_,hd,_,u⟩ := Straightening.straighten (baseProj d)
    (fun _ => rfl) K W ck ow kw fixed F sf zero 1
  obtain ⟨b,D,_,_,_,bs,bv,eD,sD,si,_⟩ := u (δ/2) (by positivity) (by linarith)
  have out (x : Box d) (hx : x ∉ tsupport b) : D =ᶠ[𝓝 x] id := by
    filter_upwards [isClosed_tsupport b |>.isOpen_compl.eventually_mem hx] with y hy
    simp [eD,image_eq_zero_of_notMem_tsupport hy]
  refine ⟨D,sD,si,fun x => ?_,fun x hx => out x (fun m => hx (bs m).1.1.1),fun t ht => ?_⟩
  · by_cases h : (x,0) ∈ tsupport b
    · rw [eD,(zero _ (bs h).1 rfl).1]; simp
    exact (out _ h).self_of_nhds
  · have eq (z) : D (P z) = P z + b (P z) • (G z - P z) := by
      simp only [eD,F,hid _,one_smul]
    by_cases h : (t,0) ∈ interior {z | G z = P z}
    · filter_upwards [mem_interior_iff_mem_nhds.mp h] with z hz
      simp [eq,show G z = P z from hz]
    have k : P (t,0) ∈ K := ⟨⟨t,ht,rfl⟩,by rwa [mem_preimage,hid _]⟩
    have c : Continuous (fun z => ‖P z - baseProj d (P z)‖) :=
      (hp.continuous.sub ((baseProj d).continuous.comp hp.continuous)).norm
    have l : ‖P (t,0) - baseProj d (P (t,0))‖ < δ/2 := by
      rw [fixed _ k,sub_self,norm_zero]; positivity
    filter_upwards [hp.continuous.continuousAt.eventually (ov.eventually_mem (kv k)),
      c.continuousAt.eventually (gt_mem_nhds l)] with z mz hz
    rw [eq,bv _ mz (le_of_lt hz),one_smul,add_sub_cancel]


def Strips (d : ℕ) (s : ℝ) : Set (Box d) :=
  {x | 0 < s * (x.1.2 - height x.1.1 / 2)}

theorem openStrips (s : ℝ) : IsOpen (Strips d s) :=
  isOpen_lt continuous_const (by unfold height; fun_prop)

theorem both {A B : Row d → Box d} {R S : Set (Row d)}
    (hr : IsOpen R) (sa : ContDiffOn ℝ ∞ A R) (ma : Matches first A R)
    (ea : ∀ r : ℝ, r = 0 ∨ r = 1 → A =ᶠ[𝓝 (r,0)] first)
    (hs : IsOpen S) (sb : ContDiffOn ℝ ∞ B S) (mb : Matches second B S)
    (eb : ∀ r : ℝ, r = 0 ∨ r = 1 → B =ᶠ[𝓝 (r,0)] second) :
    ∃ D : Box d ≃ₜ Box d, ContDiff ℝ ∞ D ∧ ContDiff ℝ ∞ D.symm ∧
      (∀ x : Plane, D (x,0) = (x,0)) ∧
      (∀ r : ℝ, r = 0 ∨ r = 1 → D =ᶠ[𝓝 (alpha r,0)] id) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ z in 𝓝 (t,0), D (first z) = A z ∧ D (second z) = B z := by
  have neg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (l : t ≠ 0) (u : t ≠ 1) :
      height t < 0 := mul_neg_of_pos_of_neg (lt_of_le_of_ne ht.1 l.symm)
        (sub_neg.mpr (lt_of_le_of_ne ht.2 u))
  have nonpos (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      height t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr ht.2)
  obtain ⟨F,sf,if',zf,of',ef⟩ := correct (by unfold first alpha; fun_prop)
    (π := left) (by unfold left; fun_prop) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hr sa ma ea (openStrips 1) (by
      intro t ht l u
      change 0 < 1 * (0 - height t / 2)
      linarith [neg t ht l u])
  obtain ⟨G,sg,ig,zg,og,eg⟩ := correct (by unfold second beta height; fun_prop)
    (π := right) (by unfold right; fun_prop) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hs sb mb eb (openStrips (-1)) (by
      intro t ht l u
      change 0 < -1 * (height t - height t / 2)
      linarith [neg t ht l u])
  refine ⟨F.trans G,sg.comp sf,if'.comp ig,fun x => (congrArg G (zf x)).trans (zg x),?_,?_⟩
  · intro r h
    have e : height r = 0 := by rcases h with rfl|rfl <;> norm_num [height]
    filter_upwards [of' (alpha r,0) (by simp [Strips,alpha,e]),
      og (alpha r,0) (by simp [Strips,alpha,e])] with z a b
    exact (congrArg G a).trans b
  · intro t ht
    have cf : Continuous (@first d) := by unfold first alpha; fun_prop
    have cg : Continuous (@second d) := by unfold second beta height; fun_prop
    have b : Tendsto (F ∘ first (d := d)) (𝓝 (t,0)) (𝓝 (alpha t,0)) := by
      simpa only [Function.comp_apply,first,show ((0 : N d), (0 : N d)) = 0 from rfl,zf]
        using (F.continuous.comp cf).tendsto (t,0)
    filter_upwards [ef t ht,eg t ht,b.eventually (og (alpha t,0) (by
      change ¬ 0 < -1 * (0 - height t / 2); linarith [nonpos t ht])),
      (cg.tendsto (t,0)).eventually (of' (second (t,0)) (by
        change ¬ 0 < 1 * (height t - height t / 2); linarith [nonpos t ht]))] with z u v p q
    exact ⟨p.trans u,(congrArg G q).trans v⟩


variable {f : M → W d} {Φ : Box d → W d} {J : W d → Box d} {V : Set (Box d)}
  {b : ℝ → M} {O : Set M}

def axis (d : ℕ) := (fun t : ℝ => ((t,0) : Row d)) '' Icc 0 1

/-- A compact restriction inside the injective sheet domain gives an embedding.
At crossings the exact corner parametrizations select the correct lift. -/
theorem narrow [CompactSpace M] [T2Space M] (cf : Continuous f) (cb : Continuous b)
    {Z : Set M} (oo : IsOpen Z) (mo : MapsTo b (Icc 0 1) Z)
    (hr : IsOpen R) (sg : ContDiffOn ℝ ∞ G R) (mg : MapsTo G R V)
    (eq : Φ '' (G '' R) = f '' O) (hm : Matches P G R)
    (vo : IsOpen V) (sf : ContDiffOn ℝ ∞ Φ V)
    (ef : ∀ t ∈ Icc (0:ℝ) 1, Φ (P (t,0)) = f (b t))
    (uf : ∀ t ∈ Icc (0:ℝ) 1, t ≠ 0 → t ≠ 1 → ∀ x, f (b t) = f x → x = b t)
    (ends : ∀ t : ℝ, t = 0 ∨ t = 1 → ∀ A ∈ 𝓝 (b t), ∀ᶠ z in 𝓝 (t,0), Φ (G z) ∈ f '' A) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ Z ∧ MapsTo b (Icc 0 1) (interior K) ∧
      ∀ᶠ z in 𝓝ˢ (axis d), Φ (G z) ∈ f '' K := by
  obtain ⟨K,⟨hk,ck⟩,ko⟩ := (isCompact_Icc.image cb).nhdsSet_basis_isCompact.mem_iff.mp
    (oo.mem_nhdsSet.mpr (show b '' Icc 0 1 ⊆ Z from image_subset_iff.mpr mo))
  have mk : MapsTo b (Icc 0 1) (interior K) :=
    fun t ht => subset_interior_iff_mem_nhdsSet.mpr hk ⟨t,ht,rfl⟩
  refine ⟨K,ck,ko,mk,mem_nhdsSet_iff_forall.mpr ?_⟩
  rintro _ ⟨t,ht,rfl⟩
  by_cases h : t = 0 ∨ t = 1
  · exact ends t h K (mem_interior_iff_mem_nhds.mp (mk ht))
  obtain ⟨m,e,_⟩ := subset_of_mem_nhdsSet hm ht
  have c := (sf.contDiffAt (vo.mem_nhds (mg m))).continuousAt.comp
    (sg.contDiffAt (hr.mem_nhds m)).continuousAt
  have cl := (isOpen_interior.isClosed_compl.isCompact.image cf :
    IsCompact (f '' (interior K)ᶜ)).isClosed
  have ex : (Φ ∘ G) (t,0) ∉ f '' (interior K)ᶜ := by
    rw [Function.comp_apply,e,ef t ht]
    rintro ⟨x,hx,hf⟩
    exact hx (uf t ht (fun a => h (.inl a)) (fun a => h (.inr a)) x hf.symm ▸ mk ht)
  filter_upwards [c.eventually (cl.isOpen_compl.eventually_mem ex),hr.eventually_mem m] with z hz mz
  obtain ⟨x,_,hx⟩ := (show Φ (G z) ∈ f '' O by rw [← eq]; exact ⟨_,⟨_,mz,rfl⟩,rfl⟩)
  exact ⟨x,interior_subset (by by_contra hn; exact hz ⟨x,hn,hx⟩),hx⟩

/-- Restrict one branch to the exact marked parameter set B. -/
theorem mark [T2Space M] (cf : Continuous f) (io : InjOn f O)
    (mg : MapsTo G R V) (eq : Φ '' (G '' R) = f '' O)
    (li : LeftInvOn J Φ V) (im : IsOpen (Φ '' V)) (sj : ContDiffOn ℝ ∞ J (Φ '' V))
    (cp : Continuous π) (lp : LeftInvOn π G R)
    {K : Set M} (ck : IsCompact K) (ko : K ⊆ O)
    (mk : MapsTo b (Icc 0 1) (interior K))
    (B : Set (Row d)) (mb : axis d ⊆ interior B) (br : B ⊆ R)
    (bk : ∀ z ∈ B, Φ (G z) ∈ f '' K)
    {I : Set ℝ} (mi : ∀ t ∈ I, (t,0) ∈ B ∧ b t ∈ K ∧ Φ (G (t,0)) = f (b t))
    (ic : Icc 0 1 ⊆ I) :
    ∃ L ⊆ K, IsEmbedding (L.domRestrict f) ∧ f '' L = Φ '' (G '' B) ∧
      MapsTo b I L ∧ MapsTo b (Icc 0 1) (interior L) := by
  let q := π ∘ J ∘ f
  let L := K ∩ q ⁻¹' B
  have lk : L ⊆ K := inter_subset_left
  have e (z) (hz : z ∈ B) : π (J (Φ (G z))) = z := by rw [li (mg (br hz)),lp (br hz)]
  have a : MapsTo b I L := by
    intro t ht
    obtain ⟨m,k,h⟩ := mi t ht
    exact ⟨k,show π (J (f (b t))) ∈ B by rw [← h,e _ m]; exact m⟩
  let := isCompact_iff_compactSpace.mp ck
  have he := (continuousOn_iff_continuous_domRestrict.mp (cf.continuousOn (s := K))).isClosedEmbedding
    (injOn_iff_injective.mp (io.mono ko))
  refine ⟨L,lk,he.isEmbedding.comp (IsEmbedding.inclusion lk),?_,a,?_⟩
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨_,⟨z,hz,rfl⟩,ez⟩ := (show f x ∈ Φ '' (G '' R) by rw [eq]; exact ⟨x,ko hx.1,rfl⟩)
      have u : q x = z := by unfold q; simp only [Function.comp_apply,← ez,li (mg hz),lp hz]
      exact ⟨_,⟨_,u ▸ (show q x ∈ B from hx.2),rfl⟩,ez⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      obtain ⟨x,hx,ex⟩ := bk z hz
      exact ⟨x,⟨hx,show π (J (f x)) ∈ B by rw [ex,e z hz]; exact hz⟩,ex⟩
  · intro t ht
    obtain ⟨m,_,h⟩ := mi t (ic ht)
    have c : ContinuousAt q (b t) := cp.continuousAt.comp
      ((sj.contDiffAt (im.mem_nhds ⟨_,mg (br m),h⟩)).continuousAt.comp cf.continuousAt)
    have v : q (b t) ∈ interior B := by
      change π (J (f (b t))) ∈ _
      rw [← h,e _ m]
      exact mb ⟨_,ht,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (inter_mem (mem_interior_iff_mem_nhds.mp (mk ht))
      (c.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp v)))


theorem smoothChart {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Manifold n .euclidean (ModelData.Euclidean n)} (ht : HasStandardEuclideanChart T)
    (e : OpenPartialHomeomorph E (ModelData.Euclidean n))
    (s : ContDiffOn ℝ ∞ e e.source) (i : ContDiffOn ℝ ∞ e.symm e.target) :
    DWhitneyChart.Model.IsSmoothChart T e := by
  obtain ⟨u,hu,hU,eu⟩ := ht
  have m (y) : y ∈ u.source := hU.symm ▸ mem_univ y
  intro c hc x hx hy
  have h := T.smoothStructure.property.1.2 u hu c hc
  constructor
  · obtain ⟨D,od,md,F,sf,ef⟩ := h.1 (u (e x))
      ⟨u.map_source (m _),by change u.symm (u (e x)) ∈ c.source; rwa [u.left_inv (m _)]⟩
    rw [eu] at md
    have se := s.contDiffAt (e.open_source.mem_nhds hx)
    apply ((sf.contDiffAt (od.mem_nhds md)).comp x se).congr_of_eventuallyEq
    filter_upwards [se.continuousAt.eventually (od.eventually_mem md),
      se.continuousAt.eventually (c.open_source.eventually_mem hy)] with y dy cy
    have eq := ef (u (e y)) ⟨u.map_source (m _),by
      change u.symm (u (e y)) ∈ c.source; rwa [u.left_inv (m _)]⟩ (by rwa [eu])
    change F (u (e y)).val = (c (u.symm (u (e y)))).val at eq
    rw [eu,u.left_inv (m _)] at eq
    exact eq.symm
  · obtain ⟨D,od,md,F,sf,ef⟩ := h.2 (c (e x)) ⟨c.map_source hy,m _⟩
    let A := (u.symm.trans c).target
    have oa : IsOpen A := (u.symm.trans c).open_target
    have cu : Continuous u := continuous_iff_continuousAt.mpr fun y => u.continuousAt (m y)
    have val (z : ModelData.ModelSpace n .euclidean) : u z.val = z := Subtype.ext (eu _)
    have hF (z : ModelData.ModelSpace n .euclidean) (hz : z ∈ A) (dz : z.val ∈ D) :
        F z.val = c.symm z := (ef z hz dz).trans (eu _)
    have ha : c (e x) ∈ A := ⟨c.map_source hy,m _⟩
    have mt : F (c (e x)).val ∈ e.target := by
      rw [hF _ ha md,c.left_inv hy]; exact e.map_source hx
    refine ⟨D ∩ (u ⁻¹' A) ∩ F ⁻¹' e.target,?_,⟨⟨md,by rw [mem_preimage,val]; exact ha⟩,mt⟩,
      e.symm ∘ F,i.comp (sf.mono fun _ h => h.1.1) (fun _ h => h.2),?_⟩
    · rw [inter_right_comm]
      exact (sf.continuousOn.isOpen_inter_preimage od e.open_target).inter (oa.preimage cu)
    · intro z hz
      have a : u z.val ∈ A := hz.1.2
      rw [val] at a
      rw [Function.comp_apply,hF z a hz.1.1]


open DProductChart DDiskFill DDiskCollar

abbrev NB (d : ℕ) := NormalBlock (d+1)
abbrev PS (d : ℕ) := ProductSpace (d+1)

def coords (τ : ℝ → ℝ) (C : NB d ≃L[ℝ] N d) (z : PS d) : Box d :=
  ((τ z.1.1,z.1.2),C z.2.1,C z.2.2)

theorem changeChart (vo : IsOpen V) (sf : ContDiffOn ℝ ∞ Φ V)
    (li : LeftInvOn J Φ V) (im : IsOpen (Φ '' V)) (sj : ContDiffOn ℝ ∞ J (Φ '' V))
    (D : Box d ≃ₜ Box d) (sd : ContDiff ℝ ∞ D) (si : ContDiff ℝ ∞ D.symm)
    {τ : ℝ → ℝ} (st : ContDiff ℝ ∞ τ) (mt : StrictMono τ) (dt : ∀ x, 0 < deriv τ x)
    (C : NB d ≃L[ℝ] N d) :
    ∃ e : OpenPartialHomeomorph (PS d) (W d), ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧ (∀ z, e z = Φ (D (coords τ C z))) ∧
      ∀ z, D (coords τ C z) ∈ V → z ∈ e.source := by
  let σ := Function.invFun τ
  have l : Function.LeftInverse σ τ := Function.leftInverse_invFun mt.injective
  have iv (x : ℝ) : Function.Bijective (fderiv ℝ τ x) := by
    constructor
    · intro a b h
      simp only [fderiv_eq_deriv_mul] at h
      exact mul_left_cancel₀ (dt x).ne' h
    · intro a
      exact ⟨a / deriv τ x,by rw [fderiv_eq_deriv_mul,mul_div_cancel₀ _ (dt x).ne']⟩
  have o : IsOpen (range τ) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,rfl⟩
    rw [← (inverseGerm st.contDiffAt (iv x)).1]
    exact mem_map.mpr (univ_mem' fun z => ⟨z,rfl⟩)
  have ss : ContDiffOn ℝ ∞ σ (range τ) := by
    rintro _ ⟨x,rfl⟩
    exact ((inverseGerm st.contDiffAt (iv x)).2 σ (Eventually.of_forall l)).contDiffWithinAt
  let B := D.symm ∘ J
  let F := Φ ∘ D ∘ coords τ C
  let H : W d → PS d := fun x =>
    ((σ (B x).1.1,(B x).1.2),C.symm (B x).2.1,C.symm (B x).2.2)
  let U := (D ∘ coords τ C) ⁻¹' V
  let Y := Φ '' V ∩ (fun x => (B x).1.1) ⁻¹' range τ
  have sb : ContDiffOn ℝ ∞ B (Φ '' V) := si.comp_contDiffOn sj
  have sc : ContDiff ℝ ∞ (coords τ C) := by unfold coords; fun_prop
  have sF : ContDiffOn ℝ ∞ F U := sf.comp (sd.comp sc).contDiffOn (fun _ h => h)
  have sH : ContDiffOn ℝ ∞ H Y := by
    have sy := sb.mono (show Y ⊆ Φ '' V from inter_subset_left)
    exact ((ss.comp sy.fst.fst (fun _ h => h.2)).prodMk sy.fst.snd).prodMk
      ((C.symm.contDiff.comp_contDiffOn sy.snd.fst).prodMk
      (C.symm.contDiff.comp_contDiffOn sy.snd.snd))
  have be (z) (hz : z ∈ U) : B (F z) = coords τ C z :=
    (congrArg D.symm (li hz)).trans (D.symm_apply_apply _)
  have ce (x) (hx : x ∈ Y) : D (coords τ C (H x)) = J x := by
    have a : τ (σ (B x).1.1) = (B x).1.1 := Function.invFun_eq hx.2
    rw [show coords τ C (H x) = B x by simp only [coords,H,a,C.apply_symm_apply]]
    exact D.apply_symm_apply _
  have jl (x) (hx : x ∈ Y) : J x ∈ V ∧ Φ (J x) = x := by
    obtain ⟨z,hz,rfl⟩ := hx.1
    rw [li hz]; exact ⟨hz,rfl⟩
  let e : OpenPartialHomeomorph (PS d) (W d) := {
    toFun := F
    invFun := H
    source := U
    target := Y
    map_source' := fun z h => ⟨⟨_,h,rfl⟩,z.1.1,by change _ = (B (F z)).1.1; rw [be z h]; rfl⟩
    map_target' := fun x h => by change D (coords τ C (H x)) ∈ V; rw [ce x h]; exact (jl x h).1
    left_inv' := fun z h => by simp only [H,be z h,coords,l _,C.symm_apply_apply]
    right_inv' := fun x h => (congrArg Φ (ce x h)).trans (jl x h).2
    continuousOn_toFun := sF.continuousOn
    continuousOn_invFun := sH.continuousOn
    open_source := vo.preimage (sd.comp sc).continuous
    open_target := sb.fst.fst.continuousOn.isOpen_inter_preimage im o }
  exact ⟨e,sF,sH,fun _ => rfl,fun _ h => h⟩

open DWhitneyChart.Model (disk leftSheet rightSheet)
theorem chooseSize {A : Set (Row d)} (ha : A ∈ 𝓝ˢ (axis d)) {I : Set ℝ}
    (hi : I ∈ 𝓝ˢ (Icc (0:ℝ) 1)) {r : ℝ} (hr : 0 < r) :
    ∃ (τ : ℝ → ℝ) (C : NB d ≃L[ℝ] N d),
      ContDiff ℝ ∞ τ ∧ StrictMono τ ∧ (∀ x, 0 < deriv τ x) ∧
      τ (-1/2) = 0 ∧ τ (1/2) = 1 ∧ MapsTo τ times I ∧
      IsProfile (height ∘ τ) (-1/2) (1/2) ∧
      MapsTo C (disk (d+1)) (Metric.ball 0 r) ∧
      let B := (τ '' times) ×ˢ (C '' disk (d+1))
      axis d ⊆ interior B ∧ B ⊆ A ∧ Icc 0 1 ⊆ τ '' times := by
  rw [show axis d = Icc (0:ℝ) 1 ×ˢ ({0} : Set (N d)) by
    ext ⟨x,y⟩; simp [axis,eq_comm (a := (0 : N d))],
    isCompact_Icc.nhdsSet_prod_eq isCompact_singleton,nhdsSet_singleton,mem_prod_iff] at ha
  obtain ⟨X,hx,Y,hy,h⟩ := ha
  obtain ⟨τ,st,mt,dt,l,u,mi,p⟩ := reparam (inter_mem hi hx)
  let E : NB d ≃L[ℝ] N d := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ disk (d+1), t • E z ∈ Y ∩ Metric.ball 0 r := by
    apply (show IsCompact (disk (d+1)) from isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro z _
    have c : Continuous (fun w : ℝ × NB d => w.1 • E w.2) := by fun_prop
    apply (c.tendsto (0,z)).eventually
    simp only [zero_smul]
    exact inter_mem hy (Metric.ball_mem_nhds _ hr)
  obtain ⟨t,et,pt⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0))).exists
  let C : NB d ≃L[ℝ] N d := E.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 t (ne_of_gt pt)))
  have m : MapsTo C (disk (d+1)) (Y ∩ Metric.ball 0 r) := fun z hz => et z hz
  have ic : Icc 0 1 ⊆ τ '' times := by
    rw [times,st.continuous.image_Ioo_of_strictMono mt]
    exact fun x hx => ⟨lt_of_lt_of_le ((mt (show (-2:ℝ) < -1/2 by norm_num)).trans_eq l) hx.1,
      lt_of_le_of_lt hx.2 (u.symm.trans_lt (mt (by norm_num)))⟩
  refine ⟨τ,C,st,mt,dt,l,u,fun _ hz => (mi hz).1,p,fun _ hz => (m hz).2,?_,?_,ic⟩
  · rintro _ ⟨x,hx',rfl⟩
    rw [interior_prod_eq]
    have ot : IsOpen (τ '' times) := by rw [times,st.continuous.image_Ioo_of_strictMono mt]; exact isOpen_Ioo
    refine ⟨ot.interior_eq.symm ▸ ic hx',mem_interior_iff_mem_nhds.mpr ?_⟩
    have z : disk (d+1) ∈ 𝓝 (0 : NB d) := Metric.closedBall_mem_nhds _ zero_lt_one
    have mh := image_mem_map (m := (C : NB d → N d)) z
    rw [show map (C : NB d → N d) (𝓝 0) = 𝓝 (C 0) from C.toHomeomorph.map_nhds_eq _,map_zero] at mh
    exact mh
  · rintro ⟨_,_⟩ ⟨⟨x,ex,rfl⟩,⟨z,ez,rfl⟩⟩
    exact h ⟨(mi ex).2,(m ez).1⟩

theorem strip {A : Set Plane} (oa : IsOpen A) (la : lens ⊆ A)
    {τ : ℝ → ℝ} (mt : StrictMono τ) (l : τ (-1/2) = 0) (u : τ (1/2) = 1) :
    ∃ h : ℝ, 0 < h ∧ Icc (-1/2) (1/2) ×ˢ Icc 0 h ⊆ (fun p : Plane => (τ p.1,p.2)) ⁻¹' A := by
  have m : A ∈ 𝓝ˢ (Icc (0:ℝ) 1 ×ˢ {0}) := by
    apply oa.mem_nhdsSet.mpr
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change y = 0 at hy
    subst y
    exact la (rimLens (.inl ⟨x,hx,rfl⟩))
  rw [isCompact_Icc.nhdsSet_prod_eq isCompact_singleton,nhdsSet_singleton,mem_prod_iff] at m
  obtain ⟨X,hx,Y,hy,h⟩ := m
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp hy
  refine ⟨r/2,by positivity,fun p hp => h ⟨subset_of_mem_nhdsSet hx
    ⟨l ▸ mt.monotone hp.1.1,u ▸ mt.monotone hp.1.2⟩,b ?_⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hp.2.1]
  exact hp.2.2.trans_lt (by linarith)


theorem transfer {m n : ℕ} {a : ModelKind} {S : Manifold m a M}
    {T : Ambient m} {f : M → World m} (hf : IsSmoothImmersion S T f)
    {e : OpenPartialHomeomorph (ProductSpace m) (World m)}
    (he : DWhitneyChart.Model.IsSmoothChart T e) (h : m+m = n) :
    let T' : Manifold n .euclidean (World m) := h ▸ T
    IsSmoothImmersion S T' f ∧ DWhitneyChart.Model.IsSmoothChart T' e := by
  subst n
  exact ⟨hf,he⟩

variable {τ : ℝ → ℝ} {C : NB d ≃L[ℝ] N d} {Φ : Box d → W d} {D : Box d ≃ₜ Box d}
  {e : OpenPartialHomeomorph (PS d) (W d)} {A B : Row d → Box d}

theorem sheetImages (ee : ∀ z, e z = Φ (D (coords τ C z)))
    (good : ∀ z ∈ (τ '' times) ×ˢ (C '' disk (d+1)),
      D (first z) = A z ∧ D (second z) = B z) :
    let X := (τ '' times) ×ˢ (C '' disk (d+1))
    Φ '' (A '' X) = e '' leftSheet DWhitneyChart.Model.alpha ∧
    Φ '' (B '' X) = e '' rightSheet (DWhitneyChart.Model.beta (height ∘ τ)) := by
  have l (t) (ht : t ∈ times) (v) (hv : v ∈ disk (d+1)) :
      e ((t,0),v,0) = Φ (A (τ t,C v)) := by
    rw [ee,← (good (τ t,C v) ⟨⟨_,ht,rfl⟩,⟨_,hv,rfl⟩⟩).1]
    simp [coords,first,alpha]
  have r (t) (ht : t ∈ times) (v) (hv : v ∈ disk (d+1)) :
      e ((t,height (τ t)),0,v) = Φ (B (τ t,C v)) := by
    rw [ee,← (good (τ t,C v) ⟨⟨_,ht,rfl⟩,⟨_,hv,rfl⟩⟩).2]
    simp [coords,second,beta]
  constructor
  · apply Subset.antisymm
    · rintro _ ⟨_,⟨⟨_,_⟩,⟨⟨t,ht,rfl⟩,⟨v,hv,rfl⟩⟩,rfl⟩,rfl⟩
      exact ⟨((t,0),v,0),⟨⟨t,ht,rfl⟩,hv,rfl⟩,l t ht v hv⟩
    · rintro _ ⟨⟨_,v,w⟩,⟨⟨t,ht,rfl⟩,hv,hw⟩,rfl⟩
      change w = 0 at hw
      subst w
      exact ⟨A (τ t,C v),⟨(τ t,C v),⟨⟨_,ht,rfl⟩,⟨_,hv,rfl⟩⟩,rfl⟩,(l t ht v hv).symm⟩
  · apply Subset.antisymm
    · rintro _ ⟨_,⟨⟨_,_⟩,⟨⟨t,ht,rfl⟩,⟨v,hv,rfl⟩⟩,rfl⟩,rfl⟩
      exact ⟨((t,height (τ t)),0,v),⟨⟨t,ht,rfl⟩,rfl,hv⟩,r t ht v hv⟩
    · rintro _ ⟨⟨_,w,v⟩,⟨⟨t,ht,rfl⟩,hw,hv⟩,rfl⟩
      change w = 0 at hw
      subst w
      exact ⟨B (τ t,C v),⟨(τ t,C v),⟨⟨_,ht,rfl⟩,⟨_,hv,rfl⟩⟩,rfl⟩,(r t ht v hv).symm⟩

theorem isolate [CompactSpace M] {f : M → W d} {P Q : Set M} (cf : Continuous f)
    {Z : Set Plane} (hits : ∀ p ∈ Z, ∀ x, e (p,0) = f x → x ∈ interior P ∪ interior Q) :
    NoOtherBranches f P Q e Z := by
  let H := interior P ∪ interior Q
  have c := (show IsOpen H from isOpen_interior.union isOpen_interior).isClosed_compl.isCompact
  refine ⟨(f '' Hᶜ)ᶜ,(c.image cf).isClosed.isOpen_compl,?_,?_⟩
  · rintro _ ⟨⟨p,z⟩,⟨hp,hz⟩,rfl⟩ ⟨x,hx,h⟩
    change z = 0 at hz
    subst z
    exact hx (hits p hp x h.symm)
  · intro x hx
    exact union_subset_union interior_subset interior_subset
      (show x ∈ H by by_contra n; exact hx ⟨x,n,rfl⟩)


set_option maxHeartbeats 4000000 in
theorem framed : framedType := by
  intro d a M _ S L T hS hd hl ht f hf g h hg hh U ψ A B col lensU sa sb hn ag ah corners apart
  let := S.topologicalManifold.hausdorff
  let := hS.1
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf.1 x).1
  obtain ⟨X,ρ,Φ,J,ox,lx,xu,pos,sΦ,im,li,sj,central,sc,ga,gb⟩ :=
    DProductChart.chart hS hd hl ht hf hg hh col lensU sa sb hn ag ah corners
  let V := X ×ˢ Metric.ball (0 : N d × N d) ρ
  have vo : IsOpen V := ox.prod Metric.isOpen_ball
  obtain ⟨O,R,G,oo,mo,ro,sg,mg,lg,eg,io,hm,ge⟩ := ga
  obtain ⟨Y,Z,H,oy,my,zo,sh,mh,lh,eh,iy,hn',he⟩ := gb
  obtain ⟨D,sd,si,zd,ed,gd⟩ := both ro sg hm ge zo sh hn' he
  obtain ⟨_,_,_,_,_,ca,cb,hits,_⟩ := col
  have ma : MapsTo alpha (Icc 0 1) X := fun t m => lx (rimLens (.inl ⟨t,m,rfl⟩))
  have mb : MapsTo beta (Icc 0 1) X := fun t m => lx (rimLens (.inr ⟨t,m,rfl⟩))
  have fa (t) (m : alpha t ∈ X) : Φ (first (t,0)) = f (arc g t) :=
    (central _ m).1.trans (ca _ (xu m)).1
  have fb (t) (m : beta t ∈ X) : Φ (second (t,0)) = f (arc h t) :=
    (central _ m).1.trans (cb _ (xu m)).1
  have ends (r : ℝ) (hr : r = 0 ∨ r = 1) : f (arc g r) = f (arc h r) := by
    have m : r ∈ Icc (0:ℝ) 1 := by rcases hr with rfl|rfl <;> simp
    rw [← (ca _ (xu (ma m))).1,← (cb _ (xu (mb m))).1,end_eq r hr]
  have ne (t : ℝ) (l : t ≠ 0) (u : t ≠ 1) : alpha t ≠ beta t := by
    intro eq
    exact mul_ne_zero l (sub_ne_zero.mpr u) (congrArg Prod.snd eq.symm)
  have dis : Disjoint (arc g '' Icc 0 1) (arc h '' Icc 0 1) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,e⟩
    exact apart (param x) trivial (param y) trivial e.symm
  obtain ⟨I,K,oi,ok,gi,hk,ik⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_Icc.image (arc_continuous g)) (isCompact_Icc.image (arc_continuous h)) dis
  obtain ⟨P,cp,po,mp,bp⟩ := narrow cf (arc_continuous g) (oi.inter oo)
    (fun t m => ⟨gi ⟨t,m,rfl⟩,mo m⟩) ro sg mg eg hm vo sΦ (fun _ m => fa _ (ma m))
    (by
      intro t m l u x hx
      rcases hits _ (xu (ma m)) x ((ca _ (xu (ma m))).1.trans hx) with q|q
      · exact q.2
      · exact (ne t l u q.1).elim)
    (by
      intro t ht O hO
      filter_upwards [ge t ht,(exactEnds ht (ends t ht) (sc t ht)).1 O hO] with z e hz
      rwa [e])
  obtain ⟨Q,cq,qy,mq,bq⟩ := narrow cf (arc_continuous h) (ok.inter oy)
    (fun t m => ⟨hk ⟨t,m,rfl⟩,my m⟩) zo sh mh eh hn' vo sΦ (fun _ m => fb _ (mb m))
    (by
      intro t m l u x hx
      rcases hits _ (xu (mb m)) x ((cb _ (xu (mb m))).1.trans hx) with q|q
      · exact (ne t l u q.1.symm).elim
      · exact q.2)
    (by
      intro t ht O hO
      filter_upwards [he t ht,(exactEnds ht (ends t ht) (sc t ht)).2 O hO] with z e hz
      rwa [e])
  have nV : D ⁻¹' V ∈ 𝓝ˢ (lens ×ˢ ({0} : Set (N d × N d))) := by
    apply (vo.preimage D.continuous).mem_nhdsSet.mpr
    rintro ⟨p,z⟩ ⟨m,hz⟩
    change z = 0 at hz
    subst z
    rw [mem_preimage,zd]; exact ⟨lx m,Metric.mem_ball_self pos⟩
  obtain ⟨W,r,ow,lw,wx,pr,sub⟩ := uniform ox lx nV compactLens
  let GoodTime := {t : ℝ | alpha t ∈ W ∧ beta t ∈ W ∧ arc g t ∈ P ∧ arc h t ∈ Q ∧
    G (t,0) = first (t,0) ∧ H (t,0) = second (t,0)}
  have gt : GoodTime ∈ 𝓝ˢ (Icc (0:ℝ) 1) := by
    have c1 : Continuous alpha := by unfold alpha; fun_prop
    have c2 : Continuous beta := by unfold beta height; fun_prop
    apply mem_nhdsSet_iff_forall.mpr
    intro t m
    exact inter_mem (c1.continuousAt.preimage_mem_nhds (ow.mem_nhds (lw (rimLens (.inl ⟨_,m,rfl⟩)))))
      (inter_mem (c2.continuousAt.preimage_mem_nhds (ow.mem_nhds (lw (rimLens (.inr ⟨_,m,rfl⟩)))))
      (inter_mem ((arc_continuous g).continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp (mp m)))
      (inter_mem ((arc_continuous h).continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp (mq m)))
      (mem_of_superset (inter_mem (mem_nhdsSet_iff_forall.mp hm _ m) (mem_nhdsSet_iff_forall.mp hn' _ m))
        fun _ a => ⟨a.1.2.1,a.2.2.1⟩))))
  let GoodRow := {z : Row d | z ∈ R ∧ z ∈ Z ∧ Φ (G z) ∈ f '' P ∧ Φ (H z) ∈ f '' Q ∧
    D (first z) = G z ∧ D (second z) = H z}
  have gr : GoodRow ∈ 𝓝ˢ (axis d) := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro _ ⟨t,m,rfl⟩
    have v : (t,(0 : N d)) ∈ axis d := ⟨t,m,rfl⟩
    exact inter_mem (ro.mem_nhds (subset_of_mem_nhdsSet hm m).1)
      (inter_mem (zo.mem_nhds (subset_of_mem_nhdsSet hn' m).1)
      (inter_mem (mem_nhdsSet_iff_forall.mp bp _ v)
      (inter_mem (mem_nhdsSet_iff_forall.mp bq _ v) (gd t m))))
  obtain ⟨τ,C,st,mt,dt,l,u,ti,prof,mc,ax,good,ic⟩ := chooseSize gr gt pr
  let X' := (τ '' times) ×ˢ (C '' disk (d+1))
  have m0 (t) (m : t ∈ τ '' times) : (t,0) ∈ X' :=
    ⟨m,⟨0,Metric.mem_closedBall_self zero_le_one,C.map_zero⟩⟩
  obtain ⟨P',pp,ep,fp,ap,ip⟩ := mark cf io mg eg li im sj
    (by unfold left; fun_prop) lg cp (po.trans inter_subset_right) mp X' ax
    (fun _ m => (good m).1) (fun _ m => (good m).2.2.1)
    (by
      intro t m
      obtain ⟨a,_,b,_,k,_⟩ := show t ∈ GoodTime from image_subset_iff.mpr ti m
      exact ⟨m0 t m,b,(congrArg Φ k).trans (fa _ (wx a))⟩) ic
  obtain ⟨Q',qq,eq',fq,aq,iq⟩ := mark cf iy mh eh li im sj
    (by unfold right; fun_prop) lh cq (qy.trans inter_subset_right) mq X' ax
    (fun _ m => (good m).2.1) (fun _ m => (good m).2.2.2.1)
    (by
      intro t m
      obtain ⟨_,a,_,b,_,k⟩ := show t ∈ GoodTime from image_subset_iff.mpr ti m
      exact ⟨m0 t m,b,(congrArg Φ k).trans (fb _ (wx a))⟩) ic


  obtain ⟨e,se,ie,ee,me⟩ := changeChart vo sΦ li im sj D sd si st mt dt C
  obtain ⟨ft,et⟩ := transfer hf (smoothChart ht e se ie) (two_mul (d+1)).symm
  obtain ⟨i1,i2⟩ := sheetImages ee (fun _ m => (good m).2.2.2.2)
  let V' := (fun p : Plane => (τ p.1,p.2)) ⁻¹' W
  have rv : region (height ∘ τ) (-1/2) (1/2) ⊆ V' :=
    fun _ m => lw ⟨m.2.1,m.2.2⟩
  have ctr (p : Plane) (m : p ∈ V') : Φ (D ((τ p.1,p.2),0)) = ψ (τ p.1,p.2) := by
    rw [zd]; exact (central _ (wx m)).1
  refine ⟨e,V',P',Q',τ,C,Φ ∘ D,st,mt,dt,l,u,?_,?_,
    fun t m => ap ⟨_,m,rfl⟩,fun t m => aq ⟨_,m,rfl⟩,
    fun p m => ⟨xu (wx m),ctr p m⟩,fun z _ => ee z,?_⟩
  · refine ⟨hS.2,ft,ik.mono (pp.trans (po.trans inter_subset_left))
      (qq.trans (qy.trans inter_subset_left)),ep,eq',prof,
      ⟨by omega,intrinsicBoundary_euclidean _,et,ow.preimage (by fun_prop),?_,?_,?_,rv,
        fp.trans i1,fq.trans i2⟩,strip ow lw mt l u⟩
    · rintro ⟨p,v,w⟩ ⟨m,mv,mw⟩
      apply me
      apply sub
      refine ⟨m,?_⟩
      change (C v,C w) ∈ Metric.ball ((0 : N d),(0 : N d)) r
      rw [← ball_prod_same]
      exact ⟨mc mv,mc mw⟩
    · rintro _ ⟨t,m,rfl⟩; exact (ti m).1
    · rintro _ ⟨t,m,rfl⟩; exact (ti m).2.1
  · apply isolate cf
    intro p m x ex
    have t : τ p.1 ∈ Icc (0:ℝ) 1 :=
      ⟨l ▸ mt.monotone m.1.1,u ▸ mt.monotone m.1.2⟩
    have a : e (p,0) = ψ (τ p.1,p.2) := by
      rw [ee]
      simp only [coords,Prod.fst_zero,Prod.snd_zero,map_zero]
      exact ctr p (rv m)
    rcases hits _ (xu (wx (rv m))) x (a.symm.trans ex) with q|q
    · exact .inl (q.2.symm ▸ ip t)
    · exact .inr (q.2.symm ▸ iq t)
  · intro r hr
    obtain ⟨X,Y,hx,hy,ax,ε,δ,pe,pd,c⟩ := sc r hr
    refine ⟨X,Y,hx,hy,ax,ε,δ,pe,pd,?_⟩
    have t : Tendsto (fun z : Box d => (planar r z.1,z.2))
        (𝓝 ((r,r),0)) (𝓝 (alpha r,0)) := by
      have a : Continuous (fun z : Box d => (planar r z.1,z.2)) := by
        unfold planar alpha beta height; fun_prop
      simpa only [planar,← end_eq r hr,add_sub_cancel_right] using a.tendsto ((r,r),0)
    filter_upwards [c,t.eventually (ed r hr)] with z hz eq
    exact (congrArg Φ eq).trans hz

end JointTopology.FramedMove

