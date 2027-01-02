import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ProductSumApproximation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftApproximation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftLocalizationTools
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CalkinSymbol
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD01_02

noncomputable section
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.ProductSumApproximation
open CompactProduct LiftBundleGeometry Psi Set LiftLocalization.Results
open Support.SymbolTriples (juxtapose)
set_option maxHeartbeats 800000

variable {M : Manifold} {D T G H : SmoothBundle M ℂ}

private lemma appendSmooth {m n : ℕ} {U : Set M} (f : M → Fin m → ℂ) (g : M → Fin n → ℂ)
    (hf : ∀ j, ScalarOn M U (fun x => f x j))
    (hg : ∀ j, ScalarOn M U (fun x => g x j)) (j : Fin (m+n)) :
    ScalarOn M U (fun x => juxtapose m n (f x,g x) j) := by
  change ScalarOn M U (fun x => Fin.append (f x) (g x) j)
  refine Fin.addCases ?_ ?_ j
  · intro i; simp only [Fin.append_left]; exact hf i
  · intro i; simp only [Fin.append_right]; exact hg i

def direct (D T : SmoothBundle M ℂ) : SmoothBundle M ℂ where
  rank := D.rank + T.rank
  fiber x := D.fiber x × T.fiber x
  patch a := D.patch a ∩ T.patch a
  opened a := (D.opened a).inter (T.opened a)
  covers a := ⟨D.covers a,T.covers a⟩
  coord a x := ((D.coord a x).prodCongr (T.coord a x)).trans (juxtapose _ _)
  transition := by
    intro a b v i
    let w := (juxtapose D.rank T.rank).symm v
    exact appendSmooth (fun x => D.coord a x ((D.coord b x).symm w.1))
      (fun x => T.coord a x ((T.coord b x).symm w.2))
      (fun j => (D.transition a b w.1 j).mono fun _ h => ⟨h.1.1,h.2.1⟩)
      (fun j => (T.transition a b w.2 j).mono fun _ h => ⟨h.1.2,h.2.2⟩) i

theorem existsSum : Spec.existsSum := by
  intro M _ D T
  let A : Spatial.Map D (direct D T) := ⟨fun _ => LinearMap.inl ℂ _ _,by
    intro a b v i
    exact appendSmooth (fun x => D.coord a x ((D.coord b x).symm v))
      (fun x => T.coord a x 0)
      (fun j => (D.transition a b v j).mono fun _ h => ⟨h.1.1,h.2⟩)
      (fun j => by simp only [map_zero,Pi.zero_apply]; exact contMDiffOn_const) i⟩
  let B : Spatial.Map T (direct D T) := ⟨fun _ => LinearMap.inr ℂ _ _,by
    intro a b v i
    exact appendSmooth (fun x => D.coord a x 0)
      (fun x => T.coord a x ((T.coord b x).symm v))
      (fun j => by simp only [map_zero,Pi.zero_apply]; exact contMDiffOn_const)
      (fun j => (T.transition a b v j).mono fun _ h => ⟨h.1.2,h.2⟩) i⟩
  let C : Spatial.Map (direct D T) D := ⟨fun _ => LinearMap.fst ℂ _ _,by
    intro a b v i
    exact (D.transition a b ((juxtapose D.rank T.rank).symm v).1 i).mono
      fun _ h => ⟨h.1,h.2.1⟩⟩
  let E : Spatial.Map (direct D T) T := ⟨fun _ => LinearMap.snd ℂ _ _,by
    intro a b v i
    exact (T.transition a b ((juxtapose D.rank T.rank).symm v).2 i).mono
      fun _ h => ⟨h.1,h.2.2⟩⟩
  have eq (s : D.sections × T.sections) (x : M) :
      ((A.act.coprod B.act) s).val x = (s.1.val x,s.2.val x) := by
    change (s.1.val x + 0,0 + s.2.val x) = _
    rw [add_zero,zero_add]
  let J : (D.sections × T.sections) ≃ₗ[ℂ] (direct D T).sections :=
    { A.act.coprod B.act with
      invFun := C.act.prod E.act
      left_inv := by
        intro s
        exact Prod.ext (Subtype.ext (funext fun x => congrArg Prod.fst (eq s x)))
          (Subtype.ext (funext fun x => congrArg Prod.snd (eq s x)))
      right_inv := fun s => Subtype.ext (funext fun x => eq ((C.act.prod E.act) s) x) }
  exact ⟨⟨direct D T,fun x => LinearEquiv.refl ℂ _,J,eq⟩,A.smooth,B.smooth,C.smooth,E.smooth⟩

private lemma frameCont (A : Spatial.Map D G) (a b : M)
    {X : Type} [TopologicalSpace X] {U : Set X} {x : X → M} {w : X → Fin D.rank → ℂ}
    (hx : ContinuousOn x U) (hw : ContinuousOn w U)
    (ha : ∀ p ∈ U, x p ∈ D.patch a) (hb : ∀ p ∈ U, x p ∈ G.patch b) :
    ContinuousOn (fun p => G.coord b (x p) (A.val (x p) ((D.coord a (x p)).symm (w p)))) U := by
  apply continuousOn_pi.mpr
  intro i
  refine ContinuousOn.congr (f := fun p => ∑ j, w p j *
    G.coord b (x p) (A.val (x p) ((D.coord a (x p)).symm (Pi.single j 1))) i)
    (continuousOn_finsetSum _ fun j _ => ((continuous_apply j).comp_continuousOn hw).mul
      ((A.smooth b a _ i).continuousOn.comp hx fun p h => ⟨hb p h,ha p h⟩)) ?_
  intro p _
  conv_lhs => dsimp only; rw [pi_eq_sum_univ' (w p)]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

def through (A : Spatial.Map D G) (B : Spatial.Map H T) (σ : Symbol G H) :
    Symbol D T := fun x ξ => (B.val x).comp ((σ x ξ).comp (A.val x))

lemma through_cont (A : Spatial.Map D G) (B : Spatial.Map H T) {σ : Symbol G H}
    (hs : ContinuousSymbol σ) : ContinuousSymbol (through A B σ) := by
  intro a i p hp
  let b := p.1
  let U := (operatorPatch D T a ∩ operatorPatch G H b) ×ˢ
    (univ : Set ((Fin M.dim → ℝ) × (Fin D.rank → ℂ)))
  have hu : IsOpen U := (((((isOpen_extChartAt_source _).inter (D.opened a)).inter
    (T.opened a)).inter (((isOpen_extChartAt_source _).inter (G.opened b)).inter
      (H.opened b)))).prod isOpen_univ
  have hpu : p ∈ U := ⟨⟨hp.1,⟨mem_extChartAt_source _,G.covers b⟩,H.covers b⟩,trivial⟩
  let F := Spatial.sameBase A B
  let z := fun q : LiftLocalization.Samples D => fun j =>
    dualCoord a q.1 q.2.1 (chartBasis b q.1 j)
  have hz : ContinuousOn z U := by
    have hc := frequency_cont F a b (p := id) (S := U) continuousOn_id
      (fun _ h => h.1.1.1.1) (fun _ h => h.1.2.1.1)
    apply continuousOn_pi.mpr
    intro j
    refine ((PiLp.continuous_apply 2 _ j).comp_continuousOn hc).congr ?_
    intro q _
    change _ = dualCoord a q.1 q.2.1
      ((mfderiv M.model M.model (@id M) q.1).inverse (chartBasis b q.1 j))
    rw [mfderiv_id,ContinuousLinearMap.inverse_id]
    rfl
  let w := fun q : LiftLocalization.Samples D =>
    G.coord b q.1 (A.val q.1 ((D.coord a q.1).symm q.2.2))
  have hw : ContinuousOn w U := frameCont A a b continuousOn_fst continuousOn_snd.snd
    (fun _ h => h.1.1.1.2) (fun _ h => h.1.2.1.2)
  have hv : ContinuousOn (fun q : LiftLocalization.Samples D =>
      H.coord b q.1 (σ q.1 (dualCoord b q.1 (z q)) ((G.coord b q.1).symm (w q)))) U :=
    continuousOn_pi.mpr fun j => (hs b j).comp (continuousOn_fst.prodMk (hz.prodMk hw))
      fun _ h => ⟨h.1.2,trivial⟩
  have ht := frameCont B b a continuousOn_fst hv (fun _ h => h.1.2.2) (fun _ h => h.1.1.2)
  have he (q : LiftLocalization.Samples D) : dualCoord b q.1 (z q) = dualCoord a q.1 q.2.1 := by
    apply (chartBasis b q.1).ext
    intro j
    simp [dualCoord,z]
  have h := (continuous_apply i).comp_continuousOn ht
  simp only [he,LinearEquiv.symm_apply_apply,w] at h
  exact (h.continuousAt (hu.mem_nhds hpu)).continuousWithinAt

def induced (A : Spatial.Map D G) (hi : ∀ x, Function.Injective (A.val x))
    (u : BundleNorm G) : BundleNorm D where
  size x w := u.size x (A.val x w)
  zero x := by rw [map_zero,u.zero]
  pos x w hw := u.pos _ _ ((map_ne_zero_iff _ (hi x)).mpr hw)
  scale x c w := by rw [map_smul,u.scale]
  triangle x w v := by rw [map_add]; exact u.triangle _ _ _
  cont := by
    intro a p hp
    let U := (D.patch a ∩ G.patch p.1) ×ˢ (univ : Set (Fin D.rank → ℂ))
    have hu : U ∈ 𝓝 p := (((D.opened a).inter (G.opened p.1)).prod isOpen_univ).mem_nhds
      ⟨⟨hp.1,G.covers p.1⟩,trivial⟩
    have hc := frameCont A a p.1 (U := U) continuousOn_fst continuousOn_snd
      (fun _ h => h.1.1) (fun _ h => h.1.2)
    have h := (u.cont p.1).comp (continuousOn_fst.prodMk hc) (fun _ h => ⟨h.1.2,trivial⟩)
    simp only [Function.comp_def,LinearEquiv.symm_apply_apply] at h
    exact (h.continuousAt hu).continuousWithinAt

private lemma mapBound (hM : Closed M) (A : Spatial.Map D G) (u : BundleNorm D)
    (v : BundleNorm G) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x w, v.size x (A.val x w) ≤ C * u.size x w := by
  have := hM.1
  obtain ⟨J⟩ := Results.refinement hM (fun a => D.patch a ∩ G.patch a)
    (fun a => (D.opened a).inter (G.opened a))
    (fun x _ => mem_iUnion.mpr ⟨x,D.covers x,G.covers x⟩)
  let S := fun i => tsupport (J.cut i)
  have localB (i : Fin J.n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S i, ∀ w,
      v.size x (A.val x w) ≤ C * u.size x w := by
    let a := J.idx i
    let K := S i ×ˢ Metric.sphere (0 : Fin D.rank → ℂ) 1
    have hs : IsCompact (S i) := (isClosed_tsupport _).isCompact
    have hk : IsCompact K := hs.prod (isCompact_sphere _ _)
    have hc := frameCont A a a (U := K) continuousOn_fst continuousOn_snd
      (fun _ h => (J.sub i h.1).1) (fun _ h => (J.sub i h.1).2)
    have hf := (v.cont a).comp (continuousOn_fst.prodMk hc)
      (fun _ h => ⟨(J.sub i h.1).2,trivial⟩)
    simp only [Function.comp_def,LinearEquiv.symm_apply_apply] at hf
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hf
    obtain ⟨L,hL,hl⟩ := Results.norm_patch u a _ hs (fun _ h => (J.sub i h).1)
    refine ⟨max B 0 * L, mul_nonneg (le_max_right _ _) hL.le,?_⟩
    intro x hx w
    by_cases hw : w = 0
    · simp [hw,u.zero,v.zero]
    let z := D.coord a x w
    have hz : z ≠ 0 := (map_ne_zero_iff _ (D.coord a x).injective).mpr hw
    have e := hB (x,(‖z‖⁻¹ : ℂ) • z) ⟨hx,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hz)⟩
    rw [Real.norm_eq_abs] at e
    have hh := (le_abs_self _).trans (e.trans (le_max_left B 0))
    simp [z,v.scale] at hh
    rw [mul_assoc]
    exact ((inv_mul_le_iff₀ (norm_pos_iff.mpr hz)).mp (le_max_iff.mpr hh)).trans (by
      rw [mul_comm ‖z‖]
      exact mul_le_mul_of_nonneg_left (hl x hx w).2 (le_max_right _ _))
  choose C hn hc using localB
  obtain ⟨B,hB⟩ := (finite_range C).bddAbove
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro x w
  have ex : ∃ i, x ∈ S i := by
    by_contra! h
    have he := J.unity x
    rw [Finset.sum_eq_zero (fun i _ => image_eq_zero_of_notMem_tsupport (h i))] at he
    exact zero_ne_one he
  obtain ⟨i,hi⟩ := ex
  exact (hc i x hi w).trans (mul_le_mul_of_nonneg_right
    ((hB (mem_range_self i)).trans (le_max_left _ _)) (Results.size_nonneg u x w))

def Approximable (P : Action D T) (σ : Symbol D T) : Prop :=
  ∃ Q a, Approximation P σ Q a

lemma corner (hM : Closed M) (A : Spatial.Map D G) (B : Spatial.Map H T)
    (I : Spatial.Map G D) (hi : ∀ x, Function.Injective (I.val x))
    (hb : ∀ x, Function.Injective (B.val x))
    {P : Action G H} {σ : Symbol G H} (hp : Approximable P σ) :
    Approximable (B.act.comp (P.comp A.act)) (through A B σ) := by
  obtain ⟨Q,a,hc,hq,hs,he⟩ := hp
  refine ⟨fun ε => B.act.comp ((Q ε).comp A.act),fun ε => through A B (a ε),
    through_cont A B hc,fun ε h => Spatial.sandwich hM A B (hq ε h),?_,?_⟩
  · intro g u v
    obtain ⟨C,hC,h⟩ := hs g (induced I hi u) (induced B hb v)
    obtain ⟨L,hL,hl⟩ := mapBound hM A u (induced I hi u)
    refine ⟨C*L,mul_nonneg hC hL,?_⟩
    intro ε hε x ξ hξ w
    have e := (h ε hε x ξ hξ (A.val x w)).trans
      (mul_le_mul_of_nonneg_left (hl x w) (mul_nonneg hC hε.1.le))
    rw [show C * ε * (L * u.size x w) = C * L * ε * u.size x w by ring] at e
    simpa only [through,induced,Pi.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply,map_sub] using e
  intro δ ν J O s X Y
  obtain ⟨γ,μ,K,N,U,V,F,Z,hF,hZ⟩ := (Spatial.sameBase_compatible hM A B).2.2 ν X Y
  obtain ⟨C,hC,h⟩ := he μ U V
  refine ⟨‖Z‖ * (C * ‖F‖),by positivity,?_⟩
  intro ε hε
  obtain ⟨L,hl,hb'⟩ := h ε hε
  refine ⟨Z.comp (L.comp F),?_,?_⟩
  · intro f x hx
    have e := hZ _ _ (hl _ _ (hF f x hx))
    simpa only [Spatial.sameBase,LinearMap.comp_apply,LinearMap.sub_apply,map_sub,
      ContinuousLinearMap.comp_apply] using e
  calc
    _ ≤ _ := Z.opNorm_comp_le _
    _ ≤ ‖Z‖ * (C * ε * ‖F‖) := mul_le_mul_of_nonneg_left
      ((L.opNorm_comp_le F).trans (mul_le_mul_of_nonneg_right hb' (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

lemma Approximable.sub (hM : Closed M) {P R : Action D T} {σ τ : Symbol D T}
    (hp : Approximable P σ) (hr : Approximable R τ) : Approximable (P-R) (σ-τ) := by
  obtain ⟨Q,a,hc,hq,hs,he⟩ := hp
  obtain ⟨W,b,kc,kq,ks,ke⟩ := hr
  refine ⟨fun ε => Q ε - W ε,fun ε => a ε - b ε,?_,
    fun ε h => CalkinSymbol.principalSub hM (hq ε h) (kq ε h),?_,?_⟩
  · intro x j
    simp only [Pi.sub_apply,LinearMap.sub_apply,map_sub]
    exact (hc x j).sub (kc x j)
  · intro g u v
    obtain ⟨C,hC,h⟩ := hs g u v
    obtain ⟨L,hL,l⟩ := ks g u v
    refine ⟨C+L,add_nonneg hC hL,?_⟩
    intro ε hε x ξ hξ w
    rw [sub_sub_sub_comm,add_mul,add_mul]
    let z := (b ε - τ) x ξ w
    have hz : v.size x (-z) = v.size x z := by simpa using v.scale x (-1) z
    change v.size x ((a ε - σ) x ξ w - z) ≤ _
    rw [sub_eq_add_neg]
    exact (v.triangle _ _ _).trans (add_le_add (h ε hε x ξ hξ w)
      (hz.le.trans (l ε hε x ξ hξ w)))
  intro δ ν J O s X Y
  obtain ⟨C,hC,h⟩ := he ν X Y
  obtain ⟨L,hL,l⟩ := ke ν X Y
  refine ⟨C+L,add_nonneg hC hL,?_⟩
  intro ε hε
  obtain ⟨U,hu,bu⟩ := h ε hε
  obtain ⟨V,hv,bv⟩ := l ε hε
  have eq : P - R - (Q ε - W ε) = P - Q ε - (R - W ε) := by
    apply LinearMap.ext; intro f; simp only [LinearMap.sub_apply]; exact sub_sub_sub_comm _ _ _ _
  dsimp only
  rw [eq,add_mul]
  exact ⟨U-V,Quantize.extensionSub hM ν X Y hu hv,(norm_sub_le _ _).trans (add_le_add bu bv)⟩

lemma Approximable.add (hM : Closed M) {P R : Action D T} {σ τ : Symbol D T}
    (hp : Approximable P σ) (hr : Approximable R τ) : Approximable (P+R) (σ+τ) := by
  have eq : P - (R - R - R) = P + R := by
    apply LinearMap.ext; intro f; simp only [LinearMap.sub_apply,LinearMap.add_apply,sub_self,zero_sub,sub_neg_eq_add]
  have h := hp.sub hM ((hr.sub hM hr).sub hM hr)
  rw [eq] at h
  simpa using h

namespace SmoothSum
variable {S : SumBundle D T} (h : SmoothSum S)

def left : Spatial.Map D S.bundle :=
  ⟨fun x => (S.fiber x).toLinearMap.comp (LinearMap.inl ℂ _ _),h.inl⟩
def right : Spatial.Map T S.bundle :=
  ⟨fun x => (S.fiber x).toLinearMap.comp (LinearMap.inr ℂ _ _),h.inr⟩
def first : Spatial.Map S.bundle D :=
  ⟨fun x => (LinearMap.fst ℂ _ _).comp (S.fiber x).symm.toLinearMap,h.fst⟩
def second : Spatial.Map S.bundle T :=
  ⟨fun x => (LinearMap.snd ℂ _ _).comp (S.fiber x).symm.toLinearMap,h.snd⟩

lemma left_inj (x : M) : Function.Injective (h.left.val x) :=
  fun _ _ e => congrArg Prod.fst ((S.fiber x).injective e)
lemma right_inj (x : M) : Function.Injective (h.right.val x) :=
  fun _ _ e => congrArg Prod.snd ((S.fiber x).injective e)

lemma left_act (f : D.sections) : h.left.act f = S.join (f,0) :=
  Subtype.ext (funext fun x => (S.pointwise (f,0) x).symm)
lemma right_act (f : T.sections) : h.right.act f = S.join (0,f) :=
  Subtype.ext (funext fun x => (S.pointwise (0,f) x).symm)

lemma split (f : S.bundle.sections) (x : M) :
    (S.fiber x).symm (f.val x) = ((S.join.symm f).1.val x,(S.join.symm f).2.val x) := by
  apply (S.fiber x).injective
  rw [LinearEquiv.apply_symm_apply,← S.pointwise,LinearEquiv.apply_symm_apply]
lemma first_act (f : S.bundle.sections) : h.first.act f = (S.join.symm f).1 :=
  Subtype.ext (funext fun x => congrArg Prod.fst (split (S := S) f x))
lemma second_act (f : S.bundle.sections) : h.second.act f = (S.join.symm f).2 :=
  Subtype.ext (funext fun x => congrArg Prod.snd (split (S := S) f x))
end SmoothSum

private lemma combine {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] (J : (U × V) ≃ₗ[ℂ] W)
    (a c : U) (b d : V) :
    J (a,0) - J (c,0) + (J (0,b) + J (0,d)) = J (a + -c,b+d) := by
  rw [← map_sub,← map_add,← map_add]
  simp [sub_eq_add_neg]

theorem approximation : Spec.approximation := by
  intro d c p S T h k
  have hm := Results.closed d.Z d.hX d.hF
  have ha := corner hm h.first k.left h.left h.left_inj k.left_inj p.pp.limits.1
  have hc := corner hm h.second k.left h.right h.right_inj k.left_inj p.mm.limits.2
  have hb := corner hm h.first k.right h.left h.left_inj k.right_inj p.pp.limits.2
  have hd := corner hm h.second k.right h.right h.right_inj k.right_inj p.mm.limits.1
  have res := (ha.sub hm hc).add hm (hb.add hm hd)
  change Approximable _ _
  refine Eq.mp (congrArg₂ (Approximable (D := S.bundle) (T := T.bundle)) ?_ ?_) res
  · apply LinearMap.ext
    intro f
    simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,
      h.first_act,k.left_act,k.right_act]
    let u := S.join.symm f
    change T.join (p.pp.hor u.1,0) - T.join (p.mm.ver (h.second.act f),0) +
      (T.join (0,p.pp.ver u.1) + T.join (0,p.mm.hor (h.second.act f))) = _
    rw [h.second_act]
    exact combine T.join (p.pp.hor u.1) (p.mm.ver u.2) (p.pp.ver u.1) (p.mm.hor u.2)
  · funext x ξ
    apply LinearMap.ext
    intro w
    simp only [Pi.add_apply,Pi.sub_apply,LinearMap.add_apply,LinearMap.sub_apply,through,
      LinearMap.comp_apply,Grid.path,Block.interpolate,Complex.ofReal_zero,sub_zero,
      Complex.ofReal_one,one_smul,zero_smul,add_zero]
    exact combine (T.fiber x) _ _ _ _

abbrev Results.SmoothSum := @ProductSumApproximation.SmoothSum

end IndexGeometry.GEO12.ProductSumApproximation
