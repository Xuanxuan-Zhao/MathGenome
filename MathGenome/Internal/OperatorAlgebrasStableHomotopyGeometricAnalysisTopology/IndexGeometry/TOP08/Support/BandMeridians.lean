import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BandTubes
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BandArcs
import Mathlib.Topology.Subpath
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BandMeridians

noncomputable section
open scoped Manifold ContDiff Topology Function InnerProductSpace
open Set Filter JointTopology.HandleData NormedSpace
namespace IndexGeometry.TOP08.BandMeridians
open Geometry Surgery BandArcSpec BandTubeSpec MeridianSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {M : Space} {q r n : ℕ} {I J K : Type}

def opposite (X : S q) : S q :=
  ⟨-X.val, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg,mem_sphere_zero_iff_norm.mp X.property])⟩

lemma unitNorm (X : S q) : ‖X.val‖ = 1 := mem_sphere_zero_iff_norm.mp X.property
lemma self (X : S q) : ⟪X.val,X.val⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq,unitNorm,one_pow]

lemma selectPoint (X : S q) (p : Path (opposite X) X) (K : Set (S q)) (hk : K.Finite) :
    ∃ u : S q, u ∉ K ∧ ⟪u.val,X.val⟫_ℝ ∈ Ioo (-1 : ℝ) 0 := by
  let f := fun u : S q => ⟪u.val,X.val⟫_ℝ
  obtain ⟨a,ha,h⟩ := (Set.Ioo_infinite (show (-1:ℝ) < 0 by norm_num)).exists_notMem_finite (hk.image f)
  have hc : Continuous (f ∘ p) := (continuous_subtype_val.inner continuous_const).comp p.continuous
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (0:unitInterval) ≤ 1 by exact zero_le_one)
    hc.continuousOn (show a ∈ Icc (f (p 0)) (f (p 1)) by
      simp only [Path.source,Path.target,f,opposite,inner_neg_left,self]
      exact ⟨ha.1.le,ha.2.le.trans zero_le_one⟩)
  exact ⟨p t,fun e => h ⟨_,e,ht⟩,by change (f ∘ p) t ∈ _; rw [ht]; exact ha⟩

lemma segmentPath (X u : S q) (h : ⟪u.val,X.val⟫_ℝ ∈ Ioo (-1 : ℝ) 0) :
    ∃ α : Path X u, Source α := by
  let f := fun t : unitInterval => (1-t.val) • X.val + t.val • u.val
  have nz (t) : f t ≠ 0 := by
    intro e
    have a := congrArg (fun z => ⟪z,X.val⟫_ℝ) e
    have b := congrArg (fun z => ⟪z,u.val⟫_ℝ) e
    simp only [f,inner_add_left,real_inner_smul_left,self,inner_zero_left] at a b
    rw [real_inner_comm u.val X.val] at b
    linarith [h.1]
  have cf : Continuous f := by unfold f; fun_prop
  refine ⟨⟨⟨fun t => ⟨normalize (f t),mem_sphere_zero_iff_norm.mpr (norm_normalize (nz t))⟩,
    ((cf.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (nz t))).smul cf).subtype_mk _⟩,
    Subtype.ext ?_,Subtype.ext ?_⟩,fun t => rfl⟩
  · simp [f,NormedSpace.normalize]
  · simp [f,NormedSpace.normalize]

lemma semicircle (X u Y : S q) (h : ⟪u.val,X.val⟫_ℝ ∈ Ioo (-1 : ℝ) 0)
    (R : V (q+1) ≃ₗᵢ[ℝ] V (q+1)) (he : R u.val = (opposite Y).val) :
    ∃ β : Path (opposite Y) Y, Target R (tangent X u) β := by
  have nz : X.val - ⟪u.val,X.val⟫_ℝ • u.val ≠ 0 := by
    intro eq
    have d := congrArg norm (sub_eq_zero.mp eq)
    rw [norm_smul,Real.norm_eq_abs,abs_of_neg h.2,unitNorm,unitNorm] at d
    linarith [h.1]
  have orth : ⟪(opposite Y).val,R (tangent X u)⟫_ℝ = 0 := by
    rw [← he,R.inner_map_map]
    simp [tangent,NormedSpace.normalize,real_inner_smul_right,inner_sub_right]
  let f := fun t : unitInterval => Real.cos (Real.pi*t.val) • (opposite Y).val +
    Real.sin (Real.pi*t.val) • R (tangent X u)
  have hf (t) : ‖f t‖ = 1 := by
    have e : ‖f t‖ ^ 2 = 1 := by
      unfold f
      rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,orth,
        norm_smul,norm_smul,unitNorm,R.norm_map,show ‖tangent X u‖ = 1 from norm_normalize nz]
      simp only [Real.norm_eq_abs,mul_one,sq_abs,mul_zero,add_zero]
      exact Real.cos_sq_add_sin_sq _
    nlinarith [norm_nonneg (f t)]
  refine ⟨⟨⟨fun t => ⟨f t,mem_sphere_zero_iff_norm.mpr (hf t)⟩,
    (show Continuous f by unfold f; fun_prop).subtype_mk _⟩,
    Subtype.ext ?_,Subtype.ext ?_⟩,fun t => rfl⟩
  · simp [f]
  · simp [f,opposite]

section Transport
variable {X : Type} [TopologicalSpace X] {a b d e : X} {W : Set X}

def Reach (W : Set X) (p : Path a b) (q : Path a d) : Prop :=
  ∃ δ : Path b d, range δ ⊆ W ∧ (p.trans δ).Homotopic q

lemma Reach.symm {p : Path a b} {q : Path a d} (h : Reach W p q) : Reach W q p := by
  obtain ⟨δ,hd,h⟩ := h
  refine ⟨δ.symm,by rwa [Path.symm_range],(h.symm.hcomp (.refl _)).trans ?_⟩
  exact (Path.Homotopic.trans_assoc _ _ _).trans
    (((Path.Homotopic.refl _).hcomp (.trans_symm _)).trans (.trans_refl _))

lemma Reach.trans {p : Path a b} {q : Path a d} {r : Path a e}
    (h : Reach W p q) (k : Reach W q r) : Reach W p r := by
  obtain ⟨δ,hd,h⟩ := h
  obtain ⟨η,he,k⟩ := k
  exact ⟨δ.trans η,by rw [Path.trans_range]; exact union_subset hd he,
    (Path.Homotopic.trans_assoc _ _ _).symm.trans ((h.hcomp (.refl _)).trans k)⟩

lemma Reach.change {p p' : Path a b} {q q' : Path a d}
    (h : Reach W p q) (l : p.Homotopic p') (r : q.Homotopic q') : Reach W p' q' := by
  obtain ⟨δ,hd,h⟩ := h
  exact ⟨δ,hd,(l.symm.hcomp (.refl _)).trans (h.trans r)⟩

lemma Reach.extend (p : Path a b) (δ : Path b d) (hd : range δ ⊆ W) :
    Reach W p (p.trans δ) := ⟨δ,hd,.refl _⟩

lemma slide {Y : Type} [TopologicalSpace Y] {u v : Y} {f g : Y → X}
    (hf : Continuous f) (hg : Continuous g) (p : ∀ y, Path (f y) (g y))
    (hp : Continuous (fun s : Y × unitInterval => p s.1 s.2))
    (α : Path u v) (h : ∀ y, g y ∈ W) :
    Reach W (p u) ((α.map hf).trans (p v)) := by
  let F : (ContinuousMap.mk f hf).Homotopy (ContinuousMap.mk g hg) :=
    ⟨⟨fun t => p t.2 t.1,hp.comp continuous_swap⟩,fun y => (p y).source,fun y => (p y).target⟩
  exact ⟨α.map hg,by rintro _ ⟨t,rfl⟩; exact h (α t),
    (Path.Homotopic.map_trans_evalAt F α).symm⟩

lemma radialFamily {Y : Type} [TopologicalSpace Y] {u v : Y} {g : Y → X}
    (hg : Continuous g) (p : ∀ y, Path a (g y))
    (hp : Continuous (fun s : Y × unitInterval => p s.1 s.2))
    (α : Path u v) (h : ∀ y, g y ∈ W) :
    Reach W (p u) (p v) := by
  have e := slide (continuous_const (y := a)) hg p hp α h
  have eq : α.map (continuous_const (y := a)) = Path.refl a := by ext; rfl
  rw [eq] at e
  exact e.change (.refl _) (.refl_trans _)

lemma traceUnique [T2Space X] (p : Path a b) (inj : Function.Injective p) (q : Path a b)
    (h : range q ⊆ range p) : p.Homotopic q := by
  choose f hf using fun t => h (mem_range_self t)
  have hc : Continuous f := (p.continuous.isClosedEmbedding inj).isEmbedding.isInducing.continuous_iff.mpr
    (by rw [show p ∘ f = q from funext hf]; exact q.continuous)
  have h0 := inj ((hf 0).trans (q.source.trans p.source.symm))
  have h1 := inj ((hf 1).trans (q.target.trans p.target.symm))
  have eq : p.reparam f hc h0 h1 = q := Path.ext (funext hf)
  exact eq ▸ (show p.Homotopic (p.reparam f hc h0 h1) from ⟨.reparam p f hc h0 h1⟩)
end Transport

section Split
variable {X : Type} [TopologicalSpace X] {a b d e : X} {W : Set X}

lemma joinInj (p : Path a b) (q : Path b d) (hp : Function.Injective p)
    (hq : Function.Injective q) (sep : ∀ s t, p s = q t → t = 0) :
    Function.Injective (p.trans q) := by
  intro s t h
  rw [Path.trans_apply,Path.trans_apply] at h
  split_ifs at h with hs ht ht
  · have e := congrArg Subtype.val (hp h)
    apply Subtype.ext
    dsimp at e
    linarith
  · have e := congrArg Subtype.val (sep _ _ h)
    simp at e
    linarith
  · have e := congrArg Subtype.val (sep _ _ h.symm)
    simp at e
    linarith
  · have e := congrArg Subtype.val (hq h)
    apply Subtype.ext
    dsimp at e
    linarith

lemma smallTime (P : unitInterval → Prop) (h : ∀ᶠ t in 𝓝 (0 : unitInterval), P t) :
    ∃ t : unitInterval, 0 < t ∧ ∀ s : unitInterval, s ≤ t → P s := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp h
  let t : unitInterval := ⟨min (ε/2) 1, le_min (by positivity) zero_le_one,min_le_right _ _⟩
  refine ⟨t,show (0:ℝ) < min (ε/2) 1 by positivity,fun s hs => h ?_⟩
  rw [Subtype.dist_eq,Real.dist_eq,show (0:unitInterval).val = 0 from rfl,sub_zero,abs_of_nonneg s.property.1]
  exact lt_of_le_of_lt (show s.val ≤ min (ε/2) 1 from hs) ((min_le_left _ _).trans_lt (half_lt_self hε))

lemma splitStart [T2Space X] (γ : Path a b) (inj : Function.Injective γ)
    (t : unitInterval) (ht : 0 < t) (good : ∀ s, s ≠ 0 → γ s ∈ W)
    (p : Path a d) (hp : ∀ s, p s = γ ⟨t.val*s.val,
       mul_nonneg t.property.1 s.property.1,
       (mul_le_of_le_one_right t.property.1 s.property.2).trans t.property.2⟩) :
    Reach W p γ := by
  have e : d = γ t := p.target.symm.trans ((hp 1).trans
    (congrArg γ (Subtype.ext (mul_one _))))
  let δ := (γ.subpath t 1).cast e γ.target.symm
  have hd : range δ = γ '' Icc t 1 := γ.range_subpath_of_le _ _ t.property.2
  refine ⟨δ,?_,(traceUnique γ inj _ ?_).symm⟩
  · rw [hd]
    rintro _ ⟨s,hs,rfl⟩
    exact good s (ht.trans_le hs.1).ne'
  rw [Path.trans_range,hd]
  refine union_subset ?_ (image_subset_range _ _)
  rintro _ ⟨s,rfl⟩
  exact ⟨_,(hp s).symm⟩

lemma Reach.pre (l : Path e a) {p : Path a b} {q : Path a d}
    (h : Reach W p q) : Reach W (l.trans p) (l.trans q) := by
  obtain ⟨δ,hd,h⟩ := h
  exact ⟨δ,hd,(Path.Homotopic.trans_assoc _ _ _).trans ((Path.Homotopic.refl _).hcomp h)⟩

lemma connect {x : X} (p : Path a b) (q : Path d e) (γ : Path a d) (r : Path a x)
    (h : Reach W p r) (k : Reach W q (γ.symm.trans r)) :
    ∃ δ : Path b e, range δ ⊆ W ∧ δ.Homotopic (p.symm.trans (γ.trans q)) := by
  obtain ⟨l,hl,h⟩ := h
  obtain ⟨s,hs,k⟩ := k
  refine ⟨l.trans s.symm,by rw [Path.trans_range,Path.symm_range]; exact union_subset hl hs,?_⟩
  open Path.Homotopic.Quotient in
    rw [← eq] at h k ⊢
    simp only [mk_trans,mk_symm] at h k ⊢
    have hr := congrArg (trans (mk γ)) k
    simp only [← trans_assoc,trans_symm,refl_trans] at hr
    rw [← hr] at h
    have hh := congrArg (fun z => trans (symm (mk p)) (trans z (symm (mk s)))) h
    simp only [trans_assoc,trans_symm,trans_refl] at hh
    rw [← trans_assoc,symm_trans,refl_trans] at hh
    exact hh
end Split

lemma points (join : ∀ X : S q, Joined (opposite X) X) (X : Fin n → S q) :
    ∃ u : Fin n → S q, Function.Injective u ∧
      ∀ k, ⟪(u k).val,(X k).val⟫_ℝ ∈ Ioo (-1 : ℝ) 0 := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun k => Fin.elim0 k,fun k => Fin.elim0 k⟩
  | succ n ih =>
    obtain ⟨u,hu,hs⟩ := ih (fun k => X k.succ)
    obtain ⟨v,hv,h⟩ := selectPoint (X 0) (join _).somePath (range u) (finite_range _)
    refine ⟨Fin.cons v u,?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp
      · exact fun e => False.elim (hv ⟨_,e.symm⟩)
      · exact fun e => hv ⟨_,e⟩
      · exact fun e => hu e
    · intro k
      cases k using Fin.cases
      · exact h
      · simpa using hs _

open BandArcs
section Collar
variable {A : Datum M q r} (L : BandArcSpec.Collar A)
abbrev High := Ioc (0:ℝ) L.depth
def dep (d : High L) : Depth L := ⟨d.val,d.property.1.le,d.property.2⟩
def half : High L := ⟨L.depth/2,half_pos L.pos,(half_lt_self L.pos).le⟩
def tip (u : S q) (z : S r) (d : High L) := point L u z d.val (dep L d).property
def stem (u : S q) (z : S r) (d : High L) : Path (core A u) (tip L u z d) :=
  (radius A u z).trans (outward L u z (dep L d))

lemma tipCont {Y : Type} [TopologicalSpace Y] {u : Y → S q} {z : Y → S r} {d : Y → High L}
    (hu : Continuous u) (hz : Continuous z) (hd : Continuous d) :
    Continuous (fun y => tip L (u y) (z y) (d y)) :=
  L.germ.patch.1.continuous.comp ((hu.prodMk hz).prodMk (hd.subtype_val.subtype_mk _))

lemma stemCont {Y : Type} [TopologicalSpace Y] {u : Y → S q} {z : Y → S r} {d : Y → High L}
    (hu : Continuous u) (hz : Continuous z) (hd : Continuous d) :
    Continuous (fun t : Y × unitInterval => stem L (u t.1) (z t.1) (d t.1) t.2) := by
  refine Path.trans_continuous_family (fun y => radius A (u y) (z y)) ?_
    (fun y => outward L (u y) (z y) (dep L (d y))) ?_
  · exact A.embedding.continuous.comp ((hu.comp continuous_fst).prodMk
      ((continuous_snd.subtype_val.smul ((hz.comp continuous_fst).subtype_val)).subtype_mk _))
  exact L.germ.patch.1.continuous.comp
    (((hu.prodMk hz).comp continuous_fst).prodMk
      (((hd.comp continuous_fst).subtype_val.mul continuous_snd.subtype_val).subtype_mk _))

lemma stemInj (u : S q) (z : S r) (d : High L) : Function.Injective (stem L u z d) := by
  apply joinInj
  · intro s t e
    have h := congrArg (fun p : Foot q r => ‖p.2.val‖) (A.embedding.injective e)
    change ‖s.val • z.val‖ = ‖t.val • z.val‖ at h
    rw [norm_smul,norm_smul,unitNorm,mul_one,mul_one,Real.norm_of_nonneg s.property.1,
      Real.norm_of_nonneg t.property.1] at h
    exact Subtype.ext h
  · intro s t e
    exact Subtype.ext (mul_left_cancel₀ d.property.1.ne' (pointInj L e).2.2)
  intro s t e
  by_contra hn
  have pos : 0 < t.val := lt_of_le_of_ne t.property.1 (fun h => hn (Subtype.ext h.symm))
  exact (L.strip (u,z) (coord L (d.val*t.val)
    ⟨mul_nonneg d.property.1.le t.property.1,
      (mul_le_of_le_one_right d.property.1.le t.property.2).trans d.property.2⟩)
    (mul_pos d.property.1 pos) ((mul_le_of_le_one_right d.property.1.le t.property.2).trans
      d.property.2)).2 ⟨(u,diskPoint z s),e⟩

lemma returnPath (u : S q) (z : S r) (d : High L)
    (h : Path (tip L u z d) (core A u))
    (hh : ∀ t, (∃ s ∈ Icc (0 : ℝ) d.val, Radial L u z s (h t)) ∨
       ∃ a : unitInterval, ∃ b : D r, b.val = a.val • z.val ∧ h t = A.a (u,b)) :
    (stem L u z d).Homotopic h.symm := by
  apply traceUnique _ (stemInj L u z d)
  rw [Path.symm_range,stem,Path.trans_range]
  rintro _ ⟨t,rfl⟩
  rcases hh t with ⟨s,hs,w,hw,e⟩|⟨a,b,hb,e⟩
  · let l : unitInterval := ⟨s/d.val,div_nonneg hs.1 d.property.1.le,
      (div_le_one d.property.1).mpr hs.2⟩
    refine .inr ⟨l,Eq.trans ?_ e.symm⟩
    exact congrArg (fun w => slice L z w u) (Subtype.ext
      (show d.val * (s/d.val) = w.val by rw [hw,mul_div_cancel₀ _ d.property.1.ne']))
  · exact .inl ⟨a,(congrArg (fun c => A.a (u,c)) (show diskPoint z a = b from
      Subtype.ext hb.symm)).trans e.symm⟩
end Collar

set_option maxHeartbeats 400000
section Exterior
variable {A : Datum M q r} (L : BandArcSpec.Collar A) {W : Set M}
  (free : ∀ u z d, tip L u z d ∈ W)
include free

lemma sourceMove {X u : S q} (α : Path X u) (z : S r) (d : High L) :
    Reach W (stem L X z d) ((toRim (A := A) α z).trans (outward L u z (dep L d))) := by
  have h := slide (show Continuous (core A) from
    A.embedding.continuous.comp (continuous_id.prodMk continuous_const))
    (tipCont L continuous_id (continuous_const (y := z)) (continuous_const (y := d)))
    (fun y => stem L y z d) (stemCont L (u := id) (z := fun _ => z) (d := fun _ => d) continuous_id continuous_const continuous_const) α
    (fun y => free y z d)
  exact h.change (.refl _) (Path.Homotopic.trans_assoc _ _ _).symm

lemma heightMove (X : S q) (z w : S r) (d e : High L) (hr : 1 ≤ r) :
    Reach W (stem L X z d) (stem L X w e) := by
  have hj := ((convex_Ioc (0:ℝ) L.depth).isPathConnected ⟨d,d.property⟩).joinedIn
    _ d.property _ e.property
  exact (radialFamily (tipCont L (u := fun _ => X) (z := id) (d := fun _ => d) continuous_const continuous_id continuous_const)
    (fun y => stem L X y d) (stemCont L (u := fun _ => X) (z := id) (d := fun _ => d) continuous_const continuous_id continuous_const)
    (sphereJoined hr z w).somePath (fun y => free X y d)).trans
    (radialFamily (tipCont L (u := fun _ => X) (z := fun _ => w) (d := id) continuous_const continuous_const continuous_id)
      (fun y => stem L X w y) (stemCont L (u := fun _ => X) (z := fun _ => w) (d := id) continuous_const continuous_const continuous_id)
      hj.joined_subtype.somePath (fun y => free X w y))

lemma targetMove {v Y : S q} (β : Path v Y) (z : S r) (d : High L) :
    Reach W (stem L Y z d) (back L β z (dep L d)).symm := by
  unfold back
  rw [Path.trans_symm,inward,Path.symm_symm]
  refine Reach.extend _ _ ?_
  rw [Path.symm_range]
  rintro _ ⟨s,rfl⟩
  exact free (β s) z d

lemma oldStart {X u : S q} (α : Path X u) (z : S r) {b : M}
    (γ : Path (A.a (u,edge z)) b) (inj : Function.Injective γ)
    (good : ∀ s, s ≠ 0 → γ s ∈ W)
    (start : ∃ a : ℝ, 0 < a ∧ ∀ᶠ t in 𝓝 (0 : unitInterval), Radial L u z (a*t.val) (γ t)) :
    ∃ d, Reach W (stem L X z d) ((toRim (A := A) α z).trans γ) := by
  obtain ⟨a,ha,hs⟩ := start
  have he : ∀ᶠ s in 𝓝 (0 : unitInterval), a*s.val < L.depth :=
    (isOpen_lt (continuous_const.mul continuous_subtype_val) continuous_const).eventually_mem
      (by simpa using L.pos)
  obtain ⟨t,ht,h⟩ := smallTime _ (hs.and he)
  let d : High L := ⟨a*t.val,mul_pos ha ht,(h t le_rfl).2.le⟩
  refine ⟨d,(sourceMove L free α z d).trans (Reach.pre _ (splitStart γ inj t ht good _ ?_))⟩
  intro s
  let l : unitInterval := ⟨t.val*s.val,mul_nonneg t.property.1 s.property.1,
    (mul_le_of_le_one_right t.property.1 s.property.2).trans t.property.2⟩
  obtain ⟨w,hw,e⟩ := (h l (mul_le_of_le_one_right t.property.1 s.property.2)).1
  refine Eq.trans ?_ e.symm
  exact congrArg (fun w => slice L z w u) (Subtype.ext
    (show a*t.val*s.val = w.val from (mul_assoc _ _ _).trans hw.symm))
end Exterior

section Family
variable {ι : Type} {F : ι → Datum M q r} (B : Regions F)

def outside : Set M := {p | ∀ i, p ∉ range (F i).a}

lemma tipFree (a : ι) (u : S q) (z : S r) (d : High (B.C a)) :
    tip (B.C a) u z d ∈ outside (F := F) := by
  intro b h
  have e := (B.C a).strip (u,z) (coord _ _ (dep _ d).property) d.property.1 d.property.2
  have eq : a = b := B.index e.1 ((B.C b).inside h) rfl
  subst b
  exact e.2 h

end Family

lemma targetCancel {X : Type} [TopologicalSpace X] {a b c : X}
    (p : Path a b) (q : Path b c) (γ : Path a c) (h : (p.trans q).Homotopic γ) :
    q.symm.Homotopic (γ.symm.trans p) := by
  apply Path.Homotopic.symm
  apply (h.symm.symm₂.hcomp (.refl _)).trans
  rw [Path.trans_symm]
  exact (.trans (.trans_assoc _ _ _) (.trans (.hcomp (.refl _) (.symm_trans _)) (.trans_refl _)))

section Mid
variable {c : BandArcSpec.Interval} {T : I → Datum M q r} {A : J → Datum M q r}
  {F : K → Datum M q r} {i : Fin n → I} {j : Fin n → J} {x : J → S q} {y : I → S q}
  {γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k)))}
  (H : BandArcSpec.System c T A F i j x y γ)

def regions : Regions (Sum.elim T (Sum.elim A F)) := ⟨H.L,H.separated⟩

lemma srcPath {ι : Type} {G : ι → Datum M q r} (B : Regions G)
    (a : ι) {X u : S q} (α : Path X u) (z : S r) :
    ((toRim (A := G a) α z).cast rfl (B.srcBase a u z)).trans (B.src a u z).path =
    (toRim (A := G a) α z).trans (outward (B.C a) u z (dep _ (half _))) := by
  ext t
  rw [Path.trans_apply,Path.trans_apply]
  split
  · rfl
  · apply congrArg (fun w => slice (B.C a) z w u)
    apply Subtype.ext
    simp [Regions.src,Regions.inner,Regions.ray,Ray.height,coord,dep,half]

set_option maxHeartbeats 900000 in
lemma middlePath (hr : 1 ≤ r) (k : Fin n) {u v : S q}
    (α : Path (x (j k)) u) (β : Path v (y (i k))) :
    let a : I ⊕ J ⊕ K := .inr (.inl (j k))
    let b : I ⊕ J ⊕ K := .inl (i k)
    let P := (regions H).src a u (H.z k)
    let p := (toRim (A := A (j k)) α (H.z k)).cast rfl ((regions H).srcBase a u (H.z k))
    let g := back (H.L b) β (H.z k) (dep _ (half _))
    ∃ δ : Path P.tip (tip (H.L b) v (H.z k) (half _)),
      range δ ⊆ outside (F := Sum.elim T (Sum.elim A F)) ∧
      δ.Homotopic ((p.trans P.path).symm.trans ((γ k).trans g.symm)) := by
  intro a b P p g
  let B := regions H
  obtain ⟨α₀,β₀,p₀,h,hp,hh,hom⟩ := H.marked k
  have ep : p₀ = radius (A (j k)) (H.u k) (H.w k) := Path.ext (funext hp)
  subst p₀
  have inj : Function.Injective (H.arc k) := by
    intro t s e
    have eq : (⟨k,t⟩ : Σ _ : Fin n, unitInterval) = ⟨k,s⟩ := H.joint e
    exact congrArg (fun x => x.2) eq
  obtain ⟨d,hd⟩ := oldStart (H.L a) (tipFree B a) α₀ (H.w k) (H.arc k) inj
    (H.clear k) (H.start k)
  let r₀ := (toRim (A := A (j k)) α₀ (H.w k)).trans (H.arc k)
  apply connect (p.trans P.path) g.symm (γ k) r₀
  · dsimp only [p,P]
    erw [srcPath B a α (H.z k)]
    exact (sourceMove (H.L a) (tipFree B a) α (H.z k) (half _)).symm.trans
      ((heightMove (H.L a) (tipFree B a) _ _ _ _ d hr).trans hd)
  let l : High (H.L b) := ⟨(H.d k).val,(H.small k).1,(H.small k).2.le⟩
  have ret := returnPath (H.L b) (y (i k)) (H.z k) l h hh
  refine (targetMove (H.L b) (tipFree B b) β (H.z k) (half _)).symm.trans
    ((heightMove (H.L b) (tipFree B b) _ _ _ _ l hr).trans
      ((targetMove (H.L b) (tipFree B b) β₀ (H.z k) l).change (.refl _) ?_))
  refine Path.Homotopic.trans ?_ (targetCancel r₀ _ _ hom)
  unfold back
  rw [Path.trans_symm,Path.trans_symm,inward,Path.symm_symm]
  exact ret.hcomp (.refl _)
end Mid

section Prescribed
open BandTubes
set_option maxHeartbeats 800000
variable {c : BandArcSpec.Interval} {T : I → Datum M q r} {A : J → Datum M q r}
  {F : K → Datum M q r} {i : Fin n → I} {j : Fin n → J} {x : J → S q} {y : I → S q}
  {γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k)))}
  (H : BandArcSpec.System c T A F i j x y γ)

/-- Only the angular chart needs adjustment to extend these prescribed disk charts. -/
lemma fixedGerm (cl : ClosedSpace M) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (k : Fin n) (s : ℤˣ) (R : Orth q) (move : R (H.u k).val = (H.v k).val)
    (sign : LinearMap.det R.toLinearEquiv.toLinearMap = -(s.val : ℝ)) :
    ∃ g : ProductGerm H k s, g.change = R := by
  obtain ⟨a,ha,start⟩ := H.start k
  obtain ⟨b,hb,finish⟩ := H.finish k
  let L := H.L (.inr (.inl (j k)))
  let N := H.L (.inl (i k))
  let left := centered (H.u k)
  let right := turned left R move
  let src := centered (H.w k)
  let dst := centered (H.z k)
  let h := fun t : ℝ => a*t
  let l := fun t : ℝ => (H.d k).val + b*(1-t)
  obtain ⟨f,hf,ef⟩ := radialEnd L left src 0 h (fun t => t/a) (by unfold h; fun_prop)
    (by fun_prop) (fun t => mul_div_cancel_left₀ t ha.ne')
    (by simp [h,L.germ.small.1])
  obtain ⟨g,hg,eg⟩ := radialEnd N right dst 1 l (fun t => 1-(t-(H.d k).val)/b)
    (by unfold l; fun_prop) (by fun_prop)
    (by intro t; simp [l,mul_div_cancel_left₀ _ hb.ne'])
    (by simp [l])
  let arc := (H.arc k : unitInterval → M)
  obtain ⟨w,P,reg,el,er⟩ := whole (α := arc ∘ clip) cl hq hr
    (endGood L left src 0 h arc f start hf ef)
    (endGood N right dst 1 l arc g finish hg eg)
    (interiorChart cl (A (j k)).dim c arc (H.smooth k))
  let E : Ends H k s := ⟨left,right,src,rechart dst P,R,sign,
    Eventually.of_forall (fun _ => rfl),a,b,ha,hb⟩
  have near (t : unitInterval) := nearRegular (show Regular M w (line q r t) from
    (reg t.val t.property).2)
  refine ⟨⟨E,w,fun t => (reg _ t.property).1.trans (congrArg arc (clip_val t)),
    fun t => (near t).2,fun t => (near t).1,?_,?_⟩,rfl⟩
  · filter_upwards [el,ef] with z eq hz
    rw [eq]
    exact hz
  · have ct := (changeAngle q P).continuous.continuousAt (x := atTime q r 1) |>.tendsto
    rw [angleFix] at ct
    filter_upwards [er,ct.eventually eg] with z eq hz
    rw [eq]
    exact hz

lemma fixedSystem [Finite I] [Finite J] [Finite K] [CompactSpace M]
    (ε : Fin n → ℤˣ) (g : ∀ k, ProductGerm H k (ε k)) :
    ∃ D : BandTubeSpec.System H ε, ∀ k, (D.ends k).change = (g k).change := by
  have pair : Pairwise (Disjoint on fun k => range (H.arc k)) := by
    intro k l h
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,e⟩
    exact h (congrArg Sigma.fst (H.joint (a₁ := ⟨k,s⟩) (a₂ := ⟨l,t⟩) e.symm))
  obtain ⟨U,hu,sep⟩ := neighborhoods _ (fun k => isCompact_range (H.arc k).continuous) pair
  have into (k) : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z ∈ box q r δ, (g k).f z ∈ U k := by
    apply smallBox
    intro t
    apply ((g k).reg t).self_of_nhds.1.continuousAt
    exact (hu k).1.mem_nhds (by rw [(g k).axis]; exact (hu k).2 (mem_range_self _))
  obtain ⟨δ,small,good⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (show (0:ℝ) < 1/3 by norm_num))).and
    (eventually_all.mpr (fun k => (into k).and ((smallBox (g k).reg).and
      ((injectiveBox (g k)).and ((matchesBox (g k)).and (clearBox (g k)))))))).exists
  refine ⟨⟨δ,small,fun k => (g k).toEnds,fun k => (g k).f,fun k => (g k).axis,
    fun k z hz => ((good k).2.1 z hz).1.contMDiffWithinAt,fun k z hz => ((good k).2.1 z hz).2,
    fun k => (good k).2.2.1,?_,fun k => (good k).2.2.2.1,fun k => (good k).2.2.2.2⟩,
    fun _ => rfl⟩
  intro k l h
  apply (sep h).mono
  · rintro _ ⟨z,hz,rfl⟩
    exact subset_closure ((good k).1 z hz)
  · rintro _ ⟨z,hz,rfl⟩
    exact subset_closure ((good l).1 z hz)
end Prescribed

lemma choosePatches (X : Fin n → S q) (hq : 1 ≤ q) :
    ∃ (u : Fin n → S q) (U : Fin n → Set (S q)),
      (∀ k, ⟪(u k).val,(X k).val⟫_ℝ ∈ Ioo (-1 : ℝ) 0) ∧
      (∀ k, IsOpen (U k) ∧ u k ∈ U k ∧ X k ∉ closure (U k)) ∧
      Pairwise (Disjoint on fun k => closure (U k)) := by
  obtain ⟨u,inj,h⟩ := points (fun X => sphereJoined hq _ _) X
  obtain ⟨U,hU,dis⟩ := neighborhoods (fun k => {u k}) (fun _ => isCompact_singleton)
    (fun _ _ e => disjoint_singleton.mpr (inj.ne e))
  have ne (k) : u k ≠ X k := by
    intro e
    have a := (h k).2
    rw [e,self] at a
    norm_num at a
  choose W op mem sub using fun k => isCompact_singleton.exists_isOpen_closure_subset
    (((hU k).1.inter (isClosed_singleton (x := X k)).isOpen_compl).mem_nhdsSet.mpr
      (singleton_subset_iff.mpr ⟨(hU k).2 (mem_singleton _),ne k⟩))
  exact ⟨u,W,h,fun k => ⟨op k,mem k (mem_singleton _),fun e => (sub k e).2 rfl⟩,
    fun k l e => (dis e).mono (fun _ a => subset_closure (sub k a).1)
      (fun _ a => subset_closure (sub l a).1)⟩

lemma joinOutside {ι : Type} [Finite ι] {G : ι → Datum M q r} (B : Regions G)
    (c : BandArcSpec.Interval) (cl : ClosedSpace M) (dim : 5 ≤ M.dim)
    (a b : Fin n → ι) (u v : Fin n → S q) (z : Fin n → S r)
    (ab : ∀ k l, a k ≠ b l) (hz : Function.Injective z) (δ : B.Mid a b u v z)
    (clear : ∀ k, range (δ k) ⊆ outside (F := G)) :
    ∃ d : B.Short b, Nonempty (B.Final c a b u v z δ d) := by
  let C := ⋃ k, range (δ k)
  have closed : IsClosed C := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (δ k).continuous).isClosed
  have avoid (l) : Disjoint C (range (G (b l)).a) := by
    apply Set.disjoint_left.mpr
    intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact clear k hk (b l)
  choose f hf gap using fun l => shallow (B.C (b l)) C closed (avoid l)
  let d : B.Short b := fun k => ⟨f k,hf k⟩
  refine ⟨d,BandArcs.join c cl dim (B.finalSeparate a b u v z ab hz d) δ _
    (B.freeOpen b z d) (B.freeLeft a b u z ab d) (B.freeRight b v z hz d) ?_⟩
  intro k t
  constructor
  · exact fun h => (mem_iUnion.mp h).elim (fun j hj => clear k (mem_range_self t) j hj)
  · intro h
    obtain ⟨l,hl⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (gap l (z l)) (mem_iUnion.mpr ⟨k,mem_range_self t⟩) hl

open BandTubes
set_option maxHeartbeats 2000000 in
theorem result : MeridianSpec.result := by
  intro M q r cl _ dim hq hr I J K _ _ _ T A F family _ n i j x y γ ε c H _
  let : CompactSpace M := cl.1
  let := sphereInfinite hq
  let X := fun k => x (j k)
  let Y := fun k => y (i k)
  obtain ⟨u,U,angle,patches,dis⟩ := choosePatches X hq
  let v := fun k => opposite (Y k)
  have away (k) : v k ≠ Y k := by
    intro e
    have h := congrArg (fun z : S q => ⟪z.val,(Y k).val⟫_ℝ) e
    norm_num [v,opposite,inner_neg_left] at h
  choose R move sign using fun k => (show ∃ R : Orth q, R (u k).val = (v k).val ∧
    LinearMap.det R.toLinearEquiv.toLinearMap = -((ε k).val : ℝ) from signedMove (u k) (v k) (ε k))
  choose α hα using fun k => segmentPath (X k) (u k) (angle k)
  choose β hβ using fun k => semicircle (X k) (u k) (Y k) (angle k) (R k) (move k)
  let B := regions H
  let a : Fin n → I ⊕ J ⊕ K := fun k => .inr (.inl (j k))
  let b : Fin n → I ⊕ J ⊕ K := fun k => .inl (i k)
  have ab : ∀ k l, a k ≠ b l := fun k l => by simp [a,b]
  let z := H.z
  choose δ clear hom using fun k => middlePath H hr k (α k) (β k)
  obtain ⟨d,⟨J'⟩⟩ := joinOutside B c cl dim a b u v z ab H.distinct δ clear
  let P := B.leftRay a u z
  let Q := B.rightRay b v z d
  have e (k) : (P k).base = (A (j k)).a (u k,edge (z k)) := B.srcBase _ _ _
  let low := fun k => (⟨(d k).val,(d k).property.1.le,(B.shortBound b d k).le⟩ :
    Depth (B.C (b k)))
  let rim := fun k => toRim (A := A (j k)) (α k) (z k)
  let ret := fun k => back (B.C (b k)) (β k) (z k) (low k)
  let arc := fun k => (J'.path k).cast (e k).symm rfl
  have mark (k) : (((rim k).trans (arc k)).trans (ret k)).Homotopic (γ k) :=
    changeStart (e k) (rim k) (J'.path k) (ret k) (γ k)
      (through (P := P k) (Q := Q k) ((rim k).cast rfl (e k)) (ret k)
        (back (B.C (b k)) (β k) (z k) (dep _ (half _))) (γ k) (δ k) (J'.path k)
        (J'.hom k) (hom k) (backSlide (Q k) (β k)))
  let G : BandArcSpec.System c T A F i j x y γ :=
    ⟨B.C,B.sep,u,U,patches,dis,v,away,z,H.distinct,z,
      fun k => coord (B.C (b k)) _ (low k).property,
      fun k => ⟨(d k).property.1,B.shortBound b d k⟩,
      arc,J'.sm,J'.inj,B.clear c J',B.caps c ab H.distinct J',
      fun k => startCoord (P := P k) (Q := Q k) (δ k) _ (J'.agree k) rfl,
      fun k => endCoord (P := P k) (Q := Q k) (δ k) _ (J'.agree k),
      fun k => ⟨α k,β k,radius (A (j k)) (u k) (z k),inward (B.C (b k)) (Y k) (z k) (low k),
        fun _ => rfl,inwardSpec (B.C (b k)) (Y k) (z k) (low k),mark k⟩⟩
  choose g hg using fun k => fixedGerm G cl hq hr k (ε k) (R k) (move k) (sign k)
  obtain ⟨D',hD⟩ := fixedSystem G ε g
  refine ⟨G,D',fun k => ?_⟩
  unfold Marked
  rw [hD k,hg k]
  exact ⟨rfl,angle k,move k,α k,β k,radius (A (j k)) (u k) (z k),
    inward (B.C (b k)) (Y k) (z k) (low k),hα k,hβ k,fun _ => rfl,
    inwardSpec (B.C (b k)) (Y k) (z k) (low k),mark k⟩

end IndexGeometry.TOP08.BandMeridians
