import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BirthCylinder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideMorse
noncomputable section
namespace IndexGeometry.TOP08.TestMarkedBirth
open JointTopology HandleData MorseData SideMorse Crossing Set Filter Topology
universe u
variable {d k : ℕ} {C : Region.{u} d} {H : Height C} {a b : ℝ}
namespace Exterior
open SideMorse.Trace SideMorse.Transport SmoothManifolds QuadraticData
variable {q : ℕ} {s δ : ℝ} {B : Trace.Core H a b k q s} {m : C.W.X → ℝ → C.W.X}

/-- A reversible time step. Only starting points in the exterior and
destinations in the given slab have to satisfy these conditions. -/
structure Step (B : Trace.Core H a b k q s) (δ : ℝ) (m : C.W.X → ℝ → C.W.X) : Prop where
  stay : ∀ x, m x (H.h x) = x
  move : ∀ x ∈ B.outside, ∀ t ∈ Icc a b, near δ (H.h x) t →
    m x t ∈ B.outside ∧ H.h (m x t) = t ∧ m (m x t) (H.h x) = x
  cont : ∀ {Y : Type u} [TopologicalSpace Y] (g : Y → C.W.X) (t : Y → ℝ) (z : Y),
    ContinuousAt g z → ContinuousAt t z →
    (∀ y, g y ∈ B.outside) → (∀ y, t y ∈ Icc a b) →
    (∀ y, near δ (H.h (g y)) (t y)) → ContinuousAt (fun y => m (g y) (t y)) z
  plot : ∀ {n} {S : Set (ModelData.Euclidean n)} (g : S → C.W.X) (t : S → ℝ) (z : S),
    charts C.W.smooth S g z → ambient id S t z →
    (∀ y, g y ∈ B.outside) → (∀ y, t y ∈ Icc a b) →
    (∀ y, near δ (H.h (g y)) (t y)) → charts C.W.smooth S (fun y => m (g y) (t y)) z

theorem halves {x t : ℝ} (hx : x ∈ Icc a b) (ht : t ∈ Icc a b) (h : near (2*δ) x t) :
    half x t ∈ Icc a b ∧ near δ x (half x t) ∧ near δ (half x t) t := by
  simp only [mem_Icc,near,half] at *
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith

theorem halfPlot {n} {S : Set (ModelData.Euclidean n)} {g : S → ℝ} {t : S → ℝ} {z : S}
    (hg : ambient id S g z) (ht : ambient id S t z) :
    ambient id S (fun x => half (g x) (t x)) z := by
  obtain ⟨U,o,p,F,h,e⟩ := hg
  obtain ⟨V,l,q,G,j,i⟩ := ht
  exact ⟨U ∩ V,o.inter l,⟨p,q⟩,fun x => half (F x) (G x),
    ((h.mono inter_subset_left).add (j.mono inter_subset_right)).div_const _,
    (e.and i).mono fun _ a => congrArg₂ half a.1 a.2⟩

theorem Step.twice (D : Step B δ m) : Step B (2*δ) (double H.h m) := by
  have mid (x) (hx : x ∈ B.outside) (t) (ht : t ∈ Icc a b) (n : near (2*δ) (H.h x) t) :=
    D.move x hx _ (halves hx.1 ht n).1 (halves hx.1 ht n).2.1
  have nd (x) (hx : x ∈ B.outside) (t) (ht : t ∈ Icc a b) (n : near (2*δ) (H.h x) t) :
      near δ (H.h (m x (half (H.h x) t))) t := by
    rw [(mid x hx t ht n).2.1]
    exact (halves hx.1 ht n).2.2
  constructor
  · intro x
    rw [double,show half (H.h x) (H.h x) = H.h x by unfold half; ring,D.stay,D.stay]
  · intro x hx t ht n
    obtain ⟨o,e,i⟩ := mid x hx t ht n
    obtain ⟨l,p,q⟩ := D.move _ o _ ht (nd x hx t ht n)
    refine ⟨l,p,?_⟩
    rw [e] at q
    unfold double
    rw [p,show half t (H.h x) = half (H.h x) t by unfold half; ring,q,i]
  · intro Y _ g t z hg ht og ot n
    have c : ContinuousAt (fun y => half (H.h (g y)) (t y)) z :=
      (((RegularSlab.scalarContinuous H.morse.1).continuousAt.comp hg).add ht).div_const _
    exact D.cont _ t z (D.cont g _ z hg c og (fun y => (halves (og y).1 (ot y) (n y)).1)
      (fun y => (halves (og y).1 (ot y) (n y)).2.1)) ht
      (fun y => (mid _ (og y) _ (ot y) (n y)).1) ot (fun y => nd _ (og y) _ (ot y) (n y))
  · intro n S g t z hg ht og ot near'
    have c := halfPlot (RegularSlab.scalarPlot H.morse.1 hg) ht
    exact D.plot _ t z (D.plot g _ z hg c og (fun y => (halves (og y).1 (ot y) (near' y)).1)
      (fun y => (halves (og y).1 (ot y) (near' y)).2.1)) ht
      (fun y => (mid _ (og y) _ (ot y) (near' y)).1) ot (fun y => nd _ (og y) _ (ot y) (near' y))

theorem Step.extend (D : Step B δ m) (hδ : 0 < δ) :
    ∃ n : ℕ, b-a < 2^n*δ ∧ Step B (2^n*δ) (repeatMove H.h m n) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((b-a)/δ) (by norm_num : (1:ℝ) < 2)
  refine ⟨n,(div_lt_iff₀ hδ).mp hn,?_⟩
  clear hn
  induction n with
  | zero => simpa [repeatMove]
  | succ n ih => rw [pow_succ',mul_assoc]; exact ih.twice

theorem follow (n : ℕ) (l : ℝ → C.W.X)
    (height : ∀ t ∈ Icc a b, H.h (l t) = t)
    (move : ∀ t ∈ Icc a b, ∀ v ∈ Icc a b, m (l t) v = l v)
    (t) (ht : t ∈ Icc a b) (v) (hv : v ∈ Icc a b) :
    repeatMove H.h m n (l t) v = l v := by
  induction n generalizing t v with
  | zero => exact move t ht v hv
  | succ n ih =>
    have hm : half t v ∈ Icc a b := by
      unfold half
      constructor <;> linarith [ht.1,ht.2,hv.1,hv.2]
    rw [repeatMove,double,height t ht,ih _ ht _ hm,ih _ hm _ hv]


/-- A connected path in the slab cannot enter the open interior of the
block without meeting its closed rim. -/
theorem noEntry (B : Trace.Core H a b k q s) {U Y : Set C.W.X}
    (op : IsOpen U) (cut : U ∩ slab H.h a b = B.inner '' {z | QuadraticData.r z.val < s})
    (conn : IsPreconnected Y) (sub : Y ⊆ slab H.h a b)
    (hit : (Y ∩ (range B.inner)ᶜ).Nonempty)
    (avoid : ∀ z, B.inner z ∈ Y → QuadraticData.r z.val ≠ s) : Y ⊆ B.outside := by
  letI := C.W.smooth.topologicalManifold.hausdorff
  letI := isCompact_iff_compactSpace.mp (Quadratic.compactBlock k q s)
  have cl := (isCompact_range B.emb.continuous).isClosed
  have cover : Y ⊆ (range B.inner)ᶜ ∪ U := by
    intro x hx
    by_cases h : x ∈ range B.inner
    · obtain ⟨z,rfl⟩ := h
      have i : B.inner z ∈ B.inner '' {w | QuadraticData.r w.val < s} :=
        ⟨z,lt_of_le_of_ne z.property.2 (avoid z hx),rfl⟩
      exact .inr ((cut.symm ▸ i : B.inner z ∈ U ∩ slab H.h a b).1)
    exact .inl h
  intro x hx
  refine ⟨sub hx,?_⟩
  rw [← cut]
  intro h
  obtain ⟨y,hy,ext,int⟩ := conn _ _ cl.isOpen_compl op cover hit ⟨x,hx,h.1⟩
  exact ext (image_subset_range _ _ (show y ∈ B.inner '' {z | QuadraticData.r z.val < s} by
    rw [← cut]; exact ⟨int,sub hy⟩))

theorem shortStep (D : Trace.Radial.Travel H) (B : Trace.Core H a b k q s)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hd : 0 < δ)
    (win : ∀ x ∈ B.outside, Transport.Window C H.h D.m δ x)
    {U : Set C.W.X} (op : IsOpen U)
    (cut : U ∩ slab H.h a b = B.inner '' {z | QuadraticData.r z.val < s})
    (track : ∀ z : block k q s, QuadraticData.r z.val = s → ∀ t ∈ Icc a b,
      ∃ w : block k q s, QuadraticData.r w.val = s ∧ D.m (B.inner z) t = B.inner w) : Step B δ D.m := by
  have unit := Icc_subset_Icc ha hb
  refine ⟨D.stay,?_,?_,?_⟩
  · intro x hx t ht n
    have W := win x hx
    have inv (v) (hv : v ∈ Icc a b) (hv' : near δ (H.h x) v) :
        D.m (D.m x v) (H.h x) = x :=
      (W.comp v (unit hv) _ (H.bounds x) hv' (by constructor <;> linarith)
        ⟨hv'.2,hv'.1⟩).trans (D.stay x)
    have tm := W.time _ (unit ht) n
    refine ⟨?_,tm,inv t ht n⟩
    by_cases inB : x ∈ range B.inner
    · obtain ⟨z,ez⟩ := inB
      have eq := le_antisymm z.property.2 (le_of_not_gt fun i => hx.2 ⟨z,i,ez⟩)
      obtain ⟨w,hw,e⟩ := track _ eq t ht
      rw [ez] at e
      refine ⟨show H.h (D.m x t) ∈ Icc a b by rwa [tm],?_⟩
      rintro ⟨v,hv,f⟩
      exact hw.not_lt ((B.emb.injective (f.trans e)) ▸ (show QuadraticData.r v.val < s from hv))
    let S := Icc a b ∩ Ioo (H.h x - δ) (H.h x + δ)
    have inside (v : S) : near δ (H.h x) v.val := by
      constructor <;> linarith [v.property.2.1,v.property.2.2]
    let path : S → C.W.X := fun v => D.m x v.val
    have cp : Continuous path := by
      have c : Continuous (fun z : C.W.X × S => D.m x z.2.val) :=
        continuous_iff_continuousAt.mpr fun z => W.cont (fun _ => x) (fun y => y.2.val)
          z rfl continuousAt_const (by fun_prop)
          (Eventually.of_forall fun y => unit y.2.property.1) (inside z.2)
      exact c.comp (show Continuous (fun v : S => (x,v)) by fun_prop)
    letI : PreconnectedSpace S := Subtype.preconnectedSpace
      ((convex_Icc a b).inter (convex_Ioo _ _)).isPreconnected
    have h0 : H.h x ∈ S := ⟨hx.1,by constructor <;> linarith⟩
    refine noEntry B op cut (isPreconnected_range cp) ?_
      ⟨x,⟨⟨_,h0⟩,D.stay x⟩,inB⟩ ?_ ⟨⟨t,ht,by constructor <;> linarith [n.1,n.2]⟩,rfl⟩
    · rintro _ ⟨v,rfl⟩
      change H.h (D.m x v.val) ∈ Icc a b
      rw [W.time _ (unit v.property.1) (inside v)]
      exact v.property.1
    rintro z ⟨v,ev⟩ hz
    obtain ⟨w,_,e⟩ := track z hz _ hx.1
    change D.m x v.val = B.inner z at ev
    rw [← ev,inv _ v.property.1 (inside v)] at e
    exact inB ⟨w,e.symm⟩
  · intro Y _ g t z hg ht og ot h
    exact (win _ (og z)).cont g t z rfl hg ht (Eventually.of_forall fun y => unit (ot y)) (h z)
  · intro n S g t z hg ht og ot h
    exact (win _ (og z)).plot g t z rfl hg ht (Eventually.of_forall fun y => unit (ot y)) (h z)


theorem sideMoves (D : Trace.Radial.Travel H) (n : ℕ) :
    ∃ w : Radius, ∀ p : C.S.X × Radius, p.2.val < w.val → ∀ i j : unitInterval,
      repeatMove H.h D.m n (C.side (p,i)) j.val = C.side (p,j) := by
  obtain ⟨w,h⟩ := D.side
  refine ⟨min w H.width,?_⟩
  intro p hp i j
  obtain ⟨l,r⟩ := lt_min_iff.mp (show p.2.val < min w.val H.width.val from hp)
  induction n generalizing i j with
  | zero => exact h (p,i) l j
  | succ n ih =>
    let u : unitInterval := ⟨half i.val j.val,by
      unfold half
      constructor <;> linarith [i.property.1,i.property.2,j.property.1,j.property.2]⟩
    rw [repeatMove,double,(H.side p r i).1,ih i u,ih u j]

theorem Step.cylinder (D : Step B δ m) (hab : a < b) (big : b-a < δ)
    (along : ∀ (u : Rim k q) (t : Icc a b) (z : block k q s),
      z.val = recover (dirs u,2*(t.val-a)/(b-a)-1,s) →
      m (B.foot (rim u)) t.val = B.inner z)
    (side : ∃ w : Radius, ∀ p : C.S.X × Radius, p.2.val < w.val → ∀ i j : unitInterval,
      m (C.side (p,i)) j.val = C.side (p,j)) : Nonempty (Trace.Cylinder B) := by
  have n (x) (hx : x ∈ B.outside) (t) (ht : t ∈ Icc a b) : near δ (H.h x) t := by
    constructor <;> linarith [hx.1.1,hx.1.2,ht.1,ht.2]
  have step (x) (hx : x ∈ B.outside) (t) (ht : t ∈ Icc a b) := D.move x hx t ht (n x hx t ht)
  have base (w : ↥B.base × Icc a b) := (B.base_iff hab w.1.property.1).mp w.1.property
  have low : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  let j := fun w : ↥B.base × Icc a b => m w.1.val w.2.val
  have out (w) : j w ∈ B.outside := (step _ (base w) _ w.2.property).1
  have tm (w) : H.h (j w) = w.2.val := (step _ (base w) _ w.2.property).2.1
  have inv (w) : m (j w) a = w.1.val := by
    exact (congrArg (m (j w)) (show H.h w.1.val = a from w.1.property.1).symm).trans
      (step _ (base w) _ w.2.property).2.2
  have bot (x : ↥B.outside) : m x.val a ∈ B.base :=
    (B.base_iff hab (step _ x.property _ low).2.1).mpr (step _ x.property _ low).1
  let ret := fun x : ↥B.outside =>
    ((⟨_,bot x⟩ : ↥B.base),(⟨_,x.property.1⟩ : Icc a b))
  let inc := fun w => (⟨_,out w⟩ : ↥B.outside)
  have left : Function.LeftInverse ret inc :=
    fun w => Prod.ext (Subtype.ext (inv w)) (Subtype.ext (tm w))
  have ci : Continuous inc := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun w => ?_) _
    exact D.cont (fun y => y.1.val) (fun y => y.2.val) w (by fun_prop) (by fun_prop)
      base (fun y => y.2.property) (fun y => n _ (base y) _ y.2.property)
  have cr : Continuous ret := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
    · exact continuous_iff_continuousAt.mpr fun z =>
        D.cont Subtype.val (fun _ => a) z continuous_subtype_val.continuousAt continuousAt_const
          (fun y => y.property) (fun _ => low) (fun y => n _ y.property _ low)
    exact ((RegularSlab.scalarContinuous H.morse.1).comp continuous_subtype_val).subtype_mk _
  have emb : IsEmbedding j := IsEmbedding.subtypeVal.comp (left.isEmbedding cr ci)
  refine ⟨⟨j,⟨emb,?_⟩,?_,tm,?_,B.seam hab j emb.injective tm out along,?_⟩⟩
  · intro w d S g z _
    constructor
    · rintro ⟨h,i⟩
      exact D.plot (fun y => (g y).1.val) (fun y => (g y).2.val) z h i
        (fun y => base (g y)) (fun y => (g y).2.property)
        (fun y => n _ (base (g y)) _ (g y).2.property)
    intro h
    have ch := RegularSlab.scalarPlot H.morse.1 h
    simp only [Function.comp_def,tm] at ch
    refine ⟨?_,ch⟩
    have hg := D.plot (j ∘ g) (fun _ => a) z h
      ⟨univ,isOpen_univ,mem_univ _,fun _ => a,contDiffOn_const,EventuallyEq.rfl⟩
      (fun y => out (g y)) (fun _ => low) (fun y => n _ (out (g y)) _ low)
    simp only [Function.comp_apply,inv] at hg
    exact hg
  · intro w hw
    rw [show j w = m w.1.val w.2.val from rfl,hw]
    exact (congrArg (m w.1.val) (show H.h w.1.val = a from w.1.property.1).symm).trans (D.stay _)
  · apply subset_antisymm
    · exact union_subset (B.inSlab hab) (range_subset_iff.mpr fun w => (out w).1)
    intro x hx
    by_cases h : x ∈ range B.inner
    · exact .inl h
    let y : ↥B.outside := ⟨x,hx,fun e => h (image_subset_range _ _ e)⟩
    exact .inr ⟨ret y,(step x y.property _ low).2.2⟩
  obtain ⟨w,hw⟩ := side
  refine ⟨w,fun p hp z t e u hu => ?_⟩
  unfold j
  rw [e,hu]
  exact hw p hp t u

end Exterior
end IndexGeometry.TOP08.TestMarkedBirth

namespace IndexGeometry.TOP08.BirthCylinder
set_option maxHeartbeats 1000000
open JointTopology HandleData MorseData SideMorse Set Filter Topology QuadraticData
open SideMorse.Trace SideMorse.Transport Trace.Physical Trace.Radial TestMarkedBirth.Exterior
universe u
variable {d k q : ℕ} {C : Region.{u} d} {H : Height C} {p : C.W.X}
  (M : HandleBlock.LocalModel C.W.smooth H.h p k q)
  {a b A B R t : ℝ}

/-- Compactness in the angular variables gives room at both endpoints. -/
private theorem enlarge (hR : 0 < R) (lo : A < a) (ab : a < b) (hi : b < B)
    (fit : ∀ u : Rim k q, ∀ v ∈ Icc a b, recover (dirs u,v-H.h p,R) ∈ M.e.target) :
    ∃ l h, A < l ∧ l < a ∧ b < h ∧ h < B ∧
      ∀ u : Rim k q, ∀ v ∈ Icc l h, recover (dirs u,v-H.h p,R) ∈ M.e.target := by
  letI := HandleBlock.compactDirections k q
  have cd : Continuous (@dirs k q) := by unfold dirs; fun_prop
  have cp : Continuous (fun z : Rim k q × ℝ => (dirs z.1,z.2-H.h p,R)) :=
    (cd.comp continuous_fst).prodMk
      ((continuous_snd.sub continuous_const).prodMk continuous_const)
  have op := M.e.open_target.preimage
    ((Quadratic.smooth_recover k q).continuousOn.comp_continuous cp (fun _ => hR))
  obtain ⟨U,V,_,o,hu,hv,sub⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set (Rim k q))) (isCompact_Icc (a := a) (b := b))
    op (fun z hz => fit z.1 z.2 hz.2)
  obtain ⟨x,y,hxy,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds (hv (left_mem_Icc.mpr ab.le)))
  obtain ⟨w,z,hwz,r⟩ := mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds (hv (right_mem_Icc.mpr ab.le)))
  obtain ⟨l,hl,la⟩ := exists_between (max_lt lo hxy.1)
  obtain ⟨h,bh,hh⟩ := exists_between (lt_min hi hwz.2)
  refine ⟨l,h,(max_lt_iff.mp hl).1,la,bh,(lt_min_iff.mp hh).1,fun u v m =>
    sub (show (u,v) ∈ U ×ˢ V from ⟨hu (mem_univ _),?_⟩)⟩
  rcases le_total v a with va | av
  · exact s ⟨(max_lt_iff.mp hl).2.trans_le m.1,va.trans_lt hxy.2⟩
  rcases le_total v b with vb | bv
  · exact hv ⟨av,vb⟩
  exact r ⟨hwz.1.trans_le bv,m.2.trans_lt (lt_min_iff.mp hh).2⟩

private theorem travelOn (ht : 0 < t) (hR : 0 < R)
    (ha : 0 < A) (hb : B < 1)
    (lo : A < H.h p - t^2) (ab : H.h p - t^2 < H.h p + t^2) (hi : H.h p + t^2 < B)
    (only : ∀ x ∈ slab H.h A B, IsCritical C.W.smooth H.h x → x = p)
    (hf : ∀ z ∈ block k q (R/t^4), t • z ∈ M.e.target) :
    ∃ D : Travel H, ∀ u : Rim k q, ∀ v ∈ Icc (H.h p-t^2) (H.h p+t^2),
      ∀ y ∈ Icc (H.h p-t^2) (H.h p+t^2), D.m (ray M R u v) y = ray M R u y := by
  obtain ⟨l,h,al,la,bh,hh,rf⟩ := enlarge M hR lo ab hi (rayFit M ht hR hf)
  have reg (u : Rim k q) (y) (hy : y ∈ Icc l h) : ray M R u y ∈ core C H.h := by
    have eq := onRay M u hR (rf u y hy)
    have m := Icc_subset_Icc al.le hh.le hy
    constructor
    · intro hc
      have e := only _ (show H.h (ray M R u y) ∈ Icc A B by rwa [eq]) hc
      have H0 := congrArg M.e e
      rw [ray,M.e.right_inv (rf u y hy),M.zero] at H0
      have er : r (recover (dirs u,y-H.h p,R)) = R :=
        congrArg (fun z => z.2.2) (Quadratic.coords_recover u (y-H.h p) R hR)
      rw [H0] at er
      exact hR.ne (by simpa [r] using er)
    · rw [← C.ends,← H.bottom,← H.top]
      exact fun he => he.elim
        (fun e => (ha.trans_le m.1).ne' (eq.symm.trans e))
        (fun e => (m.2.trans_lt hb).ne (eq.symm.trans e))
  obtain ⟨D,tr⟩ := rimMotion M hR rf reg
  exact ⟨D,fun u v hv y hy => tr u v (Icc_subset_Ioo la bh hv) y (Icc_subset_Ioo la bh hy)⟩

private theorem cylinderAt (ht : 0 < t) (hR : 0 < R)
    (ha : 0 < A) (hb : B < 1)
    (lo : A < H.h p - t^2) (ab : H.h p - t^2 < H.h p + t^2) (hi : H.h p + t^2 < B)
    (only : ∀ x ∈ slab H.h A B, IsCritical C.W.smooth H.h x → x = p)
    (hf : ∀ z ∈ block k q (R/t^4), t • z ∈ M.e.target)
    (K : Core H (H.h p-t^2) (H.h p+t^2) k q (R/t^4)) (e : K.inner = scaled M t) :
    Nonempty (Cylinder K) := by
  obtain ⟨D,tr⟩ := travelOn M ht hR ha hb lo ab hi only hf
  obtain ⟨w,side⟩ := D.side
  obtain ⟨δ,win⟩ := uniformOutside M side D.loc hR ha hb only
  have cut := interiorEq M ht hf K e
  let l := H.h p-t^2
  let h := H.h p+t^2
  have reg (u : Rim k q) (v) (hv : v ∈ Icc l h) :=
    onRay M u hR (rayFit M ht hR hf u v hv)
  have atTime (u : Rim k q) (v : ℝ) (z : block k q (R/t^4))
      (hz : z.val = recover (dirs u,2*(v-l)/(h-l)-1,R/t^4)) :
      K.inner z = ray M R u v := by
    rw [e,scaled,hz,scaledRecover ht hR,ray]
    have eq : t^2*(2*(v-l)/(h-l)-1) = v-H.h p := by
      unfold h l
      field_simp [(sub_pos.mpr ab).ne']
      ring
    rw [eq]
  have track (z : block k q (R/t^4)) (hz : r z.val = R/t^4) (v) (hv : v ∈ Icc l h) :
      ∃ y : block k q (R/t^4), r y.val = R/t^4 ∧ D.m (K.inner z) v = K.inner y := by
    obtain ⟨u,hu⟩ := (K.radial_eq z).mp hz
    have hx := K.inSlab ab (mem_range_self z)
    have he : f z.val = 2*(H.h (K.inner z)-l)/(h-l)-1 := by
      unfold h l
      rw [K.time]
      field_simp [(sub_pos.mpr ab).ne']
      ring
    rw [he] at hu
    let T := 2*(v-l)/(h-l)-1
    let y := recover (dirs u,T,R/t^4)
    have eq := Quadratic.coords_recover u T _ K.pos
    have yr : r y = R/t^4 := congrArg (fun x => x.2.2) eq
    have yf : f y = T := congrArg (fun x => x.2.1) eq
    have ym : y ∈ block k q (R/t^4) := ⟨yf.symm ▸ Core.Motion.normTime ab hv,yr.le⟩
    refine ⟨⟨y,ym⟩,yr,?_⟩
    exact (congrArg (fun x => D.m x v) (atTime u _ z hu)).trans
      ((tr u _ hx _ hv).trans (atTime u v ⟨y,ym⟩ rfl).symm)
  have W (x) (hx : x ∈ K.outside) : Window C H.h D.m δ.val x := by
    apply win x (Icc_subset_Icc lo.le hi.le hx.1)
    intro tx
    apply hx.2
    rw [← cut]
    exact ⟨tx,hx.1⟩
  have step := shortStep D K (ha.trans lo).le (hi.trans hb).le δ.property.1 W
    (openTube M R) cut track
  obtain ⟨n,big,S⟩ := step.extend δ.property.1
  apply S.cylinder ab big _ (sideMoves D n)
  intro u v z hz
  have foot : K.foot (rim u) = ray M R u l := by
    change K.inner (Quadratic.low K.pos (rim u)) = _
    rw [e,scaled,show (Quadratic.low K.pos (rim u)).val = bottom _ (rim u) from rfl,
      Quadratic.rim_bottom K.pos,scaledRecover ht hR,ray]
    rw [show l - H.h p = t^2 * (-1) by unfold l; ring]
  rw [foot,atTime u v.val z hz]
  exact follow n (ray M R u) (reg u) (tr u) l ⟨le_rfl,ab.le⟩ _ v.property

theorem fixedScale : fixedScaleType.{u} := by
  intro d i q C H p dim idx M t s A B ht hs
  dsimp only
  intro ha lo ab hi hb only hf
  obtain ⟨R,hR,eq⟩ : ∃ R : ℝ, 0 < R ∧ s = R/t^4 :=
    ⟨s*t^4,by positivity,(mul_div_cancel_right₀ s (by positivity : t^4 ≠ 0)).symm⟩
  subst s
  obtain ⟨K,e⟩ := scaledCore M dim idx hs ht hf
  obtain ⟨D⟩ := cylinderAt M ht hR ha hb lo ab hi only hf K e
  have sub : slab H.h (H.h p-t^2) (H.h p+t^2) ⊆ slab H.h A B :=
    preimage_mono (Icc_subset_Icc lo.le hi.le)
  let P := K.toPiece D ⟨(ha.trans lo).le,ab,(hi.trans hb).le⟩
    fun x hx y hy cx cy => (only x (sub hx) cx).trans (only y (sub hy) cy).symm
  refine ⟨P,rfl,fun z => congrFun e z,fun w => ?_,fun w => ?_⟩
  · exact congrFun e (Quadratic.low K.pos w)
  · exact congrFun e (Quadratic.high K.pos w)

end IndexGeometry.TOP08.BirthCylinder
