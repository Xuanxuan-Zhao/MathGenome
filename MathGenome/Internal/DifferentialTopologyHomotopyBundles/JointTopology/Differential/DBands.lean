import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandDisk
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandGlobal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandPants
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Connected.TotallyDisconnected

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandDisk
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandGlobal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandPants
noncomputable section
namespace JointTopology.Bands
open SmoothManifolds hiding Sphere
open HandleData GlueData Cap ModelData Set Topology
universe u

variable {C D : Input.{u} 1}

/-- Recover the boundary correspondence from the actual capped pushout. -/
theorem seamEquiv (P : Joined C) (full : Full C) :
    ∃ e : boundary C.M.smooth ≃ₜ boundary C.N.smooth,
      ∀ x, P.space.i x.val = P.space.j (e x).val := by
  have ex (x : boundary C.M.smooth) :
      ∃ y : boundary C.N.smooth, P.space.i x.val = P.space.j y.val := by
    obtain ⟨a,ha⟩ := show x.val ∈ range C.F.map by rw [full.1]; exact x.property
    exact ⟨⟨C.G.map (C.h a), by rw [← full.2]; exact mem_range_self _⟩,
      (P.space.meet _ _).mpr ⟨a,ha,rfl⟩⟩
  choose e he using ex
  have ey (y : boundary C.N.smooth) :
      ∃ x : boundary C.M.smooth, P.space.i x.val = P.space.j y.val := by
    obtain ⟨b,hb⟩ := show y.val ∈ range C.G.map by rw [full.2]; exact y.property
    obtain ⟨_,g,_,_,hg⟩ := C.diffeo
    exact ⟨⟨C.F.map (g b), by rw [← full.1]; exact mem_range_self _⟩,
      (P.space.meet _ _).mpr ⟨g b,rfl,by rw [hg b,hb]⟩⟩
  choose f hf using ey
  refine ⟨⟨⟨e,f,fun x => Subtype.ext (P.space.left.injective ((hf _).trans (he x).symm)),
    fun y => Subtype.ext (P.space.right.injective ((he _).symm.trans (hf y)))⟩,?_,?_⟩,he⟩
  · change Continuous e
    apply continuous_induced_rng.mpr
    apply P.space.right.isInducing.continuous_iff.mpr
    exact (P.space.left.continuous.comp continuous_subtype_val).congr he
  · change Continuous f
    apply continuous_induced_rng.mpr
    apply P.space.left.isInducing.continuous_iff.mpr
    exact (P.space.right.continuous.comp continuous_subtype_val).congr (fun y => (hf y).symm)

/-- Transport the component test through the marked identification. -/
theorem sum_of_separated {X : Type u} [TopologicalSpace X] {s : Set X}
    (P : Joined C) (Q : Joined D) (e : X ≃ₜ P.space.Y)
    (mark : e '' s = range P.space.j) (h : AnnulusReplacement D C P Q)
    (sep : ∃ x ∈ s, ∃ y ∈ s, y ∉ connectedComponent x) :
    connectedSumValue D C P Q := by
  obtain ⟨x,hx,y,hy,hn⟩ := sep
  obtain ⟨a,ha⟩ := show e x ∈ range P.space.j by rw [← mark]; exact mem_image_of_mem e hx
  obtain ⟨b,hb⟩ := show e y ∈ range P.space.j by rw [← mark]; exact mem_image_of_mem e hy
  refine ⟨h,a,b,?_⟩
  rw [ha,hb]
  intro hc
  exact hn (by simpa using e.symm.continuous.mapsTo_connectedComponent (e x) hc)

theorem diskConnected (n : ℕ) : PreconnectedSpace (Disk n) := by
  apply isPreconnected_iff_preconnectedSpace.mp
  simpa [Metric.closedBall,dist_zero_right] using!
    (Metric.isPreconnected_closedBall (x := (0 : V n)) (r := (1 : ℝ)))

theorem circleConnected : PreconnectedSpace (Sphere 2) := by
  apply isPreconnected_iff_preconnectedSpace.mp
  have hr : 1 < Module.rank ℝ (V 2) := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    norm_num
  simpa [Metric.sphere,dist_zero_right] using! isPreconnected_sphere hr (0 : V 2) 1


theorem diskComponent {n : ℕ} (d : (Fin n × Disk 2) ≃ₜ C.N.X) (x y : C.N.X) :
    y ∈ connectedComponent x ↔ (d.symm x).1 = (d.symm y).1 := by
  constructor
  · exact fun h => isConnected_connectedComponent.isPreconnected.constant
      (continuous_fst.comp d.symm.continuous).continuousOn mem_connectedComponent h
  · intro h
    let := diskConnected 2
    let f := fun p : Disk 2 => d ((d.symm x).1,p)
    have hc : IsPreconnected (range f) :=
      isPreconnected_range (d.continuous.comp (continuous_const.prodMk continuous_id))
    have hx : x ∈ range f := ⟨(d.symm x).2,d.apply_symm_apply x⟩
    apply hc.subset_connectedComponent hx
    exact ⟨(d.symm y).2,by unfold f; rw [h]; exact d.apply_symm_apply y⟩

/-- Each foot selects one entire disk, even when its interval parametrization
reverses orientation. The two labels agree exactly in the one-circle case. -/
theorem capLabels (P : Joined C) (full : Full C)
    {n : ℕ} (d : (Fin n × Disk 2) ≃ₜ C.N.X)
    (bd : ∀ i p, d (i,p) ∈ boundary C.N.smooth ↔ ‖p.val‖ = 1)
    {a : Wall 1 1 → C.M.X} (ha : framed C.M a) :
    ∃ l : Sphere 1 → Fin n,
      (Same (W := C.M) a ↔ ∀ i j, l i = l j) ∧
      affected P a = P.space.j '' {y | (d.symm y).1 ∈ range l} := by
  obtain ⟨e,he⟩ := seamEquiv P full
  let b : Wall 1 1 → boundary C.M.smooth := fun z => ⟨a z,ha.2.1 (mem_range_self z)⟩
  let k : boundary C.M.smooth → Fin n := fun x => (d.symm (e x).val).1
  have ck : Continuous k := continuous_fst.comp
    (d.symm.continuous.comp (continuous_subtype_val.comp e.continuous))
  have cb : Continuous b := ha.2.2.1.continuous.subtype_mk _
  let o : Disk 1 := ⟨0, by simp⟩
  let l : Sphere 1 → Fin n := fun i => k (b (i,o))
  have eq (z : Wall 1 1) : l z.1 = k (b z) :=
    (diskConnected 1).constant (f := fun t => k (b (z.1,t)))
      (ck.comp (cb.comp (continuous_const.prodMk continuous_id))) (x := o) (y := z.2)
  refine ⟨l,⟨?_,?_⟩,?_⟩
  · rintro ⟨s,hs,hb,ha'⟩ i j
    let g : s → boundary C.M.smooth := fun x => ⟨x.val,hb x.property⟩
    exact (isPreconnected_iff_preconnectedSpace.mp hs).constant
      (ck.comp (show Continuous g from continuous_subtype_val.subtype_mk _))
      (x := ⟨a (i,o),ha' (mem_range_self _)⟩) (y := ⟨a (j,o),ha' (mem_range_self _)⟩)
  · intro h
    let i : Sphere 1 := ⟨EuclideanSpace.single 0 (1:ℝ),by simp⟩
    let r : Sphere 2 → Disk 2 := fun t => ⟨t.val,t.property.le⟩
    let g : Sphere 2 → boundary C.N.smooth :=
      fun t => ⟨d (l i,r t),(bd _ _).mpr t.property⟩
    have cg : Continuous g :=
      (d.continuous.comp (continuous_const.prodMk
        (show Continuous r from continuous_subtype_val.subtype_mk _))).subtype_mk _
    let := circleConnected
    refine ⟨range (Subtype.val ∘ e.symm ∘ g),
      isPreconnected_range (continuous_subtype_val.comp (e.symm.continuous.comp cg)),
      range_subset_iff.mpr (fun t => (e.symm (g t)).property),?_⟩
    rintro _ ⟨z,rfl⟩
    let y := e (b z)
    have hy : d (l i,(d.symm y.val).2) = y.val := by
      rw [h i z.1,eq z]
      exact d.apply_symm_apply y.val
    have ht := (bd _ _).mp (hy.symm ▸ y.property : d (l i,(d.symm y.val).2) ∈ boundary C.N.smooth)
    let t : Sphere 2 := ⟨(d.symm y.val).2.val,ht⟩
    have gt : g t = e (b z) := Subtype.ext hy
    exact ⟨t,by simp only [Function.comp_apply,gt,e.symm_apply_apply]; rfl⟩
  · unfold affected
    congr 1
    ext y
    constructor
    · rintro ⟨z,x,hx,hy⟩
      have h : (e (b z)).val = x := P.space.right.injective ((he (b z)).symm.trans hx)
      exact ⟨z.1,(eq z).trans ((diskComponent (C := C) d _ y).mp (h.symm ▸ hy))⟩
    · rintro ⟨i,hi⟩
      exact ⟨(i,o),_,he (b (i,o)),(diskComponent (C := C) d _ y).mpr hi⟩


def east : Sphere 1 := ⟨EuclideanSpace.single 0 (1:ℝ),by simp⟩
def west : Sphere 1 := ⟨EuclideanSpace.single 0 (-1:ℝ),by simp⟩

theorem ends (x : Sphere 1) : x = east ∨ x = west := by
  have hv : x.val = EuclideanSpace.single 0 (x.val 0) := by
    ext i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  have hn := x.property
  rw [hv] at hn
  have h : |x.val 0| = 1 := by simpa [Real.norm_eq_abs] using hn
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with h|h
  · exact Or.inl (Subtype.ext (hv.trans (by rw [h]; rfl)))
  · exact Or.inr (Subtype.ext (hv.trans (by rw [h]; rfl)))

open Classical in
theorem selectDisks (P : Joined C) (hc : Caps C)
    {a : Wall 1 1 → C.M.X} (ha : framed C.M a) :
    let m := if Same (W := C.M) a then 1 else 2
    ∃ f : Fin m × Disk 2 → C.N.X, IsEmbedding f ∧
      (∀ i p, matchesAt (ambient Subtype.val) (charts C.N.smooth) (fun z : Disk 2 => f (i,z)) p) ∧
      (∀ i p, f (i,p) ∈ boundary C.N.smooth ↔ ‖p.val‖ = 1) ∧
      affected P a = range (P.space.j ∘ f) := by
  intro m
  obtain ⟨full,n,d,sm,bd⟩ := hc
  obtain ⟨l,same,mark⟩ := capLabels P full d bd ha
  have sel : ∃ b : Fin m → Fin n, Function.Injective b ∧ range b = range l := by
    by_cases h : Same (W := C.M) a
    · unfold m
      rw [ite_eq_left h]
      refine ⟨fun _ => l east,fun _ _ _ => Subsingleton.elim _ _,?_⟩
      ext y
      constructor
      · rintro ⟨i,rfl⟩
        exact mem_range_self _
      · rintro ⟨i,rfl⟩
        exact ⟨0,same.mp h _ _⟩
    · unfold m
      rw [ite_eq_right h]
      have ne : l east ≠ l west := by
        intro e
        apply h
        apply same.mpr
        intro i j
        rcases ends i with rfl|rfl <;> rcases ends j with rfl|rfl <;> simp [e]
      let b : Fin 2 → Fin n := fun i => if i = 0 then l east else l west
      refine ⟨b,?_,?_⟩
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [b,ne,Ne.symm ne]
      · ext y
        constructor
        · rintro ⟨i,rfl⟩
          unfold b
          split <;> exact mem_range_self _
        · rintro ⟨i,rfl⟩
          rcases ends i with rfl|rfl
          · exact ⟨0,rfl⟩
          · exact ⟨1,by simp [b]⟩
  obtain ⟨b,hb,rb⟩ := sel
  let f : Fin m × Disk 2 → C.N.X := fun x => d (b x.1,x.2)
  have eb : IsEmbedding b := (continuous_of_discreteTopology.isClosedEmbedding hb).isEmbedding
  refine ⟨f,d.isEmbedding.comp (eb.prodMap IsEmbedding.id),fun i => sm (b i),fun i => bd (b i),?_⟩
  rw [mark,range_comp,← rb]
  congr 1
  ext y
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨(i,(d.symm y).2),by simp only [f,hi,Prod.mk.eta,Homeomorph.apply_symm_apply]⟩
  · rintro ⟨⟨i,x⟩,rfl⟩
    exact ⟨i,by simp [f]⟩


theorem foot_mem (P : Joined C) (hc : Full C) {a : Wall 1 1 → C.M.X}
    (ha : framed C.M a) (z : Wall 1 1) : P.space.i (a z) ∈ affected P a := by
  obtain ⟨e,he⟩ := seamEquiv P hc
  let x : boundary C.M.smooth := ⟨a z, ha.2.1 (mem_range_self _)⟩
  exact ⟨(e x).val,⟨z,_,he x,mem_connectedComponent⟩,(he x).symm⟩

/-- To detect a sum across distinct components it suffices to test the
centres of the two feet, before any temporary caps are removed. -/
theorem separated_iff (P : Joined C) (hc : Full C)
    {a : Wall 1 1 → C.M.X} (ha : framed C.M a) (o : Disk 1) :
    (∃ x ∈ affected P a, ∃ y ∈ affected P a, y ∉ connectedComponent x) ↔
      P.space.i (a (west,o)) ∉ connectedComponent (P.space.i (a (east,o))) := by
  refine ⟨?_,fun h => ⟨_,foot_mem P hc ha (east,o),_,foot_mem P hc ha (west,o),h⟩⟩
  rintro ⟨x,hx,y,hy,hn⟩ h
  let s := connectedComponent (P.space.i (a (east,o)))
  have incl : affected P a ⊆ s := by
    rintro _ ⟨v,⟨⟨i,t⟩,u,hu,hv⟩,rfl⟩
    have hi : P.space.i (a (i,o)) ∈ s := by
      rcases ends i with rfl|rfl
      · exact mem_connectedComponent
      · exact h
    have c : Continuous (fun r : Disk 1 => P.space.i (a (i,r))) :=
      P.space.left.continuous.comp (ha.2.2.1.continuous.comp (continuous_const.prodMk continuous_id))
    have ht : P.space.j u ∈ s := by
      rw [← hu]
      have := diskConnected 1
      unfold s
      rw [connectedComponent_eq hi]
      exact (isPreconnected_range c).subset_connectedComponent
        (mem_range_self o) (mem_range_self t)
    have hv' := P.space.right.continuous.mapsTo_connectedComponent u hv
    unfold s
    rw [connectedComponent_eq ht]
    exact hv'
  apply hn
  rw [← connectedComponent_eq (incl hx)]
  exact incl hy

theorem sum_of_opposite_summands {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    (P : Joined C) (Q : Joined D) (e : X ⊕ Z ≃ₜ P.space.Y)
    (left : (range (e ∘ Sum.inl) ∩ range P.space.j).Nonempty)
    (right : (range (e ∘ Sum.inr) ∩ range P.space.j).Nonempty)
    (h : AnnulusReplacement D C P Q) : connectedSumValue D C P Q := by
  obtain ⟨_,⟨x,rfl⟩,a,ha⟩ := left
  obtain ⟨_,⟨y,rfl⟩,b,hb⟩ := right
  refine ⟨h,a,b,?_⟩
  rw [ha,hb]
  intro hc
  have hy : Sum.inr y ∈ connectedComponent (Sum.inl x : X ⊕ Z) := by
    simpa using e.symm.continuous.mapsTo_connectedComponent _ hc
  have hx : (Sum.inl x : X ⊕ Z) ∈ connectedComponent (Sum.inl x) := mem_connectedComponent
  rcases Sum.isPreconnected_iff.mp
    (isConnected_connectedComponent (x := (Sum.inl x : X ⊕ Z))).isPreconnected with
    ⟨t,_,ht⟩|⟨t,_,ht⟩
  · simp [ht] at hy
  · simp [ht] at hx


open Filter
section Rounding
variable {W Y : Body.{u} 2} {a : Wall 1 1 → W.X}
    {P : Pushout W Y a} (R : Rounding P)

/-- Outside the closed support the inverse change is also the identity
locally at each point of the original angle. Thus a fixed boundary ray
cannot lie strictly inside the new epigraph. -/
theorem fixed_ray {p : Plane} (hp : p ∈ square R.radius)
    (far : R.support < |p.1| ∨ R.support < |p.2|)
    (edge : max p.1 p.2 = 0) : R.graph (p.1-p.2) = p.1+p.2 := by
  have ha : p ∈ angle R.radius := ⟨hp,le_max_iff.mp edge.ge⟩
  let x : angle R.radius := ⟨p,ha⟩
  have fx : (R.change x).val = p := R.fixed x (by
    change p ∉ square _
    rintro ⟨h,k⟩
    exact far.elim (not_lt.mpr h.le) (not_lt.mpr k.le))
  have mem : p ∈ R.domain := fx ▸ (R.change x).property
  rw [R.shape] at mem
  apply le_antisymm mem.2
  by_contra! h
  let b : ℝ → Plane := fun t => (p.1-t,p.2-t)
  have b0 : b 0 = p := by simp [b]
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), b t ∈ R.domain := by
    rw [R.shape]
    have e1 : ∀ᶠ t in 𝓝 (0:ℝ), |p.1-t| < R.radius :=
      (show Continuous (fun t : ℝ => |p.1-t|) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simpa using hp.1))
    have e2 : ∀ᶠ t in 𝓝 (0:ℝ), |p.2-t| < R.radius :=
      (show Continuous (fun t : ℝ => |p.2-t|) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simpa using hp.2))
    filter_upwards [e1,e2,gt_mem_nhds (show (0:ℝ) < (p.1+p.2-R.graph (p.1-p.2))/2 by linarith)]
      with t h1 h2 ht
    refine ⟨⟨h1,h2⟩,?_⟩
    change R.graph (p.1-t-(p.2-t)) ≤ p.1-t+(p.2-t)
    rw [sub_sub_sub_cancel_right]
    linarith
  have inv : ∀ᶠ z in 𝓝 (R.change x), z.val ∈ angle R.radius := by
    have e : ∀ᶠ y in 𝓝 x, y.val ∉ square R.support := by
      rcases far with h1|h2
      · have c : Continuous (fun y : angle R.radius => |y.val.1|) := by fun_prop
        filter_upwards [c.continuousAt (x := x) |>.eventually (lt_mem_nhds h1)]
          with y hy using fun hh => not_lt.mpr hh.1.le hy
      · have c : Continuous (fun y : angle R.radius => |y.val.2|) := by fun_prop
        filter_upwards [c.continuousAt (x := x) |>.eventually (lt_mem_nhds h2)]
          with y hy using fun hh => not_lt.mpr hh.2.le hy
    have lim : Tendsto R.change.symm (𝓝 (R.change x)) (𝓝 x) := by
      simpa using R.change.symm.continuous.tendsto (R.change x)
    filter_upwards [lim.eventually e] with z hz
    have eq := R.fixed _ hz
    rw [R.change.apply_symm_apply] at eq
    rw [eq]
    exact (R.change.symm z).property
  rw [nhds_subtype, Filter.eventually_comap] at inv
  rw [fx,← b0] at inv
  have cb : Continuous b := by unfold b; fun_prop
  obtain ⟨t,ht,hm,hsb⟩ := ((eventually_mem_nhdsWithin.and
    ((ev.and ((cb.tendsto 0).eventually inv)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))))).exists
  have hpos : 0 < t := ht
  have hh : b t ∈ angle R.radius := hsb (⟨b t,hm⟩ : R.domain) rfl
  have hle := max_le_iff.mp edge.le
  rcases hh.2 with l|l <;> simp only [b] at l <;> linarith


theorem graph_tail {w : ℝ} (hs : R.support < |w|) (hr : |w| < R.radius) :
    R.graph w = -|w| := by
  have pos := R.pos.trans R.small
  rcases le_total 0 w with hw|hw
  · rw [abs_of_nonneg hw] at hs hr ⊢
    have h := fixed_ray R (p := (0,-w)) (by simpa [square,abs_of_nonneg hw] using And.intro pos hr)
      (Or.inr (by simpa [abs_of_nonneg hw] using hs)) (max_eq_left (neg_nonpos.mpr hw))
    simpa using h
  · rw [abs_of_nonpos hw] at hs hr ⊢
    have h := fixed_ray R (p := (w,0)) (by simpa [square,abs_of_nonpos hw] using And.intro hr pos)
      (Or.inl (by simpa [abs_of_nonpos hw] using hs)) (max_eq_right hw)
    simpa using h

end Rounding

/-- A finite enumeration by connected images, with the label map continuous
on the boundary itself. Overlaps within a single label are allowed. -/
def Enumeration (X : Type u) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∃ l : X → Fin n, Continuous l ∧ Function.Surjective l ∧
    ∀ i, IsPreconnected (l ⁻¹' {i})

theorem enumeration_le {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    {n m : ℕ} (e : X ≃ₜ Z) (a : Enumeration X n) (b : Enumeration Z m) : m ≤ n := by
  obtain ⟨l,_,ls,lc⟩ := a
  obtain ⟨k,kc,ks,_⟩ := b
  choose r hr using ls
  have sur : Function.Surjective (fun i => k (e (r i))) := by
    intro j
    obtain ⟨y,rfl⟩ := ks j
    refine ⟨l (e.symm y),?_⟩
    have h := (lc (l (e.symm y))).constant (kc.comp e.continuous).continuousOn
      (x := r (l (e.symm y))) (y := e.symm y) (hr _) rfl
    simpa using h
  simpa using Fintype.card_le_of_surjective _ sur

theorem enumeration_param {X : Type u} [TopologicalSpace X] {n : ℕ}
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] (t : T)
    (l : X → Fin n) (cl : Continuous l) (q : Fin n → T → X)
    (cq : ∀ i, Continuous (q i)) (hl : ∀ i z, l (q i z) = i)
    (sur : ∀ x, ∃ i z, q i z = x) : Enumeration X n := by
  refine ⟨l,cl,fun i => ⟨q i t,hl i t⟩,fun i => ?_⟩
  have eq : l ⁻¹' {i} = range (q i) := by
    ext x
    obtain ⟨j,z,rfl⟩ := sur x
    change l (q j z) = i ↔ _
    constructor
    · rw [hl]
      rintro rfl
      exact mem_range_self _
    · rintro ⟨w,hw⟩
      rw [← hw,hl]
  rw [eq]
  exact isPreconnected_range (cq i)

def baseCircle : Sphere 2 := ⟨EuclideanSpace.single 0 (1:ℝ),by simp⟩

theorem diskEnumeration {W : Body.{u} 2} {n : ℕ} (h : Disks W n) :
    Enumeration (boundary W.smooth) n := by
  obtain ⟨d,_,bd⟩ := h
  let r : Sphere 2 → Disk 2 := fun t => ⟨t.val,t.property.le⟩
  let q : Fin n → Sphere 2 → boundary W.smooth := fun i z =>
    ⟨d (i,r z),(bd _ _).mpr z.property⟩
  have := circleConnected
  apply enumeration_param baseCircle (fun x : boundary W.smooth => (d.symm x.val).1)
    (continuous_fst.comp (d.symm.continuous.comp continuous_subtype_val)) q
  · intro i
    exact (d.continuous.comp (continuous_const.prodMk
      (show Continuous r from continuous_subtype_val.subtype_mk _))).subtype_mk _
  · intro i z
    simp [q]
  · rintro ⟨x,hx⟩
    obtain ⟨⟨i,p⟩,rfl⟩ := d.surjective x
    exact ⟨i,⟨p.val,(bd i p).mp hx⟩,rfl⟩

theorem annulusEnumeration {W : Body.{u} 2} (h : Annuli W 1) :
    Enumeration (boundary W.smooth) 2 := by
  obtain ⟨d,_,bd⟩ := h
  let t : boundary W.smooth → ℝ := fun x => (d.symm x.val).2.2.val
  have ct : Continuous t := continuous_subtype_val.comp (continuous_snd.comp
    (continuous_snd.comp (d.symm.continuous.comp continuous_subtype_val)))
  let l : boundary W.smooth → Fin 2 := fun x => if t x ≤ 1/2 then 0 else 1
  have cl : Continuous l := by
    apply continuous_if_le ct continuous_const continuousOn_const continuousOn_const
    rintro ⟨x,hx⟩ he
    obtain ⟨⟨i,z,r⟩,rfl⟩ := d.surjective x
    rcases (bd i (z,r)).mp hx with hr|hr <;>
      change r = _ at hr <;> subst r <;> norm_num [t] at he
  let f : Fin 2 → unitInterval := fun i => if i = 0 then 0 else 1
  let q : Fin 2 → Sphere 2 → boundary W.smooth := fun i z =>
    ⟨d (0,z,f i),(bd _ _).mpr (by unfold f; split <;> simp)⟩
  have := circleConnected
  apply enumeration_param baseCircle l cl q
  · intro i
    exact (d.continuous.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))).subtype_mk _
  · intro i z
    fin_cases i <;> norm_num [q,l,t,f]
  · rintro ⟨x,hx⟩
    obtain ⟨⟨i,z,r⟩,rfl⟩ := d.surjective x
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rcases (bd 0 (z,r)).mp hx with hr|hr
    · change r = 0 at hr
      subst r
      exact ⟨0,z,rfl⟩
    · change r = 1 at hr
      subst r
      exact ⟨1,z,rfl⟩

theorem mobiusEnumeration {W : Body.{u} 2} (h : Mobius W) :
    Enumeration (boundary W.smooth) 1 := by
  obtain ⟨q,cq,sq,_,bd,deck⟩ := h
  let top : Icc (-1:ℝ) 1 := ⟨1,by simp⟩
  let b : ℝ → boundary W.smooth := fun t => ⟨q (t,top),(bd _).mpr (by simp [top])⟩
  apply enumeration_param (0:ℝ) (fun _ => 0) continuous_const (fun _ => b)
  · intro i
    exact (cq.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  · exact fun _ _ => Subsingleton.elim _ _
  · rintro ⟨x,hx⟩
    obtain ⟨⟨t,z⟩,rfl⟩ := sq x
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ((bd _).mp hx) with hz|hz
    · have : z = top := Subtype.ext hz
      subst z
      exact ⟨0,t,rfl⟩
    · refine ⟨0,t+1,Subtype.ext (Eq.symm ((deck (t,z) (t+1,top)).mpr ⟨1,?_,?_⟩))⟩
      · simp
      · change z.val = -1 at hz
        norm_num [hz,top]

theorem disks_of_enumeration {n : ℕ} (Q : Joined C) (hc : Caps C)
    (h : Enumeration (boundary C.M.smooth) n) : Disks C.N n := by
  obtain ⟨full,m,dm⟩ := hc
  obtain ⟨e,_⟩ := seamEquiv Q full
  have k := diskEnumeration dm
  have eq := Nat.le_antisymm (enumeration_le e h k) (enumeration_le e.symm k h)
  exact eq ▸ dm

theorem annulusCaps (Q : Joined C) (hc : Caps C) (h : Annuli C.M 1) :
    Disks C.N 2 := disks_of_enumeration Q hc (annulusEnumeration h)

theorem mobiusCaps (Q : Joined C) (hc : Caps C) (h : Mobius C.M) :
    Disks C.N 1 := disks_of_enumeration Q hc (mobiusEnumeration h)


namespace ProjectiveBand
open Bundles.Projective Real

variable (P : Presentation ℝ 2)

theorem homogeneous_eq (x y : NZ ℝ 2) :
    P.homogeneous x = P.homogeneous y ↔ ∃ a : ℝˣ, a.val • y.val = x.val := by
  rw [show P.homogeneous x = P.homogeneous y ↔
      (P.homogeneous x).space = (P.homogeneous y).space from
    ⟨congrArg Bundles.Grass.Plane.space,line_ext⟩,
    P.homogeneous_span,P.homogeneous_span,pad_span_eq]
  rfl

abbrev Strip := ℝ × Icc (-1:ℝ) 1
abbrev CapDisk := {z : ℂ // ‖z‖ ≤ 1}

def stripVec (p : Strip) : NZ ℝ 2 :=
  ⟨![cos (p.1 * π), sin (p.1 * π), p.2.val],by
    intro e
    have h0 : cos (p.1 * π) = 0 := congrFun e 0
    have h1 : sin (p.1 * π) = 0 := congrFun e 1
    have h := sin_sq_add_cos_sq (p.1 * π)
    simp [h0,h1] at h⟩

def diskVec (z : CapDisk) : NZ ℝ 2 :=
  ⟨![z.val.re,z.val.im,1],fun h => one_ne_zero (show (1:ℝ) = 0 from congrFun h 2)⟩

def strip (p : Strip) := P.homogeneous (stripVec p)
def disk (z : CapDisk) := P.homogeneous (diskVec z)

theorem strip_cont : Continuous (strip P) := by
  apply P.homogeneous_quotient.continuous.comp (f := stripVec)
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  fin_cases i <;> simp [stripVec] <;> fun_prop

theorem disk_cont : Continuous (disk P) := by
  apply P.homogeneous_quotient.continuous.comp (f := diskVec)
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  fin_cases i <;> simp [diskVec] <;> fun_prop

theorem disk_injective : Function.Injective (disk P) := by
  intro z w h
  obtain ⟨a,ha⟩ := (homogeneous_eq P _ _).mp h
  have h2 : a.val * 1 = 1 := congrFun ha 2
  have h0 : a.val * w.val.re = z.val.re := congrFun ha 0
  have h1 : a.val * w.val.im = z.val.im := congrFun ha 1
  rw [mul_one] at h2
  apply Subtype.ext
  apply Complex.ext <;> simp_all only [one_mul]

theorem deck (p r : Strip) : strip P p = strip P r ↔
    ∃ n : ℤ, r.1 = p.1 + n ∧ r.2.val = (if Even n then p.2.val else -p.2.val) := by
  rw [eq_comm,strip,strip,homogeneous_eq]
  constructor
  · rintro ⟨a,ha⟩
    have hc : a.val * cos (p.1 * π) = cos (r.1 * π) := congrFun ha 0
    have hs : a.val * sin (p.1 * π) = sin (r.1 * π) := congrFun ha 1
    have hz : a.val * p.2.val = r.2.val := congrFun ha 2
    have h : sin (r.1 * π - p.1 * π) = 0 := by
      rw [sin_sub,← hs,← hc]
      ring
    obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp h
    have ht : r.1 = p.1 + n := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      linarith
    have eq : a.val = (-1:ℝ)^n := by
      rw [ht,add_mul,cos_add_int_mul_pi] at hc
      rw [ht,add_mul,sin_add_int_mul_pi] at hs
      by_cases h₀ : cos (p.1*π) = 0
      · apply mul_right_cancel₀ _ hs
        intro h₁
        have h₂ := sin_sq_add_cos_sq (p.1*π)
        simp [h₀,h₁] at h₂
      · exact mul_right_cancel₀ h₀ hc
    refine ⟨n,ht,?_⟩
    rw [← hz,eq,neg_one_zpow_eq_ite]
    split <;> simp
  · rintro ⟨n,ht,hz⟩
    let a : ℝˣ := Units.mk0 ((-1:ℝ)^n) (zpow_ne_zero _ (by norm_num))
    refine ⟨a,?_⟩
    change ((-1:ℝ)^n) • (stripVec p).val = (stripVec r).val
    funext i
    fin_cases i <;> simp [stripVec,ht,add_mul,cos_add_int_mul_pi,sin_add_int_mul_pi]
    rw [neg_one_zpow_eq_ite,hz]
    split <;> simp


def polar (t : ℝ) : ℂ := ⟨cos (t*π),sin (t*π)⟩

theorem polar_norm (t : ℝ) : ‖polar t‖ = 1 := by
  have h : ‖polar t‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change cos (t*π) * cos (t*π) + sin (t*π) * sin (t*π) = 1
    nlinarith [sin_sq_add_cos_sq (t*π)]
  nlinarith [norm_nonneg (polar t)]

theorem polar_arg (z : ℂ) : ‖z‖ • polar (z.arg / π) = z := by
  apply Complex.ext
  · rw [Complex.smul_re]
    change ‖z‖ * cos (z.arg / π * π) = z.re
    rw [div_mul_cancel₀ _ Real.pi_ne_zero,Complex.norm_mul_cos_arg]
  · rw [Complex.smul_im]
    change ‖z‖ * sin (z.arg / π * π) = z.im
    rw [div_mul_cancel₀ _ Real.pi_ne_zero,Complex.norm_mul_sin_arg]

theorem cover (x : Lines ℝ 2) : x ∈ range (strip P) ∪ range (disk P) := by
  obtain ⟨v,rfl⟩ := P.homogeneous_quotient.surjective x
  let z : ℂ := ⟨v.val 0,v.val 1⟩
  let w := v.val 2
  rcases lt_or_ge ‖z‖ |w| with h|h
  · have hw := (norm_nonneg z).trans_lt h
    have hn := abs_pos.mp hw
    have hz : ‖w⁻¹ • z‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ hw,mul_one]
      exact h.le
    refine Or.inr ⟨⟨w⁻¹ • z,hz⟩,Eq.symm ((homogeneous_eq P _ _).mpr
      ⟨Units.mk0 w hn,?_⟩)⟩
    have hwz : w • (w⁻¹ • z) = z := smul_inv_smul₀ hn z
    funext i
    fin_cases i
    · have e := congrArg Complex.re hwz; rw [Complex.smul_re] at e; exact e
    · have e := congrArg Complex.im hwz; rw [Complex.smul_im] at e; exact e
    · exact mul_one w
  · have hz : ‖z‖ ≠ 0 := by
      intro he
      have hz := norm_eq_zero.mp he
      have hw : w = 0 := abs_nonpos_iff.mp (h.trans he.le)
      apply v.property
      funext i
      fin_cases i
      · simpa only [Complex.smul_re] using! congrArg Complex.re hz
      · simpa only [Complex.smul_im] using! congrArg Complex.im hz
      · exact hw
    have hi : w / ‖z‖ ∈ Icc (-1:ℝ) 1 := by
      apply abs_le.mp
      rw [abs_div,abs_of_nonneg (norm_nonneg z),div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) hz.symm),one_mul]
      exact h
    refine Or.inl ⟨(z.arg/π,⟨w / ‖z‖,hi⟩),Eq.symm ((homogeneous_eq P _ _).mpr
      ⟨Units.mk0 ‖z‖ hz,?_⟩)⟩
    funext i
    fin_cases i
    · simpa only [Complex.smul_re] using! congrArg Complex.re (polar_arg z)
    · simpa only [Complex.smul_im] using! congrArg Complex.im (polar_arg z)
    · exact mul_div_cancel₀ w hz

theorem meet (p : Strip) (z : CapDisk) :
    strip P p = disk P z ↔ |p.2.val| = 1 ∧ p.2.val • z.val = polar p.1 := by
  rw [strip,disk,homogeneous_eq]
  constructor
  · rintro ⟨a,ha⟩
    have hw : a.val * 1 = p.2.val := congrFun ha 2
    rw [mul_one] at hw
    have he : p.2.val • z.val = polar p.1 := by
      rw [← hw]
      apply Complex.ext
      · rw [Complex.smul_re]; exact congrFun ha 0
      · rw [Complex.smul_im]; exact congrFun ha 1
    have hn := congrArg norm he
    rw [norm_smul,Real.norm_eq_abs,polar_norm] at hn
    refine ⟨le_antisymm (abs_le.mpr p.2.property) ?_,he⟩
    exact hn.ge.trans (mul_le_of_le_one_right (abs_nonneg _) z.property)
  · rintro ⟨hw,he⟩
    have hn := abs_pos.mp (show 0 < |p.2.val| by rw [hw]; norm_num)
    refine ⟨Units.mk0 p.2.val hn,?_⟩
    funext i
    fin_cases i
    · simpa only [Complex.smul_re] using! congrArg Complex.re he
    · simpa only [Complex.smul_im] using! congrArg Complex.im he
    · exact mul_one _

theorem disk_boundary (z : CapDisk) : disk P z ∈ range (strip P) ↔ ‖z.val‖ = 1 := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨hw,he⟩ := (meet P _ _).mp h
    have hn := congrArg norm he
    rwa [norm_smul,Real.norm_eq_abs,hw,one_mul,polar_norm] at hn
  · intro hz
    refine ⟨(z.val.arg/π,⟨1,by simp⟩),(meet P _ _).mpr ⟨by simp,?_⟩⟩
    simpa [hz] using (polar_arg z.val).symm


open scoped ContDiff
variable (G : Geometry ℝ 2 2)
variable {d : ℕ} {s : Set (ModelData.Euclidean d)} {x : s}

/-- A projective plot is smooth precisely when it admits a smooth nonzero
homogeneous representative up to pointwise rescaling. -/
theorem homogeneous_plot (v : s → NZ ℝ 2)
    (cv : ContinuousAt v x) :
    charts G.model s (P.homogeneous ∘ v) x ↔
    ∃ U : Set (ModelData.Euclidean d), IsOpen U ∧ x.val ∈ U ∧
      ∃ F : ModelData.Euclidean d → Fin 3 → ℝ, ContDiffOn ℝ ∞ F U ∧
        ∀ᶠ y in 𝓝 x, ∃ c : ℝ, c ≠ 0 ∧ F y.val = c • (v y).val := by
  obtain ⟨i,hi⟩ : ∃ i, (v x).val i ≠ 0 := by
    by_contra! hn
    exact (v x).property (funext hn)
  have hv (y : s) : pad (v y).val ∈ (P.homogeneous (v y)).space := by
    rw [P.homogeneous_span]
    exact Submodule.subset_span (mem_singleton _)
  have hx : (P.homogeneous ∘ v) x ∈ (G.chart i).source := by
    rw [G.source]
    exact ⟨_,hv x,by rw [pad_apply]; exact hi⟩
  have he : ∀ᶠ y in 𝓝 x, (v y).val i ≠ 0 :=
    (((continuous_apply i).comp continuous_subtype_val).continuousAt.comp cv).eventually
      (isOpen_ne.mem_nhds hi)
  have hf (y : s) (hy : (v y).val i ≠ 0) :
      (G.chart i ((P.homogeneous ∘ v) y)).val =
        G.coords (fun j => (v y).val (i.succAbove j) / (v y).val i) := by
    simpa only [pad_apply] using! G.formula i _ _ (hv y) (by rw [pad_apply]; exact hy)
  refine (DGlue.testChart G.model (G.smooth i) s _ x hx).trans ?_
  constructor
  · rintro ⟨_,U,o,m,F,hF,eF⟩
    let H : ModelData.Euclidean d → Fin 3 → ℝ :=
      fun z => i.insertNth (α := fun _ => ℝ) 1 (G.coords.symm (F z))
    refine ⟨U,o,m,H,?_,?_⟩
    · apply contDiffOn_pi.mpr
      intro j
      cases j using Fin.succAboveCases i
      · simp only [H,Fin.insertNth_apply_same]; exact contDiffOn_const
      · simp only [H,Fin.insertNth_apply_succAbove]
        exact contDiffOn_pi.mp (G.coords.symm.contDiff.comp_contDiffOn hF) _
    · filter_upwards [he,eF] with y hy ey
      refine ⟨((v y).val i)⁻¹,inv_ne_zero hy,?_⟩
      change F y.val = (G.chart i ((P.homogeneous ∘ v) y)).val at ey
      unfold H
      rw [ey,hf y hy,G.coords.symm_apply_apply]
      funext j
      cases j using Fin.succAboveCases i <;> simp [hy,div_eq_inv_mul]
  · rintro ⟨U,o,m,F,hF,eF⟩
    obtain ⟨c,hc,ec⟩ := eF.self_of_nhds
    have hn : F x.val i ≠ 0 := by rw [ec]; exact mul_ne_zero hc hi
    let V := U ∩ {z | F z i ≠ 0}
    have oV : IsOpen V := (contDiffOn_pi.mp hF i).continuousOn.isOpen_inter_preimage o
      isOpen_ne
    have hV : ContDiffOn ℝ ∞ (fun z => G.coords (fun j => F z (i.succAbove j) / F z i)) V := by
      apply G.coords.contDiff.comp_contDiffOn
      apply contDiffOn_pi.mpr
      intro j
      exact ((contDiffOn_pi.mp hF _).mono inter_subset_left).div
        ((contDiffOn_pi.mp hF _).mono inter_subset_left) (fun z hz => hz.2)
    refine ⟨P.homogeneous_quotient.continuous.continuousAt.comp cv,V,oV,⟨m,hn⟩,_,hV,?_⟩
    filter_upwards [he,eF] with y hy ey
    obtain ⟨a,ha,ea⟩ := ey
    simp only [Function.comp_apply] at *
    simp only [ea,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ ha]
    exact (hf y hy).symm


def dot (a : ℝ) (v : Fin 3 → ℝ) := v 0 * cos a + v 1 * sin a
def cross (a : ℝ) (v : Fin 3 → ℝ) := v 1 * cos a - v 0 * sin a

theorem dot_strip (p : Strip) (a c : ℝ) :
    dot a (c • (stripVec p).val) = c * cos (p.1 * π - a) := by
  simp [dot,stripVec,cos_sub]
  ring

theorem cross_strip (p : Strip) (a c : ℝ) :
    cross a (c • (stripVec p).val) = c * sin (p.1 * π - a) := by
  simp [cross,stripVec,sin_sub]
  ring

def angleDiff (a : ℝ) (v : Fin 3 → ℝ) := arctan (cross a v / dot a v)

def readStrip (a : ℝ) (v : Fin 3 → ℝ) : ℝ × ℝ :=
  ((angleDiff a v + a) / π, v 2 * cos (angleDiff a v) / dot a v)

theorem read_strip (p : Strip) {c a : ℝ} (hc : c ≠ 0)
    (h : p.1 * π - a ∈ Ioo (-(π/2)) (π/2)) :
    readStrip a (c • (stripVec p).val) = (p.1,p.2.val) := by
  have hd : angleDiff a (c • (stripVec p).val) = p.1 * π - a := by
    unfold angleDiff
    rw [cross_strip,dot_strip,mul_div_mul_left _ _ hc,← tan_eq_sin_div_cos,arctan_tan h.1 h.2]
  unfold readStrip
  rw [hd,dot_strip,sub_add_cancel,mul_div_cancel_right₀ _ Real.pi_ne_zero]
  have hn := (cos_pos_of_mem_Ioo h).ne'
  refine Prod.ext rfl ?_
  change c * p.2.val * cos (p.1 * π - a) / (c * cos (p.1 * π - a)) = p.2.val
  field_simp

theorem read_smooth (a : ℝ) : ContDiffOn ℝ ∞ (readStrip a) {v | dot a v ≠ 0} := by
  have hd : ContDiff ℝ ∞ (dot a) := by unfold dot; fun_prop
  have he : ContDiff ℝ ∞ (cross a) := by unfold cross; fun_prop
  have ha : ContDiffOn ℝ ∞ (angleDiff a) {v | dot a v ≠ 0} :=
    contDiff_arctan.comp_contDiffOn (he.contDiffOn.div hd.contDiffOn (fun _ h => h))
  exact ((ha.add contDiffOn_const).div_const _).prodMk
    (((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (2 : Fin 3)).contDiffOn.mul ha.cos).div hd.contDiffOn (fun _ h => h))

theorem strip_plot (f : s → Strip) (cf : ContinuousAt f x) :
    ambient (fun z : Strip => (z.1,z.2.val)) s f x ↔ charts G.model s (strip P ∘ f) x := by
  have cv : Continuous stripVec := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro i
    fin_cases i <;> simp [stripVec] <;> fun_prop
  rw [show strip P ∘ f = P.homogeneous ∘ (stripVec ∘ f) from rfl,
    homogeneous_plot P G _ (cv.continuousAt.comp cf)]
  constructor
  · rintro ⟨U,o,m,F,hF,eF⟩
    refine ⟨U,o,m,fun y => ![cos ((F y).1 * π),sin ((F y).1 * π),(F y).2],?_,?_⟩
    · apply contDiffOn_pi.mpr
      intro i
      fin_cases i
      · exact (hF.fst.mul contDiffOn_const).cos
      · exact (hF.fst.mul contDiffOn_const).sin
      · exact hF.snd
    · filter_upwards [eF] with y ey
      refine ⟨1,one_ne_zero,?_⟩
      rw [one_smul,ey]
      rfl
  · rintro ⟨U,o,m,F,hF,eF⟩
    let a := (f x).1 * π
    have hdot : dot a (F x.val) ≠ 0 := by
      obtain ⟨c,hc,ec⟩ := eF.self_of_nhds
      rw [ec,Function.comp_apply,dot_strip]
      simpa [a] using hc
    have op : IsOpen {v | dot a v ≠ 0} := isOpen_ne.preimage
      (show Continuous (dot a) by unfold dot; fun_prop)
    have near : ∀ᶠ y in 𝓝 x, (f y).1 * π - a ∈ Ioo (-(π/2)) (π/2) := by
      apply (show ContinuousAt (fun y => (f y).1 * π - a) x from
        (cf.fst.mul continuousAt_const).sub continuousAt_const).eventually
      apply isOpen_Ioo.mem_nhds
      simp only [a,sub_self,mem_Ioo]
      constructor <;> linarith [Real.pi_pos]
    refine ⟨_,hF.continuousOn.isOpen_inter_preimage o op,⟨m,hdot⟩,_,(read_smooth a).comp_inter hF,?_⟩
    filter_upwards [eF,near] with y ey hy
    obtain ⟨c,hc,ec⟩ := ey
    change readStrip a (F y.val) = _
    rw [ec]
    exact read_strip _ hc hy


theorem disk_embedding : IsEmbedding (disk P) := by
  have := (exists_realGeometry 2).choose.model.topologicalManifold.hausdorff
  have : CompactSpace CapDisk := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0:ℂ) 1
  exact ((disk_cont P).isClosedEmbedding (disk_injective P)).isEmbedding

theorem disk_plot (z : CapDisk) :
    matchesAt (ambient Subtype.val) (charts G.model) (disk P) z := by
  intro k s f x _
  have cv : Continuous diskVec := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro i
    fin_cases i <;> simp [diskVec] <;> fun_prop
  constructor
  · rintro ⟨U,o,m,F,hF,eF⟩
    have cf : ContinuousAt f x := by
      apply IsInducing.subtypeVal.continuousAt_iff.mpr
      exact ((hF.continuousOn.continuousAt (o.mem_nhds m)).comp
        continuous_subtype_val.continuousAt).congr eF
    apply (homogeneous_plot P G (diskVec ∘ f) (cv.continuousAt.comp cf)).mpr
    refine ⟨U,o,m,fun y => ![(F y).re,(F y).im,1],?_,?_⟩
    · apply contDiffOn_pi.mpr
      intro i
      fin_cases i
      · exact Complex.reCLM.contDiff.comp_contDiffOn hF
      · exact Complex.imCLM.contDiff.comp_contDiffOn hF
      · exact contDiffOn_const
    · filter_upwards [eF] with y ey
      exact ⟨1,one_ne_zero,by rw [one_smul,ey]; rfl⟩
  · intro h
    have cf : ContinuousAt f x := (disk_embedding P).isInducing.continuousAt_iff.mpr h.1
    obtain ⟨U,o,m,F,hF,eF⟩ := (homogeneous_plot P G (diskVec ∘ f)
      (cv.continuousAt.comp cf)).mp h
    obtain ⟨c,hc,ec⟩ := eF.self_of_nhds
    have hn : F x.val 2 ≠ 0 := by rw [ec]; exact mul_ne_zero hc one_ne_zero
    let V := U ∩ {y | F y 2 ≠ 0}
    have op : IsOpen V := (contDiffOn_pi.mp hF 2).continuousOn.isOpen_inter_preimage o isOpen_ne
    have hv (i : Fin 3) : ContDiffOn ℝ ∞ (fun y => F y i / F y 2) V :=
      ((contDiffOn_pi.mp hF i).mono inter_subset_left).div
        ((contDiffOn_pi.mp hF 2).mono inter_subset_left) (fun y hy => hy.2)
    refine ⟨V,op,⟨m,hn⟩,fun y => (F y 0 / F y 2 : ℝ) + (F y 1 / F y 2 : ℝ) * Complex.I,
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (hv 0)).add
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hv 1)).mul contDiffOn_const),?_⟩
    filter_upwards [eF] with y hy
    obtain ⟨a,ha,ea⟩ := hy
    rw [ea]
    simp [diskVec,ha,mul_div_cancel_left₀,Complex.re_add_im]

theorem strip_boundary (p : Strip) : strip P p ∈ range (disk P) ↔ |p.2.val| = 1 := by
  constructor
  · rintro ⟨z,hz⟩
    exact ((meet P p z).mp hz.symm).1
  · intro h
    have hn : ‖p.2.val • polar p.1‖ ≤ 1 := by rw [norm_smul,Real.norm_eq_abs,h,polar_norm,one_mul]
    refine ⟨⟨_,hn⟩,Eq.symm ((meet P _ _).mpr ⟨h,?_⟩)⟩
    change p.2.val • p.2.val • polar p.1 = _
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with e|e <;> simp [e]

/-- Descend the homogeneous strip model through any Mobius parametrization. -/
theorem punctured {W : Body.{u} 2} [CompactSpace W.X] (hm : Mobius W) :
    ∃ j : W.X → Lines ℝ 2, IsEmbedding j ∧
      (∀ z, matchesAt (charts W.smooth) (charts G.model) j z) ∧
      range j = range (strip P) ∧
      ∀ x, j x ∈ range (disk P) ↔ x ∈ boundary W.smooth := by
  obtain ⟨q,hq,sq,plots,bd,eq⟩ := hm
  choose r hr using (show ∀ x, ∃ p, q p = x from sq)
  let j : W.X → Lines ℝ 2 := strip P ∘ r
  have hj (p : Strip) : j (q p) = strip P p := (deck P _ _).mpr ((eq _ _).mp (hr _))
  have cj : Continuous j := by
    apply (hq.isOpenMap.isQuotientMap hq.continuous sq).continuous_iff.mpr
    rw [show j ∘ q = strip P from funext hj]
    exact strip_cont P
  have ij : Function.Injective j := by
    intro x y h
    exact (hr x).symm.trans (((eq _ _).mpr ((deck P _ _).mp h)).trans (hr y))
  have := G.model.topologicalManifold.hausdorff
  have emb := (cj.isClosedEmbedding ij).isEmbedding
  refine ⟨j,emb,?_,?_,?_⟩
  · intro z d s f x _
    by_cases cf : ContinuousAt f x
    · obtain ⟨e,he,qe⟩ := hq (r (f x))
      have ht : f x ∈ e.target := by
        have h := e.map_source he
        rwa [← qe,hr] at h
      let g := e.symm ∘ f
      have cg : ContinuousAt g x := (e.symm.continuousAt ht).comp cf
      have eg : q ∘ g =ᶠ[𝓝 x] f := by
        filter_upwards [cf.eventually (e.open_target.mem_nhds ht)] with y hy
        rw [qe]
        exact e.right_inv hy
      have ep : strip P ∘ g =ᶠ[𝓝 x] j ∘ f := by
        filter_upwards [eg] with y hy
        exact (hj _).symm.trans (congrArg j hy)
      exact (DGlue.chartsCongr W.smooth eg).symm.trans ((plots d s g x cg).symm.trans
        ((strip_plot P G g cg).trans (DGlue.chartsCongr G.model ep)))
    · exact iff_of_false (fun h => cf h.1) (fun h => cf (emb.isInducing.continuousAt_iff.mpr h.1))
  · exact Subset.antisymm (range_comp_subset_range _ _)
      (range_subset_iff.mpr (fun p => ⟨q p,hj p⟩))
  · intro x
    obtain ⟨p,rfl⟩ := sq x
    rw [hj,strip_boundary,bd]


/-- The smooth disk and Möbius models cover the actual real Grassmannian
of lines. Their intersection is exactly the boundary in each piece. -/
theorem decomposition {W : Body.{u} 2} [CompactSpace W.X] (hm : Mobius W) :
    ∃ (H : Geometry ℝ 2 2) (j : W.X → Lines ℝ 2) (k : CapDisk → Lines ℝ 2),
      IsEmbedding j ∧ IsEmbedding k ∧
      (∀ x, matchesAt (charts W.smooth) (charts H.model) j x) ∧
      (∀ z, matchesAt (ambient Subtype.val) (charts H.model) k z) ∧
      range j ∪ range k = univ ∧
      (∀ x, j x ∈ range k ↔ x ∈ boundary W.smooth) ∧
      (∀ z, k z ∈ range j ↔ ‖z.val‖ = 1) := by
  obtain ⟨p,_⟩ := exists_presentations ℝ
  obtain ⟨H,_⟩ := exists_realGeometry 2
  obtain ⟨j,ej,sj,rj,bj⟩ := punctured (p 2) H hm
  refine ⟨H,j,disk (p 2),ej,disk_embedding _,sj,disk_plot _ _,?_,bj,?_⟩
  · rw [rj]
    exact eq_univ_of_forall (cover _)
  · rw [rj]
    exact disk_boundary _

end ProjectiveBand

namespace SphereBand
open scoped ContDiff

def pack (u : V 2) (z : ℝ) : V 3 := WithLp.toLp 2 ![u 0,u 1,z]
def flat (p : V 3) : V 2 := WithLp.toLp 2 ![p 0,p 1]

@[simp] theorem flat_pack (u : V 2) (z : ℝ) : flat (pack u z) = u := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem pack_flat (p : V 3) : pack (flat p) (p 2) = p := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem height_pack (u : V 2) (z : ℝ) : pack u z 2 = z := rfl

theorem pack_sq (u : V 2) (z : ℝ) : ‖pack u z‖ ^ 2 = ‖u‖ ^ 2 + z^2 := by
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,pack,add_assoc]

theorem flat_sq (p : Sphere 3) : ‖flat p.val‖ ^ 2 + p.val 2 ^ 2 = 1 := by
  rw [← pack_sq,pack_flat,p.property,one_pow]

theorem pack_smooth : ContDiff ℝ ∞ (fun p : V 2 × ℝ => pack p.1 p.2) := by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · exact contDiff_euclidean.mp contDiff_fst 0
  · exact contDiff_euclidean.mp contDiff_fst 1
  · exact contDiff_snd

theorem flat_smooth : ContDiff ℝ ∞ flat := by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · exact contDiff_euclidean.mp contDiff_id 0
  · exact contDiff_euclidean.mp contDiff_id 1

theorem height_smooth : ContDiff ℝ ∞ (fun p : V 3 => p 2) :=
  contDiff_euclidean.mp contDiff_id 2

def rad (z : ℝ) := Real.sqrt (1 - z^2)
def height (t : unitInterval) := t.val - 1/2
def radius := rad (1/2)

theorem height_bound (t : unitInterval) : |height t| ≤ 1/2 := by
  unfold height
  exact abs_le.mpr ⟨by linarith [t.property.1],by linarith [t.property.2]⟩

theorem rad_pos {z : ℝ} (hz : |z| ≤ 1/2) : 0 < rad z := by
  apply Real.sqrt_pos.mpr
  nlinarith [sq_abs z,abs_nonneg z]

theorem rad_sq {z : ℝ} (hz : |z| ≤ 1/2) : rad z ^ 2 = 1 - z^2 := by
  apply Real.sq_sqrt
  nlinarith [sq_abs z,abs_nonneg z]

theorem radius_pos : 0 < radius := rad_pos (by norm_num)
theorem radius_sq : radius ^ 2 = 3/4 := by
  unfold radius
  rw [rad_sq (by norm_num : |(1:ℝ)/2| ≤ 1/2)]
  norm_num

abbrev Belt := Sphere 2 × unitInterval

def belt (p : Belt) : Sphere 3 :=
  ⟨pack (rad (height p.2) • p.1.val) (height p.2),by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [pack_sq,norm_smul,p.1.property,mul_one,Real.norm_eq_abs,sq_abs,rad_sq (height_bound _)]
    ring⟩

def sign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

theorem sign_sq (i : Fin 2) : sign i ^ 2 = 1 := by unfold sign; split <;> norm_num

def level (x : V 2) := Real.sqrt (1 - ‖radius • x‖ ^ 2)

theorem level_sq (x : Disk 2) : level x.val ^ 2 = 1 - ‖radius • x.val‖ ^ 2 := by
  apply Real.sq_sqrt
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,radius_sq]
  nlinarith [x.property,norm_nonneg x.val]

def cap (p : Fin 2 × Disk 2) : Sphere 3 :=
  ⟨pack (radius • p.2.val) (sign p.1 * level p.2.val),by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [pack_sq,mul_pow,sign_sq,level_sq]
    ring⟩

theorem belt_range (x : Sphere 3) : x ∈ range belt ↔ |x.val 2| ≤ 1/2 := by
  constructor
  · rintro ⟨p,rfl⟩
    exact height_bound _
  · intro hx
    let z := x.val 2
    let t : unitInterval := ⟨z+1/2,by
      obtain ⟨l,r⟩ := abs_le.mp hx
      unfold z
      constructor <;> linarith⟩
    have ht : height t = z := add_sub_cancel_right _ _
    have he : ‖flat x.val‖ = rad z := by
      apply (sq_eq_sq₀ (norm_nonneg _) (rad_pos hx).le).mp
      rw [rad_sq hx]
      linarith [flat_sq x]
    have hn : ‖(rad z)⁻¹ • flat x.val‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (rad_pos hx),he,inv_mul_cancel₀ (rad_pos hx).ne']
    refine ⟨(⟨_,hn⟩,t),Subtype.ext ?_⟩
    have hcancel : rad z • (rad z)⁻¹ • flat x.val = flat x.val := smul_inv_smul₀ (rad_pos hx).ne' _
    simp only [belt,ht,hcancel]
    exact pack_flat _

theorem cap_range (x : Sphere 3) : x ∈ range cap ↔ 1/2 ≤ |x.val 2| := by
  constructor
  · rintro ⟨⟨i,y⟩,rfl⟩
    change (1:ℝ)/2 ≤ |sign i * level y.val|
    apply (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp
    rw [sq_abs,mul_pow,sign_sq,level_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,radius_sq]
    nlinarith [y.property,norm_nonneg y.val]
  · intro hx
    have hr : ‖flat x.val‖ ≤ radius := by
      apply (sq_le_sq₀ (norm_nonneg _) radius_pos.le).mp
      rw [radius_sq]
      nlinarith [flat_sq x,sq_abs (x.val 2)]
    let y : Disk 2 := ⟨radius⁻¹ • flat x.val,by
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos radius_pos,inv_mul_le_iff₀ radius_pos,mul_one]
      exact hr⟩
    have hy : radius • y.val = flat x.val := smul_inv_smul₀ radius_pos.ne' _
    have hl : level y.val = |x.val 2| := by
      apply (sq_eq_sq₀ (show 0 ≤ level y.val from Real.sqrt_nonneg _) (abs_nonneg _)).mp
      rw [level_sq,hy,sq_abs]
      linarith [flat_sq x]
    let i : Fin 2 := if 0 ≤ x.val 2 then 0 else 1
    have hi : sign i * |x.val 2| = x.val 2 := by
      by_cases h : 0 ≤ x.val 2
      · simp [i,h,sign,abs_of_nonneg h]
      · simp [i,h,sign,abs_of_neg (lt_of_not_ge h)]
    exact ⟨(i,y),Subtype.ext (by simp only [cap,hy,hl,hi,pack_flat])⟩


theorem cap_boundary (p : Fin 2 × Disk 2) : cap p ∈ range belt ↔ ‖p.2.val‖ = 1 := by
  rw [belt_range]
  change |sign p.1 * level p.2.val| ≤ 1/2 ↔ _
  rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2),sq_abs,mul_pow,
    sign_sq,level_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,radius_sq]
  constructor
  · intro h
    nlinarith [p.2.property,norm_nonneg p.2.val]
  · intro h
    rw [h]
    norm_num

theorem belt_boundary (p : Belt) : belt p ∈ range cap ↔ p.2 = 0 ∨ p.2 = 1 := by
  rw [cap_range]
  change 1/2 ≤ |height p.2| ↔ _
  rw [show ((1:ℝ)/2 ≤ |height p.2|) ↔ |height p.2| = 1/2 from
    ⟨fun h => le_antisymm (height_bound _) h,fun h => h.ge⟩,abs_eq (by norm_num : (0:ℝ) ≤ 1/2)]
  unfold height
  constructor
  · rintro (h|h)
    · exact Or.inr (Subtype.ext (show p.2.val = 1 by linarith))
    · exact Or.inl (Subtype.ext (show p.2.val = 0 by linarith))
  · rintro (h|h) <;> rw [h] <;> norm_num

theorem cap_inj : Function.Injective cap := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  have h := congrArg (fun p : Sphere 3 => flat p.val) e
  simp only [cap,flat_pack] at h
  have he : x = y := Subtype.ext (smul_right_injective _ radius_pos.ne' h)
  subst y
  have he := congrArg (fun p : Sphere 3 => p.val 2) e
  change sign i * level x.val = sign j * level x.val at he
  have hp : level x.val ≠ 0 := by
    have le := level_sq x
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,radius_sq] at le
    intro hz
    nlinarith [x.property,norm_nonneg x.val]
  have hs := mul_right_cancel₀ hp he
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [sign] at hs

theorem belt_inj : Function.Injective belt := by
  rintro ⟨x,t⟩ ⟨y,r⟩ e
  have h := congrArg (fun p : Sphere 3 => p.val 2) e
  change t.val - 1/2 = r.val - 1/2 at h
  have ht : t = r := Subtype.ext (sub_left_inj.mp h)
  subst r
  have he := congrArg (fun p : Sphere 3 => flat p.val) e
  simp only [belt,flat_pack] at he
  exact Prod.ext (Subtype.ext (smul_right_injective _ (rad_pos (height_bound t)).ne' he)) rfl

theorem cap_cont : Continuous cap := by
  have cs : Continuous sign := continuous_of_discreteTopology
  have cl : Continuous level := by unfold level; fun_prop
  apply continuous_induced_rng.mpr
  exact pack_smooth.continuous.comp (((continuous_const (y := radius)).smul (continuous_subtype_val.comp continuous_snd)).prodMk
    ((cs.comp continuous_fst).mul (cl.comp (continuous_subtype_val.comp continuous_snd))))

theorem belt_cont : Continuous belt := by
  have ch : Continuous height := by unfold height; fun_prop
  have cr : Continuous rad := by unfold rad; fun_prop
  apply continuous_induced_rng.mpr
  exact pack_smooth.continuous.comp (((cr.comp (ch.comp continuous_snd)).smul
    (continuous_subtype_val.comp continuous_fst)).prodMk (ch.comp continuous_snd))

theorem belt_embedding : IsEmbedding belt := by
  have : CompactSpace (Sphere 2) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V 2) 1
  exact (belt_cont.isClosedEmbedding belt_inj).isEmbedding

theorem cap_embedding : IsEmbedding cap := by
  have : CompactSpace (Disk 2) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : V 2) 1
  exact (cap_cont.isClosedEmbedding cap_inj).isEmbedding


theorem cap_plot (i : Fin 2) (z : Disk 2) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val)
      (fun p => cap (i,p)) z := by
  intro d s f x _
  constructor
  · rintro ⟨U,o,m,F,hF,eF⟩
    let b := fun y => 1 - ‖radius • F y‖ ^ 2
    have hb : ContDiffOn ℝ ∞ b U :=
      contDiffOn_const.sub ((hF.const_smul radius).norm_sq ℝ)
    have hn : b x.val ≠ 0 := by
      change 1 - ‖radius • F x.val‖ ^ 2 ≠ 0
      rw [show F x.val = (f x).val from eF.eq_of_nhds,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,radius_sq]
      nlinarith [(f x).property,norm_nonneg (f x).val]
    let V := U ∩ {y | b y ≠ 0}
    have hV : IsOpen V := hb.continuousOn.isOpen_inter_preimage o isOpen_ne
    have hl : ContDiffOn ℝ ∞ (fun y => level (F y)) V :=
      (hb.mono inter_subset_left).sqrt (fun y hy => hy.2)
    refine ⟨V,hV,⟨m,hn⟩,_,pack_smooth.comp_contDiffOn
      (((hF.const_smul radius).mono inter_subset_left).prodMk
        ((contDiffOn_const (c := sign i)).mul hl)),?_⟩
    filter_upwards [eF] with y hy
    change pack (radius • F y.val) (sign i * level (F y.val)) = _
    rw [hy]
    rfl
  · rintro ⟨U,o,m,F,hF,eF⟩
    refine ⟨U,o,m,_,(flat_smooth.comp_contDiffOn hF).const_smul radius⁻¹,?_⟩
    filter_upwards [eF] with y hy
    change radius⁻¹ • flat (F y.val) = (f y).val
    rw [show F y.val = (cap (i,f y)).val from hy]
    simp only [cap,flat_pack]
    exact inv_smul_smul₀ radius_pos.ne' _

theorem rad_smooth {d : ℕ} {U : Set (ModelData.Euclidean d)} {x : ModelData.Euclidean d}
    {t : ModelData.Euclidean d → ℝ} (o : IsOpen U) (m : x ∈ U)
    (ht : ContDiffOn ℝ ∞ t U) (h : |t x| ≤ 1/2) :
    ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ ContDiffOn ℝ ∞ (rad ∘ t) V ∧
      ∀ y ∈ V, rad (t y) ≠ 0 := by
  have hg : ContDiffOn ℝ ∞ (fun y => 1 - (t y)^2) U := contDiffOn_const.sub (ht.pow 2)
  let V := U ∩ {y | 0 < 1 - (t y)^2}
  have hp : 0 < 1 - (t x)^2 := by nlinarith [sq_abs (t x),abs_nonneg (t x)]
  exact ⟨V,inter_subset_left,hg.continuousOn.isOpen_inter_preimage o isOpen_Ioi,⟨m,hp⟩,
    (hg.mono inter_subset_left).sqrt (fun _ hy => hy.2.ne'),
    fun _ hy => (Real.sqrt_pos.mpr hy.2).ne'⟩

theorem belt_plot (p : Belt) :
    matchesAt (pair (ambient Subtype.val) (ambient Subtype.val))
      (ambient Subtype.val) belt p := by
  intro d s f x _
  constructor
  · rintro ⟨⟨U,o,m,F,hF,eF⟩,⟨T,b,k,H,hH,eH⟩⟩
    let t := fun y => H y - 1/2
    have ht : ContDiffOn ℝ ∞ t T := hH.sub contDiffOn_const
    have h : |t x.val| ≤ 1/2 := by
      unfold t
      rw [show H x.val = (f x).2.val from eH.eq_of_nhds]
      exact height_bound _
    obtain ⟨V,vt,v,w,hr,_⟩ := rad_smooth b k ht h
    refine ⟨U ∩ V,o.inter v,⟨m,w⟩,_,pack_smooth.comp_contDiffOn
      (((hr.mono inter_subset_right).smul (hF.mono inter_subset_left)).prodMk
        (ht.mono (inter_subset_right.trans vt))),?_⟩
    filter_upwards [eF,eH] with y hy ey
    change pack (rad (H y.val - 1/2) • F y.val) (H y.val - 1/2) = _
    rw [ey,hy]
    rfl
  · rintro ⟨U,o,m,F,hF,eF⟩
    let t := fun y => F y 2
    have ht : ContDiffOn ℝ ∞ t U := height_smooth.comp_contDiffOn hF
    have h : |t x.val| ≤ 1/2 := by
      unfold t
      rw [show F x.val = (belt (f x)).val from eF.eq_of_nhds]
      exact height_bound _
    obtain ⟨V,vu,v,w,hr,hn⟩ := rad_smooth o m ht h
    constructor
    · refine ⟨V,v,w,_,(hr.inv hn).smul (flat_smooth.comp_contDiffOn (hF.mono vu)),?_⟩
      filter_upwards [eF] with y hy
      change (rad (F y.val 2))⁻¹ • flat (F y.val) = (f y).1.val
      rw [show F y.val = (belt (f y)).val from hy]
      simp only [belt,height_pack,flat_pack]
      exact inv_smul_smul₀ (rad_pos (height_bound _)).ne' _
    · refine ⟨U,o,m,_,ht.add (contDiffOn_const (c := (1:ℝ)/2)),?_⟩
      filter_upwards [eF] with y hy
      change F y.val 2 + 1/2 = (f y).2.val
      rw [show F y.val = (belt (f y)).val from hy]
      exact sub_add_cancel _ _


def insert : Belt ≃ₜ (Fin 1 × Belt) where
  toFun p := (0,p)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  continuous_toFun := continuous_const.prodMk continuous_id
  continuous_invFun := continuous_snd

theorem param {W : Body.{u} 2} (h : Annuli W 1) :
    ∃ e : Belt ≃ₜ W.X,
      (∀ p, matchesAt (pair (ambient Subtype.val) (ambient Subtype.val))
        (charts W.smooth) e p) ∧
      ∀ p, e p ∈ boundary W.smooth ↔ p.2 = 0 ∨ p.2 = 1 := by
  obtain ⟨e,t,b⟩ := h
  exact ⟨insert.trans e,t 0,b 0⟩

/-- The compact annulus is a spherical belt and its two missing open pieces
are the interiors of smooth disks. -/
theorem decomposition {W : Body.{u} 2} (h : Annuli W 1) :
    ∃ j : W.X → Sphere 3, IsEmbedding j ∧
      (∀ x, matchesAt (charts W.smooth) (ambient Subtype.val) j x) ∧
      range j = range belt ∧ range j ∪ range cap = univ ∧
      (∀ x, j x ∈ range cap ↔ x ∈ boundary W.smooth) ∧
      (∀ p, cap p ∈ range j ↔ ‖p.2.val‖ = 1) := by
  obtain ⟨e,t,b⟩ := param h
  have eq : range (belt ∘ e.symm) = range belt := by
    rw [range_comp,e.symm.surjective.range_eq,image_univ]
  refine ⟨belt ∘ e.symm,belt_embedding.comp e.symm.isEmbedding,?_,eq,?_,?_,?_⟩
  · intro z d s f x _
    have he : e ∘ (e.symm ∘ f) = f := by ext; simp
    have h₁ := t _ d s (e.symm ∘ f) x rfl
    rw [he] at h₁
    exact h₁.symm.trans (belt_plot _ d s (e.symm ∘ f) x rfl)
  · rw [eq]
    apply eq_univ_of_forall
    intro x
    rw [mem_union,belt_range,cap_range]
    exact le_total _ _
  · intro x
    simpa only [Function.comp_apply,belt_boundary,e.apply_symm_apply] using (b (e.symm x)).symm
  · rw [eq]
    exact cap_boundary

end SphereBand

/-- A decomposition in a single ambient smooth model, before comparing
the choice of collars in the input. -/
structure Pieces (E : Input.{u} 1) {X : Type} [TopologicalSpace X] (T : Plots X) where
  i : E.M.X → X
  j : E.N.X → X
  left : IsEmbedding i
  right : IsEmbedding j
  leftPlots : ∀ x, matchesAt (charts E.M.smooth) T i x
  rightPlots : ∀ y, matchesAt (charts E.N.smooth) T j y
  cover : range i ∪ range j = univ
  leftBoundary : ∀ x, i x ∈ range j ↔ x ∈ boundary E.M.smooth
  rightBoundary : ∀ y, j y ∈ range i ↔ y ∈ boundary E.N.smooth

section Pieces
variable {X : Type} [TopologicalSpace X] {T : Plots X}

/-- The collar at height zero tests the smooth structure on its base. -/
theorem collarBase {A : Closed.{u} 1} {W : Body.{u} 2} {i : A.X → W.X}
    (c : Collar A.smooth W i) :
    IsEmbedding i ∧ ∀ z, matchesAt (charts A.smooth) (charts W.smooth) i z := by
  let t : Ico (0:ℝ) c.width := ⟨0,le_rfl,c.pos⟩
  have e : c.j ∘ (fun x => (x,t)) = i := funext c.base
  constructor
  · rw [← e]
    exact c.product.1.isEmbedding.comp (isEmbedding_prodMkLeft t)
  intro z d s f x _
  have h := c.product.2 _ d s (fun y => (f y,t)) x rfl
  rw [show c.j ∘ (fun y => (f y,t)) = i ∘ f from funext fun y => c.base (f y)] at h
  exact (show charts A.smooth s f x ↔
    pair (charts A.smooth) (ambient Subtype.val) s (fun y => (f y,t)) x from
    ⟨fun h₁ => ⟨h₁,univ,isOpen_univ,mem_univ _,fun _ => (0:ℝ),contDiffOn_const,
      Filter.EventuallyEq.rfl⟩,fun h₁ => h₁.1⟩).trans h

/-- The ambient model determines an attaching diffeomorphism with no
assumption on the orientation of the given boundary parametrizations. -/
theorem Pieces.attaching (M : Pieces C T) (full : Full C) :
    ∃ h, IsDiffeomorphism C.A.smooth C.B.smooth h ∧
      ∀ a, M.i (C.F.map a) = M.j (C.G.map (h a)) := by
  obtain ⟨ef,pf⟩ := collarBase (A := C.A) C.L
  obtain ⟨eg,pg⟩ := collarBase (A := C.B) C.R
  let f := M.i ∘ C.F.map
  let g := M.j ∘ C.G.map
  have left : IsEmbedding f := M.left.comp ef
  have right : IsEmbedding g := M.right.comp eg
  have ex (a) : ∃ b, f a = g b := by
    have hx : C.F.map a ∈ boundary C.M.smooth := by rw [← full.1]; exact mem_range_self _
    obtain ⟨y,hy⟩ := (M.leftBoundary _).mpr hx
    have hy' := (M.rightBoundary y).mp ⟨_,hy.symm⟩
    rw [← full.2] at hy'
    obtain ⟨b,rfl⟩ := hy'
    exact ⟨b,hy.symm⟩
  choose h eh using ex
  have ey (b) : ∃ a, f a = g b := by
    have hy : C.G.map b ∈ boundary C.N.smooth := by rw [← full.2]; exact mem_range_self _
    obtain ⟨x,hx⟩ := (M.rightBoundary _).mpr hy
    have hx' := (M.leftBoundary x).mp ⟨_,hx.symm⟩
    rw [← full.1] at hx'
    obtain ⟨a,rfl⟩ := hx'
    exact ⟨a,hx⟩
  choose k ek using ey
  have l : Function.LeftInverse k h := fun a => left.injective ((ek _).trans (eh a).symm)
  have r : Function.RightInverse k h := fun b => right.injective ((eh _).symm.trans (ek b))
  have ch : Continuous h := right.isInducing.continuous_iff.mpr (left.continuous.congr eh)
  have ck : Continuous k := left.isInducing.continuous_iff.mpr
    (right.continuous.congr (fun b => (ek b).symm))
  have mh : ∀ a, matchesAt (charts C.A.smooth) (charts C.B.smooth) h a := by
    intro a d s v x _
    have one : charts C.A.smooth s v x ↔ T s (f ∘ v) x :=
      (pf _ d s v x rfl).trans (M.leftPlots _ d s (C.F.map ∘ v) x rfl)
    have two : charts C.B.smooth s (h ∘ v) x ↔ T s (g ∘ (h ∘ v)) x :=
      (pg _ d s (h ∘ v) x rfl).trans (M.rightPlots _ d s (C.G.map ∘ (h ∘ v)) x rfl)
    rw [show g ∘ (h ∘ v) = f ∘ v from funext fun t => (eh _).symm] at two
    exact one.trans two.symm
  refine ⟨h,⟨DGlue.smoothOfMatches ch mh,k,DGlue.smoothOfMatches ck ?_,l,r⟩,eh⟩
  intro b d s v x _
  have hi := mh _ d s (k ∘ v) x rfl
  rw [show h ∘ (k ∘ v) = v from funext fun t => r _] at hi
  exact hi.symm


def PlotLocal (T : Plots X) : Prop :=
  ∀ {d : ℕ} {s : Set (ModelData.Euclidean d)} {f g : s → X} {x : s},
    T s f x → ContinuousAt f x ∧ (f =ᶠ[𝓝 x] g → T s g x)

theorem Pieces.ofDisks {n : ℕ} (h : Disks C.N n) (loc : PlotLocal T)
    {j : C.M.X → X} (ej : IsEmbedding j)
    (sj : ∀ x, matchesAt (charts C.M.smooth) T j x)
    {k : Fin n × Disk 2 → X} (ek : IsEmbedding k)
    (sk : ∀ i z, matchesAt (ambient Subtype.val) T (fun y : Disk 2 => k (i,y)) z)
    (cov : range j ∪ range k = univ)
    (bj : ∀ x, j x ∈ range k ↔ x ∈ boundary C.M.smooth)
    (bk : ∀ p, k p ∈ range j ↔ ‖p.2.val‖ = 1) :
    ∃ M : Pieces C T, range M.i = range j ∧ range M.j = range k := by
  obtain ⟨d,sm,bd⟩ := h
  have rk : range (k ∘ d.symm) = range k := by
    rw [range_comp,d.symm.surjective.range_eq,image_univ]
  have emb := ek.comp d.symm.isEmbedding
  refine ⟨⟨j,k ∘ d.symm,ej,emb,sj,?_,by rw [rk]; exact cov,by rw [rk]; exact bj,?_⟩,rfl,rk⟩
  · intro z m s f x _
    by_cases cf : ContinuousAt f x
    · let i := (d.symm (f x)).1
      let v : s → Disk 2 := fun y => (d.symm (f y)).2
      have ev : ∀ᶠ y in 𝓝 x, (d.symm (f y)).1 = i :=
        (d.symm.continuous.continuousAt.comp cf).fst.eventually
          (isOpen_discrete {i} |>.mem_nhds (mem_singleton i))
      have ef : (fun y : Disk 2 => d (i,y)) ∘ v =ᶠ[𝓝 x] f := by
        filter_upwards [ev] with y hy
        change d (i,(d.symm (f y)).2) = f y
        rw [← hy,Prod.mk.eta,d.apply_symm_apply]
      have eg : (fun y : Disk 2 => k (i,y)) ∘ v =ᶠ[𝓝 x] (k ∘ d.symm) ∘ f := by
        filter_upwards [ev] with y hy
        change k (i,(d.symm (f y)).2) = k (d.symm (f y))
        rw [← hy,Prod.mk.eta]
      exact (DGlue.chartsCongr C.N.smooth ef).symm.trans
        ((sm i _ m s v x rfl).symm.trans ((sk i _ m s v x rfl).trans
          ⟨fun h => (loc h).2 eg,fun h => (loc h).2 eg.symm⟩))
    · exact iff_of_false (fun h => cf h.1)
        (fun h => cf (emb.isInducing.continuousAt_iff.mpr (loc (g := (k ∘ d.symm) ∘ f) h).1))
  · intro y
    obtain ⟨⟨i,z⟩,rfl⟩ := d.surjective y
    rw [Function.comp_apply,d.symm_apply_apply,bk,bd]

theorem plotLocalSphere : PlotLocal (ambient (fun p : Sphere 3 => p.val)) := by
  rintro d s f g x ⟨U,o,m,F,hF,eF⟩
  exact ⟨IsInducing.subtypeVal.continuousAt_iff.mpr
    (((hF.continuousOn.continuousAt (o.mem_nhds m)).comp
      continuous_subtype_val.continuousAt).congr eF),fun e =>
    ⟨U,o,m,F,hF,eF.trans (e.fun_comp Subtype.val)⟩⟩

theorem plotLocalCharts {k : ModelKind} (S : Manifold 2 k X) :
    PlotLocal (charts S) := by
  intro d s f g x hf
  exact ⟨hf.1,fun e => (DGlue.chartsCongr S e).mp hf⟩

theorem spherePieces (Q : Joined C) (hc : Caps C) (h : Annuli C.M 1) :
    ∃ M : Pieces C (ambient (fun z : Sphere 3 => z.val)),
      range M.i = range SphereBand.belt ∧ range M.j = range SphereBand.cap := by
  obtain ⟨j,ej,sj,rj,cov,bj,bk⟩ := SphereBand.decomposition h
  obtain ⟨M,hi,hj⟩ := Pieces.ofDisks (C := C) (annulusCaps Q hc h) plotLocalSphere ej sj
    SphereBand.cap_embedding SphereBand.cap_plot cov bj bk
  exact ⟨M,hi.trans rj,hj⟩

open Bundles.Projective hiding Sphere
open ProjectiveBand

def diskCoordinates : Fin 1 × Disk 2 ≃ₜ CapDisk :=
  { toFun := fun p => ⟨Complex.orthonormalBasisOneI.repr.symm p.2.val,by rw [Complex.orthonormalBasisOneI.repr.symm.norm_map]; exact p.2.property⟩
    invFun := fun z => (0,⟨Complex.orthonormalBasisOneI.repr z.val,by rw [Complex.orthonormalBasisOneI.repr.norm_map]; exact z.property⟩)
    left_inv := fun p => Prod.ext (Subsingleton.elim _ _) (Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply _))
    right_inv := fun z => Subtype.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply _)
    continuous_toFun := (Complex.orthonormalBasisOneI.repr.symm.continuous.comp
      (continuous_subtype_val.comp continuous_snd)).subtype_mk (fun p => by simp only [Function.comp_apply,LinearIsometryEquiv.norm_map]; exact p.2.property)
    continuous_invFun := continuous_const.prodMk
      ((Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).subtype_mk (fun p => by simpa using p.property)) }

theorem coordinatePlot (i : Fin 1) (z : Disk 2) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val)
      (fun y : Disk 2 => diskCoordinates (i,y)) z := by
  let A := Complex.orthonormalBasisOneI.repr
  intro d s f x _
  constructor
  · rintro ⟨U,o,m,F,hF,eF⟩
    exact ⟨U,o,m,A.symm ∘ F,A.symm.contDiff.comp_contDiffOn hF,eF.fun_comp A.symm⟩
  · rintro ⟨U,o,m,F,hF,eF⟩
    refine ⟨U,o,m,A ∘ F,A.contDiff.comp_contDiffOn hF,?_⟩
    filter_upwards [eF] with y hy
    change F y.val = A.symm (f y).val at hy
    exact (congrArg A hy).trans (A.apply_symm_apply _)

theorem projectivePieces (Q : Joined C) (hc : Caps C) (h : Mobius C.M)
    (P : Presentation ℝ 2) (H : Geometry ℝ 2 2) :
    ∃ M : Pieces C (charts H.model),
      range M.i = range (strip P) ∧ range M.j = range (disk P) := by
  have := C.cm
  obtain ⟨j,ej,sj,rj,bj⟩ := punctured P H h
  let k := disk P ∘ diskCoordinates
  have rk : range k = range (disk P) := by
    unfold k
    rw [range_comp,diskCoordinates.surjective.range_eq,image_univ]
  have sk : ∀ i z, matchesAt (ambient Subtype.val) (charts H.model)
      (fun y : Disk 2 => k (i,y)) z := by
    intro i z d s f x _
    exact (coordinatePlot i _ d s f x rfl).trans
      (disk_plot P H _ d s (fun y => diskCoordinates (i,f y)) x rfl)
  have bk (p : Fin 1 × Disk 2) : k p ∈ range j ↔ ‖p.2.val‖ = 1 := by
    unfold k
    rw [rj,Function.comp_apply,disk_boundary]
    exact iff_of_eq (congrArg (· = (1:ℝ)) (Complex.orthonormalBasisOneI.repr.symm.norm_map p.2.val))
  have cov : range j ∪ range k = univ := by rw [rk,rj]; exact eq_univ_of_forall (cover P)
  obtain ⟨M,hi,hj⟩ := Pieces.ofDisks (C := C) (mobiusCaps Q hc h) (plotLocalCharts H.model)
    ej sj ((disk_embedding P).comp diskCoordinates.isEmbedding) sk cov (by rw [rk]; exact bj) bk
  exact ⟨M,hi.trans rj,hj.trans rk⟩

/-- With the model's boundary identification, the glued space is canonically
homeomorphic to the ambient model, preserving the two embedded pieces. -/
theorem Pieces.realize [T2Space X] (M : Pieces C T) (full : Full C)
    (Q : Space C) (agree : ∀ a, M.i (C.F.map a) = M.j (C.G.map (C.h a))) :
    ∃ e : Q.Y ≃ₜ X, (∀ x, e (Q.i x) = M.i x) ∧
      ∀ y, e (Q.j y) = M.j y := by
  have cross (x y) : Q.i x = Q.j y ↔ M.i x = M.j y := by
    rw [Q.meet]
    constructor
    · rintro ⟨a,rfl,rfl⟩
      exact agree a
    · intro he
      have hx := (M.leftBoundary x).mp ⟨y,he.symm⟩
      rw [← full.1] at hx
      obtain ⟨a,rfl⟩ := hx
      exact ⟨a,rfl,M.right.injective ((agree a).symm.trans he)⟩
  let p := Sum.elim Q.i Q.j
  let q := Sum.elim M.i M.j
  have eq (s t) : p s = p t ↔ q s = q t := by
    cases s <;> cases t
    · exact Q.left.injective.eq_iff.trans M.left.injective.eq_iff.symm
    · exact cross _ _
    · exact eq_comm.trans ((cross _ _).trans eq_comm)
    · exact Q.right.injective.eq_iff.trans M.right.injective.eq_iff.symm
  have hp : Function.Surjective p := Q.quotient.surjective
  choose r hr using hp
  let e := q ∘ r
  have ep (s) : e (p s) = q s := (eq _ _).mp (hr _)
  have inj : Function.Injective e := by
    intro x y h
    exact (hr _).symm.trans (((eq _ _).mpr h).trans (hr _))
  have sur : Function.Surjective e := by
    intro z
    have hz : z ∈ range M.i ∪ range M.j := by rw [M.cover]; trivial
    rcases hz with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨_,ep (.inl x)⟩
    · exact ⟨_,ep (.inr y)⟩
  have ce : Continuous e := by
    apply Q.quotient.continuous_iff.mpr
    change Continuous (e ∘ p)
    rw [show e ∘ p = q from funext ep]
    exact continuous_sum_dom.mpr ⟨M.left.continuous,M.right.continuous⟩
  have := Q.compact
  exact ⟨(Equiv.ofBijective e ⟨inj,sur⟩).toHomeomorphOfContinuousClosed ce ce.isClosedMap,
    fun x => ep (.inl x),fun y => ep (.inr y)⟩


theorem Pieces.modelGluing [T2Space X] (M : Pieces C T) (full : Full C) :
    ∃ (h : C.A.X → C.B.X) (dh : IsDiffeomorphism C.A.smooth C.B.smooth h)
      (Q : Space { C with h := h, diffeo := dh }) (e : Q.Y ≃ₜ X),
      (∀ x, e (Q.i x) = M.i x) ∧ ∀ y, e (Q.j y) = M.j y := by
  obtain ⟨h,dh,eq⟩ := M.attaching full
  let D := { C with h := h, diffeo := dh }
  let N : Pieces D T := ⟨M.i,M.j,M.left,M.right,M.leftPlots,M.rightPlots,
    M.cover,M.leftBoundary,M.rightBoundary⟩
  obtain ⟨Q⟩ := DGlue.topology D
  exact ⟨h,dh,Q,N.realize full Q eq⟩


private theorem matchFromPatch {Y : Type u} [TopologicalSpace Y] {k : ModelKind}
    {S : Manifold 2 k Y} (e : Y ≃ₜ X) (loc : PlotLocal T)
    {Z : Type u} {R : Plots Z} (j : Z → Y) (z : Z)
    (inj : Function.Injective j) (op : range j ∈ 𝓝 (j z))
    (a : matchesAt R (charts S) j z) (b : matchesAt R T (e ∘ j) z) :
    matchesAt (charts S) T e (j z) := by
  intro d s f x fx
  by_cases cf : ContinuousAt f x
  · have : Nonempty Z := ⟨z⟩
    let g := Function.invFun j ∘ f
    have eq : j ∘ g =ᶠ[𝓝 x] f := by
      apply (cf.eventually (show range j ∈ 𝓝 (f x) by rw [fx]; exact op)).mono
      exact fun _ h => Function.invFun_eq h
    have gz : g x = z := inj (eq.eq_of_nhds.trans fx)
    have ee : (e ∘ j) ∘ g =ᶠ[𝓝 x] e ∘ f := eq.fun_comp e
    exact (DGlue.chartsCongr S eq).symm.trans ((a d s g x gz).symm.trans
      ((b d s g x gz).trans ⟨fun h => (loc h).2 ee,fun h => (loc h).2 ee.symm⟩))
  · refine iff_of_false (fun h => cf h.1) (fun h => cf ?_)
    exact e.isEmbedding.isInducing.continuousAt_iff.mpr (loc (g := e ∘ f) h).1

/-- The comparison furnished by the two models is smooth off the seam.
Only the signed-collar germ at height zero needs to be compared. -/
theorem Pieces.seamCriterion (M : Pieces C T) (loc : PlotLocal T)
    (Q : Space C) (e : Q.Y ≃ₜ X)
    (l : ∀ x, e (Q.i x) = M.i x) (r : ∀ y, e (Q.j y) = M.j y)
    {k : ModelKind} (S : Manifold 2 k Q.Y)
    (L : ∀ x, matchesAt (charts C.M.smooth) (charts S) Q.i x)
    (R : ∀ y, matchesAt (charts C.N.smooth) (charts S) Q.j y)
    (B : openProduct (DGlue.stripPlots C) (charts S) Q.seam) :
    (∀ x, matchesAt (charts S) T e x) ↔
      ∀ z : GlueData.Strip C, z.2.val = 0 →
        matchesAt (DGlue.stripPlots C) T (e ∘ Q.seam) z := by
  constructor
  · intro h z _ d s f x fx
    exact (B.2 z d s f x fx).trans (h _ d s (Q.seam ∘ f) x rfl)
  · intro h x
    by_cases hi : x ∈ range Q.i
    · obtain ⟨u,rfl⟩ := hi
      by_cases hj : Q.i u ∈ range Q.j
      · obtain ⟨v,hv⟩ := hj
        obtain ⟨a,rfl,_⟩ := (Q.meet u v).mp hv.symm
        let z : GlueData.Strip C := (a,⟨0,neg_lt_zero.mpr C.L.pos,C.R.pos⟩)
        have hz : Q.seam z = Q.i (C.F.map a) := by
          rw [Q.minus z le_rfl]
          simp only [z,neg_zero]
          exact congrArg Q.i (C.L.base a)
        rw [← hz]
        exact matchFromPatch e loc Q.seam z Q.patch.injective
          (Q.patch.isOpen_range.mem_nhds (mem_range_self _)) (B.2 z) (h z rfl)
      · have op : range Q.i ∈ 𝓝 (Q.i u) :=
          mem_of_superset ((DGlue.openLeft Q).mem_nhds hj)
            (fun y hy => (DGlue.allSides Q y).resolve_right hy)
        exact matchFromPatch e loc Q.i u Q.left.injective op (L u)
          (by rw [show e ∘ Q.i = M.i from funext l]; exact M.leftPlots _)
    · obtain ⟨v,rfl⟩ := (DGlue.allSides Q x).resolve_left hi
      have op : range Q.j ∈ 𝓝 (Q.j v) :=
        mem_of_superset ((DGlue.openRight Q).mem_nhds hi)
          (fun y hy => (DGlue.allSides Q y).resolve_left hy)
      exact matchFromPatch e loc Q.j v Q.right.injective op (R v)
        (by rw [show e ∘ Q.j = M.j from funext r]; exact M.rightPlots _)


/-- Reattach with the boundary diffeomorphism induced by the model. This
uses the original collars. The equivalence makes the remaining smoothness
condition explicit on the signed strip. -/
theorem Pieces.modelJoin [T2Space X] (M : Pieces C T) (full : Full C) (loc : PlotLocal T) :
    ∃ (h : C.A.X → C.B.X) (dh : IsDiffeomorphism C.A.smooth C.B.smooth h)
      (Q : Joined { C with h := h, diffeo := dh }) (e : Q.space.Y ≃ₜ X),
      (∀ x, e (Q.space.i x) = M.i x) ∧ (∀ y, e (Q.space.j y) = M.j y) ∧
      ((∀ z, matchesAt T (charts Q.smooth) e.symm z) ↔
        ∀ z : GlueData.Strip C, z.2.val = 0 →
          matchesAt (DGlue.stripPlots C) T (e ∘ Q.space.seam) z) := by
  obtain ⟨h,dh,q,e,l,r⟩ := M.modelGluing full
  let D := { C with h := h, diffeo := dh }
  let N : Pieces D T := ⟨M.i,M.j,M.left,M.right,M.leftPlots,M.rightPlots,
    M.cover,M.leftBoundary,M.rightBoundary⟩
  obtain ⟨S,_,bd,L,R,B⟩ := DGlue.gluedAtlas q
  have hclosed : IsClosedManifold S := by
    refine ⟨q.compact,?_⟩
    have fd : Full D := full
    change boundary S = ∅
    rw [bd]
    change DGlue.unused (D := D) q = ∅
    simp only [DGlue.unused,fd.1,fd.2,sdiff_self,image_empty,union_empty]
  let Q : Joined D := ⟨q,_,S,hclosed,
    DGlue.embeddingOfMatches q.left (DGlue.smoothOfMatches q.left.continuous L) L,
    DGlue.embeddingOfMatches q.right (DGlue.smoothOfMatches q.right.continuous R) R,B⟩
  refine ⟨h,dh,Q,e,l,r,Iff.trans ?_ (N.seamCriterion loc q e l r S L R B)⟩
  constructor
  · intro he z d s f x _
    have ht := he _ d s (e ∘ f) x rfl
    rw [show e.symm ∘ (e ∘ f) = f from funext fun y => e.symm_apply_apply _] at ht
    exact ht.symm
  · intro he z d s f x _
    have ht := he _ d s (e.symm ∘ f) x rfl
    rw [show e ∘ (e.symm ∘ f) = f from funext fun y => e.apply_symm_apply _] at ht
    exact ht.symm

end Pieces

section Tube
open Filter
open scoped ContDiff
variable {X : Type} [TopologicalSpace X] {T : Plots X}

/-- A two-sided product around a regular level, with all smoothness tested
on the ambient model. No choice of boundary parametrization occurs here. -/
structure LevelTube (T : Plots X) where
  time : X → ℝ
  width : ℝ
  pos : 0 < width
  ct : Continuous time
  move : X → ℝ → X
  cm : ContinuousOn (Function.uncurry move) {p | time p.1 = 0 ∧ |p.2| < width}
  start : ∀ x, time x = 0 → move x 0 = x
  clock : ∀ x t, time x = 0 → |t| < width → time (move x t) = t
  inj : ∀ x y t, time x = 0 → time y = 0 → |t| < width → move x t = move y t → x = y
  onto : ∀ y, |time y| < width → ∃ x, time x = 0 ∧ move x (time y) = y
  plot : ∀ {d : ℕ} {s : Set (ModelData.Euclidean d)} (f : s → X) (t : s → ℝ) (z : s),
    (∀ y, time (f y) = 0) → (∀ᶠ y in 𝓝 z, |t y| < width) →
    (T s (fun y => move (f y) (t y)) z ↔ T s f z ∧ ambient id s t z)

namespace LevelTube

theorem scale_plot {d : ℕ} {s : Set (ModelData.Euclidean d)} (f : s → ℝ) (z : s)
    {a : ℝ} (ha : a * a = 1) :
    ambient id s (fun y => a * f y) z ↔ ambient id s f z := by
  have step (g : s → ℝ) (h : ambient id s g z) :
      ambient id s (fun y => a * g y) z := by
    obtain ⟨U,o,m,F,hF,eF⟩ := h
    exact ⟨U,o,m,fun x => a * F x,contDiffOn_const.mul hF,eF.fun_comp (a * ·)⟩
  exact ⟨fun h => by simpa only [← mul_assoc,ha,one_mul] using step _ h,step _⟩

variable (B : LevelTube T)

theorem scale_abs {a : ℝ} (ha : a * a = 1) (t : ℝ) : |a*t| = |t| := by
  have h : |a| = 1 := (sq_eq_sq₀ (abs_nonneg a) zero_le_one).mp
    (by rw [sq_abs,sq,ha,one_pow])
  rw [abs_mul,h,one_mul]

/-- Pull a half-strip back through a model embedding. Compactness on the
closed half-width strip gives an embedding even at the boundary. -/
theorem half [T2Space X] {A : Closed.{u} 1} {W : Body.{u} 2} {i : A.X → W.X}
    (c : Collar A.smooth W i) (full : range i = boundary W.smooth)
    (j : W.X → X) (ej : IsEmbedding j) (sj : ∀ x, matchesAt (charts W.smooth) T j x)
    {a : ℝ} (ha : a*a = 1)
    (side : ∀ x, x ∈ range j ↔ 0 ≤ a * B.time x)
    (edge : ∀ x, x ∈ boundary W.smooth ↔ B.time (j x) = 0) :
    ∃ d : Collar A.smooth W i, ∀ p, j (d.j p) = B.move (j (i p.1)) (a * p.2.val) := by
  obtain ⟨ei,si⟩ := collarBase (A := A) c
  let b := j ∘ i
  have eb : IsEmbedding b := ej.comp ei
  have hb (x) : B.time (b x) = 0 := (edge _).mp (by rw [← full]; exact mem_range_self _)
  let r := B.width / 2
  have hr : 0 < r := half_pos B.pos
  have hw : r < B.width := half_lt_self B.pos
  let K := Icc (0:ℝ) r
  let I := Ico (0:ℝ) r
  let m : A.X × K → X := fun p => B.move (b p.1) (a*p.2.val)
  have lt (p : K) : |a*p.val| < B.width := by
    rw [scale_abs ha,abs_of_nonneg p.property.1]
    exact p.property.2.trans_lt hw
  have tm (p : A.X × K) : B.time (m p) = a*p.2.val := B.clock _ _ (hb _) (lt _)
  have cm : Continuous m := B.cm.comp_continuous
    ((eb.continuous.comp continuous_fst).prodMk
      ((continuous_const (y := a)).mul (continuous_subtype_val.comp continuous_snd)))
    (fun p => ⟨hb _,lt _⟩)
  have im : Function.Injective m := by
    rintro ⟨x,s⟩ ⟨y,t⟩ h
    have he : a*s.val = a*t.val := (tm _).symm.trans ((congrArg B.time h).trans (tm _))
    have e : s = t := Subtype.ext (mul_left_cancel₀ (left_ne_zero_of_mul (ha.trans_ne one_ne_zero)) he)
    subst t
    exact Prod.ext (eb.injective (B.inj _ _ _ (hb _) (hb _) (lt _) h)) rfl
  have := A.closed.1
  have ck : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  have em := (cm.isClosedEmbedding im).isEmbedding
  let u : I → K := Set.inclusion Ico_subset_Icc_self
  let v : A.X × I → A.X × K := Prod.map id u
  have ev : IsEmbedding v := IsEmbedding.id.prodMap (IsEmbedding.inclusion _)
  have tv (p : A.X × I) : a * B.time (m (v p)) = p.2.val := by
    rw [tm,← mul_assoc,ha,one_mul]
    rfl
  have ex (p : A.X × I) : m (v p) ∈ range j := (side _).mpr ((tv p).symm ▸ p.2.property.1)
  choose g hg using ex
  have eg : IsEmbedding g := ej.of_comp_iff.mp (by rw [show j ∘ g = m ∘ v from funext hg]; exact em.comp ev)
  have tg (p : A.X × I) : a * B.time (j (g p)) = p.2.val := by rw [hg,tv]
  have og : IsOpen (range g) := by
    have e : range g = {y | a * B.time (j y) < r} := by
      ext y
      constructor
      · rintro ⟨p,rfl⟩
        exact (tg p).trans_lt p.2.property.2
      · intro hy
        have lo := (side (j y)).mp (mem_range_self _)
        let t : I := ⟨a * B.time (j y),lo,hy⟩
        have small : |B.time (j y)| < B.width := by
          rw [← scale_abs ha,abs_of_nonneg lo]
          exact t.property.2.trans hw
        obtain ⟨x,hx,eq⟩ := B.onto _ small
        obtain ⟨w,rfl⟩ := (side x).mpr (by rw [hx,mul_zero])
        have h := (edge w).mpr hx
        rw [← full] at h
        obtain ⟨z,rfl⟩ := h
        refine ⟨(z,t),ej.injective ?_⟩
        rw [hg]
        change B.move (j (i z)) (a * (a * B.time (j y))) = _
        rw [← mul_assoc,ha,one_mul,eq]
    rw [e]
    exact isOpen_lt (continuous_const.mul (B.ct.comp ej.continuous)) continuous_const
  have op : openProduct (pair (charts A.smooth) (ambient Subtype.val)) (charts W.smooth) g := by
    refine ⟨⟨eg,og⟩,?_⟩
    intro z d s f x _
    let F : s → X := fun y => b (f y).1
    let H : s → ℝ := fun y => (f y).2.val
    have eq : j ∘ (g ∘ f) = fun y => B.move (F y) (a * H y) := funext fun y => hg (f y)
    have e : T s (j ∘ (g ∘ f)) x ↔ T s F x ∧ ambient id s H x := by
      rw [eq]
      exact (B.plot F _ x (fun _ => hb _) (Eventually.of_forall (fun y => lt (u (f y).2)))).trans
        (and_congr Iff.rfl (scale_plot H x ha))
    have hf : charts A.smooth s (Prod.fst ∘ f) x ↔ T s F x :=
      (si _ d s _ x rfl).trans (sj _ d s (i ∘ (Prod.fst ∘ f)) x rfl)
    exact (and_congr hf Iff.rfl).trans (e.symm.trans (sj _ d s (g ∘ f) x rfl).symm)
  have base (x : A.X) : g (x,⟨0,le_rfl,hr⟩) = i x := by
    apply ej.injective
    rw [hg]
    change B.move (b x) (a*0) = b x
    rw [mul_zero,B.start _ (hb x)]
  have inward (p : A.X × I) : g p ∈ boundary W.smooth ↔ p.2.val = 0 := by
    rw [edge,← tg]
    exact (mul_eq_zero_iff_left (left_ne_zero_of_mul (ha.trans_ne one_ne_zero))).symm
  exact ⟨⟨r,hr,g,base,inward,op⟩,hg⟩

end LevelTube
end Tube

section Fit
open Filter
variable {X : Type} [TopologicalSpace X] [T2Space X] {T : Plots X}

private theorem fitSide (B : LevelTube T)
    {A : Closed.{u} 1} {W : Body.{u} 2} {i : A.X → W.X}
    (c : Collar A.smooth W i) (full : range i = boundary W.smooth)
    (j : W.X → X) (ej : IsEmbedding j) (sj : ∀ x, matchesAt (charts W.smooth) T j x)
    {a : ℝ} (ha : a*a = 1)
    (side : ∀ x, x ∈ range j ↔ 0 ≤ a * B.time x)
    (edge : ∀ x, x ∈ boundary W.smooth ↔ B.time (j x) = 0) :
    ∃ (k : W.X → X) (r : ℝ), IsEmbedding k ∧
      (∀ x, matchesAt (charts W.smooth) T k x) ∧ range k = range j ∧
      (∀ x, x ∈ boundary W.smooth ↔ B.time (k x) = 0) ∧
      0 < r ∧ ∀ p, p.2.val < r → k (c.j p) = B.move (k (i p.1)) (a * p.2.val) := by
  obtain ⟨d,hd⟩ := B.half (A := A) c full j ej sj ha side edge
  have := A.closed.1
  obtain ⟨F,r,hF,_,fixF,pos,_,le,agree⟩ :=
    CollarComparison.compareCollars c d univ isCompact_univ univ isOpen_univ (subset_univ _)
  have fix (x) : F (i x) = i x := fixF (mem_image_of_mem _ (mem_univ x))
  obtain ⟨g,hg,l,r'⟩ := hF.2
  let ef : W.X ≃ₜ W.X := ⟨⟨F,g,l,r'⟩,
    continuous_iff_continuousAt.mpr fun x => (hF.1 x).1,
    continuous_iff_continuousAt.mpr fun x => (hg x).1⟩
  have emb : IsEmbedding F := ef.isEmbedding
  refine ⟨j ∘ F,r,ej.comp emb,?_,?_,?_,pos,?_⟩
  · intro z d s f x _
    exact (DGlue.diffeoPlots hF f x).trans (sj _ d s (F ∘ f) x rfl)
  · rw [range_comp,r'.surjective.range_eq,image_univ]
  · intro x
    rw [Function.comp_apply,← edge,← full]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,(fix _).symm⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,emb.injective ((fix y).trans hy)⟩
  · rintro ⟨x,t⟩ ht
    let s : Ico (0:ℝ) d.width := ⟨t.val,t.property.1,lt_of_lt_of_le ht le⟩
    change j (F (c.j (x,t))) = B.move (j (F (i x))) (a*t.val)
    rw [fix,agree x (mem_univ _) t s rfl ht,hd]

theorem Pieces.fit (M : Pieces C T) (B : LevelTube T) (full : Full C)
    (left : ∀ x, x ∈ range M.i ↔ B.time x ≤ 0)
    (right : ∀ x, x ∈ range M.j ↔ 0 ≤ B.time x) :
    ∃ (N : Pieces C T) (r : ℝ), 0 < r ∧
      (∀ a, B.time (N.i (C.F.map a)) = 0) ∧
      (∀ p, p.2.val < r → N.i (C.L.j p) = B.move (N.i (C.F.map p.1)) (-p.2.val)) ∧
      (∀ p, p.2.val < r → N.j (C.R.j p) = B.move (N.j (C.G.map p.1)) p.2.val) := by
  have le (x) := (left _).mp (mem_range_self (f := M.i) x)
  have ge (y) := (right _).mp (mem_range_self (f := M.j) y)
  obtain ⟨i,r,ei,si,ri,bi,pr,li⟩ := fitSide B (A := C.A) C.L full.1 M.i M.left M.leftPlots
    (a := -1) (by norm_num) (by simpa using left)
    (fun x => by rw [← M.leftBoundary,right]; exact ⟨fun h => le_antisymm (le x) h,fun h => h.ge⟩)
  obtain ⟨j,s,ej,sj,rj,bj,ps,lj⟩ := fitSide B (A := C.B) C.R full.2 M.j M.right M.rightPlots
    (a := 1) (by norm_num) (by simpa using right)
    (fun y => by rw [← M.rightBoundary,left]; exact ⟨fun h => le_antisymm h (ge y),fun h => h.le⟩)
  have lb (x) : i x ∈ range j ↔ x ∈ boundary C.M.smooth := by
    have h := (left (i x)).mp (by rw [← ri]; exact mem_range_self _)
    rw [rj,right,bi]
    exact ⟨le_antisymm h,fun e => e.ge⟩
  have rb (x) : j x ∈ range i ↔ x ∈ boundary C.N.smooth := by
    have h := (right (j x)).mp (by rw [← rj]; exact mem_range_self _)
    rw [ri,left,bj]
    exact ⟨fun e => le_antisymm e h,fun e => e.le⟩
  refine ⟨⟨i,j,ei,ej,si,sj,by rw [ri,rj,M.cover],lb,rb⟩,min r s,lt_min pr ps,?_,?_,?_⟩
  · intro a
    exact (bi _).mp (by rw [← full.1]; exact mem_range_self _)
  · intro p hp
    simpa using li p (lt_min_iff.mp hp).1
  · intro p hp
    simpa using lj p (lt_min_iff.mp hp).2


/-- Gluing by any supplied collars and any attaching diffeomorphism gives
the ambient model when its common boundary has a signed product. -/
theorem Pieces.capped (M : Pieces C T) (B : LevelTube T) (P : Joined C)
    (caps : Caps C) (loc : PlotLocal T)
    (left : ∀ x, x ∈ range M.i ↔ B.time x ≤ 0)
    (right : ∀ x, x ∈ range M.j ↔ 0 ≤ B.time x) :
    ∃ e : X ≃ₜ P.space.Y, ∀ x, matchesAt T (charts P.smooth) e x := by
  obtain ⟨N,r,pr,base,L,R⟩ := M.fit B caps.1 left right
  obtain ⟨h,dh,Q,e,l,k,criterion⟩ := N.modelJoin caps.1 loc
  have seam (a) : N.i (C.F.map a) = N.j (C.G.map (h a)) := by
    rw [← l,← k]
    exact congrArg e ((Q.space.meet _ _).mpr ⟨a,rfl,rfl⟩)
  have formula (p : GlueData.Strip C) (hp : |p.2.val| < r) :
      e (Q.space.seam p) = B.move (N.i (C.F.map p.1)) p.2.val := by
    rcases le_total p.2.val 0 with hn|hn
    · rw [Q.space.minus p hn,l,L _ (neg_lt.mpr (abs_lt.mp hp).1)]
      simp
    · rw [Q.space.plus p hn,k,R _ (abs_lt.mp hp).2,seam]
  have smooth : ∀ z, matchesAt T (charts Q.smooth) e.symm z := by
    apply criterion.mpr
    intro z hz d s f x fx
    have emb : IsEmbedding (e ∘ Q.space.seam) := e.isEmbedding.comp Q.space.patch.isEmbedding
    by_cases cf : ContinuousAt f x
    · let t : s → ℝ := fun y => (f y).2.val
      let g : s → X := fun y => N.i (C.F.map (f y).1)
      have ct : ContinuousAt t x := continuousAt_subtype_val.comp cf.snd
      have zero : t x = 0 := by unfold t; rw [fx,hz]
      have near (w : ℝ) (hw : 0 < w) : ∀ᶠ y in 𝓝 x, |t y| < w :=
        ct.abs.eventually (gt_mem_nhds (by simpa [zero] using hw))
      have eq : (e ∘ Q.space.seam) ∘ f =ᶠ[𝓝 x] (fun y => B.move (g y) (t y)) :=
        (near r pr).mono fun y hy => formula (f y) hy
      have h₁ : charts C.A.smooth s (Prod.fst ∘ f) x ↔ T s g x :=
        ((collarBase (A := C.A) C.L).2 _ d s _ x rfl).trans
          (N.leftPlots _ d s (C.F.map ∘ (Prod.fst ∘ f)) x rfl)
      have h₂ := B.plot g t x (fun y => base _) (near _ B.pos)
      exact (and_congr h₁ Iff.rfl).trans (h₂.symm.trans
        ⟨fun h => (loc h).2 eq.symm,fun h => (loc h).2 eq⟩)
    · exact iff_of_false (fun h => cf (DGlue.stripContinuous h))
        (fun h => cf (emb.isInducing.continuousAt_iff.mpr
          (loc (g := (e ∘ Q.space.seam) ∘ f) h).1))
  obtain ⟨F,hF⟩ := Cap.independence C caps.1 caps.2 h dh P Q
  obtain ⟨sf,g,sg,lg,rg⟩ := hF
  let a : Q.space.Y ≃ₜ P.space.Y := ⟨⟨g,F,rg,lg⟩,
    continuous_iff_continuousAt.mpr fun y => (sg y).1,
    continuous_iff_continuousAt.mpr fun y => (sf y).1⟩
  have hg : IsDiffeomorphism Q.smooth P.smooth g := ⟨sg,F,sf,rg,lg⟩
  refine ⟨e.symm.trans a,?_⟩
  intro z d s f x hx
  exact (smooth z d s f x hx).trans (DGlue.diffeoPlots hg (e.symm ∘ f) x)

end Fit

section AmbientTools
open scoped ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d : ℕ} {s : Set (ModelData.Euclidean d)} {z : s}

theorem ambientMap {f : s → E} (hf : ambient id s f z)
    {g : E → F} {U : Set E} (o : IsOpen U) (m : f z ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    {k : s → F} (eq : ∀ᶠ y in 𝓝 z, g (f y) = k y) : ambient id s k z := by
  obtain ⟨V,v,h,F,hF,eF⟩ := hf
  refine ⟨V ∩ F ⁻¹' U,hF.continuousOn.isOpen_inter_preimage v o,
    ⟨h,show F z.val ∈ U from eF.eq_of_nhds.symm ▸ m⟩,_,hg.comp_inter hF,?_⟩
  exact (eF.fun_comp g).trans eq

theorem ambientPair {f : s → E} {g : s → F} (hf : ambient id s f z)
    (hg : ambient id s g z) : ambient id s (fun y => (f y,g y)) z := by
  obtain ⟨U,o,m,H,hH,eH⟩ := hf
  obtain ⟨V,v,n,K,hK,eK⟩ := hg
  refine ⟨U ∩ V,o.inter v,⟨m,n⟩,_,(hH.mono inter_subset_left).prodMk
    (hK.mono inter_subset_right),?_⟩
  filter_upwards [eH,eK] with y hy ky
  exact Prod.ext hy ky

end AmbientTools

namespace SphereBand
open scoped ContDiff

def latitude (v : V 3) := 4 * (v 2)^2 - 1
def horiz (t : ℝ) := Real.sqrt (1 - t / 3)
def vert (t : ℝ) := Real.sqrt (1 + t)
def expand (p : ℝ × V 3) := pack (horiz p.1 • flat p.2) (vert p.1 * p.2 2)
def contract (p : ℝ × V 3) := pack ((horiz p.1)⁻¹ • flat p.2) ((vert p.1)⁻¹ * p.2 2)

def bandZone : Set (ℝ × V 3) := {p | |p.1| < 1/2}

theorem bandOpen : IsOpen bandZone := isOpen_lt continuous_fst.abs continuous_const

theorem latitudeSmooth : ContDiff ℝ ∞ latitude :=
  (contDiff_const.mul (height_smooth.pow 2)).sub contDiff_const

theorem factors {t : ℝ} (ht : |t| < 1/2) :
    0 < horiz t ∧ 0 < vert t ∧ horiz t ^ 2 = 1 - t/3 ∧ vert t ^ 2 = 1 + t := by
  obtain ⟨a,b⟩ := abs_lt.mp ht
  have h : 0 < 1 - t/3 := by linarith
  have k : 0 < 1 + t := by linarith
  exact ⟨Real.sqrt_pos.mpr h,Real.sqrt_pos.mpr k,Real.sq_sqrt h.le,Real.sq_sqrt k.le⟩

theorem factorSmooth :
    ContDiffOn ℝ ∞ (fun p : ℝ × V 3 => horiz p.1) bandZone ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × V 3 => vert p.1) bandZone := by
  have a : ContDiffOn ℝ ∞ (@Prod.fst ℝ (V 3)) bandZone := contDiff_fst.contDiffOn
  constructor
  · apply (contDiffOn_const.sub (a.div_const 3)).sqrt
    intro p hp
    linarith [(abs_lt.mp (show |p.1| < 1/2 from hp)).2]
  · apply (contDiffOn_const.add a).sqrt
    intro p hp
    linarith [(abs_lt.mp (show |p.1| < 1/2 from hp)).1]

theorem expandSmooth : ContDiffOn ℝ ∞ expand bandZone :=
  pack_smooth.comp_contDiffOn ((factorSmooth.1.smul
    (flat_smooth.comp contDiff_snd).contDiffOn).prodMk (factorSmooth.2.mul
      (height_smooth.comp contDiff_snd).contDiffOn))

theorem contractSmooth : ContDiffOn ℝ ∞ contract bandZone :=
  pack_smooth.comp_contDiffOn (((factorSmooth.1.inv (fun _ h => (factors h).1.ne')).smul
    (flat_smooth.comp contDiff_snd).contDiffOn).prodMk
    ((factorSmooth.2.inv (fun _ h => (factors h).2.1.ne')).mul
      (height_smooth.comp contDiff_snd).contDiffOn))

theorem contract_expand {t : ℝ} (ht : |t| < 1/2) (x : V 3) :
    contract (t,expand (t,x)) = x := by
  obtain ⟨h,v,_⟩ := factors ht
  simp only [contract,expand,flat_pack,height_pack,inv_smul_smul₀ h.ne',inv_mul_cancel_left₀ v.ne',
    pack_flat]

theorem expand_contract {t : ℝ} (ht : |t| < 1/2) (x : V 3) :
    expand (t,contract (t,x)) = x := by
  obtain ⟨h,v,_⟩ := factors ht
  simp only [contract,expand,flat_pack,height_pack,smul_inv_smul₀ h.ne',mul_inv_cancel_left₀ v.ne',
    pack_flat]

theorem expand_norm (x : Sphere 3) {t : ℝ} (hx : latitude x.val = 0)
    (ht : |t| < 1/2) : ‖expand (t,x.val)‖ = 1 ∧ latitude (expand (t,x.val)) = t := by
  obtain ⟨_,_,h,v⟩ := factors ht
  unfold latitude at *
  have z : x.val 2 ^ 2 = 1/4 := by linarith
  have u : ‖flat x.val‖ ^ 2 = 3/4 := by linarith [flat_sq x]
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp only [expand,pack_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,h,v,z,u]
    ring
  · simp only [expand,height_pack,mul_pow,v,z]
    ring

theorem contract_norm (x : Sphere 3) {t : ℝ} (hx : latitude x.val = t)
    (ht : |t| < 1/2) : ‖contract (t,x.val)‖ = 1 ∧ latitude (contract (t,x.val)) = 0 := by
  obtain ⟨a,b,h,v⟩ := factors ht
  unfold latitude at *
  have z : x.val 2 ^ 2 = vert t ^ 2 * (1/4) := by linarith
  have u : ‖flat x.val‖ ^ 2 = horiz t ^ 2 * (3/4) := by linarith [flat_sq x]
  have ha := pow_ne_zero 2 a.ne'
  have hb := pow_ne_zero 2 b.ne'
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp only [contract,pack_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,z,u,
      inv_mul_cancel_left₀ ha,inv_mul_cancel_left₀ hb]
    norm_num
  · simp only [contract,height_pack,mul_pow,inv_pow,z,inv_mul_cancel_left₀ hb]
    norm_num

def shift (x : Sphere 3) (t : ℝ) : Sphere 3 :=
  if h : ‖expand (t,x.val)‖ = 1 then ⟨_,h⟩ else x

theorem shift_val (x : Sphere 3) {t : ℝ} (hx : latitude x.val = 0)
    (ht : |t| < 1/2) : (shift x t).val = expand (t,x.val) := by
  simp [shift,(expand_norm x hx ht).1]

theorem shift_time (x : Sphere 3) {t : ℝ} (hx : latitude x.val = 0)
    (ht : |t| < 1/2) : latitude (shift x t).val = t := by
  rw [shift_val x hx ht]
  exact (expand_norm x hx ht).2

def tube : LevelTube (ambient (fun p : Sphere 3 => p.val)) where
  time x := latitude x.val
  width := 1/2
  pos := by norm_num
  ct := latitudeSmooth.continuous.comp continuous_subtype_val
  move := shift
  cm := by
    apply IsInducing.subtypeVal.continuousOn_iff.mpr
    have h : Continuous (fun p : Sphere 3 × ℝ => (p.2,p.1.val)) :=
      continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)
    exact (expandSmooth.continuousOn.comp h.continuousOn (fun _ hp => hp.2)).congr
      (fun p hp => shift_val p.1 hp.1 hp.2)
  start x hx := by
    apply Subtype.ext
    rw [shift_val x hx (by norm_num : |(0:ℝ)| < 1/2)]
    simp [expand,horiz,vert]
  clock x _ hx ht := shift_time x hx ht
  inj x y t hx hy ht e := by
    have h := congrArg Subtype.val e
    rw [shift_val x hx ht,shift_val y hy ht] at h
    exact Subtype.ext (by rw [← contract_expand ht x.val,h,contract_expand ht])
  onto y hy := by
    obtain ⟨hn,hz⟩ := contract_norm y rfl hy
    let x : Sphere 3 := ⟨_,hn⟩
    exact ⟨x,hz,Subtype.ext ((shift_val x hz hy).trans (expand_contract hy y.val))⟩
  plot := by
    intro d s f t z hf ht
    let g := fun y => (shift (f y) (t y)).val
    have et : ∀ᶠ y in 𝓝 z, latitude (g y) = t y := ht.mono fun y hy => shift_time _ (hf y) hy
    have he : ∀ᶠ y in 𝓝 z, expand (t y,(f y).val) = g y :=
      ht.mono fun y hy => (shift_val _ (hf y) hy).symm
    have hc : ∀ᶠ y in 𝓝 z, contract (t y,g y) = (f y).val := by
      filter_upwards [ht,he] with y hy ey
      rw [← ey,contract_expand hy]
    change ambient id s g z ↔ ambient id s (fun y => (f y).val) z ∧ ambient id s t z
    constructor
    · intro hg
      have ht' := ambientMap hg isOpen_univ (mem_univ _) latitudeSmooth.contDiffOn et
      exact ⟨ambientMap (ambientPair ht' hg) bandOpen ht.self_of_nhds contractSmooth hc,ht'⟩
    · rintro ⟨hf',ht'⟩
      exact ambientMap (ambientPair ht' hf') bandOpen ht.self_of_nhds expandSmooth he

end SphereBand

open SphereBand in
theorem cappedAnnulus (Q : Joined C) (hc : Caps C) (h : Annuli C.M 1) :
    Disks C.N 2 ∧ RoundSphere (resultBody Q) := by
  obtain ⟨M,hi,hj⟩ := spherePieces Q hc h
  refine ⟨annulusCaps Q hc h,M.capped tube Q hc plotLocalSphere ?_ ?_⟩
  · intro x
    rw [hi,belt_range,← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2),sq_abs]
    change _ ↔ 4 * (x.val 2)^2 - 1 ≤ 0
    constructor <;> intro h' <;> linarith
  · intro x
    rw [hj,cap_range,← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/2) (abs_nonneg _),sq_abs]
    change _ ↔ 0 ≤ 4 * (x.val 2)^2 - 1
    constructor <;> intro h' <;> linarith

namespace ProjectiveBand
open Filter
open Bundles.Projective
open scoped ContDiff
variable (G : Geometry ℝ 2 2)

def linearCoords : ℂ ≃L[ℝ] ModelData.Euclidean 2 :=
  (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ))).trans G.coords

def plane (z : ℂ) : Lines ℝ 2 := (G.chart 2).symm ⟨linearCoords G z,mem_univ _⟩

theorem plane_open : IsOpenEmbedding (plane G) := by
  have h := (G.chart 2).symm.isOpenEmbedding (G.target 2)
  exact h.comp ((Homeomorph.Set.univ (ModelData.Euclidean 2)).symm.isOpenEmbedding.comp
    (linearCoords G).toHomeomorph.isOpenEmbedding)

theorem plane_in (z : ℂ) : plane G z ∈ (G.chart 2).source :=
  (G.chart 2).map_target (by rw [G.target]; exact mem_univ _)

theorem plane_chart (z : ℂ) : (G.chart 2 (plane G z)).val = linearCoords G z :=
  congrArg Subtype.val ((G.chart 2).right_inv (by rw [G.target]; exact mem_univ _))

theorem plane_disk (P : Presentation ℝ 2) (z : CapDisk) : plane G z.val = disk P z := by
  have hv : pad (diskVec z).val ∈ (disk P z).space := by
    rw [disk,P.homogeneous_span]
    exact Submodule.subset_span (mem_singleton _)
  have hn : pad (diskVec z).val (2 : Fin 3).val ≠ 0 := by
    rw [pad_apply]; exact one_ne_zero
  have hd : disk P z ∈ (G.chart 2).source := by
    rw [G.source]; exact ⟨_,hv,hn⟩
  apply (G.chart 2).injOn (plane_in G _) hd
  apply Subtype.ext
  rw [plane_chart,G.formula _ _ _ hv hn]
  unfold linearCoords
  simp only [ContinuousLinearEquiv.trans_apply,PiLp.coe_continuousLinearEquiv,pad_apply]
  apply congrArg G.coords
  funext i
  fin_cases i <;> exact (div_one _).symm

theorem plane_plot {d : ℕ} {s : Set (ModelData.Euclidean d)} (f : s → ℂ) (z : s) :
    charts G.model s (plane G ∘ f) z ↔ ambient id s f z := by
  refine (DGlue.testChart G.model (G.smooth 2) s _ z (plane_in G _)).trans ?_
  constructor
  · rintro ⟨_,U,o,m,F,hF,eF⟩
    refine ⟨U,o,m,_,(linearCoords G).symm.contDiff.comp_contDiffOn hF,?_⟩
    filter_upwards [eF] with y hy
    change F y.val = (G.chart 2 (plane G (f y))).val at hy
    rw [plane_chart] at hy
    exact (congrArg (linearCoords G).symm hy).trans ((linearCoords G).symm_apply_apply _)
  · rintro ⟨U,o,m,F,hF,eF⟩
    have cf : ContinuousAt f z := ((hF.continuousOn.continuousAt (o.mem_nhds m)).comp
      continuous_subtype_val.continuousAt).congr eF
    refine ⟨(plane_open G).continuous.continuousAt.comp cf,U,o,m,_,
      (linearCoords G).contDiff.comp_contDiffOn hF,?_⟩
    filter_upwards [eF] with y hy
    exact (congrArg (linearCoords G) hy).trans (plane_chart G _).symm

def coord := Function.invFun (plane G)

theorem coord_plane (z : ℂ) : coord G (plane G z) = z :=
  Function.leftInverse_invFun (plane_open G).injective z

theorem coord_cont (x : Lines ℝ 2) (h : x ∈ range (plane G)) : ContinuousAt (coord G) x := by
  obtain ⟨z,rfl⟩ := h
  apply (plane_open G).continuousAt_iff.mp
  rw [show coord G ∘ plane G = id from funext (coord_plane G)]
  exact continuousAt_id

open Classical in
def radialTime (x : Lines ℝ 2) :=
  if x ∈ range (plane G) then max (-(1:ℝ)/2) (1 - ‖coord G x‖ ^ 2) else -(1:ℝ)/2

theorem time_plane (z : ℂ) :
    radialTime G (plane G z) = max (-(1:ℝ)/2) (1 - ‖z‖ ^ 2) := by
  simp only [radialTime,mem_range_self,ite_true,coord_plane]

theorem time_cont : Continuous (radialTime G) := by
  have := G.model.topologicalManifold.hausdorff
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x ∈ range (plane G)
  · obtain ⟨z,rfl⟩ := h
    apply (plane_open G).continuousAt_iff.mp
    rw [show radialTime G ∘ plane G = fun z => max (-(1:ℝ)/2) (1 - ‖z‖ ^ 2)
      from funext (time_plane G)]
    fun_prop
  · have hs := ((isCompact_closedBall (0:ℂ) 2).image (plane_open G).continuous).isClosed
    have hx : x ∉ plane G '' Metric.closedBall (0:ℂ) 2 := fun e => h (image_subset_range _ _ e)
    apply (continuousAt_const (y := -(1:ℝ)/2)).congr
    filter_upwards [hs.isOpen_compl.mem_nhds hx] with y hy
    by_cases hy' : y ∈ range (plane G)
    · obtain ⟨z,rfl⟩ := hy'
      have hz : 2 < ‖z‖ := by
        by_contra! le
        exact hy ⟨z,by simpa using le,rfl⟩
      rw [time_plane,max_eq_left (by nlinarith)]
    · simp [radialTime,hy']

theorem nearPlane {x : Lines ℝ 2} (h : |radialTime G x| < 1/2) :
    plane G (coord G x) = x ∧ radialTime G x = 1 - ‖coord G x‖ ^ 2 := by
  by_cases hx : x ∈ range (plane G)
  · obtain ⟨z,rfl⟩ := hx
    rw [coord_plane,time_plane]
    rw [time_plane] at h
    refine ⟨rfl,max_eq_right ?_⟩
    have hh := (abs_lt.mp h).1
    rw [max_def] at hh
    split at hh <;> linarith
  · norm_num [radialTime,hx] at h

theorem base {x : Lines ℝ 2} (h : radialTime G x = 0) :
    plane G (coord G x) = x ∧ ‖coord G x‖ ^ 2 = 1 := by
  obtain ⟨a,b⟩ := nearPlane G (x := x) (by rw [h]; norm_num)
  exact ⟨a,by linarith⟩

def shrink (t : ℝ) := Real.sqrt (1-t)

theorem shrink_sq {t : ℝ} (h : |t| < 1/2) : shrink t ^ 2 = 1-t :=
  Real.sq_sqrt (by linarith [(abs_lt.mp h).2])

theorem shrink_ne {t : ℝ} (h : |t| < 1/2) : shrink t ≠ 0 :=
  (Real.sqrt_pos.2 (by linarith [(abs_lt.mp h).2] : 0 < 1-t)).ne'

def moveLine (x : Lines ℝ 2) (t : ℝ) := plane G (shrink t • coord G x)

theorem move_norm {x : Lines ℝ 2} {t : ℝ} (hx : radialTime G x = 0) (ht : |t| < 1/2) :
    1 - ‖shrink t • coord G x‖ ^ 2 = t := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,shrink_sq ht,(base G hx).2]
  ring

def zone : Set (ℝ × ℂ) := {p | |p.1| < 1/2}
theorem zone_open : IsOpen zone := isOpen_lt continuous_fst.abs continuous_const

theorem shrinkSmooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => shrink p.1) zone :=
  (contDiffOn_const.sub contDiffOn_fst).sqrt (fun p hp =>
    ne_of_gt (by linarith [(abs_lt.mp (show |p.1| < 1/2 from hp)).2]))

def tube : LevelTube (charts G.model) where
  time := radialTime G
  width := 1/2
  pos := by norm_num
  ct := time_cont G
  move := moveLine G
  cm := by
    intro p hp
    have hc := coord_cont G p.1 ⟨_,(base G hp.1).1⟩
    have hs : Continuous shrink := by unfold shrink; fun_prop
    exact ((plane_open G).continuous.continuousAt.comp
      ((hs.continuousAt.comp continuousAt_snd).smul (hc.comp continuousAt_fst))).continuousWithinAt
  start x hx := by simp [moveLine,shrink,(base G hx).1]
  clock x t hx ht := by
    rw [moveLine,time_plane,move_norm G hx ht,max_eq_right (by linarith [(abs_lt.mp ht).1])]
  inj x y t hx hy ht e := by
    have eq := smul_right_injective ℂ (shrink_ne ht) ((plane_open G).injective e)
    exact (base G hx).1.symm.trans ((congrArg (plane G) eq).trans (base G hy).1)
  onto y hy := by
    obtain ⟨a,b⟩ := nearPlane G hy
    have eq : ‖coord G y‖ ^ 2 = shrink (radialTime G y) ^ 2 := by rw [shrink_sq hy]; linarith
    refine ⟨plane G ((shrink (radialTime G y))⁻¹ • coord G y),?_,?_⟩
    · rw [time_plane,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,eq,inv_pow,
        inv_mul_cancel₀ (pow_ne_zero _ (shrink_ne hy))]
      norm_num
    · rw [moveLine,coord_plane,smul_inv_smul₀ (shrink_ne hy),a]
  plot := by
    intro d s f t z hf ht
    let v := coord G ∘ f
    let u := fun y => shrink (t y) • v y
    have ev : plane G ∘ v = f := funext fun y => (base G (hf y)).1
    change charts G.model s (plane G ∘ u) z ↔ _
    rw [plane_plot,← show ambient id s v z ↔ charts G.model s f z from
      (plane_plot G v z).symm.trans (by rw [ev])]
    constructor
    · intro hu
      have hs : ContDiff ℝ ∞ (fun w : ℂ => 1 - ‖w‖ ^ 2) :=
        contDiff_const.sub (contDiff_norm_sq ℝ)
      have et : ∀ᶠ y in 𝓝 z, 1 - ‖u y‖ ^ 2 = t y :=
        ht.mono fun y hy => move_norm G (hf y) hy
      have ht' := ambientMap hu isOpen_univ (mem_univ _) hs.contDiffOn et
      refine ⟨ambientMap (ambientPair ht' hu) zone_open ht.self_of_nhds
        ((shrinkSmooth.inv (fun p hp => shrink_ne hp)).smul contDiffOn_snd) ?_,ht'⟩
      exact ht.mono fun y hy => inv_smul_smul₀ (shrink_ne hy) (v y)
    · rintro ⟨hv,ht'⟩
      exact ambientMap (ambientPair ht' hv) zone_open ht.self_of_nhds
        (shrinkSmooth.smul contDiffOn_snd) (Eventually.of_forall fun _ => rfl)

theorem disk_side (P : Presentation ℝ 2) (x : Lines ℝ 2) :
    x ∈ range (disk P) ↔ 0 ≤ radialTime G x := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [← plane_disk G,time_plane]
    exact le_max_of_le_right (by nlinarith [z.property,norm_nonneg z.val])
  · intro hx
    by_cases h : x ∈ range (plane G)
    · obtain ⟨z,rfl⟩ := h
      rw [time_plane,le_max_iff] at hx
      exact ⟨⟨z,by rcases hx with a|a <;> nlinarith⟩,(plane_disk G P _).symm⟩
    · norm_num [radialTime,h] at hx

theorem strip_side (P : Presentation ℝ 2) (x : Lines ℝ 2) :
    x ∈ range (strip P) ↔ radialTime G x ≤ 0 := by
  by_cases h : x ∈ range (disk P)
  · obtain ⟨z,rfl⟩ := h
    rw [disk_boundary,← plane_disk G P z,time_plane,max_le_iff]
    constructor
    · intro e
      rw [e]
      norm_num
    · intro e
      nlinarith [e.2,norm_nonneg z.val,z.property]
  · exact iff_of_true ((cover P x).resolve_right h)
      (lt_of_not_ge (mt (disk_side G P x).mpr h)).le

end ProjectiveBand

open ProjectiveBand Bundles.Projective in
theorem cappedMobius (Q : Joined C) (hc : Caps C) (h : Mobius C.M) :
    Disks C.N 1 ∧ RP (resultBody Q) := by
  obtain ⟨p,_⟩ := exists_presentations ℝ
  obtain ⟨H,_⟩ := exists_realGeometry 2
  have := H.model.topologicalManifold.hausdorff
  obtain ⟨M,hi,hj⟩ := projectivePieces Q hc h (p 2) H
  refine ⟨mobiusCaps Q hc h,H,M.capped (ProjectiveBand.tube H) Q hc (plotLocalCharts H.model) ?_ ?_⟩
  · intro x
    rw [hi]
    exact strip_side H _ x
  · intro x
    rw [hj]
    exact disk_side H _ x

/-- The two capping results reduce the full disk model to its uncapped part. -/
theorem diskModel_iff : diskModelType.{u} ↔ classifyDiskBandType.{u} := by
  constructor
  · exact fun h W a Y d A => (h W a Y d A).1
  intro H W a Y d A
  have h := H W a Y d A
  refine ⟨h,?_⟩
  intro E Q eq caps
  subst Y
  by_cases ht : Untwisted (W := W) a
  · rw [ite_eq_left ht] at h ⊢
    exact cappedAnnulus Q caps h
  · rw [ite_eq_right ht] at h ⊢
    exact cappedMobius Q caps h

/-- The disk classification determines the model for every choice of caps. -/
theorem diskModel_conditional (classify : classifyDiskBandType.{u}) : diskModelType.{u} :=
  diskModel_iff.mpr classify

/-- The two-collar classification includes the outgoing cap and its smooth seam. -/
theorem pants_conditional (classify : classifyPantsType.{u}) : pantsType.{u} :=
  classify

/-- Apply the global comparison to the capped disk classification. -/
theorem effect_conditional (classify : classifyDiskBandType.{u})
    (compare : globalBandEffectType.{u}) : effectType.{u} :=
  compare (diskModel_conditional classify)

end JointTopology.Bands

universe v8_closure_fcd36252667571bb_u0
theorem _root_.«JointTopology».«Bands».«diskModel» : _root_.«JointTopology».«Bands».«diskModelType».{v8_closure_fcd36252667571bb_u0} :=
  @_root_.«JointTopology».«Bands».«diskModel_conditional».{v8_closure_fcd36252667571bb_u0} (@_root_.«JointTopology».«Bands».«classifyDiskBand».{v8_closure_fcd36252667571bb_u0})
theorem _root_.«JointTopology».«Bands».«effect» : _root_.«JointTopology».«Bands».«effectType».{v8_closure_fcd36252667571bb_u0} :=
  @_root_.«JointTopology».«Bands».«effect_conditional».{v8_closure_fcd36252667571bb_u0} (@_root_.«JointTopology».«Bands».«classifyDiskBand».{v8_closure_fcd36252667571bb_u0}) (@_root_.«JointTopology».«Bands».«globalBandEffect».{v8_closure_fcd36252667571bb_u0})
theorem _root_.«JointTopology».«Bands».«pants» : _root_.«JointTopology».«Bands».«pantsType».{v8_closure_fcd36252667571bb_u0} :=
  @_root_.«JointTopology».«Bands».«pants_conditional».{v8_closure_fcd36252667571bb_u0} (@_root_.«JointTopology».«Bands».«classifyPants».{v8_closure_fcd36252667571bb_u0})
