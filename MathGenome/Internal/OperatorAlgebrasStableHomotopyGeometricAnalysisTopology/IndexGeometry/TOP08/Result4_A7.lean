import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MiddleStrips
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MiddleFrames
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MiddleCollar
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Examples.SpheresAndTori
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativePosition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Intersections
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.WhitneyDisk
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.WhitneyDisk
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_A7
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Covering
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCover

noncomputable section
namespace IndexGeometry.TOP08.Middle
open Quadratic GEO12 IndexGeometry.TOP08.Geometry IntersectionSpec P202Specs.Topology JointTopology.Homotopy.HCover.Spec
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {M P : Space} {b : M} {n : ℕ}

/-- Filling of the two boundary arcs relative to their corners, before smoothing.
The deck translate is on the second arc, as in the coefficient convention. -/
theorem fillArcs [ConnectedSpace M] (f g : C(P,Total b)) (a : Pi1 M b)
    {x y z w : P} (hx : prepend a (g y) = f x) (hz : prepend a (g w) = f z)
    (α : Path x z) (β : Path y w) :
    ∃ D : C(unitInterval × unitInterval,M),
      (∀ s, D (0,s) = baseMap f (α s)) ∧ (∀ s, D (1,s) = baseMap g (β s)) ∧
      (∀ t, D (t,0) = baseMap f x) ∧ ∀ t, D (t,1) = baseMap f z := by
  have cov := (Covering.manifold M.model M).2.2.2 b
  let : SimplyConnectedSpace (Total b) := cov.1
  have hd : Continuous (down (b:=b)) := (P202.Topology.covering_to_library cov.2.1.1).continuous
  let A := α.map f.continuous
  let B := (β.map ((JointTopology.Homotopy.HCover.continuous_prepend a).comp
    g.continuous)).cast hx.symm hz.symm
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic A B
  refine ⟨⟨fun v => down (F v), hd.comp F.continuous⟩, ?_, ?_, ?_, ?_⟩
  · intro s
    exact congrArg down (F.apply_zero s)
  · intro s
    have e := congrArg (down (b:=b)) (F.apply_one s)
    exact e
  · intro t
    exact congrArg down (F.source t)
  · intro t
    exact congrArg down (F.target t)

theorem resolved_of_injective [CompactSpace P] {f : Family P b n} {V : Frames P M n}
    (hr : Regular f V) (hi : Function.Injective (value f)) : Resolved f V := by
  refine ⟨fun _ => f, fun _ => V, rfl, rfl, ⟨fun _ _ => hr, ?_⟩, ?_, hi⟩
  · intro i
    exact ⟨(f i).continuous.comp continuous_snd, (hr i).2.1.1.comp contMDiff_snd,
      fun j => ((hr i).2.2.1 j).comp contMDiff_snd⟩
  · intro i
    have inj : Function.Injective (baseMap (f i)) := fun x y e =>
      congrArg Prod.snd (hi (a₁ := (i,x)) (a₂ := (i,y)) e)
    exact ⟨(hr i).2.1, ((hr i).2.1.1.continuous.isClosedEmbedding inj).isEmbedding⟩

variable {h : P.dim + P.dim = M.dim} {o : GEO12.Orientation M}
  {u : GEO12.Orientation P} {f : Family P b n} {i j : Fin n}

private theorem sign_unit (h : P.dim + P.dim = M.dim) (o : GEO12.Orientation M)
    (u : GEO12.Orientation P) (f g : C(P,Total b)) (x y : P) :
    orientedSign h o u f g x y = 1 ∨ orientedSign h o u f g x y = -1 := by
  unfold orientedSign chartSign IntersectionSpec.sign
  split_ifs <;> decide

private theorem atom_eq {G : Type} [Group G] {a d : G} {z w : ℤ}
    (hz : z = 1 ∨ z = -1)
    (e : MonoidAlgebra.single d w = -MonoidAlgebra.single a z) :
    d = a ∧ w = -z := by
  have eq := congrArg (fun v : Lambda G => v.coeff a) e
  by_cases hd : d = a
  · subst d
    exact ⟨rfl, by simpa using eq⟩
  simp [Ne.symm hd] at eq
  omega

private theorem reversed_atom {G : Type} [Group G] (k : ℕ) (a : G) (z : ℤ) :
    epsilon G k * bar (MonoidAlgebra.single a z) =
      MonoidAlgebra.single a⁻¹ ((-1 : ℤ)^k * z) := by
  have hc : epsilon G k = ((-1:ℤ)^k : ℤ) := by simp [epsilon]
  rw [hc,bar_single]
  rcases neg_one_pow_eq_or ℤ k with e|e <;> simp [e]

/-- Convert the Boolean branch choices of algebraic cancellation into actual
ordered preimages and deck labels for the geometric construction. -/
theorem orderPairs (cancel : IntersectionSpec.cancellation.{0,0})
    (exchange : IntersectionSpec.exchange)
    (hg : General h f) (hv : Vanishing h o u f) (hij : i ≤ j) :
    ∃ (s : Finset (P × P)) (r d : P × P → P × P) (a : P × P → Pi1 M b),
      Representatives f i j s ∧
      ∀ p ∈ s, r p ∈ s ∧ r (r p) = p ∧ r p ≠ p ∧
        (d p = p ∨ (i = j ∧ d p = p.swap)) ∧
        prepend (a p) (f j (d p).2) = f i (d p).1 ∧ a (r p) = a p ∧
        orientedSign h o u (f i) (f j) (d (r p)).1 (d (r p)).2 =
          -orientedSign h o u (f i) (f j) (d p).1 (d p).2 := by
  obtain ⟨s,g,rep,lab,zero⟩ := hv i j hij
  let z := fun p : P × P => orientedSign h o u (f i) (f j) p.1 p.2
  let v := fun p => MonoidAlgebra.single (g p) (z p)
  have unit : ∀ p ∈ s, z p = 1 ∨ z p = -1 := fun _ _ => sign_unit _ _ _ _ _ _ _
  obtain ⟨mutualPairs,self⟩ := cancel _ _ s g z unit
  by_cases e : i = j
  · subst j
    simp only [ite_true] at zero
    obtain ⟨r,c,H⟩ := self P.dim zero
    let d := fun p : P × P => if c p then p.swap else p
    let a := fun p => if c p then (g p)⁻¹ else g p
    let w := fun p => if c p then epsilon (Pi1 M b) P.dim * bar (v p) else v p
    have ordered (p) (hp : p ∈ s) :
        prepend (a p) (f i (d p).2) = f i (d p).1 ∧
        w p = MonoidAlgebra.single (a p) (z (d p)) := by
      obtain ⟨ne,eq,_⟩ := rep.1 p hp
      have hd := hg.1 (i,p.1) (i,p.2) ne eq
      obtain ⟨inv,sg⟩ := exchange M P b h o u (f i) p.1 p.2 (g p) (lab p hp) hd
      by_cases cp : c p = true
      · simp only [a,d,w,v,cp,ite_true,Prod.fst_swap,Prod.snd_swap,reversed_atom]
        exact ⟨inv,congrArg (MonoidAlgebra.single (g p)⁻¹) sg.symm⟩
      · simpa [a,d,w,v,cp] using lab p hp
    refine ⟨s,r,d,a,rep,?_⟩
    intro p hp
    obtain ⟨hr,rr,rn,_,he⟩ := H p hp
    change w (r p) = -w p at he
    rw [(ordered _ hr).2,(ordered _ hp).2] at he
    exact ⟨hr,rr,rn,by cases ecp : c p <;> simp [d,ecp],(ordered p hp).1,
      atom_eq (sign_unit _ _ _ _ _ _ _) he⟩
  · rw [ite_eq_right e] at zero
    obtain ⟨r,c,H⟩ := mutualPairs zero
    refine ⟨s,r,id,g,rep,?_⟩
    intro p hp
    obtain ⟨hr,rr,rn,_,he⟩ := H p hp
    exact ⟨hr,rr,rn,Or.inl rfl,lab p hp,atom_eq (unit p hp) he⟩


private theorem distinct_images (hg : General h f) {s : Finset (P × P)}
    (rep : Representatives f i j s) {p q : P × P} (hp : p ∈ s) (hq : q ∈ s)
    (hne : q ≠ p) : baseMap (f i) p.1 ≠ baseMap (f i) q.1 := by
  intro eq
  obtain ⟨np,ep,ns⟩ := rep.1 p hp
  obtain ⟨nq,eq',_⟩ := rep.1 q hq
  have first := (hg.2 (i,p.1) (j,p.2) (i,q.1) ep eq).resolve_left np
  have second := (hg.2 (i,p.1) (j,p.2) (j,q.2) ep (eq.trans eq')).resolve_left np
  rcases first with a|a <;> rcases second with c|c
  · exact nq (a.symm.trans c)
  · exact hne (Prod.ext (congrArg (fun t : Fin n × P => t.2) a.symm) (congrArg (fun t : Fin n × P => t.2) c.symm))
  · have e : q = p.swap := Prod.ext (congrArg (fun t : Fin n × P => t.2) a.symm) (congrArg (fun t : Fin n × P => t.2) c.symm)
    exact ns (congrArg Prod.fst c) (e ▸ hq)
  · exact nq (a.symm.trans c)

/-- Every unresolved family supplies two distinct geometric crossings with
the same deck element and opposite ordered signs, even for a self-pair. -/
theorem selectPair (cancel : IntersectionSpec.cancellation.{0,0})
    (exchange : IntersectionSpec.exchange)
    (hg : General h f) (hv : Vanishing h o u f) (bad : ¬Function.Injective (value f)) :
    ∃ (i j : Fin n) (x y z w : P) (a : Pi1 M b),
      i ≤ j ∧ (i,x) ≠ (j,y) ∧ (i,z) ≠ (j,w) ∧ baseMap (f i) x ≠ baseMap (f i) z ∧
      prepend a (f j y) = f i x ∧ prepend a (f j w) = f i z ∧
      orientedSign h o u (f i) (f j) z w = -orientedSign h o u (f i) (f j) x y := by
  have hit : ∃ (i j : Fin n) (x y : P), i ≤ j ∧ (i,x) ≠ (j,y) ∧
      baseMap (f i) x = baseMap (f j) y := by
    by_contra no
    apply bad
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    by_contra ne
    rcases le_total i j with l|l
    · exact no ⟨i,j,x,y,l,ne,eq⟩
    · exact no ⟨j,i,y,x,l,Ne.symm ne,eq.symm⟩
  obtain ⟨i,j,x,y,l,ne,eq⟩ := hit
  obtain ⟨s,r,d,a,rep,H⟩ := orderPairs cancel exchange hg hv l
  have sn : s.Nonempty := (rep.2 x y ne eq).elim (fun m => ⟨_,m⟩) (fun m => ⟨_,m.2⟩)
  obtain ⟨p,hp⟩ := sn
  have branch (q) (hq : q ∈ s) :
      (i,(d q).1) ≠ (j,(d q).2) ∧ baseMap (f i) (d q).1 = baseMap (f i) q.1 := by
    obtain ⟨nq,eq',_⟩ := rep.1 q hq
    rcases (H q hq).2.2.2.1 with e|⟨e,ed⟩
    · rw [e]
      exact ⟨nq,rfl⟩
    · subst j
      rw [ed]
      exact ⟨Ne.symm nq,eq'.symm⟩
  obtain ⟨hr,_,rn,_,lab,ea,sg⟩ := H p hp
  refine ⟨i,j,_,_,_,_,a p,l,(branch p hp).1,(branch _ hr).1,?_,lab,?_,sg⟩
  · rw [(branch p hp).2,(branch _ hr).2]
    exact distinct_images hg rep hp hr rn
  · rw [← ea]
    exact (H _ hr).2.2.2.2.1

/-- Count image points, so the measure is independent of all ordering choices. -/
def crossings (f : Family P b n) : Set M :=
  {m | ∃ x y, x ≠ y ∧ value f x = m ∧ value f y = m}

theorem finite_crossings (hv : Vanishing h o u f) : (crossings f).Finite := by
  let S := fun i j : Fin n => {m : M | ∃ x y : P, (i,x) ≠ (j,y) ∧
    baseMap (f i) x = m ∧ baseMap (f j) y = m}
  have aux (i j) (l : i ≤ j) : (S i j).Finite := by
    obtain ⟨s,_,rep,_⟩ := hv i j l
    apply ((s.finite_toSet).image (fun p => baseMap (f i) p.1)).subset
    rintro m ⟨x,y,ne,ex,ey⟩
    rcases rep.2 x y ne (ex.trans ey.symm) with hp|⟨e,hp⟩
    · exact ⟨(x,y),hp,ex⟩
    · subst j
      exact ⟨(y,x),hp,ey⟩
  have fin (i j) : (S i j).Finite := by
    rcases le_total i j with l|l
    · exact aux i j l
    apply (aux j i l).subset
    rintro m ⟨x,y,ne,ex,ey⟩
    exact ⟨y,x,Ne.symm ne,ey,ex⟩
  apply (Set.finite_iUnion fun i => Set.finite_iUnion (fin i)).subset
  rintro m ⟨⟨i,x⟩,⟨j,y⟩,ne,ex,ey⟩
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,x,y,ne,ex,ey⟩⟩

open Whitney

/-- The first patch is specified on the disjoint union of the sources.
This allows the stationary branch to belong to the very same immersion.
No other part of the sources may meet W off the two sheets. -/
theorem move_decreases {p q : ℕ} {A : Sheet M p} {B : Sheet M q} {W : Set M}
    {D : Plane → M} {e : OpenPartialHomeomorph (Box p q) M}
    (straight : Straight D A B W e) (move : Move A B W e)
    (hg : General h f) (hv : Vanishing h o u f)
    (U : Set (Fin n × P)) (emb : Set.InjOn (value f) U)
    (patch : value f '' U = A.points)
    (outside : ∀ x, x ∉ U → value f x ∈ W → value f x ∈ B.points)
    (other : Set.InjOn (value f) {x | x ∉ U ∧ value f x ∈ W})
    {m : M} (hm : m ∈ crossings f) (hw : m ∈ W) (ha : m ∈ A.points) :
    ∃ (Φ Ψ : ℝ × M → M) (K : Set M),
      IsCompact K ∧ K ⊆ W ∧
      ContMDiff (𝓘(ℝ,ℝ).prod M.model) M.model ∞ Φ ∧
      ContMDiff (𝓘(ℝ,ℝ).prod M.model) M.model ∞ Ψ ∧
      (∀ x, Φ (0,x) = x) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, (∀ x, Ψ (t,Φ (t,x)) = x ∧ Φ (t,Ψ (t,x)) = x) ∧
        ∀ x ∉ K, Φ (t,x) = x) ∧
      ∀ g : Family P b n,
        (∀ x, value g x = if x ∈ U then Φ (1,value f x) else value f x) →
        crossings g ⊂ crossings f ∧ (crossings g).ncard < (crossings f).ncard ∧
        ∀ x y, x ≠ y → value g x = value g y → value f x = value f y ∧ value f x ∉ W := by
  obtain ⟨Φ,Ψ,K,_,_,kc,ke,sΦ,sΨ,_,_,_,init,avoid,flow⟩ := move
  have kw := ke.trans straight.2.2.1
  refine ⟨Φ,Ψ,K,kc,kw,sΦ,sΨ,init,fun t ht => ⟨(flow t ht).1,(flow t ht).2.1⟩,?_⟩
  intro g update
  obtain ⟨inv,fix,_⟩ := flow 1 ⟨zero_le_one,le_rfl⟩
  have inj : Function.Injective (fun a => Φ (1,a)) :=
    Function.LeftInverse.injective (g := fun a => Ψ (1,a)) (fun a => (inv a).1)
  have mixed (x y) (hx : x ∈ U) (hy : y ∉ U) (eq : value g x = value g y) :
      value f x = value g x ∧ value g x ∉ W := by
    rw [update x,update y,ite_eq_left hx,ite_eq_right hy] at eq
    have ny : value f y ∉ W := by
      intro wy
      apply Set.disjoint_left.mp avoid _ ⟨wy,outside y hy wy⟩
      exact ⟨value f x, patch ▸ Set.mem_image_of_mem (value f) hx, eq⟩
    have same := inj (show Φ (1,value f x) = Φ (1,value f y) from
      eq.trans (fix _ (fun k => ny (kw k))).symm)
    rw [update x,ite_eq_left hx,eq]
    exact ⟨same,ny⟩
  have unchanged (x y) (ne : x ≠ y) (eq : value g x = value g y) :
      value f x = value g x ∧ (value g x ∈ W → x ∉ U) := by
    by_cases hx : x ∈ U
    · by_cases hy : y ∈ U
      · rw [update x,update y,ite_eq_left hx,ite_eq_left hy] at eq
        exact (ne (emb hx hy (inj eq))).elim
      · exact ⟨(mixed x y hx hy eq).1, fun w => ((mixed x y hx hy eq).2 w).elim⟩
    · exact ⟨by rw [update x,ite_eq_right hx],fun _ => hx⟩
  have strict : crossings g ⊂ crossings f := by
    constructor
    · rintro z ⟨x,y,ne,ex,ey⟩
      exact ⟨x,y,ne,(unchanged x y ne (ex.trans ey.symm)).1.trans ex,
        (unchanged y x ne.symm (ey.trans ex.symm)).1.trans ey⟩
    · intro sub
      obtain ⟨x,y,ne,ex,ey⟩ := sub hm
      rw [← patch] at ha
      obtain ⟨z,hz,ez⟩ := ha
      obtain ⟨fx,nx⟩ := unchanged x y ne (ex.trans ey.symm)
      obtain ⟨fy,ny⟩ := unchanged y x ne.symm (ey.trans ex.symm)
      rcases hg.2 z x y (ez.trans (fx.trans ex).symm) (ez.trans (fy.trans ey).symm)
        with rfl|rfl|contra
      · exact nx (ex.symm ▸ hw) hz
      · exact ny (ey.symm ▸ hw) hz
      · exact ne contra
  refine ⟨strict, Set.ncard_lt_ncard strict (finite_crossings hv),?_⟩
  intro x y ne eq
  obtain ⟨fx,nx⟩ := unchanged x y ne eq
  obtain ⟨fy,ny⟩ := unchanged y x ne.symm eq.symm
  have hxy := fx.trans (eq.trans fy.symm)
  refine ⟨hxy,fun wx => ?_⟩
  have wy : value f y ∈ W := hxy ▸ wx
  exact ne (other ⟨nx (fx ▸ wx),wx⟩ ⟨ny (fy ▸ wy),wy⟩ hxy)

open Filter Topology

private theorem track_local {H : ℝ → Family P b n} {W : ℝ → Frames P M n}
    (hl : ∀ t : ℝ, ∃ A B, ∃ (r : ℝ → ℝ), Track A B ∧ ContDiff ℝ ∞ r ∧
      r t ∈ Set.Icc (0:ℝ) 1 ∧ ∀ᶠ s in 𝓝 t, H s = A (r s) ∧ W s = B (r s)) :
    Track H W := by
  constructor
  · intro t _
    obtain ⟨A,B,r,tr,_,hr,he⟩ := hl t
    rw [he.self_of_nhds.1,he.self_of_nhds.2]
    exact tr.1 _ hr
  intro i
  rw [continuous_iff_continuousAt]
  refine ⟨?_,?_,?_⟩
  · intro z
    obtain ⟨A,B,r,tr,dr,_,he⟩ := hl z.1
    have sm : Continuous (fun p : ℝ × P => (r p.1,p.2)) :=
      (dr.continuous.comp continuous_fst).prodMk continuous_snd
    apply ((tr.2 i).1.comp sm).continuousAt.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually he] with y hy
    simp only [Function.comp_apply,hy.1]
  · intro z
    obtain ⟨A,B,r,tr,dr,_,he⟩ := hl z.1
    have sm : ContMDiff (𝓘(ℝ,ℝ).prod P.model) (𝓘(ℝ,ℝ).prod P.model) ∞
        (fun p : ℝ × P => (r p.1,p.2)) :=
      ((contMDiff_iff_contDiff.mpr dr).comp contMDiff_fst).prodMk contMDiff_snd
    apply ((tr.2 i).2.1.comp sm z).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually he] with y hy
    simp only [Function.comp_apply,hy.1]
  · intro j z
    obtain ⟨A,B,r,tr,dr,_,he⟩ := hl z.1
    have sm : ContMDiff (𝓘(ℝ,ℝ).prod P.model) (𝓘(ℝ,ℝ).prod P.model) ∞
        (fun p : ℝ × P => (r p.1,p.2)) :=
      ((contMDiff_iff_contDiff.mpr dr).comp contMDiff_fst).prodMk contMDiff_snd
    apply (((tr.2 i).2.2 j).comp sm z).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually he] with y hy
    exact congrArg₂ (fun (g : Family P b n) (V : Frames P M n) =>
      (⟨baseMap (g i) y.2,V i j y.2⟩ : TangentBundle M.model M)) hy.1 hy.2

/-- Concatenation with a stationary interval at the seam preserves joint
smoothness of both the base map and every moving frame vector. -/
theorem Track.prependResolved {H : ℝ → Family P b n} {W : ℝ → Frames P M n}
    (tr : Track H W) (res : Resolved (H 1) (W 1)) : Resolved (H 0) (W 0) := by
  obtain ⟨G,V,hg,hv,tg,emb,inj⟩ := res
  let a := fun t : ℝ => Real.smoothTransition (3*t)
  let c := fun t : ℝ => Real.smoothTransition (3*t-2)
  let J := fun t : ℝ => if t < 1/2 then H (a t) else G (c t)
  let L := fun t : ℝ => if t < 1/2 then W (a t) else V (c t)
  have c1 : c 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  refine ⟨J,L,by simp [J,a],by simp [L,a],?_,by simpa only [J,ite_eq_right (show ¬(1:ℝ) < 1/2 by norm_num),c1] using emb,
    by simpa only [J,ite_eq_right (show ¬(1:ℝ) < 1/2 by norm_num),c1] using inj⟩
  apply track_local
  intro t
  by_cases ht : t < 1/2
  · refine ⟨H,W,a,tr,Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id),
      ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_⟩
    filter_upwards [gt_mem_nhds ht] with s hs
    simp only [J,L,ite_eq_left hs,and_self]
  · refine ⟨G,V,c,tg,Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const),
      ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_⟩
    filter_upwards [lt_mem_nhds (show 1/3 < t by linarith)] with s hs
    by_cases h : s < 1/2
    · have sa : a s = 1 := Real.smoothTransition.one_of_one_le (by
        change 1/3 < s at hs
        linarith)
      have sc : c s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [J,L,ite_eq_left h,sa,sc,hg,hv,and_self]
    · simp only [J,L,ite_eq_right h,and_self]


/-- Induction principle for the geometric one-pair construction. The initial
data and the endpoint of each step include actual lifts and actual frames. -/
theorem induction_on_crossings [CompactSpace P]
    (cancel : IntersectionSpec.cancellation.{0,0}) (exchange : IntersectionSpec.exchange)
    (step : ∀ (g : Family P b n) (V : Frames P M n),
      Regular g V → General h g → Vanishing h o u g →
      ∀ (i j : Fin n) (x y z w : P) (a : Pi1 M b),
      i ≤ j → (i,x) ≠ (j,y) → (i,z) ≠ (j,w) → baseMap (g i) x ≠ baseMap (g i) z →
      prepend a (g j y) = g i x → prepend a (g j w) = g i z →
      orientedSign h o u (g i) (g j) z w = -orientedSign h o u (g i) (g j) x y →
      ∃ H W, H 0 = g ∧ W 0 = V ∧ Track H W ∧ General h (H 1) ∧
        Vanishing h o u (H 1) ∧ crossings (H 1) ⊂ crossings g)
    {V : Frames P M n} (hr : Regular f V) (hg : General h f) (hv : Vanishing h o u f) :
    Resolved f V := by
  generalize eq : (crossings f).ncard = k
  induction k using Nat.strong_induction_on generalizing f V with
  | h k ih =>
    by_cases good : Function.Injective (value f)
    · exact resolved_of_injective hr good
    obtain ⟨i,j,x,y,z,w,a,le,ne,ne',diff,l₁,l₂,sg⟩ := selectPair cancel exchange hg hv good
    obtain ⟨H,W,hf,hw,tr,gen,van,sub⟩ :=
      step f V hr hg hv i j x y z w a le ne ne' diff l₁ l₂ sg
    have lt := Set.ncard_lt_ncard sub (finite_crossings hv)
    rw [eq] at lt
    have endpt := ih _ lt (tr.1 1 ⟨zero_le_one,le_rfl⟩) gen van rfl
    rw [← hf,← hw]
    exact tr.prependResolved endpt

section Transport

abbrev AmbientSmooth (M : Space) (Φ : ℝ × M → M) :=
  ContMDiff (𝓘(ℝ,ℝ).prod M.model) M.model ∞ Φ

abbrev spatialD (Φ : ℝ × M → M) (t : ℝ) (m : M) : E M.dim →L[ℝ] E M.dim :=
  mfderiv M.model M.model (fun y => Φ (t,y)) m

theorem smooth_frame_image {Φ : ℝ × M → M} (sΦ : AmbientSmooth M Φ)
    {g : P → M} {V : P → E M.dim}
    (sm : ContMDiff P.model (M.model.prod 𝓘(ℝ,E M.dim)) ∞
      (fun x => (⟨g x,V x⟩ : TangentBundle M.model M))) :
    ContMDiff (𝓘(ℝ,ℝ).prod P.model) (M.model.prod 𝓘(ℝ,E M.dim)) ∞
      (fun z : ℝ × P => (⟨Φ (z.1,g z.2),spatialD Φ z.1 (g z.2) (V z.2)⟩ :
        TangentBundle M.model M)) := by
  have time : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ).tangent ∞
      (fun t : ℝ => (⟨t,0⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)) :=
    Bundle.contMDiff_zeroSection _ _
  have pair : ContMDiff (𝓘(ℝ,ℝ).prod P.model) (𝓘(ℝ,ℝ).prod M.model).tangent ∞
      (fun z : ℝ × P => (⟨(z.1,g z.2),(0,V z.2)⟩ :
        TangentBundle (𝓘(ℝ,ℝ).prod M.model) (ℝ × M))) :=
    contMDiff_equivTangentBundleProd_symm.comp
      ((time.comp contMDiff_fst).prodMk (sm.comp contMDiff_snd))
  apply ((sΦ.contMDiff_tangentMap (m := ∞) (by simp)).comp pair).congr
  intro z
  have hd := mfderiv_comp (g := Φ) (f := fun y : M => (z.1,y)) (g z.2)
    (sΦ.mdifferentiable (by simp) _) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  rw [mfderiv_prod_right] at hd
  unfold spatialD
  change mfderiv M.model M.model (fun y => Φ (z.1,y)) (g z.2) = _ at hd
  rw [hd]
  rfl


/-- Lift a family of paths constant on both exterior time rays. Stationary
source points have stationary lifts by uniqueness of path lifting. -/
theorem lift_family [ConnectedSpace M] (g : C(P,Total b)) (F : ℝ × P → M)
    (sm : Continuous F) (start : ∀ x, F (0,x) = baseMap g x)
    (rays : ∀ t x, F (Set.projIcc (0:ℝ) 1 zero_le_one t,x) = F (t,x)) :
    ∃ H : ℝ → C(P,Total b), H 0 = g ∧ Continuous (fun z : ℝ × P => H z.1 z.2) ∧
      (∀ t x, baseMap (H t) x = F (t,x)) ∧
      ∀ x, (∀ t, F (t,x) = baseMap g x) → ∀ t, H t x = g x := by
  have cov : IsCoveringMap (down (b:=b)) := P202.Topology.covering_to_library
    (((Covering.manifold M.model M).2.2.2 b).2.1.1)
  let D : C(unitInterval × P,M) := ⟨fun z => F (z.1,z.2),
    sm.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  have d0 : ∀ x, D (0,x) = down (g x) := start
  let L := cov.liftHomotopy D g d0
  let r := Set.projIcc (0:ℝ) 1 zero_le_one
  let H := fun t : ℝ => (⟨fun x => L (r t,x),
    L.continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(P,Total b))
  have init : H 0 = g := by
    ext1 x
    change L (r 0,x) = _
    rw [show r 0 = 0 from Subtype.ext (by simp [r])]
    exact cov.liftHomotopy_zero D g d0 x
  have cont : Continuous (fun z : ℝ × P => H z.1 z.2) :=
    L.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)
  have proj (t x) : down (H t x) = F (t,x) :=
    (congrFun (cov.liftHomotopy_lifts D g d0) (r t,x)).trans (rays t x)
  refine ⟨H,init,cont,proj,?_⟩
  intro x hx t
  have cx : Continuous (fun s => H s x) := cont.comp (continuous_id.prodMk continuous_const)
  exact (cov.const_of_comp cx (fun a d =>
    ((proj a x).trans (hx a)).trans ((proj d x).trans (hx d)).symm) t 0).trans
      (congrArg (fun l : C(P,Total b) => l x) init)

private theorem spatialD_bij {Φ Ψ : ℝ × M → M} (sΦ : AmbientSmooth M Φ)
    (sΨ : AmbientSmooth M Ψ) {t : ℝ}
    (inv : ∀ x, Ψ (t,Φ (t,x)) = x ∧ Φ (t,Ψ (t,x)) = x) (x : M) :
    Function.Bijective (spatialD Φ t x) := by
  let e : Diffeo M M := {
    toFun := fun x => Φ (t,x)
    invFun := fun x => Ψ (t,x)
    left_inv := fun x => (inv x).1
    right_inv := fun x => (inv x).2
    contMDiff_toFun := sΦ.comp (contMDiff_const.prodMk contMDiff_id)
    contMDiff_invFun := sΨ.comp (contMDiff_const.prodMk contMDiff_id) }
  exact (e.mfderivToContinuousLinearEquiv (by simp) x).bijective


/-- A smooth ambient motion chosen separately for each source point.
The germ condition allows different motions on the two branches. -/
structure Motion (g : C(P,Total b)) where
  act : P → ℝ × M → M
  smooth : ∀ x, AmbientSmooth M (act x)
  init : ∀ x y, act x (0,y) = y
  bij : ∀ x t y, Function.Bijective (spatialD (act x) t y)
  stays : ∀ x t, act x (t,baseMap g x) ∈ M.model.interior M
  rays : ∀ x t y, act x (Set.projIcc (0:ℝ) 1 zero_le_one t,y) = act x (t,y)
  germ : ∀ x, ∀ᶠ y in 𝓝 x, ∀ t : ℝ,
    (fun m => act y (t,m)) =ᶠ[𝓝 (baseMap g y)] (fun m => act x (t,m))

namespace Motion
variable {g : C(P,Total b)} (A : Motion g)

def moved (z : ℝ × P) : M := A.act z.2 (z.1,baseMap g z.2)

def pushed (V : Fin P.dim → P → E M.dim) (t : ℝ) (j : Fin P.dim) (x : P) : E M.dim :=
  spatialD (A.act x) t (baseMap g x) (V j x)

theorem moved_smooth (sm : Smooth P M (baseMap g)) :
    ContMDiff (𝓘(ℝ,ℝ).prod P.model) M.model ∞ A.moved := by
  intro z
  have s : ContMDiff (𝓘(ℝ,ℝ).prod P.model) M.model ∞
      (fun p : ℝ × P => A.act z.2 (p.1,baseMap g p.2)) :=
    (A.smooth z.2).comp (contMDiff_fst.prodMk (sm.comp contMDiff_snd))
  apply (s z).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (A.germ z.2)] with y hy
  exact (hy y.1).eq_of_nhds

theorem pushed_smooth {V : Fin P.dim → P → E M.dim} (fr : Framing g V) (j : Fin P.dim) :
    ContMDiff (𝓘(ℝ,ℝ).prod P.model) (M.model.prod 𝓘(ℝ,E M.dim)) ∞
      (fun z : ℝ × P => (⟨A.moved z,A.pushed V z.1 j z.2⟩ : TangentBundle M.model M)) := by
  intro z
  apply (smooth_frame_image (A.smooth z.2) (fr.1 j) z).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (A.germ z.2)] with y hy
  have e : spatialD (A.act y.2) y.1 (baseMap g y.2) =
      spatialD (A.act z.2) y.1 (baseMap g y.2) := (hy y.1).mfderiv_eq
  exact congrArg₂ (fun (m : M) (d : E M.dim →L[ℝ] E M.dim) =>
    (⟨m,d (V j y.2)⟩ : TangentBundle M.model M)) (hy y.1).eq_of_nhds e

theorem moved_deriv (sm : Smooth P M (baseMap g)) (t : ℝ) (x : P) :
    @id (E P.dim →L[ℝ] E M.dim)
      (mfderiv P.model M.model (fun y => A.moved (t,y)) x) =
      (spatialD (A.act x) t (baseMap g x)).comp (derivative g x) := by
  have eq : (fun y => A.moved (t,y)) =ᶠ[𝓝 x]
      (fun y => A.act x (t,baseMap g y)) :=
    (A.germ x).mono fun _ hy => (hy t).eq_of_nhds
  have d : Smooth M M (fun m => A.act x (t,m)) :=
    (A.smooth x).comp (contMDiff_const.prodMk contMDiff_id)
  exact Eq.trans (show @id (E P.dim →L[ℝ] E M.dim)
      (mfderiv P.model M.model (fun y => A.moved (t,y)) x) =
      mfderiv P.model M.model (fun y => A.act x (t,baseMap g y)) x from eq.mfderiv_eq)
    (mfderiv_comp (g := fun m => A.act x (t,m)) (f := baseMap g) x
      (d.mdifferentiable (by simp) _) (sm.mdifferentiable (by simp) _))

theorem pushed_zero (V : Fin P.dim → P → E M.dim) : A.pushed V 0 = V := by
  funext j x
  have e : (fun m => A.act x (0,m)) = id := funext (A.init x)
  unfold pushed spatialD
  rw [e,mfderiv_id]
  rfl

theorem regular_at {V : Fin P.dim → P → E M.dim}
    (im : Immersion P M (baseMap g)) (fr : Framing g V)
    (t : ℝ) (l : C(P,Total b)) (hl : ∀ x, baseMap l x = A.moved (t,x)) :
    Set.range l ⊆ interiorLift b ∧ Immersion P M (baseMap l) ∧
      Framing l (A.pushed V t) := by
  have der (x : P) : derivative l x =
      (spatialD (A.act x) t (baseMap g x)).comp (derivative g x) := by
    unfold derivative
    rw [funext hl]
    exact A.moved_deriv im.1 t x
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    change baseMap l x ∈ M.model.interior M
    rw [hl]
    exact A.stays x t
  · rw [funext hl]
    exact (A.moved_smooth im.1).comp (contMDiff_const.prodMk contMDiff_id)
  · intro x
    change Function.Injective (derivative l x)
    rw [der]
    exact (A.bij _ _ _).1.comp (im.2 x)
  · intro j
    rw [funext hl]
    exact (A.pushed_smooth fr j).comp (contMDiff_const.prodMk contMDiff_id)
  · intro x
    let L := spatialD (A.act x) t (baseMap g x)
    have eq : (fun z : E P.dim × E P.dim =>
        derivative l x z.1 + ∑ j, z.2 j • A.pushed V t j x) =
        L ∘ (fun z : E P.dim × E P.dim =>
          derivative g x z.1 + ∑ j, z.2 j • V j x) := by
      funext z
      rw [der,Function.comp_apply,map_add,map_sum]
      simp only [map_smul,pushed,L,ContinuousLinearMap.comp_apply]
    rw [eq]
    exact (A.bij x t _).comp (fr.2 x)
end Motion

theorem motion_track [ConnectedSpace M] {V : Frames P M n} (hr : Regular f V)
    (A : ∀ i, Motion (f i)) :
    ∃ H W, H 0 = f ∧ W 0 = V ∧ Track H W ∧
      (∀ t i x, baseMap (H t i) x = (A i).moved (t,x)) ∧
      ∀ i x, (∀ t, (A i).moved (t,x) = baseMap (f i) x) → ∀ t, H t i x = f i x := by
  choose L init cont proj fixed using fun i => lift_family (f i) (A i).moved
    ((A i).moved_smooth (hr i).2.1.1).continuous
    (fun x => (A i).init x _) (fun t x => (A i).rays x t _)
  let H : ℝ → Family P b n := fun t i => L i t
  let W : ℝ → Frames P M n := fun t i => (A i).pushed (V i) t
  refine ⟨H,W,funext init,funext (fun i => (A i).pushed_zero (V i)),?_,
    fun t i => proj i t,fixed⟩
  refine ⟨fun t _ i => (A i).regular_at (hr i).2.1 (hr i).2.2 t _ (proj i t),?_⟩
  intro i
  refine ⟨cont i,((A i).moved_smooth (hr i).2.1.1).congr (fun z => proj i z.1 z.2),?_⟩
  intro j
  apply ((A i).pushed_smooth (hr i).2.2 j).congr
  intro z
  exact congrArg (fun m : M => (⟨m,W z.1 i j z.2⟩ : TangentBundle M.model M))
    (proj i z.1 z.2)

/-- The motion on a source patch is valid for a self-pair as well. The
patch membership only needs to be locally constant over the support. -/
def patchMotion {g : C(P,Total b)} (U : Set P)
    (into : Set.range g ⊆ interiorLift b) (sm : Smooth P M (baseMap g))
    {K : Set M} (kc : IsCompact K) (ki : K ⊆ M.model.interior M)
    (sep : ∀ x, baseMap g x ∈ K → ∀ᶠ y in 𝓝 x, y ∈ U ↔ x ∈ U)
    {Φ Ψ : ℝ × M → M} (sΦ : AmbientSmooth M Φ) (sΨ : AmbientSmooth M Ψ)
    (init : ∀ x, Φ (0,x) = x)
    (flow : ∀ t ∈ Set.Icc (0:ℝ) 1, (∀ x, Ψ (t,Φ (t,x)) = x ∧ Φ (t,Ψ (t,x)) = x) ∧
      ∀ x ∉ K, Φ (t,x) = x) : Motion g where
  act x z := if x ∈ U then Φ (Real.smoothTransition z.1,z.2) else z.2
  smooth := by
    intro x
    by_cases hx : x ∈ U
    · simp only [ite_eq_left hx]
      exact sΦ.comp (((contMDiff_iff_contDiff.mpr Real.smoothTransition.contDiff).comp
        contMDiff_fst).prodMk contMDiff_snd)
    · simp only [ite_eq_right hx]
      exact contMDiff_snd
  init := by intros; simp [init]
  bij := by
    intro x t m
    by_cases hx : x ∈ U
    · simp only [ite_eq_left hx]
      exact spatialD_bij sΦ sΨ (flow _ ⟨Real.smoothTransition.nonneg t,
        Real.smoothTransition.le_one t⟩).1 m
    · simp only [ite_eq_right hx]
      change Function.Bijective (mfderiv M.model M.model id m)
      rw [mfderiv_id]
      exact Function.bijective_id
  stays := by
    intro x t
    have hx : baseMap g x ∈ M.model.interior M := into (Set.mem_range_self x)
    split
    · let r := Real.smoothTransition t
      obtain ⟨inv,fix⟩ := flow r ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩
      by_cases hK : Φ (r,baseMap g x) ∈ K
      · exact ki hK
      have inj : Function.Injective (fun m => Φ (r,m)) :=
        Function.LeftInverse.injective (g := fun y => Ψ (r,y)) (fun m => (inv m).1)
      change Φ (r,baseMap g x) ∈ M.model.interior M
      rw [show Φ (r,baseMap g x) = baseMap g x from inj (fix _ hK)]
      exact hx
    · exact hx
  rays := by intros; simp
  germ := by
    intro x
    by_cases hx : baseMap g x ∈ K
    · filter_upwards [sep x hx] with y hy
      intro t
      simp only [hy]
      exact EventuallyEq.rfl
    · have h : ∀ᶠ y in 𝓝 x, baseMap g y ∉ K :=
        sm.continuous.continuousAt (kc.isClosed.isOpen_compl.mem_nhds hx)
      filter_upwards [h] with y hy
      intro t
      filter_upwards [kc.isClosed.isOpen_compl.mem_nhds hy] with m hm
      have e := (flow _ ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩).2 m hm
      simp only [e,ite_self]


/-- A local deletion leaves the germs of the lifted maps at all remaining
crossings unchanged. -/
structure Deletion (f g : Family P b n) (W : Set M) : Prop where
  fixed : ∀ i x, baseMap (f i) x ∉ W → g i =ᶠ[𝓝 x] f i
  surviving : ∀ x y, x ≠ y → value g x = value g y →
    value f x = value f y ∧ value f x ∉ W

namespace Deletion
variable {g : Family P b n} {W : Set M} (del : Deletion f g W)
include del

theorem deriv_eq (i : Fin n) (x : P) (hx : baseMap (f i) x ∉ W) :
    derivative (g i) x = derivative (f i) x := by
  have he : baseMap (g i) =ᶠ[𝓝 x] baseMap (f i) :=
    (del.fixed i x hx).mono (fun _ h => congrArg down h)
  exact he.mfderiv_eq

theorem general (hg : General h f) : General h g := by
  constructor
  · intro x y ne eq
    obtain ⟨e,hx⟩ := del.surviving x y ne eq
    have hy : value f y ∉ W := e ▸ hx
    rw [del.deriv_eq _ _ hx,del.deriv_eq _ _ hy]
    exact hg.1 x y ne e
  · intro x y z ex ey
    by_cases xy : x = y
    · exact Or.inl xy
    by_cases xz : x = z
    · exact Or.inr (Or.inl xz)
    exact hg.2 x y z (del.surviving x y xy ex).1 (del.surviving x z xz ey).1

theorem representatives {s : Finset (P × P)} (rep : Representatives f i j s) :
    Representatives g i j (s.filter fun p => baseMap (f i) p.1 ∉ W) := by
  constructor
  · intro p hp
    obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hp
    obtain ⟨ne,eq,ns⟩ := rep.1 p hs
    have hy : baseMap (f j) p.2 ∉ W := eq ▸ hx
    exact ⟨ne,(congrArg down (del.fixed i _ hx).eq_of_nhds).trans
      (eq.trans (congrArg down (del.fixed j _ hy).eq_of_nhds).symm),
      fun e h => ns e (Finset.mem_filter.mp h).1⟩
  · intro x y ne eq
    obtain ⟨e,hx⟩ := del.surviving (i,x) (j,y) ne eq
    rcases rep.2 x y ne e with hp|⟨ij,hp⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨hp,hx⟩)
    subst j
    have hy : value f (i,y) ∉ W := e ▸ hx
    exact Or.inr ⟨rfl,Finset.mem_filter.mpr ⟨hp,hy⟩⟩
end Deletion

/-- Realize the supported diffeomorphisms of a straightened Whitney chart
on the moving preimage alone. -/
theorem track_of_move [ConnectedSpace M] {V : Frames P M n}
    {p q : ℕ} {A : Sheet M p} {B : Sheet M q} {W : Set M}
    {D : Plane → M} {e : OpenPartialHomeomorph (Box p q) M}
    (straight : Straight D A B W e) (move : Move A B W e)
    (hr : Regular f V) (hg : General h f) (hv : Vanishing h o u f)
    (U : Set (Fin n × P)) (emb : Set.InjOn (value f) U)
    (patch : value f '' U = A.points)
    (outside : ∀ x, x ∉ U → value f x ∈ W → value f x ∈ B.points)
    (other : Set.InjOn (value f) {x | x ∉ U ∧ value f x ∈ W})
    (wi : W ⊆ M.model.interior M)
    (sep : ∀ i x, baseMap (f i) x ∈ W → ∀ᶠ y in 𝓝 x, (i,y) ∈ U ↔ (i,x) ∈ U)
    {m : M} (hm : m ∈ crossings f) (hw : m ∈ W) (ha : m ∈ A.points) :
    ∃ H T, H 0 = f ∧ T 0 = V ∧ Track H T ∧ General h (H 1) ∧
      Deletion f (H 1) W ∧ crossings (H 1) ⊂ crossings f := by
  obtain ⟨Φ,Ψ,K,kc,kw,sΦ,sΨ,init,flow,cut⟩ :=
    move_decreases straight move hg hv U emb patch outside other hm hw ha
  let L : ∀ i, Motion (f i) := fun i =>
    patchMotion {x | (i,x) ∈ U} (hr i).1 (hr i).2.1.1 kc (kw.trans wi)
      (fun x hk => sep i x (kw hk)) sΦ sΨ init flow
  obtain ⟨H,T,h0,t0,tr,proj,fixed⟩ := motion_track hr L
  have upd (x : Fin n × P) :
      value (H 1) x = if x ∈ U then Φ (1,value f x) else value f x := by
    rcases x with ⟨i,x⟩
    unfold value
    rw [proj]
    simp [L,Motion.moved,patchMotion]
  obtain ⟨strict,_,surv⟩ := cut (H 1) upd
  have del : Deletion f (H 1) W := by
    refine ⟨?_,surv⟩
    intro i x hx
    have hk : baseMap (f i) x ∉ K := fun h => hx (kw h)
    filter_upwards [(hr i).2.1.1.continuous.continuousAt
      (kc.isClosed.isOpen_compl.mem_nhds hk)] with y hy
    apply fixed i y _ 1
    intro t
    have fy := (flow _ ⟨Real.smoothTransition.nonneg t,
      Real.smoothTransition.le_one t⟩).2 (baseMap (f i) y) hy
    simp [L,Motion.moved,patchMotion,fy]
  exact ⟨H,T,h0,t0,tr,del.general hg,del,strict⟩

private theorem crossing_order {i j r s : Fin n} {x y z w : P}
    (hg : General h f) (le : i ≤ j) (le' : r ≤ s)
    (ne : (i,x) ≠ (j,y)) (ne' : (r,z) ≠ (s,w))
    (eq : baseMap (f i) x = baseMap (f j) y)
    (eq' : baseMap (f r) z = baseMap (f s) w)
    (same : baseMap (f i) x = baseMap (f r) z) : i = r ∧ j = s := by
  have a := (hg.2 (i,x) (j,y) (r,z) eq same).resolve_left ne
  have c := (hg.2 (i,x) (j,y) (s,w) eq (same.trans eq')).resolve_left ne
  rcases a with a|a <;> rcases c with c|c
  · exact (ne' (a.symm.trans c)).elim
  · exact ⟨congrArg Prod.fst a,congrArg Prod.fst c⟩
  · have jr : j = r := congrArg Prod.fst a
    have is' : i = s := congrArg Prod.fst c
    subst r
    subst s
    exact ⟨le_antisymm le le',le_antisymm le' le⟩
  · exact (ne' (a.symm.trans c)).elim

abbrev atom (h : P.dim + P.dim = M.dim) (o : GEO12.Orientation M)
    (u : GEO12.Orientation P) (f : Family P b n) (i j : Fin n)
    (p : P × P) (a : Pi1 M b) : Lambda (Pi1 M b) :=
  MonoidAlgebra.single a (orientedSign h o u (f i) (f j) p.1 p.2)

private theorem project_turn {G : Type} [Group G] (k : ℕ) (v : Lambda G) :
    project k (epsilon G k * bar v) = project k v := by
  symm
  rw [← sub_eq_zero,← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure (show v - epsilon G k * bar v ∈ Set.range (fun a : Lambda G => a - epsilon G k * bar a) from ⟨v,rfl⟩))

/-- The summand at a specified ordered crossing, independently of which
representative was used to state the self-intersection hypothesis. -/
private theorem contribution (exchange : IntersectionSpec.exchange)
    (hg : General h f) (o : GEO12.Orientation M) (u : GEO12.Orientation P)
    {s : Finset (P × P)} (rep : Representatives f i j s)
    {a : P × P → Pi1 M b} (lab : ∀ p ∈ s, prepend (a p) (f j p.2) = f i p.1)
    {x y : P} {d : Pi1 M b} (ne : (i,x) ≠ (j,y)) (lift : prepend d (f j y) = f i x) :
    ∃ p ∈ s, baseMap (f i) p.1 = baseMap (f i) x ∧
      (if i = j then
        project P.dim (atom h o u f i j p (a p)) = project P.dim (atom h o u f i j (x,y) d)
       else atom h o u f i j p (a p) = atom h o u f i j (x,y) d) := by
  have eq : baseMap (f i) x = baseMap (f j) y := (congrArg down lift).symm
  rcases rep.2 x y ne eq with hp|⟨ij,hp⟩
  · have ad := (JointTopology.Homotopy.HCover.simplyTransitive (f j y) (f i x)
      eq.symm).unique (lab (x,y) hp) lift
    refine ⟨(x,y),hp,rfl,?_⟩
    rw [ad]
    split <;> rfl
  · subst j
    obtain ⟨inv,sg⟩ := exchange M P b h o u (f i) x y d lift (hg.1 (i,x) (i,y) ne eq)
    have ad := (JointTopology.Homotopy.HCover.simplyTransitive (f i x) (f i y)
      eq).unique (lab (y,x) hp) inv
    refine ⟨(y,x),hp,eq.symm,?_⟩
    simp only [ite_true,atom,ad,sg]
    rw [← reversed_atom,project_turn]

private theorem sum_erase_crossings (exchange : IntersectionSpec.exchange)
    (hg : General h f) (o : GEO12.Orientation M) (u : GEO12.Orientation P)
    {s : Finset (P × P)} (rep : Representatives f i j s)
    {a : P × P → Pi1 M b} (lab : ∀ p ∈ s, prepend (a p) (f j p.2) = f i p.1)
    {x y z w : P} {d : Pi1 M b} (ne : (i,x) ≠ (j,y)) (ne' : (i,z) ≠ (j,w))
    (diff : baseMap (f i) x ≠ baseMap (f i) z)
    (lift : prepend d (f j y) = f i x) (lift' : prepend d (f j w) = f i z)
    (sg : orientedSign h o u (f i) (f j) z w = -orientedSign h o u (f i) (f j) x y)
    {W : Set M} (cut : ∀ m ∈ crossings f, m ∈ W ↔
      m = baseMap (f i) x ∨ m = baseMap (f i) z)
    (zero : let v := ∑ p ∈ s, atom h o u f i j p (a p)
            if i = j then project P.dim v = 0 else v = 0) :
    let v := ∑ p ∈ s.filter (fun p => baseMap (f i) p.1 ∉ W), atom h o u f i j p (a p)
    if i = j then project P.dim v = 0 else v = 0 := by
  obtain ⟨p,hp,ep,ap⟩ := contribution exchange hg o u rep lab ne lift
  obtain ⟨q,hq,eq,aq⟩ := contribution exchange hg o u rep lab ne' lift'
  have qp : q ≠ p := by rintro rfl; exact diff (ep.symm.trans eq)
  have hq' := Finset.mem_erase.mpr ⟨qp,hq⟩
  have filt : s.filter (fun r => baseMap (f i) r.1 ∉ W) = (s.erase p).erase q := by
    ext r
    simp only [Finset.mem_filter,Finset.mem_erase]
    by_cases hr : r ∈ s
    · obtain ⟨nr,er,_⟩ := rep.1 r hr
      have cr : baseMap (f i) r.1 ∈ crossings f :=
        ⟨(i,r.1),(j,r.2),nr,rfl,er.symm⟩
      rw [cut _ cr,← ep,← eq]
      have inj (l) (hl : l ∈ s) : baseMap (f i) r.1 = baseMap (f i) l.1 ↔ r = l :=
        ⟨fun e => by_contra fun hne => distinct_images hg rep hr hl (Ne.symm hne) e,
         fun e => e ▸ rfl⟩
      simp [inj p hp,inj q hq,hr,and_comm]
    · simp [hr]
  have neg : atom h o u f i j (z,w) d = -atom h o u f i j (x,y) d := by
    simp [atom,sg]
  dsimp only at zero ⊢
  rw [filt]
  let F := fun p => atom h o u f i j p (a p)
  rw [← Finset.add_sum_erase s F hp,← Finset.add_sum_erase _ F hq'] at zero
  by_cases e : i = j
  · simp only [e,ite_true] at ap aq zero ⊢
    simp only [e] at neg
    simpa only [F,e,map_add,ap,aq,neg,map_neg,add_neg_cancel_left] using zero
  · simp only [ite_eq_right e] at ap aq zero ⊢
    simpa only [F,ap,aq,neg,add_neg_cancel_left] using zero

theorem Deletion.vanishing {g : Family P b n} {W : Set M}
    (del : Deletion f g W) (exchange : IntersectionSpec.exchange)
    (hg : General h f) (hv : Vanishing h o u f)
    {i j : Fin n} (le : i ≤ j) {x y z w : P} {d : Pi1 M b}
    (ne : (i,x) ≠ (j,y)) (ne' : (i,z) ≠ (j,w))
    (diff : baseMap (f i) x ≠ baseMap (f i) z)
    (lift : prepend d (f j y) = f i x) (lift' : prepend d (f j w) = f i z)
    (sg : orientedSign h o u (f i) (f j) z w = -orientedSign h o u (f i) (f j) x y)
    (cut : ∀ m ∈ crossings f, m ∈ W ↔ m = baseMap (f i) x ∨ m = baseMap (f i) z) :
    Vanishing h o u g := by
  intro r l rl
  obtain ⟨s,a,rep,lab,zero⟩ := hv r l rl
  let t := s.filter (fun p => baseMap (f r) p.1 ∉ W)
  have fixed (p) (hp : p ∈ t) : baseMap (f r) p.1 ∉ W ∧ baseMap (f l) p.2 ∉ W := by
    obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hp
    exact ⟨hx, (rep.1 p hs).2.1 ▸ hx⟩
  refine ⟨t,a,del.representatives rep,?_,?_⟩
  · intro p hp
    obtain ⟨a₁,a₂⟩ := fixed p hp
    rw [(del.fixed _ _ a₁).eq_of_nhds,(del.fixed _ _ a₂).eq_of_nhds]
    exact lab _ (Finset.mem_filter.mp hp).1
  have same : (∑ p ∈ t, atom h o u g r l p (a p)) =
      ∑ p ∈ t, atom h o u f r l p (a p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨a₁,a₂⟩ := fixed p hp
    have ex : baseMap (g r) p.1 = baseMap (f r) p.1 :=
      congrArg down (del.fixed _ _ a₁).eq_of_nhds
    unfold atom orientedSign
    rw [ex,del.deriv_eq _ _ a₁,del.deriv_eq _ _ a₂]
  change let v := ∑ p ∈ t, atom h o u g r l p (a p)
         if r = l then project P.dim v = 0 else v = 0
  rw [same]
  by_cases indices : i = r ∧ j = l
  · obtain ⟨rfl,rfl⟩ := indices
    exact sum_erase_crossings exchange hg o u rep lab ne ne' diff lift lift' sg cut zero
  have full : t = s := by
    refine Finset.filter_true_of_mem fun p hp hm => indices ?_
    obtain ⟨np,ep,_⟩ := rep.1 p hp
    have cr : baseMap (f r) p.1 ∈ crossings f :=
      ⟨(r,p.1),(l,p.2),np,rfl,ep.symm⟩
    rcases (cut _ cr).mp hm with e|e
    · exact crossing_order hg le rl ne np (congrArg down lift).symm ep e.symm
    · exact crossing_order hg le rl ne' np (congrArg down lift').symm ep e.symm
  rw [full]
  exact zero

/-- The local geometry still needed to apply the Whitney theorem. The two
open sets lie in the disjoint union of the sources. -/
structure DiskData (f : Family P b n) (m₀ m₁ : M) where
  D : Plane → M
  A : Sheet M (P.dim-1)
  B : Sheet M (P.dim-1)
  U : Set (Fin n × P)
  S : Set (Fin n × P)
  opened : IsOpen U
  opened' : IsOpen S
  sep : Disjoint U S
  inj : Set.InjOn (value f) U
  inj' : Set.InjOn (value f) S
  left : value f '' U = A.points
  right : value f '' S = B.points
  disk : Patch M D lens
  first : Edge D A 0
  second : Edge D B height
  opp : Opposite A B
  inside : D '' lens ⊆ M.model.interior M
  avoid : ∀ x, value f x ∈ D '' lens → x ∈ U ∪ S
  start : D (arc 0 (-1)) = m₀
  finish : D (arc 0 1) = m₁

namespace DiskData
variable {m₀ m₁ : M} (d : DiskData f m₀ m₁)

theorem corners :
    d.D '' lens ∩ d.A.points ∩ d.B.points = (d.D ∘ arc 0) '' ({-1,1} : Set ℝ) := by
  ext m
  constructor
  · rintro ⟨⟨hd,ha⟩,hb⟩
    obtain ⟨t,ht,et⟩ := d.first.1.1 ▸ (show m ∈ d.D '' lens ∩ d.A.points from ⟨hd,ha⟩)
    obtain ⟨r,hr,er⟩ := d.second.1.1 ▸ (show m ∈ d.D '' lens ∩ d.B.points from ⟨hd,hb⟩)
    have hle (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) : height x ≤ 0 := by
      unfold height
      nlinarith [hx.1,hx.2]
    have same : arc 0 t = arc height r := by
      have ht' : arc 0 t ∈ lens := ⟨hle t ht,le_rfl⟩
      have hr' : arc height r ∈ lens := ⟨le_rfl,hle r hr⟩
      exact congrArg Subtype.val (d.disk.2.1.injective
        (a₁ := ⟨_,ht'⟩) (a₂ := ⟨_,hr'⟩) (et.trans er.symm))
    obtain ⟨tr,eq⟩ := Prod.mk.inj same
    subst r
    change (0:ℝ) = t^2 - 1 at eq
    refine ⟨t,?_,et⟩
    have e : (t+1)*(t-1) = 0 := by nlinarith
    rcases mul_eq_zero.mp e with l|l
    · exact Or.inl (by linarith)
    · exact Or.inr (by exact sub_eq_zero.mp l)
  · rintro ⟨t,ht,rfl⟩
    have h : t ∈ Set.Icc (-1:ℝ) 1 ∧ height t = 0 := by
      rcases ht with rfl|ht
      · norm_num [height]
      · rw [Set.mem_singleton_iff] at ht
        subst t
        norm_num [height]
    have top : arc 0 t ∈ lens := ⟨h.2.le,le_rfl⟩
    have e : arc 0 t = arc height t := by simp [arc,h.2]
    refine ⟨⟨Set.mem_image_of_mem _ top,?_⟩,?_⟩
    · rw [Function.comp_apply,(d.first.1.2 t h.1).1]
      exact Set.mem_image_of_mem _ (d.A.contains t h.1)
    · rw [Function.comp_apply,e,(d.second.1.2 t h.1).1]
      exact Set.mem_image_of_mem _ (d.B.contains t h.1)
end DiskData

namespace DiskData
variable {m₀ m₁ : M} (d : DiskData f m₀ m₁)

theorem neighborhood [CompactSpace P] {V : Frames P M n}
    (hr : Regular f V) (hv : Vanishing h o u f) :
    ∃ W, Clean d.D d.A d.B W ∧
      (∀ x, value f x ∈ W → x ∈ d.U ∪ d.S) ∧
      ∀ m ∈ crossings f, m ∈ W ↔ m = m₀ ∨ m = m₁ := by
  have ca : (d.D ∘ arc 0) '' ({-1,1} : Set ℝ) = {m₀,m₁} := by
    rw [Set.image_insert_eq,Set.image_singleton,Function.comp_apply,Function.comp_apply,
      d.start,d.finish]
  have corners := d.corners.trans ca
  have incl : {m₀,m₁} ⊆ d.D '' lens := by
    rw [← corners]
    exact fun _ hx => hx.1.1
  have cv : Continuous (value f) :=
    continuous_prod_of_discrete_left.mpr (fun i => (hr i).2.1.1.continuous)
  let R := value f '' (d.U ∪ d.S)ᶜ
  let T := crossings f \ {m₀,m₁}
  have rc : IsClosed R :=
    ((d.opened.union d.opened').isClosed_compl.isCompact.image cv).isClosed
  have tc : IsClosed T := ((finite_crossings hv).subset
    (show T ⊆ crossings f from Set.diff_subset)).isClosed
  let W := M.model.interior M ∩ Rᶜ ∩ Tᶜ
  have wo : IsOpen W :=
    ((M.model.isOpen_interior (n:=∞) (by simp)).inter rc.isOpen_compl).inter tc.isOpen_compl
  have dw : d.D '' lens ⊆ W := by
    intro m hm
    refine ⟨⟨d.inside hm,?_⟩,?_⟩
    · rintro ⟨x,hx,rfl⟩
      exact hx (d.avoid x hm)
    · rintro ⟨⟨x,y,ne,ex,ey⟩,out⟩
      apply out
      rw [← corners,← d.left,← d.right]
      rcases d.avoid x (ex.symm ▸ hm) with xu|xs <;>
        rcases d.avoid y (ey.symm ▸ hm) with yu|ys
      · exact (ne (d.inj xu yu (ex.trans ey.symm))).elim
      · exact ⟨⟨hm,⟨x,xu,ex⟩⟩,⟨y,ys,ey⟩⟩
      · exact ⟨⟨hm,⟨y,yu,ey⟩⟩,⟨x,xs,ex⟩⟩
      · exact (ne (d.inj' xs ys (ex.trans ey.symm))).elim
  have cut (m) (hm : m ∈ crossings f) : m ∈ W ↔ m = m₀ ∨ m = m₁ :=
    ⟨fun hw => by_contra fun hn => hw.2 ⟨hm,hn⟩,fun he => dw (incl he)⟩
  refine ⟨W,⟨d.disk,d.first,d.second,d.opp,wo,dw,fun _ hx => hx.1.1,?_⟩,?_,cut⟩
  · rw [ca]
    apply Set.Subset.antisymm
    · rintro m ⟨⟨wm,ha⟩,hb⟩
      rw [← d.left] at ha
      rw [← d.right] at hb
      obtain ⟨x,hx,ex⟩ := ha
      obtain ⟨y,hy,ey⟩ := hb
      exact (cut m ⟨x,y,fun e => Set.disjoint_left.mp d.sep (e ▸ hx) hy,ex,ey⟩).mp wm
    · intro m hm
      rw [← corners] at hm
      exact ⟨⟨dw hm.1.1,hm.1.2⟩,hm.2⟩
  · intro x hx
    exact by_contra fun hn => hx.1.2 ⟨x,hn,rfl⟩
end DiskData

/-- Reduction to constructing the disk, its two source strips and the
opposite crossing frames. All moves, lifts and frame transport follow. -/
theorem removal_of_disks
    (disks : ∀ (M P : Space) [ConnectedSpace M] [ConnectedSpace P] (b : M)
      (h : P.dim + P.dim = M.dim) (o : GEO12.Orientation M) (u : GEO12.Orientation P),
      3 ≤ P.dim → ClosedSpace P → ∀ (n : ℕ) (f : Family P b n) (V : Frames P M n),
      Regular f V → General h f → Vanishing h o u f →
      ∀ (i j : Fin n) (x y z w : P) (a : Pi1 M b),
      i ≤ j → (i,x) ≠ (j,y) → (i,z) ≠ (j,w) → baseMap (f i) x ≠ baseMap (f i) z →
      prepend a (f j y) = f i x → prepend a (f j w) = f i z →
      orientedSign h o u (f i) (f j) z w = -orientedSign h o u (f i) (f j) x y →
      Nonempty (DiskData f (baseMap (f i) x) (baseMap (f i) z))) : removal := by
  intro M P _ _ b h o u hk closed n f V hr hg hv
  have : CompactSpace P := closed.1
  refine induction_on_crossings Intersections.cancellation Intersections.exchange ?_ hr hg hv
  intro g Y reg gen van i j x y z w a le ne ne' diff lift lift' sg
  obtain ⟨d⟩ := disks M P b h o u hk closed n g Y reg gen van i j x y z w a
    le ne ne' diff lift lift' sg
  obtain ⟨W,clean,cover,cut⟩ := d.neighborhood reg van
  obtain ⟨e,st,mv⟩ := Whitney.cancellation (M:=M) (p:=P.dim-1) (q:=P.dim-1)
    (by omega) (by omega) (by omega) _ _ _ _ clean
  have outside (r) (hu : r ∉ d.U) (hw : value g r ∈ W) : value g r ∈ d.B.points := by
    rw [← d.right]
    exact Set.mem_image_of_mem _ ((cover r hw).resolve_left hu)
  have other : Set.InjOn (value g) {r | r ∉ d.U ∧ value g r ∈ W} :=
    d.inj'.mono (fun r hr => (cover r hr.2).resolve_left hr.1)
  have sep (l : Fin n) (p : P) (hw : baseMap (g l) p ∈ W) :
      ∀ᶠ q in 𝓝 p, (l,q) ∈ d.U ↔ (l,p) ∈ d.U := by
    have c : Continuous (fun q : P => (l,q)) := continuous_const.prodMk continuous_id
    rcases cover (l,p) hw with hu|hs
    · filter_upwards [c.continuousAt (d.opened.mem_nhds hu)] with q hq
      exact iff_of_true hq hu
    · filter_upwards [c.continuousAt (d.opened'.mem_nhds hs)] with q hq
      exact iff_of_false (fun h => Set.disjoint_left.mp d.sep h hq)
        (fun h => Set.disjoint_left.mp d.sep h hs)
  have cm : baseMap (g i) x ∈ crossings g :=
    ⟨(i,x),(j,y),ne,rfl,(show down (prepend a (g j y)) = down (g i x) from congrArg down lift)⟩
  have am : baseMap (g i) x ∈ d.A.points := by
    exact ⟨(-1,0),d.A.contains _ (by norm_num),((d.first.1.2 (-1) (by norm_num)).1).symm.trans d.start⟩
  obtain ⟨H,T,h0,t0,tr,gen',del,sub⟩ := track_of_move st mv reg gen van d.U d.inj d.left
    outside other clean.2.2.2.2.2.2.1 sep cm ((cut _ cm).mpr (Or.inl rfl)) am
  exact ⟨H,T,h0,t0,tr,gen',del.vanishing Intersections.exchange gen van le ne ne' diff
    lift lift' sg cut,sub⟩


section RelativeEmbedding
open JetSpec Set

private theorem distinct_free {N : ℕ} {X : Fin N → Space}
    {C : Fixed X false} {F : MapsAt X M false} (gen : JetSpec.General C 2 F)
    (p q : Σ l, X l) (ne : p ≠ q) (hd : (X p.1).dim + (X q.1).dim < M.dim)
    (free : ¬ ((0,p.2) ∈ C p.1 ∧ (0,q.2) ∈ C q.1)) :
    F p.1 (0,p.2) ≠ F q.1 (0,q.2) := by
  intro eq
  let z : Fin 2 → Σ l, X l := ![p,q]
  have hz : Function.Injective z := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (ne hij).elim
    · exact (ne hij.symm).elim
    · rfl
  apply MultiJet.no_coincidence gen z hz hd free
  intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact eq
  · exact eq.symm
  · rfl

/-- Relative general position for a single source against *immersed* fixed
sheets. We include the latter as fully fixed slots of the multijet problem. -/
theorem embed_away {X : Space} [CompactSpace X] [CompactSpace P]
    (sheets : Fin n → P → M)
    (hs : ∀ i, Smooth P M (sheets i)) (hi : ∀ i y, sheets i y ∈ M.model.interior M)
    (dim : 2 * X.dim < M.dim) (codim : X.dim + P.dim < M.dim)
    (F : X → M) (sm : Smooth X M F) (inside : ∀ x, F x ∈ M.model.interior M)
    (C : Set X) (cl : IsClosed C) (bd : X.model.boundary X ⊆ C)
    (imm : ∀ x ∈ C, Function.Injective (mfderiv X.model M.model F x))
    (inj : InjOn F C) :
    ∃ G : X → M, Embedding X M G ∧ EqOn G F C ∧
      (∀ x, G x ∈ M.model.interior M) ∧
      ∀ x ∉ C, ∀ i y, G x ≠ sheets i y := by
  let Y : Fin (n+1) → Space := Fin.cons X (fun _ => P)
  let inst : ∀ i, CompactSpace (Y i) := Fin.cases (inferInstanceAs (CompactSpace X))
    (fun _ => inferInstanceAs (CompactSpace P))
  let L : MapsAt Y M false := Fin.cases (fun z => F z.2)
    (fun i z => sheets i z.2)
  let K : Fixed Y false := Fin.cases (univ ×ˢ C) (fun _ => univ)
  have cube_eq : cube false = univ := by
    exact eq_univ_of_forall fun _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have zm : (0 : Time false) ∈ cube false := cube_eq.symm ▸ mem_univ _
  have ad : Admissible L := by
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨(sm.comp contMDiff_snd).contMDiffOn,fun _ _ => ⟨sm,inside⟩⟩
    | succ i =>
      have si := hs i
      exact ⟨(si.comp contMDiff_snd).contMDiffOn,fun _ _ =>
        ⟨si,hi i⟩⟩
  have rel : Relative K := by
    intro i
    cases i using Fin.cases with
    | zero =>
      refine ⟨isClosed_univ.prod cl,?_⟩
      intro t _ x hx
      rcases hx with h|h
      · exact ⟨trivial,bd h⟩
      · simp [cube_eq] at h
    | succ i => exact ⟨isClosed_univ,fun _ _ _ _ => trivial⟩
  obtain ⟨H,_,_,all,good⟩ := MultiJet.perturbation _ Y M false L K ad rel 2 0 Fin.elim0
  obtain ⟨a,gen,_⟩ := good.exists
  obtain ⟨adm,stay⟩ := all a
  let G : X → M := fun x => H a 0 (0,x)
  have eq : EqOn G F C := fun x hx => (stay 0).1 ⟨trivial,hx⟩
  have smooth : Smooth X M G := ((adm 0).2 0 zm).1
  have one : Function.Injective G := by
    intro x y e
    by_contra ne
    apply distinct_free gen ⟨0,x⟩ ⟨0,y⟩
      (fun he => ne (eq_of_heq (Sigma.mk.inj he).2)) (by change X.dim + X.dim < M.dim; omega)
      _ e
    intro h
    exact ne (inj h.1.2 h.2.2 ((eq h.1.2).symm.trans (e.trans (eq h.2.2))))
  refine ⟨G,⟨⟨smooth,?_⟩,(smooth.continuous.isClosedEmbedding one).isEmbedding⟩,
    eq,((adm 0).2 0 zm).2,?_⟩
  · intro x
    change Function.Injective (spatial (H a) 0 0 x)
    by_cases hx : x ∈ C
    · rw [((stay 0).2 _ zm x ⟨trivial,hx⟩).1]
      exact imm x hx
    exact MultiJet.free_immersion gen 0 x (fun h => hx h.2) dim
  · intro x hx i y e
    have fixed : H a i.succ (0,y) = sheets i y := (stay i.succ).1 trivial
    exact distinct_free gen ⟨0,x⟩ ⟨i.succ,y⟩
      (fun he => Fin.succ_ne_zero i (Sigma.mk.inj he).1.symm)
      codim (fun h => hx h.1.2) (e.trans fixed.symm)
end RelativeEmbedding

open Set in
/-- Smooth an interior filling relative to a closed collar, then remove
all self-intersections and all contacts off that collar by dimension. -/
theorem smooth_embed_away {X : Space} [CompactSpace X] [CompactSpace P]
    (sheets : Fin n → P → M)
    (hs : ∀ i, Smooth P M (sheets i)) (hi : ∀ i y, sheets i y ∈ M.model.interior M)
    (dim : 2 * X.dim < M.dim) (codim : X.dim + P.dim < M.dim)
    (F : X → M) (cf : Continuous F) (inside : ∀ x, F x ∈ M.model.interior M)
    (C : Set X) (cl : IsClosed C) (bd : X.model.boundary X ⊆ C)
    (D : Set X) (op : IsOpen D) (cd : C ⊆ D)
    (sm : ContMDiffOn X.model M.model ∞ F D)
    (imm : ∀ x ∈ C, Function.Injective (mfderiv X.model M.model F x))
    (inj : InjOn F C) :
    ∃ G : X → M, Embedding X M G ∧ EqOn G F C ∧
      (∀ x, G x ∈ M.model.interior M) ∧
      ∀ x ∉ C, ∀ i y, G x ≠ sheets i y := by
  obtain ⟨B,ob,cb,bc⟩ := normal_exists_closure_subset cl op cd
  obtain ⟨H,defm,sH⟩ := Position.smoothing X M F (closure B)
    (univ ×ˢ M.model.interior M) cf isClosed_closure ⟨D,op,bc,sm⟩
    (isOpen_univ.prod (M.model.isOpen_interior (n:=∞) (by simp)))
    (fun x => ⟨trivial,inside x⟩)
  let J := fun x => H (1,x)
  have eq : EqOn J F C := fun x hx => defm.2.2.1 _ x (subset_closure (cb hx))
  have ij : InjOn J C := fun x hx y hy e =>
    inj hx hy ((eq hx).symm.trans (e.trans (eq hy)))
  have im : ∀ x ∈ C, Function.Injective (mfderiv X.model M.model J x) := by
    intro x hx
    have he : J =ᶠ[𝓝 x] F := by
      filter_upwards [ob.mem_nhds (cb hx)] with y hy
      exact defm.2.2.1 _ y (subset_closure hy)
    have de : @id (E X.dim →L[ℝ] E M.dim) (mfderiv X.model M.model J x) =
        mfderiv X.model M.model F x := he.mfderiv_eq
    exact (show Function.Injective (@id (E X.dim →L[ℝ] E M.dim)
      (mfderiv X.model M.model J x)) by rw [de]; exact imm x hx)
  obtain ⟨G,emb,eg,ig,miss⟩ := embed_away sheets hs hi dim codim J sH
    (fun x => (defm.2.2.2 1 x).2) C cl bd im ij
  exact ⟨G,emb,eg.trans eq,ig,miss⟩


open Set Metric

/-- Local inward deformation, fixed on a closed subset away from the
chosen boundary point. Every moved point ends in the interior. -/
private theorem push_local (K : Set M) (hk : IsClosed K) (x : M) (hx : x ∉ K) :
    ∃ F : M → M, Continuous F ∧ EqOn F id K ∧
      (∀ y, F y = y ∨ F y ∈ M.model.interior M) ∧ F x ∈ M.model.interior M := by
  let e := extChartAt M.model x
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (extChartAt_target_mem_nhdsWithin (I := M.model) x)
  let B := ball (e x) r
  have bx : e x ∈ B := mem_ball_self hr
  have sub' : B ∩ range M.model ⊆ e.target := sub
  obtain ⟨v,bv,iv⟩ := mem_closure_iff_nhds.mp
    (M.model.range_subset_closure_interior (extChartAt_target_subset_range x
      (mem_extChartAt_target (I := M.model) x))) B (isOpen_ball.mem_nhds bx)
  let U := (e.source ∩ e ⁻¹' B) ∩ Kᶜ
  have op : IsOpen U := (isOpen_extChartAt_preimage' x isOpen_ball).inter hk.isOpen_compl
  have xu : x ∈ U := ⟨⟨mem_extChartAt_source _,bx⟩,hx⟩
  have := M.model.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) M
  obtain ⟨b,b0,b1,bb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model (n:=⊤)
    op.isClosed_compl (isClosed_singleton (x:=x)) (disjoint_left.mpr (by
      rintro _ hu rfl
      exact hu xu))
  let z := fun y => (b y / 2) • v + (1 - b y / 2) • e y
  let F := fun y => if y ∈ U then e.symm (z y) else y
  have zero (y) (hy : b y = 0) : F y = y := by
    by_cases h : y ∈ U
    · simp [F,h,z,hy,e.left_inv h.1.1]
    · exact ite_eq_right h
  have move (y) (hy : y ∈ U) (hb : b y ≠ 0) : z y ∈ interior e.target := by
    have pos : 0 < b y / 2 := half_pos (lt_of_le_of_ne (bb y).1 (Ne.symm hb))
    have lt : 0 < 1 - b y / 2 := by linarith [(bb y).2]
    have bi : z y ∈ B := convex_ball (e x) r bv hy.1.2 pos.le lt.le (by ring)
    have ri : z y ∈ interior (range M.model) :=
      M.model.convex_range.openSegment_interior_self_subset_interior iv
        (extChartAt_target_subset_range x (e.map_source hy.1.1)) ⟨_,_,pos,lt,by ring,rfl⟩
    apply interior_mono sub'
    rw [interior_inter,isOpen_ball.interior_eq]
    exact ⟨bi,ri⟩
  have into (y) (hy : y ∈ U) (hb : b y ≠ 0) : F y ∈ M.model.interior M := by
    have iz := move y hy hb
    have ht := interior_subset iz
    rw [show F y = e.symm (z y) from ite_eq_left hy]
    apply (M.model.isInteriorPoint_iff_of_mem_atlas (n:=∞) (by simp)
      (chart_mem_atlas _ x) (by rw [← extChartAt_source M.model]; exact e.map_target ht)).mpr
    change e (e.symm (z y)) ∈ interior e.target
    rw [e.right_inv ht]
    exact iz
  refine ⟨F,continuous_iff_continuousAt.mpr ?_,fun y hy => ite_eq_right
    (fun h : y ∈ U => h.2 hy),?_,into x xu ?_⟩
  · intro y
    by_cases hy : y ∈ U
    · have cb := b.contMDiff.continuous.continuousAt (x:=y)
      have cz : ContinuousAt z y :=
        ((cb.div_const _).smul continuousAt_const).add
          ((continuousAt_const.sub (cb.div_const _)).smul (continuousAt_extChartAt' hy.1.1))
      have ht : z y ∈ e.target := by
        by_cases h : b y = 0
        · simpa [z,h] using e.map_source hy.1.1
        · exact interior_subset (move y hy h)
      apply ((continuousAt_extChartAt_symm'' ht).comp cz).congr_of_eventuallyEq
      filter_upwards [op.mem_nhds hy] with w hw
      exact ite_eq_left hw
    · apply continuousAt_id.congr_of_eventuallyEq
      filter_upwards [b0.filter_mono (nhds_le_nhdsSet hy)] with w hw
      exact zero w hw
  · intro y
    by_cases hy : y ∈ U
    · by_cases h : b y = 0
      · exact Or.inl (zero y h)
      · exact Or.inr (into y hy h)
    · exact Or.inl (ite_eq_right hy)
  · have h : b x = 1 := (b1.filter_mono (nhds_le_nhdsSet (mem_singleton x))).self_of_nhds
    exact ne_of_eq_of_ne h one_ne_zero

/-- Push a compact image into the interior while fixing a prescribed compact
part already there. Composition works since every changed point goes inside. -/
theorem push_inside {K L : Set M} (hk : IsCompact K) (hl : IsClosed L)
    (li : L ⊆ M.model.interior M) :
    ∃ F : M → M, Continuous F ∧ EqOn F id L ∧ MapsTo F K (M.model.interior M) := by
  let I := M.model.interior M
  let P := fun S : Set M => ∃ F : M → M, Continuous F ∧ EqOn F id L ∧
    (∀ x, F x = x ∨ F x ∈ I) ∧ MapsTo F S I
  have op : IsOpen I := M.model.isOpen_interior (n:=∞) (by simp)
  suffices P K by
    obtain ⟨F,c,e,_,m⟩ := this
    exact ⟨F,c,e,m⟩
  apply hk.induction_on (p:=P)
  · exact ⟨id,continuous_id,fun _ _ => rfl,fun x => Or.inl rfl,fun _ h => h.elim⟩
  · rintro s t st ⟨F,c,e,h,m⟩
    exact ⟨F,c,e,h,fun _ hx => m (st hx)⟩
  · rintro s t ⟨F,c,e,h,m⟩ ⟨G,d,a,k,l⟩
    refine ⟨G ∘ F,d.comp c,fun x hx => by rw [Function.comp_apply,e hx]; exact a hx,?_,?_⟩
    · intro x
      rcases k (F x) with g|g
      · change G (F x) = x ∨ G (F x) ∈ I
        rw [g]
        exact h x
      · exact Or.inr g
    · intro x hx
      change G (F x) ∈ I
      have keep : F x ∈ I → G (F x) ∈ I := fun i => (k (F x)).elim (fun eq => eq.symm ▸ i) id
      rcases hx with hs|ht
      · exact keep (m hs)
      rcases h x with r|i
      · rw [r]; exact l ht
      exact keep i
  · intro x _
    by_cases hx : x ∈ I
    · exact ⟨I,mem_nhdsWithin_of_mem_nhds (op.mem_nhds hx),id,continuous_id,
        fun _ _ => rfl,fun _ => Or.inl rfl,fun _ h => h⟩
    obtain ⟨F,c,e,h,m⟩ := push_local L hl x (fun h => hx (li h))
    exact ⟨F ⁻¹' I,mem_nhdsWithin_of_mem_nhds ((op.preimage c).mem_nhds m),F,c,e,h,
      fun _ hz => hz⟩

theorem fillArcs_inside [ConnectedSpace M] (f g : C(P,Total b)) (a : Pi1 M b)
    (fi : range f ⊆ interiorLift b) (gi : range g ⊆ interiorLift b)
    {x y z w : P} (hx : prepend a (g y) = f x) (hz : prepend a (g w) = f z)
    (α : Path x z) (β : Path y w) :
    ∃ D : C(unitInterval × unitInterval,M), range D ⊆ M.model.interior M ∧
      (∀ s, D (0,s) = baseMap f (α s)) ∧ (∀ s, D (1,s) = baseMap g (β s)) ∧
      (∀ t, D (t,0) = baseMap f x) ∧ ∀ t, D (t,1) = baseMap f z := by
  obtain ⟨D,h₀,h₁,c₀,c₁⟩ := fillArcs f g a hx hz α β
  let L := range (fun s => D (0,s)) ∪ range (fun s => D (1,s))
  have lc : IsCompact L :=
    (isCompact_range (D.continuous.comp (continuous_const.prodMk continuous_id))).union
      (isCompact_range (D.continuous.comp (continuous_const.prodMk continuous_id)))
  have li : L ⊆ M.model.interior M := by
    rintro _ (⟨s,rfl⟩|⟨s,rfl⟩)
    · change D (0,s) ∈ M.model.interior M
      rw [h₀]
      exact fi (mem_range_self _)
    · change D (1,s) ∈ M.model.interior M
      rw [h₁]
      exact gi (mem_range_self _)
  obtain ⟨F,c,e,m⟩ := push_inside (isCompact_range D.continuous) lc.isClosed li
  have e0 (s) : F (D (0,s)) = D (0,s) := e (Or.inl (mem_range_self s))
  have e1 (s) : F (D (1,s)) = D (1,s) := e (Or.inr (mem_range_self s))
  refine ⟨⟨F ∘ D,c.comp D.continuous⟩,?_,fun s => (e0 s).trans (h₀ s),
    fun s => (e1 s).trans (h₁ s),?_,?_⟩
  · rintro _ ⟨v,rfl⟩
    exact m (mem_range_self v)
  · intro t
    change F (D (t,0)) = _
    rw [c₀ t,← c₀ 0,e0]
  · intro t
    change F (D (t,1)) = _
    rw [c₁ t,← c₁ 0,e0]

private def squareLens : C(unitInterval × unitInterval, ↥lens) where
  toFun p := ⟨(2*p.2.val-1,p.1.val * height (2*p.2.val-1)), by
    have neg : height (2*p.2.val-1) ≤ 0 := by
      unfold height
      nlinarith [p.2.property.1,p.2.property.2]
    exact ⟨le_mul_of_le_one_left neg p.1.property.2,
      mul_nonpos_of_nonneg_of_nonpos p.1.property.1 neg⟩⟩
  continuous_toFun := by unfold height; fun_prop

private theorem squareLens_onto : Function.Surjective squareLens := by
  rintro ⟨⟨x,y⟩,hy⟩
  change height x ≤ y ∧ y ≤ 0 at hy
  have h : x^2 - 1 ≤ 0 := hy.1.trans hy.2
  let s : unitInterval := ⟨(x+1)/2,by constructor <;> nlinarith⟩
  have e : 2*s.val - 1 = x := by dsimp [s]; ring
  by_cases hz : height x = 0
  · refine ⟨(0,s),Subtype.ext ?_⟩
    change (2*s.val-1,(0:ℝ)*height (2*s.val-1)) = (x,y)
    rw [e,zero_mul,le_antisymm (hz ▸ hy.1 : 0 ≤ y) hy.2]
  have neg := lt_of_le_of_ne (hy.1.trans hy.2) hz
  let t : unitInterval := ⟨y / height x,div_nonneg_of_nonpos hy.2 neg.le,
    (div_le_iff_of_neg neg).mpr (by simpa using hy.1)⟩
  refine ⟨(t,s),Subtype.ext ?_⟩
  change (2*s.val-1,y / height x * height (2*s.val-1)) = (x,y)
  rw [e,div_mul_cancel₀ _ hz]

/-- Collapse the two constant sides of the homotopy square. This gives an
interior-valued continuous filling on the exact lens of Whitney.Clean. -/
theorem fill_lens [ConnectedSpace M] (f g : C(P,Total b)) (a : Pi1 M b)
    (fi : range f ⊆ interiorLift b) (gi : range g ⊆ interiorLift b)
    {x y z w : P} (hx : prepend a (g y) = f x) (hz : prepend a (g w) = f z)
    (α : Path x z) (β : Path y w) :
    ∃ D : Plane → M, ContinuousOn D lens ∧ D '' lens ⊆ M.model.interior M ∧
      (∀ s : unitInterval, D (arc 0 (2*s.val-1)) = baseMap f (α s)) ∧
      ∀ s : unitInterval, D (arc height (2*s.val-1)) = baseMap g (β s) := by
  obtain ⟨F,fi',h₀,h₁,c₀,c₁⟩ := fillArcs_inside f g a fi gi hx hz α β
  have fact : Function.FactorsThrough F squareLens := by
    rintro ⟨t,s⟩ ⟨u,r⟩ eq
    have e := congrArg Subtype.val eq
    change (2*s.val-1,t.val*height (2*s.val-1)) =
      (2*r.val-1,u.val*height (2*r.val-1)) at e
    obtain ⟨es,et⟩ := Prod.mk.inj e
    have sr : s = r := Subtype.ext (by linarith)
    subst r
    by_cases he : height (2*s.val-1) = 0
    · unfold height at he
      have se : s.val * (s.val-1) = 0 := by nlinarith
      rcases mul_eq_zero.mp se with l|l
      · rw [show s = 0 from Subtype.ext l,c₀,c₀]
      · rw [show s = 1 from Subtype.ext (sub_eq_zero.mp l),c₁,c₁]
    · rw [show t = u from Subtype.ext (mul_right_cancel₀ he et)]
  have q := Topology.IsQuotientMap.of_surjective_continuous squareLens_onto squareLens.continuous
  let G := q.lift F fact
  let D := fun v : Plane => if h : v ∈ lens then G ⟨v,h⟩ else baseMap f x
  have eg (v : ↥lens) : D v.val = G v := dif_pos v.property
  have comp (p) : D (squareLens p).val = F p :=
    (eg _).trans (DFunLike.congr_fun (q.lift_comp F fact) p)
  refine ⟨D,continuousOn_iff_continuous_restrict.mpr (G.continuous.congr (fun v => (eg v).symm)),?_,?_,?_⟩
  · rintro _ ⟨m,hm,rfl⟩
    obtain ⟨p,hp⟩ := squareLens_onto ⟨m,hm⟩
    have em : (squareLens p).val = m := congrArg Subtype.val hp
    rw [← em,comp]
    exact fi' (mem_range_self _)
  · intro s
    have e := (comp (0,s)).trans (h₀ s)
    simpa [squareLens,arc] using e
  · intro s
    have e := (comp (1,s)).trans (h₁ s)
    simpa [squareLens,arc] using e


/-- The forbidden source points for the interiors of both arcs. -/
theorem finite_double_preimages (hg : General h f) (hv : Vanishing h o u f) :
    (value f ⁻¹' crossings f).Finite := by
  apply (finite_crossings hv).preimage'
  rintro m ⟨x,y,ne,ex,ey⟩
  apply (Set.finite_singleton y |>.insert x).subset
  intro z hz
  have ez : value f z = m := hz
  exact (hg.2 x y z (ex.trans ey.symm) (ex.trans ez.symm)).resolve_left ne |>.imp
    Eq.symm Eq.symm

/-- Keep a fixed end collar, avoiding both a finite set and another curve.
The extra slots used for the finite set are constant maps. -/
private theorem avoid_curve {X : Space} [CompactSpace X]
    (hd : 2 * X.dim < P.dim) (closed : ClosedSpace P)
    (F G : X → P) (sf : Smooth X P F) (sg : Smooth X P G)
    (C : Set X) (cl : IsClosed C) (bd : X.model.boundary X ⊆ C)
    (imm : ∀ x ∈ C, Function.Injective (mfderiv X.model P.model F x))
    (inj : InjOn F C) (S : Set P) (fin : S.Finite) :
    ∃ H : X → P, Embedding X P H ∧ EqOn H F C ∧
      ∀ x ∉ C, H x ∉ S ∧ H x ∉ range G := by
  letI := fin.fintype
  let a := (Fintype.equivFin S).symm
  let L : Fin (Fintype.card S + 1) → X → P :=
    Fin.cons G (fun i _ => (a i).val)
  have sm : ∀ i, Smooth X P (L i) := by
    intro i
    cases i using Fin.cases
    · exact sg
    · exact contMDiff_const
  have inside (x : P) : x ∈ P.model.interior P := by
    rw [← P.model.compl_boundary,closed.2]
    simp
  obtain ⟨H,emb,eq,_,miss⟩ := embed_away L sm (fun _ _ => inside _) hd
    (by omega) F sf (fun _ => inside _) C cl bd imm inj
  refine ⟨H,emb,eq,?_⟩
  intro x hx
  constructor
  · intro hs
    obtain ⟨i,hi⟩ := a.surjective ⟨H x,hs⟩
    exact miss x hx i.succ x (congrArg Subtype.val hi.symm)
  · rintro ⟨y,hy⟩
    exact miss x hx 0 y hy.symm

/-- In particular this applies to two arcs on a single source. The free
part of the first avoids the prescribed ends of the second because the
whole original second curve was included as a fixed slot. -/
theorem disjoint_curves {X : Space} [CompactSpace X]
    (hd : 2 * X.dim < P.dim) (closed : ClosedSpace P)
    (F G : X → P) (sf : Smooth X P F) (sg : Smooth X P G)
    (C : Set X) (cl : IsClosed C) (bd : X.model.boundary X ⊆ C)
    (imf : ∀ x ∈ C, Function.Injective (mfderiv X.model P.model F x))
    (img : ∀ x ∈ C, Function.Injective (mfderiv X.model P.model G x))
    (injf : InjOn F C) (injg : InjOn G C) (ends : Disjoint (F '' C) (G '' C))
    (S : Set P) (fin : S.Finite) :
    ∃ A B : X → P, Embedding X P A ∧ Embedding X P B ∧
      EqOn A F C ∧ EqOn B G C ∧ Disjoint (range A) (range B) ∧
      ∀ x ∉ C, A x ∉ S ∧ B x ∉ S := by
  obtain ⟨A,ea,fa,ma⟩ := avoid_curve hd closed F G sf sg C cl bd imf injf S fin
  obtain ⟨B,eb,gb,mb⟩ := avoid_curve hd closed G A sg ea.1.1 C cl bd img injg S fin
  refine ⟨A,B,ea,eb,fa,gb,?_,fun x hx => ⟨(ma x hx).1,(mb x hx).1⟩⟩
  apply Set.disjoint_left.mpr
  rintro m ⟨x,rfl⟩ ⟨y,hy⟩
  by_cases cy : y ∈ C
  · have gy := (gb cy).symm.trans hy
    by_cases cx : x ∈ C
    · exact Set.disjoint_left.mp ends ⟨x,cx,(fa cx).symm⟩ ⟨y,cy,gy⟩
    exact (ma x cx).2 ⟨y,gy⟩
  exact (mb y cy).2 ⟨x,hy.symm⟩

end Transport

section CompactDomain
open Set SmoothManifolds.ModelData

private def fullModel (d : ℕ) :
    ModelWithCorners ℝ (Euclidean d) (ModelSpace d .euclidean) :=
  ModelWithCorners.ofConvexRange
    (Homeomorph.Set.univ (Euclidean d)).toEquiv.toPartialEquiv rfl
    (convex_univ) continuous_subtype_val (continuous_id.subtype_mk _)
    (by change (interior (univ : Set (Euclidean d))).Nonempty; simp)

private theorem fullModel_univ (d : ℕ) : range (fullModel d) = univ :=
  eq_univ_of_forall fun x => ⟨⟨x,mem_univ x⟩,rfl⟩

open SmoothManifolds.SphereTorusData SmoothManifolds.AtlasData in
/-- Supply a compact boundaryless parameter manifold of any required dimension
using the angular atlas of the flat torus. -/
theorem compact_parameter (d : ℕ) : ∃ X : Space,
    Nonempty X ∧ ClosedSpace X ∧ X.dim = d := by
  obtain ⟨_,ha,T,_,ts⟩ := SmoothManifolds.SphereTorus.angleManifold d
  choose chart hc hx using ha.1
  let cs : ChartedSpace (ModelSpace d .euclidean) (FlatTorus d) :=
    ⟨angleAtlas d,chart,hx,hc⟩
  have reg : IsManifold (fullModel d) ∞ (FlatTorus d) := by
    apply isManifold_of_contDiffOn
    intro e e' he he' x h
    obtain ⟨U,op,hx',g,dg,eq⟩ :=
      (ha.2 e he e' he').1 ((fullModel d).symm x) h.1
    apply (dg.contDiffAt (op.mem_nhds (show x ∈ U from hx'))).contDiffWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (op.mem_nhds (show x ∈ U from hx'))] with y hy hU
      exact (eq ((fullModel d).symm y) hy.1 hU).symm
    · exact (eq _ h.1 hx').symm
  let X : Space := {
    dim := d
    kind := .euclidean
    carrier := FlatTorus d
    presentation := T
    model := fullModel d
    inclusion := fun _ => rfl
    charts := cs
    compatible := by rw [ts]; exact fun e he e' he' => ha.2 e he e' he'
    regular := reg }
  refine ⟨X,inferInstanceAs (Nonempty (FlatTorus d)),⟨inferInstanceAs
    (CompactSpace (FlatTorus d)),?_⟩,rfl⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x
  change ¬ (fullModel d).IsBoundaryPoint (M:=FlatTorus d) x
  rw [ModelWithCorners.isBoundaryPoint_iff,fullModel_univ,frontier_univ]
  simp


variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- An inverse coordinate map defined globally by a cutoff. Only the
forward coordinates near the compact parameter set will be needed. -/
theorem place_compact {X : Space} [CompactSpace X] [Nonempty X]
    (bd : X.model.boundary X = ∅) (dim : X.dim = Module.finrank ℝ Z)
    {K : Set Z} (hk : IsCompact K) :
    ∃ (j : Z → X) (r : X → Z), ContMDiff X.model 𝓘(ℝ,Z) ∞ r ∧
      ∀ x ∈ K, ContMDiffAt 𝓘(ℝ,Z) X.model ∞ j x ∧
        (r ∘ j) =ᶠ[𝓝 x] id := by
  obtain ⟨a⟩ := ‹Nonempty X›
  let e := extChartAt X.model a
  have ia : X.model.IsInteriorPoint a := by
    rw [X.model.isInteriorPoint_iff_not_isBoundaryPoint]
    change a ∉ X.model.boundary X
    rw [bd]; simp
  have it : e a ∈ interior e.target := X.model.isInteriorPoint_iff.mp ia
  let L : Z ≃L[ℝ] E X.dim :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [E,dim])
  let f := fun p : Z × ℝ => e a + p.2 • L p.1
  have cf : Continuous f := by unfold f; fun_prop
  have sub : K ×ˢ ({0} : Set ℝ) ⊆ f ⁻¹' interior e.target := by
    rintro ⟨x,t⟩ ⟨_,rfl⟩
    simpa [f] using it
  obtain ⟨U,V,_,ov,ku,zv,h⟩ :=
    generalized_tube_lemma hk isCompact_singleton (isOpen_interior.preimage cf) sub
  have nv : V ∈ 𝓝[>] (0:ℝ) := mem_nhdsWithin_of_mem_nhds (ov.mem_nhds (zv rfl))
  obtain ⟨t,ht,pt⟩ := Filter.nonempty_of_mem (inter_mem nv self_mem_nhdsWithin)
  have tn : t ≠ 0 := ne_of_gt pt
  let A := fun x : Z => e a + t • L x
  let B := fun v : E X.dim => L.symm (t⁻¹ • (v - e a))
  have BA (x) : B (A x) = x := by simp [B,A,inv_smul_smul₀ tn]
  have sA : ContDiff ℝ ∞ A := by unfold A; fun_prop
  have sB : ContDiff ℝ ∞ B := by unfold B; fun_prop
  let j := e.symm ∘ A
  have intA (x) (hx : x ∈ K) : A x ∈ interior e.target := @h (x,t) ⟨ku hx,ht⟩
  have sj (x) (hx : x ∈ K) : ContMDiffAt 𝓘(ℝ,Z) X.model ∞ j x :=
    ((contMDiffOn_extChartAt_symm (I:=X.model) (n:=∞) a).contMDiffAt
      (mem_interior_iff_mem_nhds.mp (intA x hx))).comp x
        (contMDiffAt_iff_contDiffAt.mpr sA.contDiffAt)
  have kj : IsCompact (j '' K) :=
    hk.image_of_continuousOn (fun x hx => (sj x hx).continuousAt.continuousWithinAt)
  have js : j '' K ⊆ e.source := by
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_target (interior_subset (intA x hx))
  obtain ⟨b,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed X.model (n:=⊤)
    (isOpen_extChartAt_source a).isClosed_compl kj.isClosed
    (disjoint_left.mpr fun _ h' h'' => h' (js h''))
  let r := fun y => b y • B (e y)
  refine ⟨j,r,?_,fun x hx => ⟨sj x hx,?_⟩⟩
  · intro y
    by_cases hy : y ∈ e.source
    · have de : ContMDiffAt X.model 𝓘(ℝ,E X.dim) ∞ e y :=
        contMDiffAt_extChartAt' (by rw [← extChartAt_source X.model]; exact hy)
      exact (b.contMDiff y).smul ((contMDiffAt_iff_contDiffAt.mpr sB.contDiffAt).comp y de)
    · apply (contMDiffAt_const (c := (0:Z))).congr_of_eventuallyEq
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet hy)] with v hv
      simp [r,hv]
  · have ev : ∀ᶠ y in 𝓝 (j x), b y = 1 :=
      h1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem j hx))
    filter_upwards [(sj x hx).continuousAt.eventually ev,
      sA.continuous.continuousAt (mem_interior_iff_mem_nhds.mp (intA x hx))] with y hy he
    change b (j y) • B (e (e.symm (A y))) = y
    rw [hy,one_smul,e.right_inv he,BA]

private theorem chart_derivs {X : Space} (dim : X.dim = Module.finrank ℝ Z)
    {j : Z → X} {r : X → Z} (dr : ContMDiff X.model 𝓘(ℝ,Z) ∞ r)
    {x : Z} (dj : ContMDiffAt 𝓘(ℝ,Z) X.model ∞ j x) (eq : (r ∘ j) =ᶠ[𝓝 x] id) :
    Function.Injective (mfderiv 𝓘(ℝ,Z) X.model j x) ∧
    Function.Injective (mfderiv X.model 𝓘(ℝ,Z) r (j x)) := by
  let L : Z →L[ℝ] E X.dim := mfderiv 𝓘(ℝ,Z) X.model j x
  let R : E X.dim →L[ℝ] Z := mfderiv X.model 𝓘(ℝ,Z) r (j x)
  have e : R.comp L = ContinuousLinearMap.id ℝ Z := by
    have comp := mfderiv_comp (g := r) (f := j) x (dr.mdifferentiable (by simp) _)
      (dj.mdifferentiableAt (by simp))
    have same : @id (Z →L[ℝ] Z) (mfderiv 𝓘(ℝ,Z) 𝓘(ℝ,Z) (r ∘ j) x) =
        mfderiv 𝓘(ℝ,Z) 𝓘(ℝ,Z) id x := eq.mfderiv_eq
    rw [mfderiv_id,comp] at same
    exact same
  have li : Function.LeftInverse R L := fun z => DFunLike.congr_fun e z
  have sur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap)
      (by simp [E,dim])).mp li.injective
  exact ⟨li.injective,(li.rightInverse_of_surjective sur).injective⟩

/-- Perturb relative to C on any Euclidean compact set K, including a
cornered domain. F is an extension, and only needs to be smooth near C.
The other sheets need not be injective. -/
theorem compact_embed_away [CompactSpace P]
    (sheets : Fin n → P → M)
    (hs : ∀ i, Smooth P M (sheets i)) (hi : ∀ i y, sheets i y ∈ M.model.interior M)
    (dim : 2 * Module.finrank ℝ Z < M.dim) (codim : Module.finrank ℝ Z + P.dim < M.dim)
    (F : Z → M) (cf : Continuous F) (inside : ∀ x, F x ∈ M.model.interior M)
    {K C : Set Z} (hk : IsCompact K) (hc : IsClosed C) (ck : C ⊆ K)
    (O : Set Z) (oo : IsOpen O) (oc : C ⊆ O) (sm : ContMDiffOn 𝓘(ℝ,Z) M.model ∞ F O)
    (imm : ∀ x ∈ C, Function.Injective (mfderiv 𝓘(ℝ,Z) M.model F x))
    (inj : InjOn F C) :
    ∃ G : Z → M, EqOn G F C ∧ InjOn G K ∧
      (∀ x ∈ K, ContMDiffAt 𝓘(ℝ,Z) M.model ∞ G x ∧
        Function.Injective (mfderiv 𝓘(ℝ,Z) M.model G x)) ∧
      (∀ x, G x ∈ M.model.interior M) ∧
      (∀ x ∉ C, x ∈ K → ∀ i y, G x ≠ sheets i y) ∧
      ∃ X : Space, ClosedSpace X ∧ X.dim = Module.finrank ℝ Z ∧
        ∃ B : X → M, Smooth X M B ∧ range G ⊆ range B := by
  obtain ⟨X,ne,⟨co,bd⟩,dx⟩ := compact_parameter (Module.finrank ℝ Z)
  obtain ⟨j,r,dr,hj⟩ := place_compact bd dx hk
  let L := j '' C
  have lc : IsClosed L := ((hk.of_isClosed_subset hc ck).image_of_continuousOn
    (fun x hx => (hj x (ck hx)).1.continuousAt.continuousWithinAt)).isClosed
  have inv (x) (hx : x ∈ K) : r (j x) = x := (hj x hx).2.eq_of_nhds
  have im : ∀ y ∈ L, Function.Injective (mfderiv X.model M.model (F ∘ r) y) := by
    rintro _ ⟨x,hx,rfl⟩
    have fr : Function.Injective (mfderiv 𝓘(ℝ,Z) M.model F (r (j x))) := by
      rw [inv x (ck hx)]
      exact imm x hx
    have ds : ContMDiffAt 𝓘(ℝ,Z) M.model ∞ F (r (j x)) := by
      rw [inv x (ck hx)]
      exact (sm x (oc hx)).contMDiffAt (oo.mem_nhds (oc hx))
    rw [mfderiv_comp _ (ds.mdifferentiableAt (by simp)) (dr.mdifferentiable (by simp) _)]
    exact fr.comp (chart_derivs dx dr (hj x (ck hx)).1 (hj x (ck hx)).2).2
  have one : InjOn (F ∘ r) L := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    simp only [Function.comp_apply,inv x (ck hx),inv y (ck hy)] at e
    exact congrArg j (inj hx hy e)
  let D := r ⁻¹' O
  have op : IsOpen D := oo.preimage dr.continuous
  have ld : L ⊆ D := by
    rintro _ ⟨x,hx,rfl⟩
    change r (j x) ∈ O
    rw [inv x (ck hx)]
    exact oc hx
  obtain ⟨G,eg,eq,ig,miss⟩ := smooth_embed_away (X:=X) sheets hs hi (by omega) (by omega)
    (F ∘ r) (cf.comp dr.continuous) (fun _ => inside _) L lc (by rw [bd]; exact empty_subset _)
    D op ld (sm.comp dr.contMDiffOn (fun _ hy => hy))
    im one
  refine ⟨G ∘ j,?_,?_,?_,fun _ => ig _,?_,X,⟨co,bd⟩,dx,G,eg.1.1,
    by rintro _ ⟨y,rfl⟩; exact ⟨j y,rfl⟩⟩
  · intro x hx
    exact (eq (mem_image_of_mem j hx)).trans (congrArg F (inv x (ck hx)))
  · intro x hx y hy e
    exact (inv x hx).symm.trans ((congrArg r (eg.2.injective e)).trans (inv y hy))
  · intro x hx
    obtain ⟨dj,e⟩ := hj x hx
    refine ⟨(eg.1.1 _).comp _ dj,?_⟩
    rw [mfderiv_comp _ (eg.1.1.mdifferentiable (by simp) _) (dj.mdifferentiableAt (by simp))]
    exact (eg.1.2 _).comp (chart_derivs dx dr dj e).1
  · intro x hx kx i y
    apply miss (j x) _ i y
    rintro ⟨z,hz,hzx⟩
    have zx := (inv z (ck hz)).symm.trans ((congrArg r hzx).trans (inv x kx))
    exact hx (zx ▸ hz)

/-- Smooth and separate the interior of the disk while fixing its collar. -/
theorem embed_lens [CompactSpace P] {V : Frames P M n}
    (hr : Regular f V) (hd : P.dim + P.dim = M.dim) (hk : 3 ≤ P.dim)
    (F : Plane → M) (cf : Continuous F) (inside : ∀ x, F x ∈ M.model.interior M)
    {C : Set Plane} (hc : IsClosed C) (ck : C ⊆ lens)
    (O : Set Plane) (oo : IsOpen O) (oc : C ⊆ O) (sm : ContMDiffOn 𝓘(ℝ,Plane) M.model ∞ F O)
    (imm : ∀ x ∈ C, Function.Injective (mfderiv 𝓘(ℝ,Plane) M.model F x))
    (inj : InjOn F C) :
    ∃ G : Plane → M, Patch M G lens ∧ EqOn G F C ∧ G '' lens ⊆ M.model.interior M ∧
      ∀ x ∈ lens, G x ∈ range (value f) → x ∈ C := by
  have d : Module.finrank ℝ Plane = 2 := by simp [Plane,Module.finrank_prod]
  obtain ⟨G,eq,one,sg,ig,miss,_⟩ := compact_embed_away (P:=P) (M:=M)
    (fun i => baseMap (f i)) (fun i => (hr i).2.1.1)
    (fun i y => (hr i).1 (mem_range_self y)) (by omega) (by omega)
    F cf inside compact_lens hc ck O oo oc sm imm inj
  have smooth : ContMDiffOn 𝓘(ℝ,Plane) M.model ∞ G lens :=
    fun x hx => (sg x hx).1.contMDiffWithinAt
  haveI := isCompact_iff_compactSpace.mp compact_lens
  refine ⟨G,⟨smooth,?_,?_⟩,eq,image_subset_iff.mpr (fun _ _ => ig _),?_⟩
  · exact (smooth.continuousOn.restrict.isClosedEmbedding
      (fun x y e => Subtype.ext (one x.property y.property e))).isEmbedding
  · intro x hx
    rw [mfderivWithin_eq_mfderiv (lens_unique.uniqueMDiffOn x hx)
      ((sg x hx).1.mdifferentiableAt (by simp))]
    exact (sg x hx).2
  · rintro x hx ⟨⟨i,y⟩,e⟩
    exact Classical.byContradiction fun ne => miss x ne hx i y e.symm


/-- Contact conditions checked only on the fixed part of the disk. -/
abbrev RimContact {p : ℕ} (F : Plane → M) (C : Set Plane) (A : Sheet M p)
    (g : ℝ → ℝ) := MiddleCollar.Contact F C A g

theorem RimContact.edge {p : ℕ} {F G : Plane → M} {C : Set Plane} {A : Sheet M p}
    {g : ℝ → ℝ} (a : RimContact F C A g) (ck : C ⊆ lens) (eq : EqOn G F C)
    (miss : ∀ x ∈ lens, G x ∈ closure A.points → x ∈ C) : Edge G A g := by
  have along (t) (ht : t ∈ Icc (-1:ℝ) 1) : G (arc g t) = A.f (t,0) :=
    (eq (a.collar t ht).1).trans (a.along t ht).1
  have sub : G '' lens ∩ closure A.points ⊆ (G ∘ arc g) '' Icc (-1) 1 := by
    rintro _ ⟨⟨x,hx,rfl⟩,ha⟩
    have cx := miss x hx ha
    obtain ⟨t,ht,e⟩ := a.contact ⟨⟨x,cx,(eq cx).symm⟩,ha⟩
    exact ⟨t,ht,(eq (a.collar t ht).1).trans e⟩
  have points : (G ∘ arc g) '' Icc (-1) 1 ⊆ A.points := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨(t,0),A.contains t ht,(along t ht).symm⟩
  refine ⟨⟨Subset.antisymm ((inter_subset_inter_right _ subset_closure).trans sub) ?_,?_⟩,
    sub.trans points⟩
  · intro m hm
    refine ⟨?_,points hm⟩
    obtain ⟨t,ht,rfl⟩ := hm
    exact ⟨_,ck (a.collar t ht).1,rfl⟩
  · intro t ht
    refine ⟨along t ht,?_⟩
    have ev : G =ᶠ[𝓝[lens] (arc g t)] F := eventually_of_mem (a.collar t ht).2 fun _ h => eq h
    have de : @id (Plane →L[ℝ] E M.dim) (mfderivWithin 𝓘(ℝ,Plane) M.model G lens (arc g t)) =
        mfderivWithin 𝓘(ℝ,Plane) M.model F lens (arc g t) :=
      ev.mfderivWithin_eq (eq (a.collar t ht).1)
    intro v w h
    apply (a.along t ht).2 v w
    exact HEq.trans (heq_of_eq (DFunLike.congr_fun de.symm v)) h


/-- Only the rim of this continuous filling needs to be embedded, smooth
and in the prescribed position relative to the sheets. -/
structure CollarData (f : Family P b n) (m₀ m₁ : M) where
  F : Plane → M
  cf : Continuous F
  inside : ∀ x, F x ∈ M.model.interior M
  C : Set Plane
  closed : IsClosed C
  sub : C ⊆ lens
  O : Set Plane
  op : IsOpen O
  co : C ⊆ O
  sm : ContMDiffOn 𝓘(ℝ,Plane) M.model ∞ F O
  imm : ∀ x ∈ C, Function.Injective (mfderiv 𝓘(ℝ,Plane) M.model F x)
  one : InjOn F C
  A : Sheet M (P.dim-1)
  B : Sheet M (P.dim-1)
  U : Set (Fin n × P)
  S : Set (Fin n × P)
  opened : IsOpen U
  opened' : IsOpen S
  sep : Disjoint U S
  inj : InjOn (value f) U
  inj' : InjOn (value f) S
  left : value f '' U = A.points
  right : value f '' S = B.points
  first : RimContact F C A 0
  second : RimContact F C B height
  opp : Opposite A B
  avoid : ∀ x, value f x ∈ F '' C → x ∈ U ∪ S
  start : F (arc 0 (-1)) = m₀
  finish : F (arc 0 1) = m₁

theorem CollarData.disk [CompactSpace P] {V : Frames P M n} {m₀ m₁ : M}
    (d : CollarData f m₀ m₁) (hr : Regular f V)
    (hd : P.dim + P.dim = M.dim) (hk : 3 ≤ P.dim) :
    Nonempty (DiskData f m₀ m₁) := by
  obtain ⟨G,patch,eq,inside,miss⟩ := embed_lens hr hd hk d.F d.cf d.inside
    d.closed d.sub d.O d.op d.co d.sm d.imm d.one
  have cv : Continuous (value f) :=
    continuous_prod_of_discrete_left.mpr (fun i => (hr i).2.1.1.continuous)
  have cl (T : Set (Fin n × P)) : closure (value f '' T) ⊆ range (value f) :=
    closure_minimal (image_subset_range _ _) (isCompact_range cv).isClosed
  refine ⟨⟨G,d.A,d.B,d.U,d.S,d.opened,d.opened',d.sep,d.inj,d.inj',d.left,d.right,patch,
    d.first.edge d.sub eq ?_,d.second.edge d.sub eq ?_,d.opp,inside,?_,?_,?_⟩⟩
  · rw [← d.left]
    exact fun x hx hm => miss x hx (cl d.U hm)
  · rw [← d.right]
    exact fun x hx hm => miss x hx (cl d.S hm)
  · rintro x ⟨y,hy,e⟩
    have cy := miss y hy ⟨x,e.symm⟩
    exact d.avoid x ⟨y,cy,(eq cy).symm.trans e⟩
  · exact (eq (d.first.collar _ (by norm_num)).1).trans d.start
  · exact (eq (d.first.collar _ (by norm_num)).1).trans d.finish


theorem lens_retraction : ∃ p : Plane → Plane, Continuous p ∧
    (∀ x, p x ∈ lens) ∧ EqOn p id lens := by
  let b := fun x : Plane => max (-1) (min 1 x.1)
  let p := fun x : Plane => (b x, max (height (b x)) (min 0 x.2))
  have cp : Continuous p := by unfold p height b; fun_prop
  have lp (x) : p x ∈ lens := by
    have h : b x ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    have l : -1 ≤ b x := le_max_left _ _
    have e : height (b x) ≤ 0 := by unfold height; nlinarith
    exact ⟨le_max_left _ _,max_le e (min_le_left _ _)⟩
  have fix (x) (hx : x ∈ lens) : p x = x := by
    have h : x.1^2 - 1 ≤ 0 := hx.1.trans hx.2
    have e : b x = x.1 := by
      unfold b
      rw [min_eq_right (by nlinarith : x.1 ≤ 1), max_eq_right (by nlinarith : -1 ≤ x.1)]
    simp only [p,e,min_eq_right hx.2,max_eq_right hx.1]
  exact ⟨p,cp,lp,fix⟩

/-- Map the entire plane into any prescribed neighborhood of the lens,
keeping a smaller neighborhood pointwise fixed. -/
theorem lens_neighborhood_map {W : Set Plane} (ow : IsOpen W) (lw : lens ⊆ W) :
    ∃ r : Plane → Plane, Continuous r ∧ (∀ x, r x ∈ W) ∧
      ∃ U : Set Plane, IsOpen U ∧ lens ⊆ U ∧ EqOn r id U := by
  obtain ⟨p,cp,lp,fp⟩ := lens_retraction
  have fix (x) (hx : x ∈ lens) : p x = x := fp hx
  obtain ⟨ε,he,sub⟩ := compact_lens.exists_cthickening_subset_open ow lw
  let d := fun x => ‖x - p x‖
  have cd : Continuous d := (continuous_id.sub cp).norm
  have pos (x) : 0 < max ε (d x) := he.trans_le (le_max_left _ _)
  let r := fun x => p x + (ε / max ε (d x)) • (x - p x)
  refine ⟨r,cp.add ((continuous_const.div (continuous_const.max cd)
    (fun x => (pos x).ne')).smul (continuous_id.sub cp)),?_,
    {x | d x < ε},isOpen_lt cd continuous_const,?_,?_⟩
  · intro x
    apply sub
    apply Metric.mem_cthickening_of_dist_le _ _ _ _ (lp x)
    rw [dist_eq_norm,show r x - p x = (ε / max ε (d x)) • (x - p x) from
      add_sub_cancel_left _ _,norm_smul,Real.norm_of_nonneg (div_nonneg he.le (pos x).le)]
    exact (mul_le_mul_of_nonneg_left (le_max_right ε (d x))
      (div_nonneg he.le (pos x).le)).trans_eq (div_mul_cancel₀ ε (pos x).ne')
  · intro x hx
    change ‖x - p x‖ < ε
    rw [fix x hx,sub_self,norm_zero]; exact he
  · intro x hx
    simp [r,max_eq_left (show d x < ε from hx).le,he.ne']


/-- A filling smooth near the frontier admits a global continuous extension
agreeing with its given germs on a neighborhood of the lens. -/
theorem extend_lens {F : Plane → M} (cf : ContinuousOn F lens)
    (fi : F '' lens ⊆ M.model.interior M) {O : Set Plane} (oo : IsOpen O)
    (fo : frontier lens ⊆ O) (sm : ContMDiffOn 𝓘(ℝ,Plane) M.model ∞ F O) :
    ∃ G : Plane → M, Continuous G ∧ (∀ x, G x ∈ M.model.interior M) ∧
      ∃ U : Set Plane, IsOpen U ∧ lens ⊆ U ∧ EqOn G F U := by
  let T := interior lens ∪ O
  have ot : IsOpen T := isOpen_interior.union oo
  have ct : ContinuousOn F T :=
    (cf.mono interior_subset).union_of_isOpen sm.continuousOn isOpen_interior oo
  let W := T ∩ F ⁻¹' M.model.interior M
  have ow : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have nt := ot.mem_nhds hx.1
    exact inter_mem nt ((ct.continuousAt nt)
      ((M.model.isOpen_interior (n:=∞) (by simp)).mem_nhds hx.2))
  have lw : lens ⊆ W := by
    intro x hx
    refine ⟨?_,fi (mem_image_of_mem F hx)⟩
    by_cases h : x ∈ interior lens
    · exact Or.inl h
    · exact Or.inr (fo ⟨subset_closure hx,h⟩)
  obtain ⟨r,cr,wr,U,ou,lu,e⟩ := lens_neighborhood_map ow lw
  exact ⟨F ∘ r,ct.comp_continuous cr (fun x => (wr x).1),fun x => (wr x).2,
    U,ou,lu,fun _ hx => congrArg F (e hx)⟩


open Metric
/-- Replace a continuous map by prescribed interior-valued germs along
a compact coincidence set. Each local interpolation fixes every point
where the two maps already agree. -/
theorem fit_germs {K O : Set Z} (hk : IsCompact K) (op : IsOpen O) (ko : K ⊆ O)
    {H : Z → M} (ch : ContinuousOn H O) (hi : MapsTo H K (M.model.interior M))
    (F : Z → M) (cf : Continuous F) (fi : ∀ y, F y ∈ M.model.interior M)
    (eq : EqOn F H K) :
    ∃ G : Z → M, Continuous G ∧ (∀ y, G y ∈ M.model.interior M) ∧
      ∀ x ∈ K, G =ᶠ[𝓝 x] H := by
  let I := M.model.interior M
  let P := fun S : Set Z => ∀ D : Z → M, Continuous D → (∀ y, D y ∈ I) →
    EqOn D H K → ∃ G : Z → M, Continuous G ∧ (∀ y, G y ∈ I) ∧
      (∀ y, D y = H y → G y = H y) ∧ ∀ x ∈ S, G =ᶠ[𝓝 x] H
  suffices P K by
    obtain ⟨G,c,i,_,a⟩ := this F cf fi eq
    exact ⟨G,c,i,a⟩
  apply hk.induction_on (p:=P)
  · exact fun D c i _ => ⟨D,c,i,fun _ h => h,fun _ h => h.elim⟩
  · intro s t st ht D c i a
    obtain ⟨G,d,j,h,g⟩ := ht D c i a
    exact ⟨G,d,j,h,fun x hx => g x (st hx)⟩
  · intro s t hs ht D c i a
    obtain ⟨G,d,j,h,g⟩ := hs D c i a
    obtain ⟨J,l,m,k,r⟩ := ht G d j (fun y hy => h y (a hy))
    refine ⟨J,l,m,fun y e => k y (h y e),?_⟩
    rintro x (hx|hx)
    · exact (g x hx).mono k
    · exact r x hx
  intro x hx
  let e := extChartAt M.model (H x)
  have it : e (H x) ∈ interior e.target := M.model.isInteriorPoint_iff.mp (hi hx)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds it)
  let B := ball (e (H x)) r
  let A := e.source ∩ e ⁻¹' B
  have oa : IsOpen A := isOpen_extChartAt_preimage' _ isOpen_ball
  let T := O ∩ H ⁻¹' A
  have ot : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have no := op.mem_nhds hy.1
    exact inter_mem no ((ch.continuousAt no) (oa.mem_nhds hy.2))
  have xt : x ∈ T := ⟨ko hx,mem_extChartAt_source _,mem_ball_self hr⟩
  obtain ⟨V,nv,cl,vt⟩ := exists_mem_nhds_isClosed_subset (ot.mem_nhds xt)
  refine ⟨V ∩ K,inter_mem (mem_nhdsWithin_of_mem_nhds nv) self_mem_nhdsWithin,?_⟩
  intro D c i a
  let U := T ∩ D ⁻¹' A
  have ou : IsOpen U := ot.inter (oa.preimage c)
  have su : V ∩ K ⊆ U := by
    intro y hy
    exact ⟨vt hy.1,show D y ∈ A by rw [a hy.2]; exact (vt hy.1).2⟩
  obtain ⟨b,b0,b1,bb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,Z) (n:=⊤)
    ou.isClosed_compl (cl.inter hk.isClosed) (disjoint_left.mpr fun _ p q => p (su q))
  let z := fun y => b y • e (H y) + (1 - b y) • e (D y)
  let G := fun y => if y ∈ U then e.symm (z y) else D y
  have iz (y) (hy : y ∈ U) : z y ∈ interior e.target :=
    sub (convex_ball _ _ hy.1.2.2 hy.2.2 (bb y).1 (sub_nonneg.mpr (bb y).2) (by ring))
  refine ⟨G,continuous_iff_continuousAt.mpr ?_,?_,?_,?_⟩
  · intro y
    by_cases h : y ∈ U
    · have cb := b.contMDiff.continuous.continuousAt (x:=y)
      have cz : ContinuousAt z y :=
        (cb.smul ((continuousAt_extChartAt' h.1.2.1).comp
          (ch.continuousAt (op.mem_nhds h.1.1)))).add
          ((continuousAt_const.sub cb).smul ((continuousAt_extChartAt' h.2.1).comp c.continuousAt))
      apply ((continuousAt_extChartAt_symm'' (interior_subset (iz y h))).comp cz).congr_of_eventuallyEq
      filter_upwards [ou.mem_nhds h] with w hw
      exact ite_eq_left hw
    · apply c.continuousAt.congr_of_eventuallyEq
      filter_upwards [b0.filter_mono (nhds_le_nhdsSet h)] with w hw
      by_cases hw' : w ∈ U
      · simp [G,hw',z,hw,e.left_inv hw'.2.1]
      · exact ite_eq_right hw'
  · intro y
    by_cases h : y ∈ U
    · have ht := interior_subset (iz y h)
      rw [show G y = e.symm (z y) from ite_eq_left h]
      apply (M.model.isInteriorPoint_iff_of_mem_atlas (n:=∞) (by simp)
        (chart_mem_atlas _ (H x)) (by rw [← extChartAt_source M.model]; exact e.map_target ht)).mpr
      change e (e.symm (z y)) ∈ interior e.target
      rw [e.right_inv ht]
      exact iz y h
    · simpa only [G,if_neg h] using i y
  · intro y hy
    by_cases h : y ∈ U
    · simp only [G,if_pos h,z,hy,← add_smul,add_sub_cancel,one_smul,e.left_inv h.1.2.1]
    · exact (ite_eq_right h).trans hy
  · intro y hy
    filter_upwards [ou.mem_nhds (su hy),b1.filter_mono (nhds_le_nhdsSet hy)] with w hw hb
    simp [G,hw,z,hb,e.left_inv hw.1.2.1]


theorem rim_subset_lens : rim ⊆ lens := by
  have hh (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : height t ≤ 0 := by
    unfold height
    nlinarith [ht.1,ht.2]
  rintro _ (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
  · exact ⟨hh t ht,le_rfl⟩
  · exact ⟨le_rfl,hh t ht⟩

/-- The equal deck labels allow any continuous prescription near the
rim with the specified boundary arcs to be retained on a thinner collar. -/
theorem fill_with_collar [ConnectedSpace M] (f g : C(P,Total b)) (a : Pi1 M b)
    (fi : range f ⊆ interiorLift b) (gi : range g ⊆ interiorLift b)
    {x y z w : P} (hx : prepend a (g y) = f x) (hz : prepend a (g w) = f z)
    (α : Path x z) (β : Path y w) {H : Plane → M} {O : Set Plane}
    (op : IsOpen O) (ro : rim ⊆ O) (ch : ContinuousOn H O)
    (ha : ∀ s : unitInterval, H (arc 0 (2*s.val-1)) = baseMap f (α s))
    (hb : ∀ s : unitInterval, H (arc height (2*s.val-1)) = baseMap g (β s)) :
    ∃ G : Plane → M, Continuous G ∧ (∀ y, G y ∈ M.model.interior M) ∧
      ∃ U : Set Plane, IsOpen U ∧ rim ⊆ U ∧ U ⊆ O ∧ EqOn G H U := by
  obtain ⟨D,cd,di,da,db⟩ := fill_lens f g a fi gi hx hz α β
  obtain ⟨p,cp,pl,pe⟩ := lens_retraction
  have reparam (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      ∃ s : unitInterval, 2*s.val-1 = t :=
    ⟨⟨(t+1)/2,by constructor <;> linarith [ht.1,ht.2]⟩,by dsimp; ring⟩
  have dh : EqOn D H rim := by
    rintro _ (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · obtain ⟨s,rfl⟩ := reparam t ht
      exact (da s).trans (ha s).symm
    · obtain ⟨s,rfl⟩ := reparam t ht
      exact (db s).trans (hb s).symm
  have hi : MapsTo H rim (M.model.interior M) := by
    intro x h
    rw [← dh h]
    exact di (mem_image_of_mem _ (rim_subset_lens h))
  obtain ⟨G,c,i,h⟩ := fit_germs rim_compact op ro ch hi (D ∘ p)
    (cd.comp_continuous cp pl) (fun y => di (mem_image_of_mem D (pl y)))
    (fun _ hy => (congrArg D (pe (rim_subset_lens hy))).trans (dh hy))
  refine ⟨G,c,i,O ∩ interior {x | G x = H x},op.inter isOpen_interior,
    fun x hx => ⟨ro hx,mem_interior_iff_mem_nhds.mpr (h x hx)⟩,
    inter_subset_left,fun _ hx => show _ ∈ {x | G x = H x} from interior_subset hx.2⟩


theorem RimContact.shrink {p : ℕ} {H G : Plane → M} {C L : Set Plane}
    {A : Sheet M p} {g : ℝ → ℝ} (h : RimContact H C A g)
    (lc : L ⊆ C) (eq : EqOn G H L)
    (l : ∀ t ∈ Icc (-1:ℝ) 1, arc g t ∈ L ∧ L ∈ 𝓝[lens] (arc g t)) :
    RimContact G L A g := by
  refine ⟨l,?_,?_⟩
  · rintro _ ⟨⟨x,hx,rfl⟩,ha⟩
    obtain ⟨t,ht,e⟩ := h.contact ⟨⟨x,lc hx,(eq hx).symm⟩,ha⟩
    exact ⟨t,ht,(eq (l t ht).1).trans e⟩
  · intro t ht
    refine ⟨(eq (l t ht).1).trans (h.along t ht).1,?_⟩
    have ev : G =ᶠ[𝓝[lens] (arc g t)] H := eventually_of_mem (l t ht).2 fun _ e => eq e
    have de : @id (Plane →L[ℝ] E M.dim) (mfderivWithin 𝓘(ℝ,Plane) M.model G lens (arc g t)) =
        mfderivWithin 𝓘(ℝ,Plane) M.model H lens (arc g t) :=
      ev.mfderivWithin_eq (eq (l t ht).1)
    intro v w a
    apply (h.along t ht).2 v w
    exact HEq.trans (heq_of_eq (DFunLike.congr_fun de.symm v)) a

/-- To obtain the required disk it suffices to construct a local collar
of the two arcs. No extension into the middle is required as input. -/
theorem disk_of_rim [ConnectedSpace M] [CompactSpace P] {V : Frames P M n}
    (hr : Regular f V) (hd : P.dim + P.dim = M.dim) (hk : 3 ≤ P.dim)
    {x y z w : P} {a : Pi1 M b}
    (hx : prepend a (f j y) = f i x) (hz : prepend a (f j w) = f i z)
    (α : Path x z) (β : Path y w) {H : Plane → M} {O C : Set Plane}
    (op : IsOpen O) (co : C ⊆ O) (cl : IsClosed C) (sub : C ⊆ lens)
    (sm : ContMDiffOn 𝓘(ℝ,Plane) M.model ∞ H O)
    (imm : ∀ r ∈ C, Function.Injective (mfderiv 𝓘(ℝ,Plane) M.model H r))
    (one : InjOn H C)
    (ha : ∀ s : unitInterval, H (arc 0 (2*s.val-1)) = baseMap (f i) (α s))
    (hb : ∀ s : unitInterval, H (arc height (2*s.val-1)) = baseMap (f j) (β s))
    {A B : Sheet M (P.dim-1)} {U S : Set (Fin n × P)}
    (ou : IsOpen U) (os : IsOpen S) (sep : Disjoint U S)
    (iu : InjOn (value f) U) (is' : InjOn (value f) S)
    (left : value f '' U = A.points) (right : value f '' S = B.points)
    (first : RimContact H C A 0) (second : RimContact H C B height)
    (opp : Opposite A B) (avoid : ∀ r, value f r ∈ H '' C → r ∈ U ∪ S) :
    Nonempty (DiskData f (baseMap (f i) x) (baseMap (f i) z)) := by
  have rc : rim ⊆ C := by
    rintro _ (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact (first.collar t ht).1
    · exact (second.collar t ht).1
  obtain ⟨G,cg,gi,T,ot,rt,to',eq⟩ := fill_with_collar (f i) (f j) a (hr i).1
    (hr j).1 hx hz α β op (rc.trans co) sm.continuousOn ha hb
  obtain ⟨R,orr,rr,ct⟩ := normal_exists_closure_subset rim_compact.isClosed ot rt
  let L := C ∩ closure R
  have lt : L ⊆ T := fun _ h => ct h.2
  have el := eq.mono lt
  have corners (p) (hp : p ∈ rim) (hn : C ∈ 𝓝[lens] p) : p ∈ L ∧ L ∈ 𝓝[lens] p :=
    ⟨⟨rc hp,subset_closure (rr hp)⟩,inter_mem hn
      (mem_nhdsWithin_of_mem_nhds (mem_of_superset (orr.mem_nhds (rr hp)) subset_closure))⟩
  have ga (s : unitInterval) : G (arc 0 (2*s.val-1)) = baseMap (f i) (α s) :=
    (eq (rt (Or.inl ⟨2*s.val-1,by constructor <;> linarith [s.property.1,s.property.2],
      rfl⟩))).trans (ha s)
  suffices Nonempty (CollarData f (baseMap (f i) x) (baseMap (f i) z)) by
    obtain ⟨d⟩ := this
    exact d.disk hr hd hk
  refine ⟨⟨G,cg,gi,L,cl.inter isClosed_closure,fun _ h => sub h.1,T,ot,lt,
    (sm.mono to').congr eq,?_,?_,A,B,U,S,ou,os,sep,iu,is',left,right,
    first.shrink inter_subset_left el (fun t ht =>
      corners _ (Or.inl ⟨t,ht,rfl⟩) (first.collar t ht).2),
    second.shrink inter_subset_left el (fun t ht =>
      corners _ (Or.inr ⟨t,ht,rfl⟩) (second.collar t ht).2),opp,?_,?_,?_⟩⟩
  · intro p hp
    have ev : G =ᶠ[𝓝 p] H := eventually_of_mem (ot.mem_nhds (lt hp)) fun _ h => eq h
    have de : @id (Plane →L[ℝ] E M.dim) (mfderiv 𝓘(ℝ,Plane) M.model G p) =
        mfderiv 𝓘(ℝ,Plane) M.model H p := ev.mfderiv_eq
    exact (show Function.Injective (@id (Plane →L[ℝ] E M.dim)
      (mfderiv 𝓘(ℝ,Plane) M.model G p)) by rw [de]; exact imm p hp.1)
  · exact fun p hp q hq e => one hp.1 hq.1 ((el hp).symm.trans (e.trans (el hq)))
  · rintro r ⟨p,hp,e⟩
    exact avoid r ⟨p,hp.1,(el hp).symm.trans e⟩
  · simpa using ga 0
  · have e := ga 1; norm_num at e; exact e



/-- A short regular curve through a given point in a closed source. -/
private theorem regular_germ (cl : ClosedSpace P) (dim : 3 ≤ P.dim) (x : P) (t : ℝ) :
    ∃ γ : ℝ → P, γ t = x ∧ (∃ O : Set ℝ, IsOpen O ∧ t ∈ O ∧ ContMDiffOn 𝓘(ℝ,ℝ) P.model ∞ γ O) ∧
      Function.Injective (mfderiv 𝓘(ℝ,ℝ) P.model γ t) := by
  let e := extChartAt P.model x
  have ix : P.model.IsInteriorPoint x := by
    rw [P.model.isInteriorPoint_iff_not_isBoundaryPoint]
    change x ∉ P.model.boundary P
    rw [cl.2]; simp
  have ex : e x ∈ interior e.target := P.model.isInteriorPoint_iff.mp ix
  let L : ℝ →L[ℝ] E P.dim := (ContinuousLinearMap.id ℝ ℝ).smulRight 1
  have li : Function.Injective L := by
    intro a b h
    simpa [L] using congrFun h (⟨0,by omega⟩ : Fin P.dim)
  let A := fun s => (e x - L t) + L s
  have atx : A t = e x := sub_add_cancel _ _
  have da : ContDiff ℝ ∞ A := by unfold A; fun_prop
  have nt : e.target ∈ 𝓝 (A t) := by rw [atx]; exact mem_interior_iff_mem_nhds.mp ex
  let γ := e.symm ∘ A
  have gt : γ t = x := by
    rw [show γ t = e.symm (A t) from rfl,atx,e.left_inv (mem_extChartAt_source _)]
  have dg : ContMDiffAt 𝓘(ℝ,ℝ) P.model ∞ γ t :=
    ((contMDiffOn_extChartAt_symm (I:=P.model) (n:=∞) x).contMDiffAt nt).comp t
      (contMDiffAt_iff_contDiffAt.mpr da.contDiffAt)
  refine ⟨γ,gt,⟨A ⁻¹' interior e.target,isOpen_interior.preimage da.continuous,
    show A t ∈ interior e.target by rw [atx]; exact ex,?_⟩,?_⟩
  · exact (contMDiffOn_extChartAt_symm (I:=P.model) (n:=∞) x).comp
      (contMDiff_iff_contDiff.mpr da).contMDiffOn (fun s h => show A s ∈ e.target from interior_subset h)
  have ev : e ∘ γ =ᶠ[𝓝 t] A := by
    filter_upwards [da.continuous.continuousAt nt] with s hs
    exact e.right_inv hs
  have de : ContMDiffAt P.model 𝓘(ℝ,E P.dim) ∞ e (γ t) := by
    rw [gt]
    exact contMDiffAt_extChartAt' (by rw [← extChartAt_source P.model]; exact mem_extChartAt_source _)
  have h : @id (ℝ →L[ℝ] E P.dim) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E P.dim) (e ∘ γ) t) =
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E P.dim) A t := ev.mfderiv_eq
  rw [mfderiv_comp _ (de.mdifferentiableAt (by simp)) (dg.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at h
  have d : fderiv ℝ A t = L := by
    unfold A
    rw [fderiv_const_add,L.hasFDerivAt.fderiv]
  rw [d] at h
  intro a b hab
  apply li
  have hl : @id (ℝ →L[ℝ] E P.dim) ((mfderiv P.model 𝓘(ℝ,E P.dim) e (γ t)).comp
      (mfderiv 𝓘(ℝ,ℝ) P.model γ t)) = L := h
  rw [← hl]
  exact congrArg (mfderiv P.model 𝓘(ℝ,E P.dim) e (γ t)) hab


private theorem initial_curve [ConnectedSpace P] (cl : ClosedSpace P) (dim : 3 ≤ P.dim)
    (x z : P) (ne : x ≠ z) :
    ∃ F : ℝ → P, Continuous F ∧ F (-1) = x ∧ F 1 = z ∧
      InjOn F ({-1,1} : Set ℝ) ∧
      (∀ t ∈ ({-1,1} : Set ℝ), Function.Injective (mfderiv 𝓘(ℝ,ℝ) P.model F t)) ∧
      ∃ T : Set ℝ, IsOpen T ∧ ({-1,1} : Set ℝ) ⊆ T ∧ ContMDiffOn 𝓘(ℝ,ℝ) P.model ∞ F T := by
  obtain ⟨A,ax,⟨U,ou,au,sa⟩,ia⟩ := regular_germ cl dim x (-1)
  obtain ⟨B,bz,⟨V,ov,bv,sb⟩,ib⟩ := regular_germ cl dim z 1
  let H := fun t : ℝ => if t < 0 then A t else B t
  let O := (U ∩ Iio 0) ∪ (V ∩ Ioi 0)
  have oo : IsOpen O := (ou.inter isOpen_Iio).union (ov.inter isOpen_Ioi)
  have ko : ({-1,1} : Set ℝ) ⊆ O := by
    rintro t (rfl|h)
    · exact Or.inl ⟨au,by norm_num⟩
    · rw [mem_singleton_iff.mp h]; exact Or.inr ⟨bv,by norm_num⟩
  have ha : H =ᶠ[𝓝 (-1)] A := by
    filter_upwards [Iio_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with t ht
    exact if_pos (show t < 0 from ht)
  have hb : H =ᶠ[𝓝 1] B := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    exact if_neg (not_lt.mpr ht.le)
  have sh : ContMDiffOn 𝓘(ℝ,ℝ) P.model ∞ H O := by
    rintro t (⟨hu,ht⟩|⟨hv,ht⟩)
    · apply ContMDiffAt.contMDiffWithinAt
      apply ((sa t hu).contMDiffAt (ou.mem_nhds hu)).congr_of_eventuallyEq
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      exact if_pos hs
    · apply ContMDiffAt.contMDiffWithinAt
      apply ((sb t hv).contMDiffAt (ov.mem_nhds hv)).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact if_neg (not_lt.mpr (le_of_lt hs))
  haveI : PathConnectedSpace P := (Covering.manifold P.model P).2.1
  let γ := PathConnectedSpace.somePath x z
  let D := fun t : ℝ => γ.extend ((t+1)/2)
  have cd : Continuous D := γ.continuous_extend.comp (by fun_prop)
  have eq : EqOn D H ({-1,1} : Set ℝ) := by
    rintro t (rfl|h)
    · rw [ha.eq_of_nhds,ax]; norm_num [D]
    · rw [mem_singleton_iff.mp h,hb.eq_of_nhds,bz]; norm_num [D]
  have inside (p : P) : p ∈ P.model.interior P := by
    rw [← P.model.compl_boundary,cl.2]; simp
  obtain ⟨F,c,_,e⟩ := fit_germs (isCompact_singleton.insert (-1)) oo ko sh.continuousOn
    (fun _ _ => inside _) D cd (fun _ => inside _) eq
  have ea := (e (-1) (by simp)).trans ha
  have eb := (e 1 (by simp)).trans hb
  have fx := ea.eq_of_nhds.trans ax
  have fz := eb.eq_of_nhds.trans bz
  refine ⟨F,c,fx,fz,?_,?_,O ∩ interior {t | F t = H t},oo.inter isOpen_interior,
    fun t ht => ⟨ko ht,mem_interior_iff_mem_nhds.mpr (e t ht)⟩,
    (sh.mono inter_subset_left).congr (fun t ht => show t ∈ {s | F s = H s} from interior_subset ht.2)⟩
  · intro t ht s hs
    simp only [mem_insert_iff,mem_singleton_iff] at ht hs
    rcases ht with rfl|rfl <;> rcases hs with rfl|rfl <;> simp [fx,fz,ne,ne.symm]
  · intro t ht
    simp only [mem_insert_iff,mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · have h : @id (ℝ →L[ℝ] E P.dim) (mfderiv 𝓘(ℝ,ℝ) P.model F (-1)) =
          mfderiv 𝓘(ℝ,ℝ) P.model A (-1) := ea.mfderiv_eq
      exact fun _ _ h' => ia (by rw [← h]; exact h')
    · have h : @id (ℝ →L[ℝ] E P.dim) (mfderiv 𝓘(ℝ,ℝ) P.model F 1) =
          mfderiv 𝓘(ℝ,ℝ) P.model B 1 := eb.mfderiv_eq
      exact fun _ _ h' => ib (by rw [← h]; exact h')


structure SourceArc (x z : P) (S : Set P) where
  γ : ℝ → P
  start : γ (-1) = x
  finish : γ 1 = z
  one : InjOn γ (Icc (-1) 1)
  smooth : ∀ t ∈ Icc (-1:ℝ) 1, ContMDiffAt 𝓘(ℝ,ℝ) P.model ∞ γ t
  extension : ContMDiffOn 𝓘(ℝ,ℝ) P.model ∞ γ (Ioo (-2) 2)
  regular : ∀ t ∈ Icc (-1:ℝ) 1, Function.Injective (mfderiv 𝓘(ℝ,ℝ) P.model γ t)
  avoid : ∀ t ∈ Icc (-1:ℝ) 1, t ∉ ({-1,1} : Set ℝ) → γ t ∉ S

theorem source_arc [ConnectedSpace P] (cl : ClosedSpace P) (dim : 3 ≤ P.dim)
    (x z : P) (ne : x ≠ z) (S : Set P) (fin : S.Finite)
    {X : Space} [CompactSpace X] [Nonempty X] (dx : X.dim = 1)
    (B : X → P) (sb : Smooth X P B) :
    ∃ A : SourceArc x z S, (∀ t ∈ Icc (-1:ℝ) 1, t ∉ ({-1,1} : Set ℝ) → A.γ t ∉ range B) ∧
      ∃ Y : Space, ClosedSpace Y ∧ Y.dim = 1 ∧ ∃ D : Y → P, Smooth Y P D ∧ range A.γ ⊆ range D := by
  obtain ⟨F,c,fx,fz,inj,imm,T,ot,ct,sm⟩ := initial_curve cl dim x z ne
  letI := fin.fintype
  let a := (Fintype.equivFin S).symm
  let L : Fin (Fintype.card S + 1) → X → P := Fin.cons B (fun i _ => (a i).val)
  have sl : ∀ i, Smooth X P (L i) := by
    intro i
    cases i using Fin.cases
    · exact sb
    · exact contMDiff_const
  have inside (p : P) : p ∈ P.model.interior P := by
    rw [← P.model.compl_boundary,cl.2]; simp
  have dr : Module.finrank ℝ ℝ = 1 := by simp
  have ck : ({-1,1} : Set ℝ) ⊆ Icc (-2) 2 := by
    simp only [insert_subset_iff,singleton_subset_iff]; norm_num
  obtain ⟨G,eq,one,sg,_,miss,Y,cy,dy,D,sd,sub⟩ :=
    compact_embed_away L sl (fun _ _ => inside _) (by omega) (by omega) F c
      (fun _ => inside _) isCompact_Icc (isCompact_singleton.insert _).isClosed ck T ot ct sm imm inj
  have small : Icc (-1:ℝ) 1 ⊆ Icc (-2) 2 := Icc_subset_Icc (by norm_num) (by norm_num)
  obtain ⟨u⟩ := ‹Nonempty X›
  refine ⟨⟨G,(eq (by simp : (-1:ℝ) ∈ ({-1,1} : Set ℝ))).trans fx,
    (eq (by simp : (1:ℝ) ∈ ({-1,1} : Set ℝ))).trans fz,one.mono small,
    fun t ht => (sg t (small ht)).1,fun t ht => (sg t ⟨ht.1.le,ht.2.le⟩).1.contMDiffWithinAt,
    fun t ht => (sg t (small ht)).2,?_⟩,?_,Y,cy,dy.trans dr,D,sd,sub⟩
  · intro t ht h hs
    obtain ⟨i,hi⟩ := a.surjective ⟨G t,hs⟩
    exact miss t h (small ht) i.succ u (congrArg Subtype.val hi.symm)
  · rintro t ht h ⟨v,hv⟩
    exact miss t h (small ht) 0 v hv.symm

theorem source_arcs [ConnectedSpace P] (cl : ClosedSpace P) (dim : 3 ≤ P.dim)
    (x z y w : P) (ne : x ≠ z) (ne' : y ≠ w) (S : Set P) (fin : S.Finite) :
    ∃ (A : SourceArc x z S) (B : SourceArc y w S),
      Disjoint ({x,z} : Set P) {y,w} →
      Disjoint (A.γ '' Icc (-1) 1) (B.γ '' Icc (-1) 1) := by
  obtain ⟨X,nx,⟨cx,_⟩,dx⟩ := compact_parameter 1
  obtain ⟨A,_,Y,⟨cy,_⟩,dy,D,sd,sub⟩ := source_arc cl dim x z ne
    (insert y (insert w S)) ((fin.insert w).insert y) dx (fun _ => x) contMDiff_const
  obtain ⟨u,_⟩ := sub (mem_range_self (f:=A.γ) 0)
  haveI : Nonempty Y := ⟨u⟩
  obtain ⟨B,miss,_⟩ := source_arc cl dim y w ne' S fin dy D sd
  refine ⟨⟨A.γ,A.start,A.finish,A.one,A.smooth,A.extension,A.regular,
    fun t ht h hs => A.avoid t ht h (Or.inr (Or.inr hs))⟩,B,?_⟩
  intro sep
  apply disjoint_left.mpr
  rintro _ ⟨t,ht,rfl⟩ ⟨s,hs,e⟩
  change B.γ s = A.γ t at e
  by_cases h : s ∈ ({-1,1} : Set ℝ)
  · have m : A.γ t ∈ ({y,w} : Set P) := by
      rw [← e]
      simp only [mem_insert_iff,mem_singleton_iff] at h
      rcases h with rfl|rfl <;> simp [B.start,B.finish]
    by_cases k : t ∈ ({-1,1} : Set ℝ)
    · apply disjoint_left.mp sep _ m
      simp only [mem_insert_iff,mem_singleton_iff] at k
      rcases k with rfl|rfl <;> simp [A.start,A.finish]
    · apply A.avoid t ht k; simp only [mem_insert_iff,mem_singleton_iff] at m ⊢; tauto
  · exact miss s hs h (sub ⟨t,e.symm⟩)


def SourceArc.path {x z : P} {S : Set P} (A : SourceArc x z S) : Path x z where
  toFun s := A.γ (2*s.val-1)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have h : 2*s.val-1 ∈ Icc (-1:ℝ) 1 := by
      constructor <;> linarith [s.property.1,s.property.2]
    exact (A.smooth _ h).continuousAt.comp (f:=fun t : unitInterval => 2*t.val-1) (show ContinuousAt
      (fun t : unitInterval => 2*t.val-1) s by fun_prop)
  source' := by simpa using A.start
  target' := by norm_num; exact A.finish

def forbidden (f : Family P b n) : Set P := Prod.snd '' (value f ⁻¹' crossings f)

theorem selected_arcs [ConnectedSpace P] (cl : ClosedSpace P) (dim : 3 ≤ P.dim)
    (hg : General h f) (hv : Vanishing h o u f) {x y z w : P} {a : Pi1 M b}
    (ne : (i,x) ≠ (j,y)) (ne' : (i,z) ≠ (j,w))
    (diff : baseMap (f i) x ≠ baseMap (f i) z)
    (hx : prepend a (f j y) = f i x) (hz : prepend a (f j w) = f i z) :
    ∃ (A : SourceArc x z (forbidden f)) (B : SourceArc y w (forbidden f)),
      Disjoint ((fun t => (i,A.γ t)) '' Icc (-1) 1) ((fun t => (j,B.γ t)) '' Icc (-1) 1) := by
  have e : baseMap (f j) y = baseMap (f i) x := by have k := congrArg down hx; exact k
  have d : baseMap (f j) w = baseMap (f i) z := by have k := congrArg down hz; exact k
  have xz : x ≠ z := fun p => diff (congrArg _ p)
  have yw : y ≠ w := fun p => diff (e.symm.trans ((congrArg (baseMap (f j)) p).trans d))
  obtain ⟨A,B,dis⟩ := source_arcs cl dim x z y w xz yw (forbidden f)
    ((finite_double_preimages hg hv).image _)
  refine ⟨A,B,disjoint_left.mpr ?_⟩
  rintro _ ⟨t,ht,rfl⟩ ⟨s,hs,eq⟩
  obtain ⟨rfl,he⟩ := Prod.mk.inj eq
  have sep : Disjoint ({x,z} : Set P) {y,w} := by
    apply disjoint_left.mpr
    simp only [mem_insert_iff,mem_singleton_iff]
    rintro p (rfl|rfl) (rfl|rfl)
    · exact ne rfl
    · exact diff d
    · exact diff e.symm
    · exact ne' rfl
  exact disjoint_left.mp (dis sep) ⟨t,ht,rfl⟩ ⟨s,hs,he⟩


def SourceArc.trace {x z : P} {S : Set P} (A : SourceArc x z S) :=
  A.γ '' Icc (-1) 1

theorem SourceArc.compact_trace {x z : P} {S : Set P} (A : SourceArc x z S) :
    IsCompact A.trace :=
  isCompact_Icc.image_of_continuousOn (fun t ht =>
    (A.smooth t ht).continuousAt.continuousWithinAt)

theorem SourceArc.only_ends {x z : P} {S : Set P} (A : SourceArc x z S)
    {p : P} (h : p ∈ A.trace) (s : p ∈ S) : p = x ∨ p = z := by
  obtain ⟨t,ht,rfl⟩ := h
  have e : t ∈ ({-1,1} : Set ℝ) := Classical.byContradiction fun k => A.avoid t ht k s
  simp only [mem_insert_iff,mem_singleton_iff] at e
  rcases e with rfl|rfl
  · exact Or.inl A.start
  · exact Or.inr A.finish

theorem SourceArc.open_patch {x z : P} (A : SourceArc x z (forbidden f))
    {V : Frames P M n} (hr : Regular f V) (cl : ClosedSpace P)
    (diff : baseMap (f i) x ≠ baseMap (f i) z) :
    ∃ U : Set P, IsOpen U ∧ A.trace ⊆ U ∧ InjOn (baseMap (f i)) U := by
  have one : InjOn (baseMap (f i)) A.trace := by
    intro p hp q hq e
    by_contra ne
    have c : baseMap (f i) p ∈ crossings f :=
      ⟨(i,p),(i,q),fun h => ne (congrArg Prod.snd h),rfl,e.symm⟩
    have a := A.only_ends hp (show p ∈ forbidden f from ⟨(i,p),c,rfl⟩)
    have b' := A.only_ends hq (show q ∈ forbidden f from
      ⟨(i,q),show baseMap (f i) q ∈ crossings f by rw [← e]; exact c,rfl⟩)
    rcases a with rfl|rfl <;> rcases b' with rfl|rfl <;> first
      | exact ne rfl
      | exact diff e
      | exact diff e.symm
  apply injectiveNearCompact A.compact_trace one (fun _ _ => (hr i).2.1.1.continuous.continuousAt)
  intro p _
  apply Intersections.immersionInj _ (hr i).2.1
  rw [P.model.isInteriorPoint_iff_not_isBoundaryPoint]
  change p ∉ P.model.boundary P
  rw [cl.2]; simp


/-- Every source point over the first arc belongs either to that arc
or to the two paired endpoints of the other arc. -/
theorem SourceArc.preimages {x z y w : P} (A : SourceArc x z (forbidden f))
    (hg : General h f) (ne : (i,x) ≠ (j,y)) (ne' : (i,z) ≠ (j,w))
    (e : baseMap (f j) y = baseMap (f i) x) (d : baseMap (f j) w = baseMap (f i) z)
    {r : Fin n × P} (hr : value f r ∈ baseMap (f i) '' A.trace) :
    r ∈ Prod.mk i '' A.trace ∨ r = (j,y) ∨ r = (j,w) := by
  obtain ⟨p,hp,ep⟩ := hr
  by_cases rp : r = (i,p)
  · exact Or.inl ⟨p,hp,rp.symm⟩
  have cp : value f (i,p) ∈ crossings f := ⟨(i,p),r,(Ne.symm rp),rfl,ep.symm⟩
  rcases A.only_ends hp (show p ∈ forbidden f from ⟨(i,p),cp,rfl⟩) with rfl|rfl
  · exact Or.inr (Or.inl (((hg.2 (i,p) (j,y) r e.symm ep).resolve_left ne).resolve_left (Ne.symm rp)).symm)
  · exact Or.inr (Or.inr (((hg.2 (i,p) (j,w) r d.symm ep).resolve_left ne').resolve_left (Ne.symm rp)).symm)

theorem SourceArc.ends {x z : P} {S : Set P} (A : SourceArc x z S) :
    x ∈ A.trace ∧ z ∈ A.trace :=
  ⟨⟨-1,by norm_num,A.start⟩,⟨1,by norm_num,A.finish⟩⟩

/-- The entire loop is separated from the image of the complement
of any given open neighborhoods of its source arcs. -/
theorem isolate_loop [CompactSpace P] {V : Frames P M n}
    {x z y w : P} (A : SourceArc x z (forbidden f)) (B : SourceArc y w (forbidden f))
    (hr : Regular f V) (hg : General h f) (ne : (i,x) ≠ (j,y)) (ne' : (i,z) ≠ (j,w))
    (e : baseMap (f j) y = baseMap (f i) x) (d : baseMap (f j) w = baseMap (f i) z)
    {U : Set (Fin n × P)} (ou : IsOpen U) (au : Prod.mk i '' A.trace ⊆ U)
    (bu : Prod.mk j '' B.trace ⊆ U) :
    ∃ W : Set M, IsOpen W ∧ baseMap (f i) '' A.trace ⊆ W ∧
      baseMap (f j) '' B.trace ⊆ W ∧ ∀ r, value f r ∈ W → r ∈ U := by
  have cv : Continuous (value f) :=
    continuous_prod_of_discrete_left.mpr (fun i => (hr i).2.1.1.continuous)
  refine ⟨(value f '' Uᶜ)ᶜ,(ou.isClosed_compl.isCompact.image cv).isClosed.isOpen_compl,
    ?_,?_,fun r h => Classical.byContradiction fun p => h ⟨r,p,rfl⟩⟩
  · rintro _ hm ⟨r,hu,rfl⟩
    apply hu
    rcases A.preimages hg ne ne' e d hm with q|rfl|rfl
    · exact au q
    · exact bu ⟨_,B.ends.1,rfl⟩
    · exact bu ⟨_,B.ends.2,rfl⟩
  · rintro _ hm ⟨r,hu,rfl⟩
    apply hu
    rcases B.preimages hg ne.symm ne'.symm e.symm d.symm hm with q|rfl|rfl
    · exact bu q
    · exact au ⟨_,A.ends.1,rfl⟩
    · exact au ⟨_,A.ends.2,rfl⟩


/-- A parametrized branch together with its actual open source patch.
The larger neighborhood N also accounts for limit points of the image. -/
private structure Branch {x z : P} (α : SourceArc x z (forbidden f)) (i : Fin n)
    (N : Set (Fin n × P)) where
  A : Sheet M (P.dim - 1)
  φ : Strip (P.dim - 1) → P
  chart : Patch P φ A.U
  center : ∀ t ∈ Icc (-1:ℝ) 1, φ (t,0) = α.γ t
  expr : EqOn A.f (baseMap (f i) ∘ φ) A.U
  U : Set (Fin n × P)
  op : IsOpen U
  sub : U ⊆ N
  trace : Prod.mk i '' α.trace ⊆ U
  inj : InjOn (value f) U
  image : value f '' U = A.points
  limit : closure A.points ⊆ value f '' N

private theorem SourceArc.branch {x z : P} (α : SourceArc x z (forbidden f))
    {V : Frames P M n} (hr : Regular f V) (cl : ClosedSpace P)
    (hk : 3 ≤ P.dim) (hd : P.dim + P.dim = M.dim)
    (diff : baseMap (f i) x ≠ baseMap (f i) z)
    {N : Set (Fin n × P)} (on' : IsOpen N) (an : Prod.mk i '' α.trace ⊆ N) :
    Nonempty (Branch α i N) := by
  have : CompactSpace P := cl.1
  obtain ⟨R,ro,ar,one⟩ := α.open_patch hr cl diff
  let T := R ∩ Prod.mk i ⁻¹' N
  have ot : IsOpen T := ro.inter (on'.preimage (continuous_const.prodMk continuous_id))
  have at' : α.trace ⊆ T := fun p hp => ⟨ar hp,an ⟨p,hp,rfl⟩⟩
  obtain ⟨A,φ,patch,center,expr,op,sub⟩ := MiddleStrips.sourceStrip P M cl hk hd.symm b
    (f i) (hr i).1 (hr i).2.1 α.γ α.extension α.one α.regular T ot at'
    (one.mono inter_subset_left)
  let L := φ '' A.U
  let U := ({i} : Set (Fin n)) ×ˢ L
  have le (p) (hp : p ∈ L) : p ∈ T := sub (subset_closure hp)
  have im : value f '' U = A.points := by
    ext m
    constructor
    · rintro ⟨⟨l,p⟩,⟨hl,⟨q,hq,rfl⟩⟩,rfl⟩
      change l = i at hl
      subst l
      exact ⟨q,hq,expr hq⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨(i,φ q),⟨rfl,⟨q,hq,rfl⟩⟩,(expr hq).symm⟩
  refine ⟨⟨A,φ,patch,center,expr,U,(isOpen_discrete _).prod op,?_,?_,?_,im,?_⟩⟩
  · rintro ⟨l,p⟩ ⟨hl,hp⟩
    change l = i at hl
    subst l
    exact (le p hp).2
  · rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨rfl,⟨(t,0),A.contains t ht,center t ht⟩⟩
  · rintro ⟨l,p⟩ ⟨hl,hp⟩ ⟨m,q⟩ ⟨hm,hq⟩ e
    change l = i at hl
    change m = i at hm
    subst l m
    exact Prod.ext rfl (one (le p hp).1 (le q hq).1 e)
  · have incl : A.points ⊆ baseMap (f i) '' closure L := by
      rintro _ ⟨q,hq,rfl⟩
      exact ⟨φ q,subset_closure (mem_image_of_mem φ hq),(expr hq).symm⟩
    have hc : IsClosed (baseMap (f i) '' closure L) :=
      (isClosed_closure.isCompact.image (hr i).2.1.1.continuous).isClosed
    refine (closure_minimal incl hc).trans ?_
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨(i,p),(sub hp).2,rfl⟩

namespace Branch

variable {x z : P} {α : SourceArc x z (forbidden f)} {N : Set (Fin n × P)}
  (D : Branch α i N)

private theorem along (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
    D.A.f (t,0) = baseMap (f i) (α.γ t) :=
  (D.expr (D.A.contains t ht)).trans (congrArg (baseMap (f i)) (D.center t ht))

private theorem inside {V : Frames P M n} (hr : Regular f V) :
    D.A.points ⊆ M.model.interior M := by
  rw [← D.image]
  rintro _ ⟨⟨l,p⟩,_,rfl⟩
  exact (hr l).1 (mem_range_self p)

/-- Any contact of the central arc with the other closed patch has a
distinct preimage. The choice of the arc confines this to its endpoints. -/
private theorem corners {y w : P} {β : SourceArc y w (forbidden f)}
    {T : Set (Fin n × P)} (F : Branch β j T) (sep : Disjoint N T)
    (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) (hm : D.A.f (t,0) ∈ closure F.A.points) :
    t ∈ ({-1,1} : Set ℝ) := by
  obtain ⟨r,hr,eq⟩ := F.limit hm
  have hn : (i,α.γ t) ∈ N := D.sub (D.trace ⟨_,⟨t,ht,rfl⟩,rfl⟩)
  have ne : (i,α.γ t) ≠ r := fun e => disjoint_left.mp sep (e ▸ hn) hr
  by_contra h
  apply α.avoid t ht h
  exact ⟨(i,α.γ t),⟨(i,α.γ t),r,ne,rfl,eq.trans (D.along t ht)⟩,rfl⟩

end Branch


/-- Removal of labelled middle intersections (TOP-08 4.A7). The source
patches live in the disjoint union even when both arcs lie on one sphere. -/
theorem removeIntersections : removal := by
  apply removal_of_disks
  intro M P _ _ b h o u hk cl n f V hr hg hv i j x y z w a _ ne ne' diff hx hz sg
  have : CompactSpace P := cl.1
  have e : baseMap (f j) y = baseMap (f i) x := by
    have k := congrArg down hx
    exact k
  have d : baseMap (f j) w = baseMap (f i) z := by
    have k := congrArg down hz
    exact k
  have diff' : baseMap (f j) y ≠ baseMap (f j) w :=
    fun p => diff (e.symm.trans (p.trans d))
  obtain ⟨α,β,sep⟩ := selected_arcs cl hk hg hv ne ne' diff hx hz
  have ds : Disjoint (Prod.mk i '' α.trace) (Prod.mk j '' β.trace) := by
    unfold SourceArc.trace
    rw [image_image,image_image]
    exact sep
  obtain ⟨N,T,on',ot,an,bt,nt⟩ := normal_separation
    (α.compact_trace.image (continuous_const.prodMk continuous_id)).isClosed
    (β.compact_trace.image (continuous_const.prodMk continuous_id)).isClosed ds
  obtain ⟨D⟩ := α.branch hr cl hk h diff on' an
  obtain ⟨F⟩ := β.branch hr cl hk h diff' ot bt
  have ll : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have rr : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have dx : D.φ (-1,0) = x := (D.center _ ll).trans α.start
  have dz : D.φ (1,0) = z := (D.center _ rr).trans α.finish
  have fy : F.φ (-1,0) = y := (F.center _ ll).trans β.start
  have fw : F.φ (1,0) = w := (F.center _ rr).trans β.finish
  have ends (t : ℝ) (ht : t ∈ ({-1,1} : Set ℝ)) :
      baseMap (f i) (D.φ (t,0)) = baseMap (f j) (F.φ (t,0)) := by
    simp only [mem_insert_iff,mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · rw [dx,fy,e]
    · rw [dz,fw,d]
  have opp : Opposite D.A F.A := by
    refine MiddleFrames.opposite M P b h o u hk cl (f i) (f j)
      (hr i).1 (hr i).2.1 (hr j).1 (hr j).2.1 D.A F.A D.φ F.φ
      D.chart F.chart D.expr F.expr ends ?_ ?_
    · intro t ht
      simp only [mem_insert_iff,mem_singleton_iff] at ht
      rcases ht with rfl|rfl
      · rw [dx,fy]
        exact hg.1 (i,x) (j,y) ne e.symm
      · rw [dz,fw]
        exact hg.1 (i,z) (j,w) ne' d.symm
    · rw [dz,fw,dx,fy]
      exact sg
  have joint (t : ℝ) (ht : t ∈ ({-1,1} : Set ℝ)) : D.A.f (t,0) = F.A.f (t,0) := by
    have ht' : t ∈ Icc (-1:ℝ) 1 := by
      simp only [mem_insert_iff,mem_singleton_iff] at ht
      exact ht.elim (fun p => p.symm ▸ ll) (fun p => p.symm ▸ rr)
    exact (D.expr (D.A.contains t ht')).trans
      ((ends t ht).trans (F.expr (F.A.contains t ht')).symm)
  obtain ⟨W,ow,aw,bw,cover⟩ := isolate_loop α β hr hg ne ne' e d (D.op.union F.op)
    (D.trace.trans subset_union_left) (F.trace.trans subset_union_right)
  obtain ⟨H,O,C,op,co,closed,sub,sm,imm,one,inside,first,second⟩ :=
    MiddleCollar.collar hk h.symm D.A F.A (D.inside hr) (F.inside hr) joint opp
      (fun t ht q => q.elim (D.corners F nt t ht) (F.corners D nt.symm t ht)) W ow
      (fun t ht => ⟨aw ⟨_,⟨t,ht,rfl⟩,(D.along t ht).symm⟩,
        bw ⟨_,⟨t,ht,rfl⟩,(F.along t ht).symm⟩⟩)
  have it (s : unitInterval) : 2*s.val-1 ∈ Icc (-1:ℝ) 1 := by
    constructor <;> linarith [s.property.1,s.property.2]
  exact disk_of_rim hr h hk hx hz α.path β.path op co closed sub sm imm one
    (fun s => (first.along _ (it s)).1.trans (D.along _ (it s)))
    (fun s => (second.along _ (it s)).1.trans (F.along _ (it s)))
    D.op F.op (nt.mono D.sub F.sub) D.inj F.inj D.image F.image first second opp
    (fun r m => cover r (inside m).1)

end CompactDomain
end IndexGeometry.TOP08.Middle
