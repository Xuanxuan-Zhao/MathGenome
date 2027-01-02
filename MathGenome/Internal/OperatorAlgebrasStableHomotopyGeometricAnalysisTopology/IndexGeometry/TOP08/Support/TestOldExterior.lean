import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideMorse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TestOldExterior
import Mathlib.Topology.Subpath
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
noncomputable section
namespace IndexGeometry.TOP08.TestOldExterior
open JointTopology HandleData MorseData SideMorse TestSphere Set Filter Topology Metric
universe u
set_option backward.isDefEq.respectTransparency false

section Paths
variable {X : Type u} [TopologicalSpace X] {x y z : X} {U D : Set X}

private theorem inside {p : Path x y} {q : Path y z}
    (hp : range p ⊆ U) (hq : range q ⊆ U) : range (p.trans q) ⊆ U := by
  rw [Path.trans_range]
  exact union_subset hp hq

private def Lifted (U : Set X) (p : Path x y) :=
  ∃ q : Path x y, range q ⊆ U ∧ p.Homotopic q

private def Pending (U D : Set X) (p : Path x y) :=
  Lifted U p ∨ ∃ (z : X) (q : Path x z) (r : Path z y),
    range q ⊆ U ∧ range r ⊆ D ∧ p.Homotopic (q.trans r)

private theorem finish {p : Path x y} (hp : Pending U D p) (hy : y ∈ U)
    (conn : IsPathConnected (U ∩ D))
    (simple : ∀ {x y : X} (q r : Path x y), range q ⊆ D → range r ⊆ D → q.Homotopic r) :
    Lifted U p := by
  rcases hp with h|⟨z,q,r,hq,hr,e⟩
  · exact h
  obtain ⟨s,hs⟩ := conn.joinedIn z ⟨hq ⟨1,q.target⟩,hr ⟨0,r.source⟩⟩ y ⟨hy,hr ⟨1,r.target⟩⟩
  exact ⟨q.trans s,inside hq (range_subset_iff.mpr fun t => (hs t).1),
    e.trans ((Path.Homotopic.refl q).hcomp (simple r s hr
      (range_subset_iff.mpr fun t => (hs t).2)))⟩

private theorem detour (ou : IsOpen U) (od : IsOpen D)
    (conn : IsPathConnected (U ∩ D))
    (simple : ∀ {x y : X} (q r : Path x y), range q ⊆ D → range r ⊆ D → q.Homotopic r)
    (p : Path x y) (hx : x ∈ U) (hy : y ∈ U) (hp : range p ⊆ U ∪ D) :
    Lifted U p := by
  let cover : Bool → Set unitInterval := fun i => p ⁻¹' (if i then U else D)
  have op (i) : IsOpen (cover i) := by
    cases i
    · exact od.preimage p.continuous
    · exact ou.preimage p.continuous
  have all : univ ⊆ ⋃ i, cover i := by
    intro t _
    rcases hp (mem_range_self t) with h|h
    · exact mem_iUnion.mpr ⟨true,h⟩
    · exact mem_iUnion.mpr ⟨false,h⟩
  obtain ⟨t,t0,mono,⟨N,last⟩,step⟩ := exists_monotone_Icc_subset_open_cover_unitInterval op all
  have run (n : ℕ) : Pending U D (p.subpath 0 (t n)) := by
    induction n with
    | zero =>
      rw [t0,Path.subpath_self]
      exact .inl ⟨_,range_subset_iff.mpr (fun _ => p.source.symm ▸ hx : ∀ _ : unitInterval, p 0 ∈ U),
        Path.Homotopic.refl _⟩
    | succ n ih =>
      obtain ⟨i,hi⟩ := step n
      have seg : range (p.subpath (t n) (t (n+1))) ⊆ if i then U else D := by
        rw [Path.range_subpath_of_le p _ _ (mono (Nat.le_succ n))]
        exact image_subset_iff.mpr hi
      have e := (Path.Homotopic.subpath_trans_subpath p 0 (t n) (t (n+1))).symm
      cases i with
      | true =>
        change range _ ⊆ U at seg
        obtain ⟨q,hq,e'⟩ := finish ih (seg ⟨0,(p.subpath _ _).source⟩) conn simple
        exact .inl ⟨_,inside hq seg,e.trans (e'.hcomp (.refl _))⟩
      | false =>
        change range _ ⊆ D at seg
        rcases ih with ⟨q,hq,e'⟩|⟨z,q,r,hq,hr,e'⟩
        · exact .inr ⟨_,q,_,hq,seg,e.trans (e'.hcomp (.refl _))⟩
        exact .inr ⟨z,q,_,hq,inside hr seg,
          e.trans ((e'.hcomp (.refl _)).trans (.trans_assoc _ _ _))⟩
  have h := run N
  rw [last N le_rfl,Path.subpath_zero_one] at h
  obtain ⟨q,hq,e⟩ := finish h (p.target.symm ▸ hy) conn simple
  exact ⟨q.cast p.source.symm p.target.symm,hq,e.pathCast p.source.symm p.target.symm⟩

private def Good (S : Set X) : Prop :=
  S.Nonempty ∧ ∀ {x y : X}, x ∈ S → y ∈ S → ∀ p : Path x y, Lifted S p

private theorem remove (h : Good U) (ou : IsOpen U) (S : Set X) (cl : IsClosed S)
    (od : IsOpen D) (sub : D ⊆ U) (inc : S ⊆ D) (conn : IsPathConnected (D \ S))
    (simple : ∀ {x y : X} (q r : Path x y), range q ⊆ D → range r ⊆ D → q.Homotopic r) :
    Good (U \ S) := by
  refine ⟨conn.nonempty.mono (sdiff_subset_sdiff_left sub),?_⟩
  intro x y hx hy p
  obtain ⟨q,hq,e⟩ := h.2 hx.1 hy.1 p
  have eq : (U \ S) ∩ D = D \ S := by grind
  obtain ⟨r,hr,f⟩ := detour (ou.sdiff cl) od (eq.symm ▸ conn) simple q hx hy
    (hq.trans (by grind))
  exact ⟨r,hr,e.trans f⟩

private def restrictPath (p : Path x y) (hx : x ∈ U) (hy : y ∈ U) (h : range p ⊆ U) :
    Path (⟨x,hx⟩ : U) ⟨y,hy⟩ where
  toFun t := ⟨p t,h (mem_range_self _)⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

end Paths

open Simultaneous Simultaneous.Avoidance
attribute [local instance] JointTopology.Surgery.Radial.sphereCompact JointTopology.Surgery.Radial.ballCompact

section Balls
variable {X : Type u} [TopologicalSpace X] {j : ℕ} {R : ℝ}

private theorem shell (hj : 1 < j) (hr : 1 < R)
    (f : ball (0 : V j) R → X) (hf : IsOpenEmbedding f) :
    IsPathConnected (range f \ range (fun z : Disk j =>
      f ⟨z.val,mem_ball_zero_iff.mpr (z.property.trans_lt hr)⟩)) := by
  let S := sphere (0 : V j) 1
  have hs : IsPathConnected S := isPathConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by simpa [V] using hj)) _ zero_le_one
  let := isPathConnected_iff_pathConnectedSpace.mp hs
  let := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioo (𝕜 := ℝ) (1:ℝ) R).isPathConnected (Set.nonempty_Ioo.mpr hr))
  have norm (p : S × Ioo (1:ℝ) R) : ‖p.2.val • p.1.val‖ = p.2.val := by
    rw [norm_smul,mem_sphere_zero_iff_norm.mp p.1.property,Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans p.2.property.1),mul_one]
  let g : S × Ioo (1:ℝ) R → ball (0 : V j) R := fun p =>
    ⟨p.2.val • p.1.val,mem_ball_zero_iff.mpr ((norm p).trans_lt p.2.property.2)⟩
  suffices range f \ range (fun z : Disk j =>
      f ⟨z.val,mem_ball_zero_iff.mpr (z.property.trans_lt hr)⟩) = range (f ∘ g) by
    rw [this]
    exact isPathConnected_range (hf.continuous.comp (by unfold g; fun_prop))
  ext x
  constructor
  · rintro ⟨⟨v,rfl⟩,out⟩
    have big : 1 < ‖v.val‖ := lt_of_not_ge fun h => out ⟨⟨v.val,h⟩,rfl⟩
    have pos := zero_lt_one.trans big
    let z : S := ⟨‖v.val‖⁻¹ • v.val,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne'])⟩
    refine ⟨(z,⟨‖v.val‖,big,mem_ball_zero_iff.mp v.property⟩),congrArg f (Subtype.ext ?_)⟩
    exact smul_inv_smul₀ pos.ne' _
  rintro ⟨p,rfl⟩
  refine ⟨mem_range_self _,?_⟩
  rintro ⟨z,h⟩
  have e : z.val = p.2.val • p.1.val := congrArg Subtype.val (hf.injective h)
  exact p.2.property.1.not_ge ((norm p).symm.trans_le (e ▸ z.property : ‖p.2.val • p.1.val‖ ≤ 1))

private theorem simpleBall (hr : 1 < R)
    (f : ball (0 : V j) R → X) (hf : IsOpenEmbedding f)
    {x y : X} (q r : Path x y) (hq : range q ⊆ range f) (hr' : range r ⊆ range f) :
    q.Homotopic r := by
  let := (convex_ball (0 : V j) R).contractibleSpace
    ⟨0,mem_ball_self (zero_lt_one.trans hr)⟩
  let := hf.isEmbedding.toHomeomorph.symm.contractibleSpace
  have hx := hq ⟨0,q.source⟩
  have hy := hq ⟨1,q.target⟩
  exact (SimplyConnectedSpace.paths_homotopic (restrictPath q hx hy hq)
    (restrictPath r hx hy hr')).map (⟨Subtype.val,continuous_subtype_val⟩ : C(range f,X))

private theorem signs : ∃ a b : HandleData.Sphere 1, a ≠ b ∧ ∀ z, z = a ∨ z = b := by
  let a : HandleData.Sphere 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let b : HandleData.Sphere 1 := ⟨-a.val, by rw [norm_neg,a.property]⟩
  refine ⟨a,b,fun e => ?_,fun z => ?_⟩
  · have h := congrArg (fun p : HandleData.Sphere 1 => p.val 0) e
    norm_num [b,a] at h
  have hz : |z.val 0| = 1 := by
    apply (abs_eq zero_le_one).mpr
    simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs] using z.property
  rcases (abs_eq zero_le_one).mp hz with h|h
  · left
    apply Subtype.ext
    ext i
    fin_cases i
    simpa [a] using h
  right
  apply Subtype.ext
  ext i
  fin_cases i
  simpa [b,a] using h

private theorem removeTube [T2Space X] (hj : 1 < j) (hr : 1 < R)
    (f : Tube 1 j R → X) (hf : IsOpenEmbedding f) {U : Set X}
    (ou : IsOpen U) (h : Good U) (sub : range f ⊆ U) :
    Good (U \ range (f ∘ includeWall hr)) := by
  obtain ⟨a,b,ne,pair⟩ := signs
  let : Finite (HandleData.Sphere 1) :=
    Set.finite_univ_iff.mp ((Set.toFinite ({a,b} : Set (HandleData.Sphere 1))).subset
      (by intro z _; simpa using pair z))
  let : DiscreteTopology (HandleData.Sphere 1) := inferInstance
  let g (s : HandleData.Sphere 1) (v : ball (0 : V j) R) := f (s,v)
  let w (s : HandleData.Sphere 1) (v : Disk j) := f (includeWall hr (s,v))
  have emb (s) : IsOpenEmbedding (g s) := by
    refine hf.comp (f := fun v : ball (0 : V j) R => (s,v)) ?_
    refine ⟨IsEmbedding.of_comp (g := Prod.snd) (continuous_const.prodMk continuous_id)
      continuous_snd IsEmbedding.id,?_⟩
    rw [show range (fun v : ball (0 : V j) R => (s,v)) = Prod.fst ⁻¹' {s} by
      ext p
      constructor
      · rintro ⟨v,rfl⟩; rfl
      intro h
      exact ⟨p.2,Prod.ext (show s = p.1 from Eq.symm h) rfl⟩]
    exact (isOpen_discrete _).preimage continuous_fst
  have incl (s) : range (w s) ⊆ range (g s) := by
    rintro _ ⟨v,rfl⟩
    exact ⟨_,rfl⟩
  have cl (s) : IsClosed (range (w s)) := by
    apply IsCompact.isClosed
    apply isCompact_range
    exact hf.continuous.comp (by unfold includeWall; fun_prop :
      Continuous (fun v : Disk j => includeWall hr (s,v)))
  have sub' (s) : range (g s) ⊆ U := by rintro _ ⟨v,rfl⟩; exact sub (mem_range_self _)
  have ha := remove h ou _ (cl a) (emb a).isOpen_range (sub' a) (incl a)
    (shell hj hr _ (emb a)) (simpleBall hr _ (emb a))
  have sb : range (g b) ⊆ U \ range (w a) := by
    refine subset_inter (sub' b) ?_
    rintro _ ⟨v,rfl⟩ ⟨z,hz⟩
    exact ne (congrArg Prod.fst (hf.injective hz))
  have hb := remove ha (ou.sdiff (cl a)) _ (cl b) (emb b).isOpen_range sb (incl b)
    (shell hj hr _ (emb b)) (simpleBall hr _ (emb b))
  have eq : range (f ∘ includeWall hr) = range (w a) ∪ range (w b) := by
    ext x
    constructor
    · rintro ⟨⟨s,v⟩,rfl⟩
      rcases pair s with rfl|rfl
      · exact .inl ⟨v,rfl⟩
      · exact .inr ⟨v,rfl⟩
    rintro (⟨v,rfl⟩|⟨v,rfl⟩)
    · exact ⟨(a,v),rfl⟩
    · exact ⟨(b,v),rfl⟩
  rw [eq,← Set.sdiff_sdiff]
  exact hb
end Balls

variable {d : ℕ} {C : Region.{u} d} {H : Height C}
  {a b c : ℝ} {n j : ℕ} {g : Rel C} {A : Set (Sheet C 1 j)} {B : Set (Sheet C j 1)}

private theorem incoming (H : Height C) :
    ∃ e : C.A.X ≃ₜ level H.h 0, ∀ x, (e x).val = C.lo x := by
  have emb : IsEmbedding C.lo := by
    rw [show C.lo = C.left.j ∘ (fun x => (x,⟨0,le_rfl,C.left.pos⟩)) from
      funext fun x => (C.left.base x).symm]
    exact C.left.product.1.isEmbedding.comp
      (IsEmbedding.of_comp (g := Prod.fst) (continuous_id.prodMk continuous_const)
        continuous_fst IsEmbedding.id)
  rw [H.bottom]
  exact ⟨emb.toHomeomorph,fun x => rfl⟩

/-- Carry all marks to one interior regular slice where the wall extension
theorem applies. Its closed obstacle can encode any previously removed feet. -/
private theorem eraseMark (hd : 6 ≤ d+1) (M : Mark H 0 1)
    {l t r} (band : Band H l t r) (G : level H.h t ≃ₜ level H.h 0)
    (hg : Carries C _ _ G) (e : C.A.X ≃ₜ level H.h 0) (he : ∀ x, (e x).val = C.lo x)
    {U : Set C.A.X} (ou : IsOpen U) (good : Good U) (sub : C.lo ⁻¹' range M.w ⊆ U) :
    Good (U \ C.lo ⁻¹' range M.w) := by
  let := C.A.smooth.topologicalManifold.hausdorff
  let w : Wall 1 M.j → level H.h 0 := fun p => ⟨M.w p,M.sub (mem_range_self _)⟩
  have fr : Framed C _ w := ⟨IsEmbedding.subtypeVal.of_comp_iff.mp M.emb,M.test⟩
  have moved := hg.symm.2 w fr
  let E := G.trans e.symm
  have agree (p) : C.lo (E (G.symm (w p))) = M.w p := by
    rw [← he]
    simp [E,w]
  obtain ⟨K,cl,hk⟩ := IsEmbedding.subtypeVal.isInducing.isClosed_iff.mp
    (ou.isClosed_compl.preimage E.continuous)
  have ok (x : level H.h t) : x.val ∈ K ↔ E x ∉ U := Set.ext_iff.mp hk x
  obtain ⟨D,avoid⟩ := extendWall band (w := Subtype.val ∘ G.symm ∘ w) M.dim
    (IsEmbedding.subtypeVal.comp moved.1)
    (by rintro _ ⟨p,rfl⟩; exact (G.symm (w p)).property) moved.2 K cl
    (disjoint_left.mpr (by
      rintro _ ⟨p,rfl⟩ h
      exact (ok _).mp h (sub ⟨p,(agree p).symm⟩)))
  let f := E ∘ D.chart
  have onWall (p) : C.lo (f (includeWall D.large p)) = M.w p := by
    have eq : D.chart (includeWall D.large p) = G.symm (w p) := Subtype.ext (D.onWall p)
    exact (congrArg (C.lo ∘ E) eq).trans (agree p)
  have inj : Function.Injective C.lo := by
    intro x y h
    apply e.injective
    exact Subtype.ext ((he x).trans (h.trans (he y).symm))
  have eq : C.lo ⁻¹' range M.w = range (f ∘ includeWall D.large) := by
    ext x
    exact ⟨fun ⟨p,hp⟩ => ⟨p,inj ((onWall p).trans hp)⟩,by
      rintro ⟨p,rfl⟩; exact ⟨p,(onWall p).symm⟩⟩
  rw [eq]
  refine removeTube (by have := M.dim; omega) D.large f
    (E.isOpenEmbedding.comp D.product.1) ou good ?_
  rintro _ ⟨p,rfl⟩
  exact by_contra fun h => avoid _ (mem_range_self p) ((ok _).mpr h)

private theorem eraseFamily (hd : 6 ≤ d+1)
    {l t r} (band : Band H l t r) (G : level H.h t ≃ₜ level H.h 0)
    (hg : Carries C _ _ G) (e : C.A.X ≃ₜ level H.h 0) (he : ∀ x, (e x).val = C.lo x)
    {S} (L : Family H 0 1 S) {U : Set C.A.X} (ou : IsOpen U) (good : Good U)
    (sub : C.lo ⁻¹' S ⊆ U) : Good (U \ C.lo ⁻¹' S) := by
  induction L generalizing U with
  | one M => exact eraseMark hd M band G hg e he ou good sub
  | @join A B L R dis left right =>
    have cont : Continuous C.lo := by
      rw [show C.lo = Subtype.val ∘ e from funext fun x => (he x).symm]
      exact continuous_subtype_val.comp e.continuous
    rw [preimage_union,← Set.sdiff_sdiff]
    exact right (ou.sdiff (L.closed.preimage cont))
      (left ou good (fun _ h => sub (.inl h)))
      (fun _ h => ⟨sub (.inr h),fun z => disjoint_left.mp dis z h⟩)

/-- Discard the empty stages. The graph itself is unchanged, so the
batch domain theorem computes the exact missing set of the layer. -/
private theorem batchOrId (L : Layer H 1 j a b n g A B) :
    Batch H 1 a b n g ∨ (n = 0 ∧ b = a ∧ g = fun x y => x ∈ level H.h a ∧ x = y) := by
  induction L with
  | empty => exact .inr ⟨rfl,rfl,rfl⟩
  | one P => exact .inl (.single P)
  | @join a b c l m f h _ _ _ _ L R apart ih ik =>
    rcases ih with p|⟨rfl,rfl,rfl⟩
    · rcases ik with q|⟨rfl,rfl,rfl⟩
      · exact .inl (.join p q apart)
      have eq : (fun x z => ∃ y, f x y ∧ y ∈ level H.h c ∧ y = z) = f := by
        funext x z
        exact propext ⟨by rintro ⟨y,v,_,rfl⟩; exact v,
          fun v => ⟨z,v,((graphFacts p).1 _ _ v).2,rfl⟩⟩
      rw [eq]
      exact .inl p
    rcases ik with q|⟨rfl,rfl,rfl⟩
    · have eq : (fun x z => ∃ y, (x ∈ level H.h b ∧ x = y) ∧ h y z) = h := by
        funext x z
        exact propext ⟨by rintro ⟨y,⟨_,rfl⟩,v⟩; exact v,
          fun v => ⟨x,⟨((graphFacts q).1 _ _ v).1,rfl⟩,v⟩⟩
      rw [eq,Nat.zero_add]
      exact .inl q
    refine .inr ⟨rfl,rfl,?_⟩
    funext x z
    exact propext ⟨by rintro ⟨y,⟨v,rfl⟩,_,rfl⟩; exact ⟨v,rfl⟩,
      fun v => ⟨x,⟨v.1,rfl⟩,v⟩⟩

private theorem consequences {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    {S : Set X} (h : Good S) :
    PathConnectedSpace S ∧ ∀ x : S, Function.Surjective
      (FundamentalGroup.map (⟨Subtype.val,continuous_subtype_val⟩ : C(S,X)) x) := by
  constructor
  · refine ⟨h.1.to_subtype,fun x y => ?_⟩
    obtain ⟨q,hq,_⟩ := h.2 x.property y.property (PathConnectedSpace.somePath _ _)
    exact ⟨restrictPath q x.property y.property hq⟩
  intro x b
  obtain ⟨p,hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath b)
  obtain ⟨q,hq,e⟩ := h.2 x.property x.property p
  refine ⟨FundamentalGroup.fromPath (.mk (restrictPath q x.property x.property hq)),?_⟩
  have eq : Path.Homotopic.Quotient.mk q = FundamentalGroup.toPath b :=
    (Path.Homotopic.Quotient.eq.mpr e.symm).trans hp
  exact congrArg FundamentalGroup.fromPath eq

theorem exterior : exteriorType.{u} := by
  intro d r C H W hd ends _iso _F _chosen
  let := ends.2
  let := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace C.A.smooth.topologicalManifold
  let : PathConnectedSpace C.A.X := pathConnectedSpace_iff_connectedSpace.mpr ends.2
  have top : Good (univ : Set C.A.X) :=
    ⟨univ_nonempty,fun _ _ p => ⟨p,subset_univ _,.refl p⟩⟩
  have base (x) : C.lo x ∈ level H.h 0 := H.bottom.symm ▸ mem_range_self _
  apply consequences
  rcases batchOrId W.low with L|⟨_,_,eq⟩
  · obtain ⟨b,q,⟨P⟩⟩ := firstPiece L
    obtain ⟨t,pos,lt⟩ := exists_between (show (0:ℝ) < (0+b)/2 by linarith [P.interval.2.1])
    have tb : t < b := by linarith
    have reg := Exchange.regularSide P (le_refl 0) tb.le (fun h => lt.not_ge h.2)
    have bound := tb.trans_le P.interval.2.2
    obtain ⟨G,hg,_⟩ := transport H (le_refl 0) pos.le bound.le reg
    obtain ⟨l,s,⟨band⟩⟩ := bandExists H ⟨pos,bound⟩ (fun x hx =>
      reg x ⟨pos.le.trans (le_of_eq (Eq.symm hx)),le_of_eq hx⟩)
    obtain ⟨e,he⟩ := incoming H
    have good := eraseFamily hd band G hg e he (domainFamily L) isOpen_univ top (subset_univ _)
    have eq : {x | ∃ y, W.lower (C.lo x) y} = univ \ C.lo ⁻¹' missing H 0 W.lower := by
      ext x
      simp [missing,base x]
    rw [eq]
    exact good
  · have all : {x | ∃ y, W.lower (C.lo x) y} = univ := by
      exact eq_univ_of_forall fun x => ⟨C.lo x,by rw [eq]; exact ⟨base x,rfl⟩⟩
    rw [all]
    exact top

end IndexGeometry.TOP08.TestOldExterior
