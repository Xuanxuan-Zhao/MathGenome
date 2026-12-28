import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_10_A1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DFramedMove
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DPairArcs
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_4

noncomputable section
namespace JointTopology.ClosedPair
open SmoothManifolds ModelData RegularLevelData PairData DoubleData DiskCollar DiskFill
  FrameBoundary Filter Topology Set
open DWhitneyChart.Model (ProductSpace NormalBlock times region HasMarkedSheets NoOtherBranches disk)
open scoped ContDiff
open Module OrientationData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {m d : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
  {S : Manifold m a M} {T : Ambient m} {f F : M → World m} {x y : M}

/-- Express the differential at a fixed target point so that equality of germs
can be used without changing the tangent spaces. -/
private theorem action {z : World m}
    {A : TangentData.TangentSpace S x →ₗ[ℝ] TangentData.TangentSpace T z} (e : z = f x) :
    AtValue S T f x z A ↔
    ∀ (v : TangentData.TangentSpace S x) (b : TangentData.SmoothGerm T z) (k : TangentData.SmoothGerm S x)
      (r : World m → ℝ), Germ.ofFun r = b.val → Germ.ofFun (r ∘ f) = k.val →
      (A v).val b = v.val k := by
  subst z
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨rfl,h⟩⟩

private theorem at_congr (h : f =ᶠ[𝓝 x] F) {z : World m}
    {A : TangentData.TangentSpace S x →ₗ[ℝ] TangentData.TangentSpace T z} (ha : AtValue S T f x z A) :
    AtValue S T F x z A := by
  have e := ha.choose
  apply (action (e.trans h.eq_of_nhds)).mpr
  intro v b k r hr hk
  exact (action e).mp ha v b k r hr ((Germ.coe_eq.mpr (h.fun_comp r)).trans hk)

private theorem signs (h : f =ᶠ[𝓝 x] F) (k : f =ᶠ[𝓝 y] F)
    {o : DetData.SmoothOrientation S} {t : DetData.SmoothOrientation T} {s : ℝ}
    (hs : HasOrderedSign o t f x y s) : HasOrderedSign o t F x y s := by
  obtain ⟨dp,A,B,p,q,b,ha,hb,rest⟩ := hs
  refine ⟨⟨dp.1,h.eq_of_nhds.symm.trans (dp.2.trans k.eq_of_nhds)⟩,?_⟩
  let P (w : World m) : Prop := ∃ (A : TangentData.TangentSpace S x →ₗ[ℝ] TangentData.TangentSpace T w)
    (B : TangentData.TangentSpace S y →ₗ[ℝ] TangentData.TangentSpace T w)
    (p : Basis (Fin m) ℝ (TangentData.TangentSpace S x)) (q : Basis (Fin m) ℝ (TangentData.TangentSpace S y))
    (e : Basis (Fin (m+m)) ℝ (TangentData.TangentSpace T w)),
    AtValue S T F x w A ∧ AtValue S T F y w B ∧
    IsCompl (LinearMap.range A) (LinearMap.range B) ∧
    IsPositive (o.val x) (exteriorPower.ιMulti ℝ m p) ∧
    IsPositive (o.val y) (exteriorPower.ιMulti ℝ m q) ∧
    IsPositive (t.val w) (exteriorPower.ιMulti ℝ (m+m) e) ∧
    let E := e.reindex finSumFinEquiv.symm
    orderedSign (LinearMap.toMatrix p E A) (LinearMap.toMatrix q E B) = s
  change P (F x)
  rw [← h.eq_of_nhds]
  unfold P
  exact ⟨A,B,p,q,b,at_congr h ha,at_congr k hb,rest⟩

private theorem transverse (h : f =ᶠ[𝓝 x] F) (k : f =ᶠ[𝓝 y] F)
    (dp : DoublePair F x y) (ht : TransverseDouble S T f x y) : TransverseDouble S T F x y := by
  obtain ⟨_,A,B,ha,hb,rest⟩ := ht
  refine ⟨dp,?_⟩
  rw [← h.eq_of_nhds]
  exact ⟨A,B,at_congr h ha,at_congr k hb,rest⟩

private theorem uncast {n : ℕ} (e : m+m = n)
    (h : IsSmoothImmersion S (show Manifold n .euclidean (World m) from e ▸ T) f) :
    IsSmoothImmersion S T f := by subst n; exact h

section Frames
variable {S' : Manifold (d+1) a M} {L : Axis} {T' : Ambient (d+1)}
  {g h : SmoothMaps L S'} {U : Set Plane} {ψ : Plane → W d} {j : M → W d}

private theorem restrictCollar (c : Collar T' j g h U ψ) {O : Set Plane}
    (ho : IsOpen O) (lo : lens ⊆ O) (sub : O ⊆ U) : Collar T' j g h O ψ := by
  obtain ⟨_,_,sm,emb,inj,ca,cb,hits,corners⟩ := c
  exact ⟨ho,DDiskFill.rimLens.trans lo,sm.mono sub,emb.comp (IsEmbedding.inclusion sub),
    fun p m => inj p (sub m), fun t m => ca t (sub m),fun t m => cb t (sub m),
    fun p m => hits p (sub m),corners⟩

private theorem changeAlong {γ : ℝ → Plane} {A B : Plane → Columns d}
    (c : Continuous γ) {K : Set Plane} (mk : MapsTo γ (Icc 0 1) K)
    (eq : B =ᶠ[𝓝ˢ K] A) (ag : along T' j g γ ψ A) : along T' j g γ ψ B := by
  unfold along at *
  filter_upwards [ag,(c.tendsto_nhdsSet mk).eventually eq] with t ht e
  rw [e]
  exact ht

private theorem changeCorners {A B F G : Plane → Columns d}
    (ea : F =ᶠ[𝓝ˢ rim] A) (eb : G =ᶠ[𝓝ˢ (beta '' Icc 0 1)] B)
    {r : ℝ} (hr : r = 0 ∨ r = 1) (hc : cornerFrames j g h ψ A B r) :
    cornerFrames j g h ψ F G r := by
  obtain ⟨X,Y,hx,hy,ax,sm,bi,u,v,hu,hv,c⟩ := hc
  refine ⟨X,Y,hx,hy,ax,sm,bi,u,v,hu,hv,?_⟩
  have mr : r ∈ Icc (0:ℝ) 1 := by rcases hr with rfl|rfl <;> simp
  have cp : Continuous (planar r) := by unfold planar alpha beta height; fun_prop
  have e : planar r (r,r) = beta r := by simp [planar]
  have mb : planar r (r,r) ∈ beta '' Icc 0 1 := ⟨r,mr,e.symm⟩
  have t := cp.tendsto (r,r)
  filter_upwards [c,(tendsto_nhdsSet_of_tendsto_nhds (show planar r (r,r) ∈ rim from .inr mb) t).eventually ea,
    (tendsto_nhdsSet_of_tendsto_nhds mb t).eventually eb] with p hp ha hb
  dsimp only
  rw [ha,hb]
  exact hp
end Frames

/-- Two preimages over the disk force the two boundary arcs to coincide,
which happens only at the endpoints. Separate all other double values at once. -/
private theorem separateDisk {L : Axis} {g h : SmoothMaps L S} {U : Set Plane}
    {ψ : Plane → World m} (c : Collar T f g h U ψ) (lu : lens ⊆ U)
    (fin : (Bad f).Finite) :
    ∃ V Z : Set (World m), IsOpen V ∧ IsOpen Z ∧ ψ '' lens ⊆ V ∧
      (∀ x ∈ Bad f, f x ≠ f (arc g 0) → f x ≠ f (arc g 1) → f x ∈ Z) ∧ Disjoint V Z := by
  let K := {x ∈ Bad f | f x ≠ f (arc g 0) ∧ f x ≠ f (arc g 1)}
  have kc : IsClosed (f '' K) := ((fin.subset (show K ⊆ Bad f from fun _ h => h.1)).image f).isClosed
  obtain ⟨_,_,sm,_,_,ca,_,hits,_⟩ := c
  have dc := (DDiskFill.compactLens.image_of_continuousOn (sm.continuousOn.mono lu)).isClosed
  have dis : Disjoint (ψ '' lens) (f '' K) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p,hp,rfl⟩ ⟨x,⟨⟨y,n,eq⟩,n0,n1⟩,ex⟩
    have hx := hits p (lu hp) x ex.symm
    have hy := hits p (lu hp) y (ex.symm.trans eq)
    have both : p = alpha p.1 ∧ p = beta p.1 := by
      rcases hx with hx|hx <;> rcases hy with hy|hy
      · exact (n (hx.2.trans hy.2.symm)).elim
      · exact ⟨hx.1,hy.1⟩
      · exact ⟨hy.1,hx.1⟩
      · exact (n (hx.2.trans hy.2.symm)).elim
    have e : p.1 * (p.1 - 1) = 0 := congrArg Prod.snd (both.2.symm.trans both.1)
    have val := ex.trans ((congrArg ψ both.1).trans (ca p.1 (both.1 ▸ lu hp)).1)
    rcases mul_eq_zero.mp e with l|l
    · exact n0 (l ▸ val)
    · exact n1 ((sub_eq_zero.mp l) ▸ val)
  obtain ⟨V,Z,vo,zo,v,z,d⟩ := normal_separation dc kc dis
  exact ⟨V,Z,vo,zo,v,fun x hx n0 n1 => z ⟨x,⟨hx,n0,n1⟩,rfl⟩,d⟩

omit [TopologicalSpace M] in
private theorem fewer (ht : TripleFree f)
    (h : ∀ x y, DoublePair F x y → DoublePair f x y) : TripleFree F := by
  intro z
  by_cases hz : ∃ x, F x = z
  · obtain ⟨x,rfl⟩ := hz
    have sub : {p | F p = F x} ⊆ {p | f p = f x} := by
      intro p ep
      by_cases e : p = x
      · rw [e]; exact rfl
      exact (h p x ⟨e,ep⟩).2
    rcases ht (f x) with hs|⟨p,q,pq⟩
    · exact .inl (fun _ hx _ hy => hs (sub hx) (sub hy))
    · exact .inr ⟨p,q,fun y hy => pq y (sub hy)⟩
  exact .inl fun x hx => (hz ⟨x,hx⟩).elim

/-- The initial slice of every active trajectory also lies in the sweep neighborhood. -/
private theorem sweep {P Q : Set M} {e : OpenPartialHomeomorph (ProductSpace m) (World m)}
    {U : Set Plane} {g : ℝ → ℝ} {l r : ℝ} {V Z : Set (World m)}
    (marked : HasMarkedSheets S (FramedMove.twice T) f P Q e U g l r)
    (iso : NoOtherBranches f P Q e (region g l r))
    (vo : IsOpen V) (zo : IsOpen Z) (dis : Disjoint V Z)
    (sub : e '' (region g l r ×ˢ {(0,0)}) ⊆ V) :
    ∃ F : M → World m, IsSmoothImmersion S T F ∧
      (∀ x y, DoublePair F x y ↔ DoublePair f x y ∧ f x ≠ e (alpha l,0,0) ∧
        f x ≠ e (alpha r,0,0)) ∧ ∀ x, f x ∈ Z → F =ᶠ[𝓝 x] f := by
  obtain ⟨h,ρ,H,_,_,_,_,_,_,_,_,_,_,all,_,pairs,_⟩ :=
    WhitneyMove.move S (FramedMove.twice T) f P Q e U g l r marked iso V vo sub
  obtain ⟨imm,off,form,_⟩ := all 1 (by simp)
  refine ⟨H 1,uncast (two_mul m).symm imm,pairs,?_⟩
  obtain ⟨_,hf,_,_,_,_,⟨_,_,_,_,_,_,_,_,_,req⟩,_⟩ := marked
  intro x hx
  filter_upwards [(hf.1 x).1.preimage_mem_nhds (zo.mem_nhds hx)] with y hy
  by_cases yq : y ∈ Q
  · have fy : f y ∈ f '' Q := mem_image_of_mem f yq
    rw [req] at fy
    obtain ⟨⟨p,u,v⟩,⟨⟨t,ht,et⟩,hu,hv⟩,ey⟩ := fy
    change DWhitneyChart.Model.beta g t = p at et
    change u = 0 at hu
    subst p u
    have eq : f y = e (WhitneyMove.graph g t v) := ey.symm
    rw [form y yq t ht v hv eq,eq]
    by_cases a : h t = 0
    · simp [WhitneyMove.graph,DWhitneyChart.Model.beta,a]
    by_cases b : ρ v = 0
    · simp [WhitneyMove.graph,DWhitneyChart.Model.beta,b]
    have act := ((all 0 (by simp)).2.2.2 t (subset_tsupport h a) v (subset_tsupport ρ b)).2.1
    have mem : f y ∈ V := by
      rw [eq]
      simpa [WhitneyMove.graph,DWhitneyChart.Model.beta] using act
    exact (Set.disjoint_left.mp dis mem hy).elim
  exact off y yq

/-- Cancel two crossings of a closed immersion, preserving all surviving germs. -/
theorem cancel : cancelType := by
  intro m
  cases m with
  | zero => intro a M _ _ S T hS hm; omega
  | succ d =>
  intro a M _ _ S T hS hm ht f hf fin triple tr p r q z pr qz ne alt
  have hd : 2 ≤ d := by omega
  let L : Axis := RegularLevels.standardEuclideanManifold 1
  have hl : HasStandardEuclideanChart L := RegularLevels.standardEuclideanManifold_standard 1
  obtain ⟨t,sign⟩ : ∃ t : DetData.SmoothOrientation T,
      Odd (d+1) ∨ (¬ Nonempty (DetData.SmoothOrientation S)) ∨
      ∃ (o : DetData.SmoothOrientation S) (s : ℝ),
        HasOrderedSign o t f p r s ∧ HasOrderedSign o t f q z (-s) := by
    obtain ⟨t⟩ := DPairArcs.euclideanOrientation T ht
    rcases alt with odd|non|⟨_,o,u,s,h⟩
    · exact ⟨t,.inl odd⟩
    · exact ⟨t,.inr (.inl non)⟩
    · exact ⟨u,.inr (.inr ⟨o,s,h⟩)⟩
  obtain ⟨g,h,u,v,s,g0,_,ends,sg,sh,ap,ig,ih,fg,fh,jg,jh,meet,ug,vh,sn,s0,s1⟩ :=
    DPairArcs.pairing S L T hS hm hl ht t f hf fin triple tr p r q z pr qz ne sign
  have left : f (arc g 0) = f p := congrArg f g0
  have right : f (arc g 1) = f q := by
    rcases ends with e|e
    · exact congrArg f e.1
    · exact (congrArg f e.2.1).trans qz.2.symm
  obtain ⟨_,_,collar⟩ := DDiskCollar.collar S L T hS hm hl ht f hf fin triple tr g h
    sg sh ap ig ih fg fh jg jh meet
  obtain ⟨K,_,ψ,_,_,lk,_,_,_,_,c,_⟩ := DDiskFill.fill hS.2 hm ht hf.1 collar
  -- The extension agrees with the given frames near the respective arcs.
  obtain ⟨V,A,B,_,vo,rv,_,sa,sb,ia,ag,bh,_,full,_,corners⟩ :=
    DFrameBoundary.boundary hS hd hl ht hf c ug vh t s sn s0 s1
  obtain ⟨O,X,Y,oo,lo,ok,sx,sy,ex,ey,basis⟩ :=
    DFrameInterior.extend hd c.1 lk c.2.2.1 c.2.2.2.2.1 vo rv sa sb ia
      (fun _ m => (subset_of_mem_nhdsSet full m).1)
  have ax := changeAlong (γ := alpha) (by unfold alpha; fun_prop)
    (fun t m => Or.inl ⟨t,m,rfl⟩) ex ag
  have by' := changeAlong (γ := beta) (K := beta '' Icc 0 1) (by unfold beta height; fun_prop)
    (fun t m => ⟨t,m,rfl⟩) ey bh
  obtain ⟨e,D,P,Q,τ,C,J,_,_,_,l,r',marked,iso,_,_,center,chart,_⟩ :=
    FramedMove.framed hS hd hl ht hf ig ih (restrictCollar c oo lo ok) lo sx sy
      (fun p m => (basis p m).1) ax by'
      (fun r hr => changeCorners ex ey hr (corners r hr).1) ap
  obtain ⟨_,_,_,_,box,_,_,diskD,_,_⟩ := marked.2.2.2.2.2.2.1
  obtain ⟨W',Z,wo,zo,inside,outside,dis⟩ := separateDisk c lk fin
  -- Identify the central slice after the change of time coordinate.
  have central (b : Plane) (mb : b ∈ region (height ∘ τ) (-1/2) (1/2)) :
      e (b,0,0) = ψ (τ b.1,b.2) := by
    rw [chart _ (box
      ⟨diskD mb,Metric.mem_closedBall_self zero_le_one,Metric.mem_closedBall_self zero_le_one⟩)]
    simp only [map_zero]
    exact (center b (diskD mb)).2
  have sub : e '' (region (height ∘ τ) (-1/2) (1/2) ×ˢ {(0,0)}) ⊆ W' := by
    rintro _ ⟨⟨b,w⟩,⟨mb,mw⟩,rfl⟩
    change w = (0,0) at mw
    subst w
    exact inside ⟨(τ b.1,b.2),⟨mb.2.1,mb.2.2⟩,(central b mb).symm⟩
  have endpoint (b t : ℝ) (mb : b ∈ Icc (-1/2:ℝ) (1/2)) (eq : τ b = t)
      (et : t = 0 ∨ t = 1) : e (alpha b,0,0) = f (arc g t) := by
    have mh : height (τ b) = 0 := by rw [eq]; rcases et with rfl|rfl <;> simp [height]
    rw [central (alpha b) ⟨mb,mh.le,le_rfl⟩]
    change ψ (alpha (τ b)) = _
    rw [eq]
    exact (c.2.2.2.2.2.1 t (lk (DDiskFill.rimLens (.inl ⟨t,by rcases et with rfl|rfl <;> simp,rfl⟩)))).1
  obtain ⟨F,imm,pairs,germ⟩ := sweep marked iso wo zo dis sub
  rw [(endpoint _ _ (by constructor <;> norm_num) l (.inl rfl)).trans left,
      (endpoint _ _ (by constructor <;> norm_num) r' (.inr rfl)).trans right] at pairs
  -- Restriction of the double relation also preserves the fiber bound.
  have old (x y) (h : DoublePair F x y) := ((pairs x y).mp h).1
  refine ⟨F,imm,fin.subset ?_,fewer triple old,pairs,?_⟩
  · rintro x ⟨y,h⟩
    exact ⟨y,old x y h⟩
  intro x y hxy
  have near (x y) (h : DoublePair F x y) : F =ᶠ[𝓝 x] f := by
    obtain ⟨dp,n0,n1⟩ := (pairs x y).mp h
    exact germ x (outside x ⟨y,dp⟩ (left.symm ▸ n0) (right.symm ▸ n1))
  have nx := near x y hxy
  have ny := near y x ⟨hxy.1.symm,hxy.2.symm⟩
  exact ⟨nx,ny,transverse nx.symm ny.symm hxy (tr x y (old x y hxy)),
    fun _ _ _ => ⟨signs nx ny,signs nx.symm ny.symm⟩⟩

end JointTopology.ClosedPair
