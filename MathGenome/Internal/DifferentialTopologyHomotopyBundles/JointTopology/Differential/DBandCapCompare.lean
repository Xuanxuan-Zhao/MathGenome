import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandCapCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Boundary
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bands
open HandleData GlueData Cap SmoothManifolds ModelData Set Topology Filter DGlue Cap.Polar
open private recoverPlot pullLocal diffeoOpen from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
universe u

namespace CapComparison
section
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {n : ℕ} {a b c : ModelKind} {S : Manifold n a X} {T : Manifold n b Y}
  {V : Manifold n c Z} {f : X → Y} {g : Y → Z}

theorem trans (h : IsDiffeomorphism S T f) (j : IsDiffeomorphism T V g) :
    IsDiffeomorphism S V (g ∘ f) := by
  obtain ⟨m,i,p,l,r⟩ := h
  obtain ⟨k,o,q,u,v⟩ := j
  exact ⟨C3_1.compose m k,i ∘ o,C3_1.compose q p,
    fun x => by simp [u _,l _],fun x => by simp [r _,v _]⟩

theorem inv (h : IsDiffeomorphism S T f) :
    ∃ j, IsDiffeomorphism T S j ∧ Function.LeftInverse j f ∧ Function.RightInverse j f := by
  obtain ⟨m,i,p,l,r⟩ := h
  exact ⟨i,⟨p,f,m,r,l⟩,l,r⟩

theorem bd (h : IsDiffeomorphism S T f) (x : X) :
    f x ∈ boundary T ↔ x ∈ boundary S := by
  obtain ⟨m,i,p,l,r⟩ := h
  exact diffeomorph_boundary_iff S T ⟨⟨f,i,l,r⟩,m,p⟩ x

theorem homeo (h : IsDiffeomorphism S T f) : ∃ e : X ≃ₜ Y, ⇑e = f := by
  obtain ⟨m,i,p,l,r⟩ := h
  exact ⟨⟨⟨f,i,l,r⟩,continuous_iff_continuousAt.mpr fun x => (m x).1,
    continuous_iff_continuousAt.mpr fun x => (p x).1⟩,rfl⟩
end

section
variable {M N : Body.{u} 2} {A B : Closed.{u} 1}

theorem faceEmb (F : Face M A) : IsEmbedding F.map := by
  have := A.closed.1
  have := M.smooth.topologicalManifold.hausdorff
  have p := C3_1.faceParam F
  exact ((continuous_iff_continuousAt.mpr fun x => (p.sm x).1).isClosedEmbedding p.inj).isEmbedding

theorem onFace (F : Face M A) (G : Face N B) {f : M.X → N.X}
    (hf : IsDiffeomorphism M.smooth N.smooth f) {a : A.X → B.X}
    (e : ∀ x, f (F.map x) = G.map (a x)) : IsSmooth A.smooth B.smooth a := by
  have := A.closed.1
  have := B.closed.1
  have := M.smooth.topologicalManifold.hausdorff
  have := N.smooth.topologicalManifold.hausdorff
  have eq : G.map ∘ a = f ∘ F.map := (funext e).symm
  apply smoothOfMatches
  · apply (faceEmb G).isInducing.continuous_iff.mpr
    rw [eq]
    exact (diffeoOpen hf).continuous.comp (faceEmb F).continuous
  intro _ d s g x _
  have test (H : Face M A) : charts A.smooth s g x ↔ charts M.smooth s (H.map ∘ g) x :=
    ⟨smoothPlots (C3_1.faceParam H).sm,recoverPlot (faceEmb H) (C3_1.faceParam H).embedding⟩
  refine ((test F).trans (diffeoPlots hf (F.map ∘ g) x)).trans ?_
  rw [← Function.comp_assoc,← eq,Function.comp_assoc]
  exact ⟨recoverPlot (faceEmb G) (C3_1.faceParam G).embedding,smoothPlots (C3_1.faceParam G).sm⟩

theorem faceMap (F : Face M A) (G : Face N B) {f : M.X → N.X}
    (hf : IsDiffeomorphism M.smooth N.smooth f) (e : f '' range F.map = range G.map) :
    ∃ a, IsDiffeomorphism A.smooth B.smooth a ∧ ∀ x, f (F.map x) = G.map (a x) := by
  choose a ha using fun x => (show f (F.map x) ∈ range G.map by
    rw [← e]; exact mem_image_of_mem f (mem_range_self _))
  obtain ⟨g,hg,l,r⟩ := inv hf
  have hit (y) : g (G.map y) ∈ range F.map := by
    obtain ⟨z,hz,eq⟩ := e.symm.subset (mem_range_self y)
    rw [← eq,l z]; exact hz
  choose b hb using hit
  refine ⟨a,⟨onFace F G hf (fun x => (ha x).symm),b,onFace G F hg (fun y => (hb y).symm),
    fun x => (faceEmb F).injective ?_,fun y => (faceEmb G).injective ?_⟩,fun x => (ha x).symm⟩
  · rw [hb,ha,l _]
  · rw [ha,hb,r _]

def transport {L : Closed.{u} 1} {i : L.X → M.X} (c : Collar L.smooth M i)
    {a : A.X → L.X} (ha : IsDiffeomorphism A.smooth L.smooth a)
    {f : M.X → N.X} (hf : IsDiffeomorphism M.smooth N.smooth f)
    (j : A.X → N.X) (e : ∀ x, f (i (a x)) = j x) : Collar A.smooth N j where
  width := c.width
  pos := c.pos
  j p := f (c.j (a p.1,p.2))
  base x := by rw [c.base]; exact e x
  inward p := (bd hf _).trans (c.inward _)
  product := by
    refine ⟨(diffeoOpen hf).comp (c.product.1.comp
      ((diffeoOpen ha).prodMap IsOpenEmbedding.id)),?_⟩
    intro _ d s g x _
    let h := fun y => (a (g y).1,(g y).2)
    exact (and_congr (diffeoPlots ha (Prod.fst ∘ g) x) Iff.rfl).trans
      ((c.product.2 _ d s h x rfl).trans (diffeoPlots hf (c.j ∘ h) x))

def Agrees {i : A.X → M.X} {j : B.X → N.X}
    (c : Collar A.smooth M i) (d : Collar B.smooth N j)
    (a : A.X → B.X) (f : M.X → N.X) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ x (s : Ico (0:ℝ) c.width) (t : Ico (0:ℝ) d.width),
    s.val = t.val → s.val < r → f (c.j (x,s)) = d.j (a x,t)

theorem straighten {i : A.X → M.X} {j : B.X → N.X}
    (c : Collar A.smooth M i) (d : Collar B.smooth N j)
    {a : A.X → B.X} (ha : IsDiffeomorphism A.smooth B.smooth a)
    {f : M.X → N.X} (hf : IsDiffeomorphism M.smooth N.smooth f)
    (e : ∀ x, f (i x) = j (a x)) :
    ∃ g, IsDiffeomorphism M.smooth N.smooth g ∧ Agrees c d a g := by
  have hi := C3_1.identitySmooth A.smooth
  have hj := C3_1.identitySmooth N.smooth
  let p := transport c (a := id) ⟨hi,id,hi,fun _ => rfl,fun _ => rfl⟩ hf (j ∘ a) e
  let q := transport d ha (f := id) ⟨hj,id,hj,fun _ => rfl,fun _ => rfl⟩ (j ∘ a) (fun _ => rfl)
  have := A.closed.1
  obtain ⟨g,r,hg,_,_,hr,_,_,eq⟩ := CollarComparison.compareCollars p q univ
    isCompact_univ univ isOpen_univ (subset_univ _)
  exact ⟨g ∘ f,trans hf hg,r,hr,fun x => eq x (mem_univ _)⟩
end

/-- The first coordinate is constant on each connected rim in both directions. -/
private theorem rimCount {n m : ℕ} (e : (Fin n × U) ≃ₜ (Fin m × U)) : n = m := by
  have first {i j : ℕ} (g : (Fin i × U) ≃ₜ (Fin j × U)) (x : Fin i) (z : U) :
      (g (x,z)).1 = (g (x,1)).1 :=
    PreconnectedSpace.constant inferInstance
      (show Continuous (fun t : U => (g (x,t)).1) from
        (g.continuous.comp (continuous_const.prodMk continuous_id)).fst)
  have left {i j : ℕ} (g : (Fin i × U) ≃ₜ (Fin j × U)) (x : Fin i) :
      (g.symm ((g (x,1)).1,1)).1 = x := by
    rw [← first g.symm _ (g (x,1)).2,Prod.mk.eta,g.symm_apply_apply]
  exact Fin.equiv_iff_eq.mp ⟨⟨fun i => (e (i,1)).1, fun j => (e.symm (j,1)).1,
    left e,left e.symm⟩⟩

section
variable {M N : Body.{u} 2} {A B : Closed.{u} 1} {n : ℕ}

theorem changeDisks (p : Family M n) (q : Family N n) :
    IsSmooth M.smooth N.smooth (q.d ∘ p.d.symm) := by
  apply smoothOfMatches (q.d.continuous.comp p.d.symm.continuous)
  intro _ d s f x _
  by_cases h : ContinuousAt f x
  · let g := p.d.symm ∘ f
    let i := (g x).1
    have c : ContinuousAt g x := p.d.symm.continuous.continuousAt.comp h
    have E : (fun y => p.d (i,(g y).2)) =ᶠ[𝓝 x] f := by
      filter_upwards [c.fst.eventually ((isOpen_discrete {i}).mem_nhds
        (show (g x).1 ∈ {i} from rfl))] with y hy
      rw [← show (g y).1 = i from hy,Prod.mk.eta]
      exact p.d.apply_symm_apply _
    have H : (fun y => q.d (i,(g y).2)) =ᶠ[𝓝 x] (q.d ∘ p.d.symm) ∘ f := by
      simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using (E.fun_comp (q.d ∘ p.d.symm))
    exact (chartsCongr M.smooth E).symm.trans
      ((p.plots i _ d s (Prod.snd ∘ g) x rfl).symm.trans
        ((q.plots i _ d s (Prod.snd ∘ g) x rfl).trans (chartsCongr N.smooth H)))
  · refine iff_of_false (fun a => h a.1) (fun a => h ?_)
    exact (p.d.symm.trans q.d).isEmbedding.isInducing.continuousAt_iff.mpr a.1

/-- Identify the disk families sheetwise, then correct the induced boundary map
by extending a self-diffeomorphism on the target rims. -/
theorem extendAcross (F : Face M A) (G : Face N B)
    (hF : range F.map = boundary M.smooth) (hG : range G.map = boundary N.smooth)
    (m : ∃ i, Disks M i) (n' : ∃ i, Disks N i) {b : A.X → B.X}
    (hb : IsDiffeomorphism A.smooth B.smooth b) :
    ∃ g, IsDiffeomorphism M.smooth N.smooth g ∧ ∀ x, g (F.map x) = G.map (b x) := by
  obtain ⟨i,d,t,h⟩ := m
  obtain ⟨j,e,s,k⟩ := n'
  let p : Family M i := ⟨d,t,h⟩
  let q : Family N j := ⟨e,s,k⟩
  obtain ⟨v,_⟩ := rimEquiv F hF p
  obtain ⟨w,_⟩ := rimEquiv G hG q
  obtain ⟨l,_⟩ := homeo hb
  have ij := rimCount ((v.trans l).trans w.symm)
  subst j
  let f := q.d ∘ p.d.symm
  have hf : IsDiffeomorphism M.smooth N.smooth f :=
    ⟨changeDisks p q,p.d ∘ q.d.symm,changeDisks q p,
      fun x => by simp [f],fun x => by simp [f]⟩
  have im : f '' range F.map = range G.map := by
    rw [hF,hG]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (bd hf x).mpr hx
    · intro hy
      obtain ⟨x,rfl⟩ := (p.d.symm.trans q.d).surjective y
      exact ⟨x,(bd hf x).mp hy,rfl⟩
  obtain ⟨a,ha,eq⟩ := faceMap F G hf im
  obtain ⟨r,hr,lr,_⟩ := inv ha
  obtain ⟨g,hg,eg⟩ := diskExtension G hG q _ (trans hr hb)
  refine ⟨g ∘ f,trans hf hg,fun x => ?_⟩
  simp only [Function.comp_apply,eq,eg,lr x]
end

variable {C D : Input.{u} 1}

structure Compatible (C D : Input.{u} 1) (f : C.M.X → D.M.X) (g : C.N.X → D.N.X) where
  a : C.A.X → D.A.X
  ha : IsDiffeomorphism C.A.smooth D.A.smooth a
  hf : IsDiffeomorphism C.M.smooth D.M.smooth f
  hg : IsDiffeomorphism C.N.smooth D.N.smooth g
  left : Agrees C.L D.L a f
  right : ∃ r : ℝ, 0 < r ∧ ∀ x (s : Ico (0:ℝ) C.R.width) (t : Ico (0:ℝ) D.R.width),
    s.val = t.val → s.val < r → g (C.R.j (C.h x,s)) = D.R.j (D.h (a x),t)

variable {f : C.M.X → D.M.X} {g : C.N.X → D.N.X}

theorem reverse (H : Compatible C D f g) :
    ∃ (i : D.M.X → C.M.X) (j : D.N.X → C.N.X), Nonempty (Compatible D C i j) ∧
      Function.LeftInverse i f ∧ Function.RightInverse i f ∧
      Function.LeftInverse j g ∧ Function.RightInverse j g := by
  obtain ⟨i,hi,li,ri⟩ := inv H.hf
  obtain ⟨j,hj,lj,rj⟩ := inv H.hg
  obtain ⟨a,ha,_,ra⟩ := inv H.ha
  refine ⟨i,j,⟨⟨a,ha,hi,hj,?_,?_⟩⟩,li,ri,lj,rj⟩
  · obtain ⟨r,hr,e⟩ := H.left
    refine ⟨r,hr,fun x s t h ht => ?_⟩
    have eq := e (a x) t s h.symm (h ▸ ht)
    rw [ra x] at eq
    rw [← eq,li _]
  · obtain ⟨r,hr,e⟩ := H.right
    refine ⟨r,hr,fun x s t h ht => ?_⟩
    have eq := e (a x) t s h.symm (h ▸ ht)
    rw [ra x] at eq
    rw [← eq,lj _]

variable (Z : Space C) (W : Space D)

theorem paste (H : Compatible C D f g) :
    ∃ F : Z.Y → W.Y, Continuous F ∧
      (∀ x, F (Z.i x) = W.i (f x)) ∧ (∀ y, F (Z.j y) = W.j (g y)) := by
  obtain ⟨F,l,r⟩ := pasteDependent Z (F := fun _ => W.Y) (W.i ∘ f) (W.j ∘ g) (by
    intro x y e
    obtain ⟨a,rfl,rfl⟩ := (Z.meet x y).mp e
    apply heq_of_eq
    apply (W.meet _ _).mpr
    obtain ⟨_,p,L⟩ := H.left
    obtain ⟨_,q,R⟩ := H.right
    have u := L a ⟨0,le_rfl,C.L.pos⟩ ⟨0,le_rfl,D.L.pos⟩ rfl p
    have v := R a ⟨0,le_rfl,C.R.pos⟩ ⟨0,le_rfl,D.R.pos⟩ rfl q
    rw [C.L.base,D.L.base] at u
    rw [C.R.base,D.R.base] at v
    exact ⟨H.a a,u.symm,v.symm⟩)
  refine ⟨F,Z.quotient.continuous_iff.mpr ?_,l,r⟩
  rw [show F ∘ Sum.elim Z.i Z.j = Sum.elim (W.i ∘ f) (W.j ∘ g)
    from funext fun x => by cases x with | inl a => exact l a | inr b => exact r b]
  exact continuous_sum_dom.mpr ⟨W.left.continuous.comp (diffeoOpen H.hf).continuous,
    W.right.continuous.comp (diffeoOpen H.hg).continuous⟩

variable {k l : ModelKind} {S : Manifold 2 k Z.Y} {T : Manifold 2 l W.Y}
  {F : Z.Y → W.Y} {d : ℕ} {s : Set (ModelData.Euclidean d)} {x : s}

/-- Near height zero the target strip admits the same height germ. The two
straightened collars give the same formula on either side of the seam. -/
theorem throughSeam (H : Compatible C D f g)
    (L : ∀ y, F (Z.i y) = W.i (f y)) (R : ∀ y, F (Z.j y) = W.j (g y))
    {p : s → Strip C} (hp : stripPlots C s p x) (hz : (p x).2.val = 0) :
    ∃ q : s → Strip D, stripPlots D s q x ∧ W.seam ∘ q =ᶠ[𝓝 x] F ∘ Z.seam ∘ p := by
  let h := fun y => (p y).2.val
  have ch : ContinuousAt h x := continuousAt_subtype_val.comp (stripContinuous hp).snd
  have hx : h x = 0 := hz
  have nh : range (Subtype.val : Ioo (-D.L.width) D.R.width → ℝ) ∈ 𝓝 (h x) := by
    rw [Subtype.range_val,hx]
    exact Ioo_mem_nhds (neg_lt_zero.mpr D.L.pos) D.R.pos
  obtain ⟨t,et⟩ := pullLocal ch nh
  let q : s → Strip D := fun y => (H.a (p y).1,t y)
  refine ⟨q,⟨smoothPlots H.ha.1 hp.1,?_⟩,?_⟩
  · obtain ⟨V,o,m,b,c,e⟩ := hp.2
    exact ⟨V,o,m,b,c,e.trans et.symm⟩
  obtain ⟨a,ha,ea⟩ := H.left
  obtain ⟨b,hb,eb⟩ := H.right
  have near := ch.eventually (Ioo_mem_nhds (show -a < h x by rw [hx]; exact neg_lt_zero.mpr ha)
    (show h x < b by rw [hx]; exact hb))
  filter_upwards [et,near] with y ey hy
  change (q y).2.val = (p y).2.val at ey
  change W.seam (q y) = F (Z.seam (p y))
  rcases le_total (p y).2.val 0 with u|u
  · rw [W.minus _ (ey.trans_le u),Z.minus _ u,L]
    exact congrArg W.i (ea (p y).1 _ _ (congrArg Neg.neg ey.symm)
      (neg_lt.mp hy.1)).symm
  · rw [W.plus _ (u.trans_eq ey.symm),Z.plus _ u,R]
    exact congrArg W.j (eb (p y).1 _ _ ey.symm hy.2).symm

theorem pushSide {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : ModelKind} {A : Manifold 2 a X} {B : Manifold 2 b Y}
    {i : X → Z.Y} {j : Y → W.Y} {e : X → Y}
    (hi : IsEmbedding i) (si : IsSmoothEmbedding A S i) (sj : IsSmoothEmbedding B T j)
    (he : IsSmooth A B e) (eq : ∀ y, F (i y) = j (e y))
    {p : s → Z.Y} (hp : charts S s p x) (nh : range i ∈ 𝓝 (p x)) :
    charts T s (F ∘ p) x := by
  obtain ⟨q,hq⟩ := pullLocal hp.1 nh
  have test := recoverPlot hi si ((chartsCongr S hq).mpr hp)
  have E : j ∘ e ∘ q =ᶠ[𝓝 x] F ∘ p :=
    EventuallyEq.trans (Eventually.of_forall fun y => (eq (q y)).symm) (hq.fun_comp F)
  exact (chartsCongr T E).mp (smoothPlots sj.1 (smoothPlots he test))

theorem pushPlots (P : PartialCap C Z S) (Q : PartialCap D W T)
    (H : Compatible C D f g) (L : ∀ y, F (Z.i y) = W.i (f y))
    (R : ∀ y, F (Z.j y) = W.j (g y)) {p : s → Z.Y} (hp : charts S s p x) :
    charts T s (F ∘ p) x := by
  by_cases hi : p x ∈ range Z.i
  · by_cases hj : p x ∈ range Z.j
    · obtain ⟨a,ha⟩ := hi
      obtain ⟨b,hb⟩ := hj
      obtain ⟨u,hu,_⟩ := (Z.meet a b).mp (ha.trans hb.symm)
      let z : Strip C := (u,⟨0,neg_lt_zero.mpr C.L.pos,C.R.pos⟩)
      have ez : Z.seam z = p x := by
        rw [Z.minus z le_rfl]
        simp only [z,neg_zero]
        change Z.i (C.L.j (u,⟨0,le_rfl,C.L.pos⟩)) = p x
        rw [C.L.base,hu,ha]
      obtain ⟨q,eq⟩ := pullLocal hp.1 (Z.patch.isOpen_range.mem_nhds ⟨z,ez⟩)
      have hq : stripPlots C s q x :=
        (P.2.2.2.2.1.2 _ d s q x rfl).mpr ((chartsCongr S eq).mpr hp)
      have qx : q x = z := Z.patch.injective (eq.eq_of_nhds.trans ez.symm)
      obtain ⟨v,hv,ev⟩ := throughSeam Z W H L R hq (by rw [qx])
      exact (chartsCongr T (ev.trans (eq.fun_comp F))).mp
        ((Q.2.2.2.2.1.2 _ d s v x rfl).mp hv)
    · exact pushSide Z W Z.left P.2.2.1 Q.2.2.1 H.hf.1 L hp
        (mem_of_superset ((openLeft Z).mem_nhds hj)
          (fun y hy => (allSides Z y).resolve_right hy))
  · exact pushSide Z W Z.right P.2.2.2.1 Q.2.2.2.1 H.hg.1 R hp
      (mem_of_superset ((openRight Z).mem_nhds hi)
        (fun y hy => (allSides Z y).resolve_left hy))

theorem glue (P : PartialCap C Z S) (Q : PartialCap D W T) (H : Compatible C D f g) :
    ∃ F, IsDiffeomorphism S T F := by
  obtain ⟨i,j,⟨K⟩,li,ri,lj,rj⟩ := reverse H
  obtain ⟨A,cA,L,R⟩ := paste Z W H
  obtain ⟨B,cB,l,r⟩ := paste W Z K
  have left : Function.LeftInverse B A := by
    intro z
    rcases allSides Z z with ⟨y,rfl⟩|⟨y,rfl⟩
    · rw [L,l,li y]
    · rw [R,r,lj y]
  have right : Function.LeftInverse A B := by
    intro w
    rcases allSides W w with ⟨y,rfl⟩|⟨y,rfl⟩
    · rw [l,L,ri y]
    · rw [r,R,rj y]
  refine ⟨A,smoothOfMatches cA ?_,B,smoothOfMatches cB ?_,left,right⟩
  · intro _ d s p x _
    refine ⟨pushPlots Z W P Q H L R,fun h => ?_⟩
    simpa only [Function.comp_def,left _] using pushPlots W Z Q P K l r h
  · intro _ d s p x _
    refine ⟨pushPlots W Z Q P K l r,fun h => ?_⟩
    simpa only [Function.comp_def,right _] using pushPlots Z W P Q H L R h

theorem ofJoined (P : Joined C) (h : Caps C) : PartialCap C P.space P.smooth := by
  refine ⟨h.2,h.1.2,P.left,P.right,P.seam,?_⟩
  rw [h.1.1,Set.sdiff_self,image_empty]
  exact P.closed.2

end CapComparison

open CapComparison

theorem compareCaps : compareCapsType.{u} := by
  intro C D Z W k l S T P Q f hf e
  obtain ⟨a,ha,ea⟩ := faceMap C.F D.F hf e
  obtain ⟨i,hi,li,_⟩ := inv C.diffeo
  have hb := CapComparison.trans hi (CapComparison.trans ha D.diffeo)
  obtain ⟨g,hg,eg⟩ := extendAcross C.G D.G P.2.1 Q.2.1 P.1 Q.1 hb
  obtain ⟨u,hu,L⟩ := straighten C.L D.L ha hf ea
  obtain ⟨v,hv,r,hr,R⟩ := straighten C.R D.R hb hg eg
  refine CapComparison.glue Z W P Q (f := u) (g := v) ⟨a,ha,hu,hv,L,r,hr,?_⟩
  intro x s t h ht
  simpa only [Function.comp_apply,li x] using R (C.h x) s t h ht

theorem compareFullCaps : compareFullCapsType.{u} := by
  rintro C D P Q h k ⟨f,hf⟩
  apply compareCaps C D P.space Q.space P.smooth Q.smooth (ofJoined P h) (ofJoined Q k) f hf
  rw [h.1.1,k.1.1]
  obtain ⟨i,_,_,ri⟩ := inv hf
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (bd hf x).mpr hx
  · intro hy
    exact ⟨i y,(bd hf _).mp (by rw [ri y]; exact hy),ri y⟩

end JointTopology.Bands
