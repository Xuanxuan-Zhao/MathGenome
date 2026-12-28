import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransverseHomotopy

noncomputable section
namespace JointTopology.C3_1
open HandleData GlueData SmoothManifolds ModelData MapData BoundaryOrientationData
  OrientationData DifferentialData TangentData Set Topology
universe u

theorem gluing : gluingType.{u} := ⟨DGlue.topology, DGlue.glue, DGlue.zero⟩

variable {n : ℕ}

open OrientationProducts AtlasData
set_option maxHeartbeats 350000

section
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m k : ℕ} {a b c : ModelKind} {S : Manifold n a X} {T : Manifold m b Y}
  {U : Manifold k c Z} {f : X → Y} {g : Y → Z}

lemma compose (hf : IsSmooth S T f) (hg : IsSmooth T U g) : IsSmooth S U (g ∘ f) :=
  manifoldContDiff_comp _ _ _ _ T.smoothStructure.property.1.1 _ _ hf hg

lemma identitySmooth (S : Manifold n a X) : IsSmooth S S id :=
  manifoldContDiff_id _ _ S.smoothStructure.property.1

lemma between (hf : IsDiffeomorphism S T f) {j : X → Z} (hj : IsDiffeomorphism S U j) :
    ∃ h, IsDiffeomorphism T U h := by
  obtain ⟨hf,i,hi,li,ri⟩ := hf
  obtain ⟨hj,l,hl,ll,rl⟩ := hj
  exact ⟨_,compose hi hj,_,compose hl hf,fun y => by simp [ll _,ri _],
    fun z => by simp [li _,rl _]⟩

structure Param (S : Manifold n a X) (T : Manifold m b Y) (f : X → Y) : Prop where
  sm : IsSmooth S T f
  inj : Function.Injective f
  imm : MapClassData.IsImmersion S T f

lemma Param.comp (hf : Param S T f) (hg : Param T U g) : Param S U (g ∘ f) := by
  refine ⟨compose hf.sm hg.sm,hg.inj.comp hf.inj,fun x => ?_⟩
  obtain ⟨L,hL,_⟩ := differential_exists S T f hf.sm x
  obtain ⟨K,hK,_⟩ := differential_exists T U g hg.sm (f x)
  have d := differential_comp S T U f g hf.sm hg.sm x L K hL hK
  exact (MapClasses.smooth_tangent_invariants S U _ (compose hf.sm hg.sm) x _ d).2.1.mpr
    (((MapClasses.smooth_tangent_invariants T U _ hg.sm _ _ hK).2.1.mp (hg.imm _)).comp
    ((MapClasses.smooth_tangent_invariants S T _ hf.sm _ _ hL).2.1.mp (hf.imm _)))

lemma paramEmb (h : IsSmoothEmbedding S T f) : Param S T f := ⟨h.1,h.2.1,h.2.2.1⟩

lemma Param.lift (hg : Param T U g) (h : Param S U (g ∘ f)) (hc : Continuous f) :
    Param S T f := by
  have hf := SubmanifoldRestrictions.lift_through_immersion S U T g f hg.sm hg.imm hc h.sm
  refine ⟨hf,fun _ _ e => h.inj (congrArg g e),fun x => ?_⟩
  obtain ⟨L,hL,_⟩ := differential_exists S T f hf x
  obtain ⟨K,hK,_⟩ := differential_exists T U g hg.sm (f x)
  have d := differential_comp S T U f g hf hg.sm x L K hL hK
  have inj := (MapClasses.smooth_tangent_invariants S U _ h.sm x _ d).2.1.mp (h.imm x)
  exact (MapClasses.smooth_tangent_invariants S T _ hf _ _ hL).2.1.mpr
    fun _ _ e => inj (congrArg K e)

lemma Param.embedding [CompactSpace X] (h : Param S T f) : IsSmoothEmbedding S T f := by
  have := T.topologicalManifold.hausdorff
  have hc := continuous_iff_continuousAt.mpr fun x => (h.sm x).1
  exact ⟨h.sm,h.inj,h.imm,((hc.isClosedEmbedding h.inj).isEmbedding).toHomeomorph,fun _ => rfl⟩

end

variable {A B C E : Closed.{u} n} {W : Body.{u} (n+1)}

lemma boundaryParam {T : Manifold n .euclidean (boundary W.smooth)}
    (h : IsNaturalBoundary W.smooth T) : Param T W.smooth Subtype.val :=
  paramEmb (TransversePreimage.natural_boundary_embedding W.smooth T h)

lemma faceParam (F : Face W A) : Param A.smooth W.smooth F.map :=
  (paramEmb F.embedding).comp (boundaryParam (W := W) F.induced)



lemma makeEnds (W : Body.{u} (n+1)) (f : A.X → W.X) (g : B.X → W.X)
    (hf : Param A.smooth W.smooth f) (hg : Param B.smooth W.smooth g)
    (hd : ∀ x y, f x ≠ g y) (hc : boundary W.smooth = range f ∪ range g) :
    ∃ (F : Face W A) (G : Face W B), F.map = f ∧ G.map = g ∧
      Disjoint (range F.incl) (range G.incl) ∧ range F.incl ∪ range G.incl = univ := by
  obtain ⟨T,hT,_⟩ := DCollar.full W
  let i : A.X → boundary W.smooth := fun x => ⟨f x, hc.symm ▸ Or.inl (mem_range_self x)⟩
  let j : B.X → boundary W.smooth := fun x => ⟨g x, hc.symm ▸ Or.inr (mem_range_self x)⟩
  have ci : Continuous i := (continuous_iff_continuousAt.mpr fun x => (hf.sm x).1).subtype_mk _
  have cj : Continuous j := (continuous_iff_continuousAt.mpr fun x => (hg.sm x).1).subtype_mk _
  have := A.closed.1
  have := B.closed.1
  have := W.smooth.topologicalManifold.hausdorff
  have fi := (isCompact_range ci).isClosed
  have fj := (isCompact_range cj).isClosed
  have dis : Disjoint (range i) (range j) := by
    rw [disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    exact hd x y (congrArg Subtype.val e.symm)
  have cov : range i ∪ range j = univ := by
    apply eq_univ_of_forall
    intro p
    have h := (Set.ext_iff.mp hc p.val).mp p.property
    rcases h with ⟨x,hx⟩ | ⟨y,hy⟩
    · exact Or.inl ⟨x,Subtype.ext hx⟩
    · exact Or.inr ⟨y,Subtype.ext hy⟩
  have cp : IsCompl (range i) (range j) := ⟨dis,codisjoint_iff.mpr cov⟩
  have hi := Param.lift (boundaryParam (W := W) hT) (f := i) hf ci
  have hj := Param.lift (boundaryParam (W := W) hT) (f := j) hg cj
  exact ⟨⟨i,T,hT,hi.embedding,fi,by rw [← cp.symm.compl_eq]; exact fj.isOpen_compl⟩,
    ⟨j,T,hT,hj.embedding,fj,by rw [← cp.compl_eq]; exact fi.isOpen_compl⟩,rfl,rfl,dis,cov⟩

def swap (H : Cobordism A B) : Cobordism B A :=
  ⟨H.W,H.compact,H.outgoing,H.incoming,H.separate.symm,(union_comm _ _).trans H.cover⟩

lemma unused (H : Cobordism A B) :
    boundary H.W.smooth \ range H.outgoing.map = range H.incoming.map := by
  ext x
  constructor
  · rintro ⟨hx,h⟩
    have p : (⟨x,hx⟩ : boundary H.W.smooth) ∈ range H.incoming.incl ∪ range H.outgoing.incl :=
      H.cover.symm ▸ mem_univ _
    rcases p with ⟨y,e⟩ | ⟨y,e⟩
    · exact ⟨y,congrArg Subtype.val e⟩
    · exact (h ⟨y,congrArg Subtype.val e⟩).elim
  · rintro ⟨y,rfl⟩
    refine ⟨(H.incoming.incl y).property,?_⟩
    rintro ⟨z,e⟩
    exact disjoint_left.mp H.separate (mem_range_self y) ⟨z,Subtype.ext e⟩

lemma concatenate (H : Cobordism A B) (K : Cobordism C E)
    (h : B.X → C.X) (hh : IsDiffeomorphism B.smooth C.smooth h) :
    Nonempty (Cobordism A E) := by
  obtain ⟨_,L,_⟩ := DCollar.disjoint H.incoming H.outgoing H.separate
  obtain ⟨R,_,_⟩ := DCollar.disjoint K.incoming K.outgoing K.separate
  let D : Input n := ⟨H.W,K.W,H.compact,K.compact,B,C,H.outgoing,K.incoming,L,R,h,hh⟩
  obtain ⟨Q⟩ := DGlue.topology D
  obtain ⟨k,S,hi,hj,_,_,_,bd,_⟩ := DGlue.glue D Q
  let W : Body (n+1) := ⟨Q.Y,k,S⟩
  have d : ∀ x y, Q.i (H.incoming.map x) ≠ Q.j (K.outgoing.map y) := by
    intro x y eq
    obtain ⟨z,e,_⟩ := (Q.meet _ _).mp eq
    exact disjoint_left.mp H.separate (mem_range_self x) ⟨z,Subtype.ext e⟩
  have b : boundary S = range (Q.i ∘ H.incoming.map) ∪ range (Q.j ∘ K.outgoing.map) := by
    rw [bd, range_comp, range_comp, ← unused H, ← show
      boundary K.W.smooth \ range K.incoming.map = range K.outgoing.map from unused (swap K)]
  obtain ⟨F,G,_,_,dis,cov⟩ := makeEnds W _ _ ((faceParam H.incoming).comp (paramEmb hi))
    ((faceParam K.outgoing).comp (paramEmb hj)) d b
  exact ⟨⟨W,Q.compact,F,G,dis,cov⟩⟩

lemma transitive {P Q R : range (@classOf.{u} n)} (h : cobordant P Q) (k : cobordant Q R) :
    cobordant P R := by
  obtain ⟨A,a,B,b,⟨H⟩⟩ := h
  obtain ⟨C,c,E,e,⟨K⟩⟩ := k
  obtain ⟨M,m⟩ := Q.property
  rw [← m] at b c
  obtain ⟨_,f⟩ := b
  obtain ⟨_,g⟩ := c
  obtain ⟨j,hj⟩ := between f g
  exact ⟨A,a,E,e,concatenate H K j hj⟩


open TransverseHomotopy TransverseHomotopyData ProductData Filter

lemma sliceParam (A : Closed.{u} n) {m : ℕ}
    (S : Manifold m .halfSpace (unitInterval × A.X))
    (hs : IsSmooth S A.smooth Prod.snd) (t : unitInterval)
    (ht : IsSmooth A.smooth S (fun x => (t,x))) :
    Param A.smooth S (fun x => (t,x)) := by
  refine ⟨ht,fun _ _ e => congrArg Prod.snd e,fun x => ?_⟩
  obtain ⟨L,hL,_⟩ := differential_exists _ _ _ ht x
  obtain ⟨K,hK,_⟩ := differential_exists _ _ _ hs (t,x)
  have d := differential_comp _ _ _ _ _ ht hs x L K hL hK
  have e := (differential_exists _ _ id (identitySmooth A.smooth) x).unique d
    (differential_id A.smooth x)
  apply (MapClasses.smooth_tangent_invariants _ _ _ ht _ _ hL).2.1.mpr
  intro v w h
  exact (LinearMap.congr_fun e v).symm.trans ((congrArg K h).trans (LinearMap.congr_fun e w))

lemma cylinder (A : Closed.{u} n) : Nonempty (Cobordism A A) := by
  obtain ⟨E,I,C,Q,_,se,es,hi,hq,_⟩ := cylinder_structures_exist A.smooth A.closed.2
  have hs : IsSmooth Q E Prod.snd := by
    intro z
    obtain ⟨c,hc,hz⟩ := I.smoothStructure.property.1.1 z.1
    obtain ⟨e,he,hy⟩ := E.smoothStructure.property.1.1 z.2
    apply (manifoldContDiffAt_iff_oneChart _ _ _ Q.smoothStructure.property.1
      E.smoothStructure.property.1 Prod.snd z).mpr
    refine ⟨continuous_snd.continuousAt,_,cylinder_productChart_mem E I C Q hq hc he,e,he,
      ?_,hy,univ,isOpen_univ,mem_univ _,fun y => (C.linearEquiv.symm y).2,
      (contDiff_snd.comp C.linearEquiv.symm.contDiff).contDiffOn,?_⟩
    · rw [productChart_source]; exact ⟨hz,hy⟩
    · exact Eventually.of_forall fun w => by
        simp only [productChart_val,ContinuousLinearEquiv.symm_apply_apply]
  have hp : ∀ t : unitInterval, Param A.smooth Q (fun x => (t,x)) :=
    fun t => sliceParam A Q (compose (g := id) hs es) t (cylinder_slice_smooth _ E I C Q se hi hq t)
  have bd : boundary Q = range (fun x : A.X => ((0 : unitInterval),x)) ∪
      range (fun x : A.X => ((1 : unitInterval),x)) := by
    refine (cylinder_boundary E I C Q hi hq).trans ?_
    ext ⟨t,x⟩
    simp [eq_comm]
  have build : ∀ (m : ℕ), m = n+1 → ∀ S : Manifold m .halfSpace (unitInterval × A.X),
      (∀ t : unitInterval, Param A.smooth S (fun x => (t,x))) →
      boundary S = range (fun x : A.X => ((0 : unitInterval),x)) ∪
        range (fun x : A.X => ((1 : unitInterval),x)) → Nonempty (Cobordism A A) := by
    rintro _ rfl S p b
    let W : Body (n+1) := ⟨_,.halfSpace,S⟩
    have := A.closed.1
    obtain ⟨F,G,_,_,d,c⟩ := makeEnds (A := A) (B := A) W _ _ (p 0) (p 1)
      (fun _ _ e => zero_ne_one (congrArg Prod.fst e)) b
    exact ⟨⟨W,inferInstanceAs (CompactSpace (unitInterval × A.X)),F,G,d,c⟩⟩
  exact build _ (Nat.add_comm 1 n) Q hp bd

theorem unoriented (n : ℕ) : Equivalence (@cobordant.{u} n) := by
  refine ⟨?_,?_,fun h k => transitive h k⟩
  · rintro ⟨_,A,rfl⟩
    have h : A ∈ classOf A := ⟨id,identitySmooth _,id,identitySmooth _,fun _ => rfl,fun _ => rfl⟩
    exact ⟨A,h,A,h,cylinder A⟩
  · rintro _ _ ⟨A,a,B,b,⟨H⟩⟩
    exact ⟨B,b,A,a,⟨swap H⟩⟩


def opposite {X : Type u} [TopologicalSpace X] {a : ModelKind}
    {S : Manifold n a X} (o : Orientation S) : Orientation S :=
  ⟨fun x => -o.val x,by
    intro K c hc
    simp only [Module.Ray.map_neg]
    exact (o.property K c hc).comp Neg.neg⟩

lemma posOpposite {V : Type u} [AddCommGroup V] [Module ℝ V]
    (r : Module.Ray ℝ V) (x : V) : IsPositive (-r) x ↔ IsPositive r (-x) := by
  constructor
  · rintro ⟨h,e⟩
    exact ⟨neg_ne_zero.mpr h,by rw [← neg_rayOfNeZero ℝ _ h,e,neg_neg]⟩
  · rintro ⟨h,e⟩
    have hx := neg_ne_zero.mp h
    rw [← neg_rayOfNeZero ℝ _ hx] at e
    exact ⟨hx,by rw [← e,neg_neg]⟩

lemma flipWedge {V U : Type u} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    (L : U →ₗ[ℝ] V) (v : V) (r : Module.Ray ℝ (⋀[ℝ]^n U))
    (q : Module.Ray ℝ (⋀[ℝ]^(n+1) V))
    (h : ∀ η, IsPositive r η ↔ IsPositive q (normalWedge L v η)) (η : ⋀[ℝ]^n U) :
    IsPositive (-r) η ↔ IsPositive (-q) (normalWedge L v η) := by
  have e : normalWedge L v (-η) = -normalWedge L v η := by
    apply Subtype.ext
    simp only [BoundaryOrientations.coe_normalWedge,map_neg,Submodule.coe_neg,mul_neg]
  exact (posOpposite r η).trans ((h (-η)).trans ((congrArg (IsPositive q) e).to_iff.trans (posOpposite q _).symm))

lemma oppositeVal {X : Type u} [TopologicalSpace X] {a : ModelKind}
    {S : Manifold n a X} (o : Orientation S) (x : X) :
    (opposite o).val x = -(o.val x) := rfl

open scoped SmoothManifolds.BoundaryConeData in
set_option maxHeartbeats 160000 in
lemma oppositeBoundaryAux {a : ModelKind} {X : Type u} [TopologicalSpace X]
    {S : Manifold (n+1) a X} {T : Manifold n .euclidean (boundary S)}
    {o : Orientation S} {p : Orientation T} (h : DetData.IsBoundaryOrientation o p) :
    ∀ (q : Orientation S) (r : Orientation T), (∀ x, q.val x = -o.val x) →
    (∀ x, r.val x = -p.val x) → DetData.IsBoundaryOrientation q r := by
  intro q r eq er
  refine ⟨h.1,?_⟩
  intro x L d v hv η
  exact (congrArg (fun t => IsPositive t η) (er x)).to_iff.trans
    ((flipWedge (V := TangentData.TangentSpace S x.val) (U := TangentData.TangentSpace T x)
      (n := n) L v (p.val x) (o.val x.val) (h.2 x L d v hv) η).trans
        (congrArg (fun t => IsPositive t (normalWedge L v η)) (eq x.val)).to_iff.symm)

lemma oppositeBoundary {a : ModelKind} {X : Type u} [TopologicalSpace X]
    {S : Manifold (n+1) a X} {T : Manifold n .euclidean (boundary S)}
    {o : Orientation S} {p : Orientation T} (h : DetData.IsBoundaryOrientation o p) :
    DetData.IsBoundaryOrientation (opposite o) (opposite p) :=
  oppositeBoundaryAux h _ _ (oppositeVal o) (oppositeVal p)

lemma changeSign {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : ModelKind} {S : Manifold n a X} {T : Manifold n b Y}
    {o : Orientation S} {p : Orientation T} {f : X → Y} {s : Bool}
    (h : signed o p f s) (q : Orientation T) (e : ∀ x, q.val x = -p.val x) :
    signed o q f (!s) := by
  intro x
  obtain ⟨L,d,l⟩ := h x
  refine ⟨L,d,?_⟩
  rw [l,e]
  cases s <;> simp
  exact (neg_neg (p.val (f x))).symm

lemma swapCompatible {M N : Oriented.{u} n} {H : Cobordism M.toClosed N.toClosed}
    {o : Orientation H.W.smooth} (h : compatible (A := M) (B := N) H o) :
    compatible (A := N) (B := M) (swap H) (opposite o) := by
  obtain ⟨⟨i,hi,si⟩,⟨j,hj,sj⟩⟩ := h
  exact ⟨⟨opposite j,oppositeBoundary hj,changeSign sj _ (oppositeVal j)⟩,
    ⟨opposite i,oppositeBoundary hi,changeSign si _ (oppositeVal i)⟩⟩

theorem orientedSymm {P Q : range (@orientedClassOf.{u} n)} (h : orientedCobordant P Q) :
    orientedCobordant Q P := by
  obtain ⟨M,m,N,l,H,o,h⟩ := h
  exact ⟨N,l,M,m,swap H,opposite o,swapCompatible h⟩


open OrientationProductData

lemma detId {V : Type u} [AddCommGroup V] [Module ℝ V]
    (r : Module.Ray ℝ (⋀[ℝ]^n V)) :
    Module.Ray.map (determinantMap n (LinearEquiv.refl ℝ V)) r = r := by
  let I := LinearEquiv.refl ℝ V
  have e : I.trans I = I := by ext; rfl
  have h := rayMap_trans (determinantMap n I) (determinantMap n I) r
  rw [← determinantMap_trans,e] at h
  exact (Module.Ray.map (determinantMap n I)).injective h.symm

lemma orientedSelf (M : Oriented.{u} n) : M ∈ orientedClassOf M := by
  refine ⟨id,⟨identitySmooth _,id,identitySmooth _,fun _ => rfl,fun _ => rfl⟩,fun x => ?_⟩
  exact ⟨LinearEquiv.refl ℝ _,differential_id _ _,detId (M.orient.val x)⟩

lemma signedBetween {M N P : Oriented.{u} n} (hm : M ∈ orientedClassOf P)
    (hn : N ∈ orientedClassOf P) :
    ∃ h, IsDiffeomorphism M.smooth N.smooth h ∧ signed M.orient N.orient h false := by
  obtain ⟨f,⟨hf,i,hi,li,ri⟩,sf⟩ := hm
  obtain ⟨g,⟨hg,j,hj,lj,rj⟩,sg⟩ := hn
  let h := g ∘ i
  have dh : IsDiffeomorphism M.smooth N.smooth h :=
    ⟨compose hi hg,_,compose hj hf,fun y => by simp [h,lj _,ri _],
      fun z => by simp [h,li _,rj _]⟩
  let D : MapData.Diffeomorph M.smooth.smoothStructure.val N.smooth.smoothStructure.val :=
    ⟨⟨h,f ∘ j,fun y => by simp [h,lj _,ri _],fun z => by simp [h,li _,rj _]⟩,
      dh.1,compose (f := j) (g := f) hj hf⟩
  refine ⟨h,dh,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := (Function.RightInverse.surjective ri) y
  obtain ⟨F,dF,eF⟩ := sf x
  obtain ⟨K,dK⟩ := differential_diffeomorph M.smooth N.smooth D (f x)
  refine ⟨K,dK,?_⟩
  have eq : h ∘ f = g := by ext z; simp [h,li z]
  have sign : signed P.orient N.orient (h ∘ f) false := eq.symm ▸ sg
  obtain ⟨J,dJ,eJ⟩ := sign x
  have d := differential_comp _ _ _ f h hf dh.1 x _ _ dF dK
  have ej : J = F.trans K := LinearEquiv.toLinearMap_injective
    ((differential_exists _ _ _ (compose hf dh.1) x).unique dJ d)
  rw [ej,determinantMap_trans (V := TangentData.TangentSpace P.smooth x)
    (W := TangentData.TangentSpace M.smooth (f x))
    (X := TangentData.TangentSpace N.smooth (h (f x))) n F K,
    rayMap_trans (V := DeterminantLine P.smooth x) (W := DeterminantLine M.smooth (f x))
    (X := DeterminantLine N.smooth (h (f x))),eF] at eJ
  exact eJ

lemma sourceOpposite {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : ModelKind} {S : Manifold n a X} {T : Manifold n b Y}
    {o : Orientation S} {p : Orientation T} {f : X → Y}
    (h : signed o p f true) : signed (opposite o) p f false := by
  intro x
  obtain ⟨L,d,l⟩ := h x
  refine ⟨L,d,?_⟩
  rw [oppositeVal,Module.Ray.map_neg,l]
  exact neg_neg (p.val (f x))

lemma middleReverses {M N P R : Oriented.{u} n}
    (H : Cobordism M.toClosed N.toClosed) (K : Cobordism P.toClosed R.toClosed)
    (L : Collar N.smooth H.W H.outgoing.map) (J : Collar P.smooth K.W K.incoming.map)
    (f : N.X → P.X) (df : IsDiffeomorphism N.smooth P.smooth f)
    (sf : signed N.orient P.orient f false)
    {o : Orientation H.W.smooth} {p : Orientation K.W.smooth}
    (a : compatible (A := M) (B := N) H o) (b : compatible (A := P) (B := R) K p) :
    reverses (n := n) ⟨H.W,K.W,H.compact,K.compact,N.toClosed,P.toClosed,
      H.outgoing,K.incoming,L,J,f,df⟩ o p := by
  obtain ⟨i,hi,si⟩ := a.2
  obtain ⟨j,hj,sj⟩ := b.1
  exact ⟨N.orient,opposite P.orient,i,j,hi,hj,si,sourceOpposite sj,
    changeSign sf _ (oppositeVal P.orient)⟩

open BoundaryOrientations
open scoped SmoothManifolds.BoundaryConeData

def NoForward {X : Type u} [TopologicalSpace X] {a : ModelKind}
    (S : Manifold (n+1) a X) (p : X) (v : TangentData.TangentSpace S p) : Prop :=
  ¬ ∃ c, TangentData.CurveRepresentsDerivation S p .forward c v

lemma outwardWitness {X : Type u} [TopologicalSpace X] {a : ModelKind}
    (S : Manifold (n+1) a X) (p : boundary S) :
    ∃ v, IsOutward S p v ∧ NoForward S p.val v := by
  cases a with
  | euclidean => exact (show False from (intrinsicBoundary_euclidean S).subset p.property).elim
  | halfSpace =>
    obtain ⟨d,hd,hp⟩ := S.smoothStructure.property.1.1 p.val
    let L := coordinateDerivationEquiv S p.val d hd hp
    have h := coordinateDerivationEquiv_isChartCoordinates S p.val d hd hp
    let v := L.symm (fun _ => -1)
    have hv : L v (Fin.last n) < 0 := by
      dsimp [v]
      rw [LinearEquiv.apply_symm_apply]
      exact neg_one_lt_zero
    exact ⟨v,(outward_iff_coordinate S p d hd hp L h v).mpr hv,
      fun hc => hv.not_ge ((boundary_curve_cones S p d hd hp L h .forward v).mp hc)⟩

def PositiveFace {A : Closed.{u} n} {W : Body.{u} (n+1)}
    (a : Orientation A.smooth) (o : Orientation W.smooth) (f : A.X → W.X) : Prop :=
  ∀ x, ∃ i : TangentData.TangentSpace A.smooth x →ₗ[ℝ] TangentData.TangentSpace W.smooth (f x),
    IsDifferential A.smooth W.smooth f x i ∧
    ∀ v, NoForward W.smooth (f x) v → ∀ η, IsPositive (a.val x) η →
      IsPositive (o.val (f x)) (normalWedge i v η)

lemma pushFace {V : Body.{u} (n+1)} (F : Face W A)
    (a : Orientation A.smooth) (o : Orientation W.smooth) (p : Orientation V.smooth)
    (b : Orientation F.natural) (hb : DetData.IsBoundaryOrientation o b)
    (ha : signed a b F.incl false) (g : W.X → V.X) (hg : IsSmooth W.smooth V.smooth g)
    (h : signed o p g false) : PositiveFace (A := A) (W := V) a p (g ∘ F.map) := by
  intro x
  obtain ⟨i,di,hi⟩ := DGlue.faceNormal F o a b hb ha x
  obtain ⟨L,dL,eL⟩ := h (F.map x)
  refine ⟨L.toLinearMap.comp i,differential_comp _ _ _ _ _ (DGlue.faceSmooth F) hg x _ _ di dL,?_⟩
  intro v hv η he
  have hn : IsOutward W.smooth (F.incl x) (L.symm v) := by
    by_contra bad
    obtain ⟨c,hc⟩ := DGlue.forwardOfNotOut W.smooth (F.incl x) _ bad
    apply hv
    have hcv := differential_curve W.smooth V.smooth g hg (F.map x) _ dL .forward c (L.symm v) hc
    refine ⟨g ∘ c,?_⟩
    simp only [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply] at hcv
    exact hcv
  have good := (positive_map_iff (determinantMap (n+1) L) (o.val (F.map x)) _).mpr
    (hi _ hn η he)
  rw [eL,normalWedge_map,LinearEquiv.apply_symm_apply] at good
  exact good


lemma posExists {V : Type u} [AddCommGroup V] [Module ℝ V] (r : Module.Ray ℝ V) :
    ∃ v, IsPositive r v := by
  induction r using Module.Ray.ind with | h v hv => exact ⟨v,hv,rfl⟩

lemma rayFromWedge {U V Z : Type u}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z]
    (P : U ≃ₗ[ℝ] V) (L : V →ₗ[ℝ] Z) (v : Z)
    (a : Module.Ray ℝ (⋀[ℝ]^n U)) (b : Module.Ray ℝ (⋀[ℝ]^n V))
    (o : Module.Ray ℝ (⋀[ℝ]^(n+1) Z))
    (hb : ∀ η, IsPositive b η ↔ IsPositive o (normalWedge L v η))
    (h : ∀ η, IsPositive a η → IsPositive o (normalWedge (L.comp P.toLinearMap) v η)) :
    Module.Ray.map (determinantMap n P) a = b := by
  obtain ⟨η,hη⟩ := posExists a
  have q := (hb (determinantMap n P η)).mpr
    ((congrArg (IsPositive o) (normalWedge_source_equiv L P.symm v η)).mpr (h η hη))
  have r := (positive_map_iff (determinantMap n P) a η).mpr hη
  exact r.choose_spec.symm.trans q.choose_spec

lemma faceTest (F : Face W A) (a : Orientation A.smooth) (o : Orientation W.smooth)
    (h : PositiveFace (A := A) (W := W) a o F.map) (x : A.X)
    (P : TangentData.TangentSpace A.smooth x ≃ₗ[ℝ] TangentData.TangentSpace F.natural (F.incl x))
    (dP : IsDifferential A.smooth F.natural F.incl x P.toLinearMap)
    (L : TangentData.TangentSpace F.natural (F.incl x) →ₗ[ℝ] TangentData.TangentSpace W.smooth (F.incl x).val)
    (dL : IsDifferential F.natural W.smooth Subtype.val (F.incl x) L) :
    ∀ v, NoForward W.smooth (F.incl x).val v → ∀ η, IsPositive (a.val x) η →
      IsPositive (o.val (F.incl x).val) (normalWedge (L.comp P.toLinearMap) v η) := by
  obtain ⟨i,di,hi⟩ := h x
  have e := (differential_exists _ _ _ (DGlue.faceSmooth F) x).unique di
    (differential_comp _ _ _ _ _ F.embedding.1 F.induced.1 x _ _ dP dL)
  rw [e] at hi
  exact hi

lemma getInduced (F : Face W A) (o : Orientation W.smooth) :
    ∃ b : Orientation F.natural, DetData.IsBoundaryOrientation o b := by
  obtain ⟨b,⟨hb,_⟩,_⟩ := (boundary_orientation W.smooth o).2 F.natural F.induced
  exact ⟨b,F.induced,hb⟩

lemma readRay (F : Face W A) (a : Orientation A.smooth) (o : Orientation W.smooth)
    (h : PositiveFace (A := A) (W := W) a o F.map)
    (b : Orientation F.natural) (hb : DetData.IsBoundaryOrientation o b) (x : A.X)
    (P : TangentData.TangentSpace A.smooth x ≃ₗ[ℝ] TangentData.TangentSpace F.natural (F.incl x))
    (dP : IsDifferential A.smooth F.natural F.incl x P.toLinearMap) :
    Module.Ray.map (determinantMap n P) (a.val x) = b.val (F.incl x) := by
  obtain ⟨L,dL,_⟩ := differential_exists F.natural W.smooth Subtype.val F.induced.1 (F.incl x)
  obtain ⟨v,hv,hf⟩ := outwardWitness W.smooth (F.incl x)
  have ht := faceTest F a o h x P dP L dL v hf
  exact rayFromWedge (U := TangentData.TangentSpace A.smooth x)
    (V := TangentData.TangentSpace F.natural (F.incl x))
    (Z := TangentData.TangentSpace W.smooth (F.incl x).val) P L v (a.val x)
    (b.val (F.incl x)) (o.val (F.incl x).val) (hb.2 _ L dL v hv) ht

lemma readFace (F : Face W A) (a : Orientation A.smooth) (o : Orientation W.smooth)
    (h : PositiveFace (A := A) (W := W) a o F.map) :
    ∃ b : Orientation F.natural, DetData.IsBoundaryOrientation o b ∧ signed a b F.incl false := by
  obtain ⟨b,hb⟩ := getInduced F o
  refine ⟨b,hb,fun x => ?_⟩
  obtain ⟨P,dP⟩ := DGlue.embeddingEquiv _ _ _ F.embedding x
  refine ⟨P,dP,?_⟩
  exact readRay F a o h b hb x P dP

lemma incomingSign {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : ModelKind} {S : Manifold n a X} {T : Manifold n b Y}
    {o : Orientation S} {p : Orientation T} {f : X → Y}
    (h : signed (opposite o) p f false) : signed o p f true := by
  intro x
  obtain ⟨L,d,l⟩ := h x
  rw [oppositeVal,Module.Ray.map_neg] at l
  refine ⟨L,d,?_⟩
  exact (neg_neg _).symm.trans (congrArg Neg.neg l)


theorem orientedTrans {U V Z : range (@orientedClassOf.{u} n)}
    (uv : orientedCobordant U V) (vz : orientedCobordant V Z) : orientedCobordant U Z := by
  obtain ⟨A,a,B,b₀,H,o,ho⟩ := uv
  obtain ⟨C,c₀,E,e₀,K,p,hp⟩ := vz
  obtain ⟨M,m⟩ := V.property
  rw [← m] at b₀ c₀
  obtain ⟨h,hh,sh⟩ := signedBetween b₀ c₀
  obtain ⟨_,L,_⟩ := DCollar.disjoint H.incoming H.outgoing H.separate
  obtain ⟨R,_,_⟩ := DCollar.disjoint K.incoming K.outgoing K.separate
  let D : Input n := ⟨H.W,K.W,H.compact,K.compact,B.toClosed,C.toClosed,H.outgoing,K.incoming,L,R,h,hh⟩
  obtain ⟨Q⟩ := DGlue.topology D
  obtain ⟨k,S,hi,hj,_,_,_,bd,extend⟩ := DGlue.glue D Q
  let W : Body (n+1) := ⟨Q.Y,k,S⟩
  have d : ∀ x y, Q.i (H.incoming.map x) ≠ Q.j (K.outgoing.map y) := by
    intro x y eq
    obtain ⟨z,e,_⟩ := (Q.meet _ _).mp eq
    exact disjoint_left.mp H.separate (mem_range_self x) ⟨z,Subtype.ext e⟩
  have b : boundary S = range (Q.i ∘ H.incoming.map) ∪ range (Q.j ∘ K.outgoing.map) := by
    rw [bd, range_comp, range_comp, ← unused H, ← show
      boundary K.W.smooth \ range K.incoming.map = range K.outgoing.map from unused (swap K)]
  obtain ⟨F,G,ef,eg,dis,cov⟩ := makeEnds W _ _ ((faceParam H.incoming).comp (paramEmb hi))
    ((faceParam K.outgoing).comp (paramEmb hj)) d b
  obtain ⟨q,l,r⟩ := extend o p (middleReverses H K L R h hh sh ho hp)
  obtain ⟨i,ui,si⟩ := ho.1
  obtain ⟨j,uj,sj⟩ := hp.2
  have left := pushFace (V := W) H.incoming (opposite A.orient) o q i ui
    (sourceOpposite si) Q.i hi.1 l
  have right := pushFace (V := W) K.outgoing E.orient p q j uj sj Q.j hj.1 r
  rw [← ef] at left
  rw [← eg] at right
  obtain ⟨b',u',s'⟩ := readFace F _ _ left
  exact ⟨A,a,E,e₀,⟨W,Q.compact,F,G,dis,cov⟩,q,⟨b',u',incomingSign s'⟩,readFace G _ _ right⟩

/-! ## Orientation of the cylinder

Use the coordinate order (space, time) to put the boundary coordinate last.
The determinant convention still puts time first. The left interval chart
(b = false) reads t and the right one (b = true) reads 1 - t. -/
namespace Time
open OrientationResults TangentBundleData
set_option maxHeartbeats 600000

abbrev R (n : ℕ) := ModelData.Euclidean n
abbrev Vec (n : ℕ) := ↥(⋀[ℝ]^n (R n))

def block (n : ℕ) : ProductCoordinates n .euclidean 1 .halfSpace .halfSpace :=
  ⟨appendCoordinates n 1, by
    intro z
    change 0 ≤ appendCoordinates n 1 z (Fin.last n) ↔ True ∧ 0 ≤ z.2 (Fin.last 0)
    rw [show appendCoordinates n 1 z (Fin.last n) = z.2 (Fin.last 0) from
      appendCoordinates_natAdd n 1 z (Fin.last 0)]
    simp⟩

def hor (n : ℕ) : R n →L[ℝ] R (n+1) :=
  (appendCoordinates n 1).toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)

def axis (n : ℕ) := Pi.basisFun ℝ (Fin (n+1)) (Fin.last n)

lemma hor_first (x : R n) (i : Fin n) : hor n x i.castSucc = x i :=
  appendCoordinates_castAdd n 1 (x,0) i
lemma hor_last (x : R n) : hor n x (Fin.last n) = 0 :=
  appendCoordinates_natAdd n 1 (x,0) (Fin.last 0)

lemma hor_basis (i : Fin n) : hor n (Pi.basisFun ℝ (Fin n) i) =
    Pi.basisFun ℝ (Fin (n+1)) i.castSucc := by
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [hor_last]; simp [Pi.basisFun_apply]
  · rw [hor_first]; simp [Pi.basisFun_apply, Pi.single_apply]

lemma line (n : ℕ) : Module.finrank ℝ (Vec n) = 1 := by
  rw [exteriorPower.finrank_eq]
  simp [R,ModelData.Euclidean]

lemma wedge_ne : normalWedge (hor n).toLinearMap (-(axis n))
    (exteriorPower.ιMulti ℝ n (Pi.basisFun ℝ (Fin n))) ≠ 0 := by
  have e : normalWedge (hor n).toLinearMap (-(axis n))
      (exteriorPower.ιMulti ℝ n (Pi.basisFun ℝ (Fin n))) =
      (-1 : ℝ)^(n+1) • exteriorPower.ιMulti ℝ (n+1) (Pi.basisFun ℝ (Fin (n+1))) := by
    apply Subtype.ext
    simp only [coe_normalWedge,exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.map_apply_ιMulti,Submodule.coe_smul_of_tower]
    change ExteriorAlgebra.ι ℝ (-(axis n)) *
      ExteriorAlgebra.ιMulti ℝ n (fun i => hor n (Pi.basisFun ℝ (Fin n) i)) = _
    simp_rw [hor_basis]
    exact outward_coordinate_wedge (Pi.basisFun ℝ (Fin (n+1)))
  rw [e]
  exact smul_ne_zero (pow_ne_zero _ (by norm_num)) (standardDeterminantVector_ne_zero _)

def dir (b : Bool) (n : ℕ) := if b then -axis n else axis n

/-- Insert the increasing time vector before the horizontal determinant.
This also acts on signed scalars when the base has dimension zero. -/
def extend (b : Bool) (n : ℕ) : Vec n ≃ₗ[ℝ] Vec (n+1) := by
  let F : Vec n →ₗ[ℝ] Vec (n+1) := faceWedgeMap rfl (hor n).toLinearMap (dir b n)
  have h : F ≠ 0 := by
    intro hz
    have h0 := LinearMap.congr_fun hz (exteriorPower.ιMulti ℝ n (Pi.basisFun ℝ (Fin n)))
    change normalWedge (hor n).toLinearMap (dir b n) _ = 0 at h0
    cases b
    · apply wedge_ne (n := n)
      rw [← neg_one_smul ℝ (axis n),normalWedge_smul]
      exact (congrArg (fun x : Vec (n+1) => (-1 : ℝ) • x) h0).trans (smul_zero _)
    · exact wedge_ne h0
  have hs := surjective_of_nonzero_of_finrank_eq_one (line (n+1)) h
  exact LinearEquiv.ofBijective F ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := F) ((line n).trans (line (n+1)).symm)).mpr hs,hs⟩



def slope (b : Bool) (z : R (n+1)) :=
  if b then -(z (Fin.last n)) else z (Fin.last n)

lemma slope_dir (b : Bool) (n : ℕ) : slope b (dir b n) = 1 := by
  cases b <;> simp [slope,dir,axis,Pi.basisFun_apply]

lemma split (b : Bool) (z : R (n+1)) :
    z = slope b z • dir b n + hor n (fun i => z i.castSucc) := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Pi.add_apply,hor_last]
    cases b <;> simp [slope,dir,axis,Pi.basisFun_apply]
  · rw [Pi.add_apply,hor_first]
    cases b <;> simp [dir,axis,Pi.basisFun_apply]

lemma coordWedge (b : Bool) (z : R (n+1)) (η : Vec n) :
    normalWedge (hor n).toLinearMap z η = slope b z • extend b n η := by
  conv_lhs => rw [split b z]
  have dim : Module.finrank ℝ (R n) = n := by simp [R,ModelData.Euclidean]
  rw [normalWedge_add,normalWedge_smul]
  have hz := normalWedge_tangent dim (hor n).toLinearMap (fun i => z i.castSucc) η
  exact (congrArg (fun w => slope b z • normalWedge (hor n).toLinearMap (dir b n) η + w)
    hz).trans (add_zero _)

section
variable {U V : Type u} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  (L : U →ₗ[ℝ] V) (t : V → ℝ) (a : Module.Ray ℝ (⋀[ℝ]^n U))
  (r : Module.Ray ℝ (⋀[ℝ]^(n+1) V))

def PositiveTime : Prop :=
  ∀ v, 0 < t v → ∀ η, IsPositive a η → IsPositive r (normalWedge L v η)

/-- Positive time followed by a positive slice generator determines the
ambient ray. Tangential components of a time vector drop out of the wedge. -/
lemma criterion (b : Bool) (F : U ≃ₗ[ℝ] R n) (G : V ≃ₗ[ℝ] R (n+1))
    (hL : ∀ v, G (L v) = hor n (F v)) (ht : ∀ v, t v = slope b (G v)) :
    PositiveTime L t a r ↔ Module.Ray.map (determinantMap (n+1) G) r =
      Module.Ray.map (extend b n) (Module.Ray.map (determinantMap n F) a) := by
  have key (v : V) (η : ⋀[ℝ]^n U) :
      determinantMap (n+1) G (normalWedge L v η) =
      t v • extend b n (determinantMap n F η) := by
    have eq : G.toLinearMap.comp L = (hor n).toLinearMap.comp F.toLinearMap :=
      LinearMap.ext hL
    rw [ht,← coordWedge,normalWedge_map,eq]
    exact (normalWedge_source_equiv (hor n).toLinearMap F.symm (G v) η).symm
  have pos (η) (hη : IsPositive a η) :=
    (positive_map_iff (extend b n) _ _).mpr ((positive_map_iff (determinantMap n F) a η).mpr hη)
  constructor
  · intro h
    obtain ⟨η,hη⟩ := posExists a
    let v := G.symm (dir b n)
    have hv : t v = 1 := by rw [ht,show G v = _ from G.apply_symm_apply _,slope_dir]
    have hp := (positive_map_iff (determinantMap (n+1) G) r _).mpr
      (h v (zero_lt_one.trans_eq hv.symm) η hη)
    rw [key,hv,one_smul] at hp
    exact hp.choose_spec.symm.trans (pos η hη).choose_spec
  · intro h v hv η hη
    apply (positive_map_iff (determinantMap (n+1) G) r _).mp
    rw [h,key]
    exact (positive_smul_iff _ _ hv).mpr (pos η hη)
end


variable {X : Type u} [TopologicalSpace X]
abbrev Base (n : ℕ) (X : Type u) [TopologicalSpace X] := Manifold n .euclidean X
abbrev Bulk (n : ℕ) (X : Type u) [TopologicalSpace X] :=
  Manifold (n+1) .halfSpace (X × unitInterval)
abbrev Ch (n : ℕ) (X : Type u) [TopologicalSpace X] := ModelData.ModelChart n .euclidean X

def edge (b : Bool) : ModelData.ModelChart 1 .halfSpace unitInterval :=
  if b then intervalRightChart else intervalLeftChart

lemma edge_cover (t : unitInterval) : ∃ b, t ∈ (edge b).source := by
  by_cases h : t.val < 1
  · exact ⟨false,h⟩
  · refine ⟨true,?_⟩
    change t ∈ intervalRightChart.source
    rw [intervalRightChart_source]
    change 0 < t.val
    exact zero_lt_one.trans_le (not_lt.mp h)

def patch (c : Ch n X) (b : Bool) := productChart (block n) c (edge b)

lemma patch_source (c : Ch n X) (b : Bool) (p : X × unitInterval) :
    p ∈ (patch c b).source ↔ p.1 ∈ c.source ∧ p.2 ∈ (edge b).source := by
  simp only [patch,productChart_source,mem_prod]

lemma first (c : Ch n X) (b : Bool) (p : X × unitInterval) (i : Fin n) :
    (patch c b p).val i.castSucc = (c p.1).val i :=
  appendCoordinates_castAdd n 1 _ i

lemma last (c : Ch n X) (b : Bool) (p : X × unitInterval) :
    (patch c b p).val (Fin.last n) = if b then 1 - p.2.val else p.2.val := by
  have h : (patch c b p).val (Fin.last n) = (edge b p.2).val (Fin.last 0) :=
    appendCoordinates_natAdd n 1 ((c p.1).val,(edge b p.2).val) (Fin.last 0)
  rw [h]
  cases b <;> rfl

variable {B : Base n X} {S : Bulk n X}
def Covers (B : Base n X) (S : Bulk n X) : Prop :=
  ∀ c ∈ B.smoothStructure.val, ∀ b, patch c b ∈ S.smoothStructure.val

lemma covers_exists (B : Base n X) : ∃ S, Covers B S := by
  obtain ⟨S,_,hs⟩ := exists_product_smoothManifold B intervalManifold (block n)
  refine ⟨S,fun c hc b => ?_⟩
  rw [hs]
  refine subset_maximalExtension (productAtlas_isContDiffAtlas (block n) _ _ _
    B.smoothStructure.property.1 intervalManifold.smoothStructure.property.1)
    ⟨c,hc,edge b,?_,rfl⟩
  cases b
  · exact intervalLeftChart_mem intervalManifold rfl
  · exact intervalRightChart_mem intervalManifold rfl

lemma patches (B : Base n X) (p : X × unitInterval) :
    ∃ c ∈ B.smoothStructure.val, ∃ b, p ∈ (patch c b).source := by
  obtain ⟨c,hc,hp⟩ := B.smoothStructure.property.1.1 p.1
  obtain ⟨b,hb⟩ := edge_cover p.2
  exact ⟨c,hc,b,(patch_source _ _ _).mpr ⟨hp,hb⟩⟩

def Clock (S : Bulk n X) (p : X × unitInterval) (g : TangentData.SmoothGerm S p) : Prop :=
  g.val = Germ.ofFun (fun y : X × unitInterval => y.2.val)

lemma clock_exists (h : Covers B S) (p : X × unitInterval) : ∃ g, Clock S p g := by
  obtain ⟨c,hc,b,hp⟩ := patches B p
  let z := coordinateGerm S p (patch c b) (h c hc b) hp (Fin.last n)
  cases b
  · refine ⟨z,?_⟩
    change Germ.ofFun (fun y => (patch c false y).val (Fin.last n)) = _
    exact Germ.coe_eq.mpr (Eventually.of_forall fun y => last c false y)
  · refine ⟨algebraMap ℝ (TangentData.SmoothGerm S p) 1 - z,?_⟩
    change Germ.ofFun (fun y => 1 - (patch c true y).val (Fin.last n)) = _
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun y => by simp [last]

lemma rate {p : X × unitInterval} {g : TangentData.SmoothGerm S p} (hg : Clock S p g)
    {c : Ch n X} {b : Bool} (G : TangentData.TangentSpace S p ≃ₗ[ℝ] R (n+1))
    (hG : IsChartCoordinates S p (patch c b) G) (v : TangentData.TangentSpace S p) :
    v.val g = slope b (G v) := by
  obtain ⟨z,hz,ez⟩ := hG
  unfold slope
  rw [ez]
  cases b
  · have e : z (Fin.last n) = g := by
      apply Subtype.ext
      rw [hz,hg]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun y => last c false y)
    rw [e]; rfl
  · have e : z (Fin.last n) = algebraMap ℝ (TangentData.SmoothGerm S p) 1 - g := by
      apply Subtype.ext
      rw [hz]
      change _ = Germ.ofFun (fun _ : X × unitInterval => (1 : ℝ)) - g.val
      rw [hg]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun y => last c true y)
    rw [e,map_sub,derivation_kills_constants,zero_sub]
    exact (neg_neg _).symm


def slice (t : unitInterval) (x : X) := (x,t)

lemma slice_smooth (h : Covers B S) (t : unitInterval) : IsSmooth B S (slice t) := by
  intro x
  obtain ⟨c,hc,hx⟩ := B.smoothStructure.property.1.1 x
  obtain ⟨b,hb⟩ := edge_cover t
  apply (manifoldContDiffAt_iff_oneChart _ _ _ B.smoothStructure.property.1
    S.smoothStructure.property.1 (slice t) x).mpr
  refine ⟨(continuous_id.prodMk continuous_const).continuousAt,c,hc,_,h c hc b,hx,
    (patch_source _ _ _).mpr ⟨hx,hb⟩,univ,isOpen_univ,mem_univ _,
    fun y => appendCoordinates n 1 (y,(edge b t).val),?_,Eventually.of_forall (fun _ => rfl)⟩
  exact ((appendCoordinates n 1).contDiff.comp
    (contDiff_id.prodMk contDiff_const)).contDiffOn

lemma slice_coords {p : X × unitInterval} {c : Ch n X} {b : Bool}
    (F : TangentData.TangentSpace B p.1 ≃ₗ[ℝ] R n)
    (G : TangentData.TangentSpace S p ≃ₗ[ℝ] R (n+1))
    (hF : IsChartCoordinates B p.1 c F) (hG : IsChartCoordinates S p (patch c b) G)
    (L : TangentData.TangentSpace B p.1 →ₗ[ℝ] TangentData.TangentSpace S p)
    (dL : IsDifferential B S (slice p.2) p.1 L) (v : TangentData.TangentSpace B p.1) :
    G (L v) = hor n (F v) := by
  obtain ⟨z,hz,ez⟩ := hG
  obtain ⟨w,hw,ew⟩ := hF
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [ez,hor_last]
    let r := if b then 1 - p.2.val else p.2.val
    refine (dL v (z (Fin.last n)) (algebraMap ℝ (TangentData.SmoothGerm B p.1) r)
      (fun y => (patch c b y).val (Fin.last n)) (hz _).symm ?_).trans
        (derivation_kills_constants _ _ _)
    exact Germ.coe_eq.mpr (Eventually.of_forall fun y => last c b (slice p.2 y))
  · rw [ez,hor_first,ew]
    apply dL v _ _ (fun y => (patch c b y).val i.castSucc) (hz _).symm
    rw [hw]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun y => first c b (slice p.2 y) i)

lemma slice_param (h : Covers B S) (t : unitInterval) : Param B S (slice t) := by
  have hs := slice_smooth h t
  refine ⟨hs,fun _ _ e => congrArg Prod.fst e,fun x => ?_⟩
  obtain ⟨L,dL,_⟩ := differential_exists _ _ _ hs x
  apply (MapClasses.smooth_tangent_invariants _ _ _ hs x L dL).2.1.mpr
  obtain ⟨c,hc,b,hp⟩ := patches B (x,t)
  have hx := ((patch_source _ _ _).mp hp).1
  let F := coordinateDerivationEquiv B x c hc hx
  let G := coordinateDerivationEquiv S (x,t) (patch c b) (h c hc b) hp
  have e := slice_coords (p := (x,t)) F G
    (coordinateDerivationEquiv_isChartCoordinates B x c hc hx)
    (coordinateDerivationEquiv_isChartCoordinates S _ _ (h c hc b) hp) L dL
  intro v w hv
  apply F.injective
  ext i
  exact (hor_first (F v) i).symm.trans ((congrFun
    ((e v).symm.trans ((congrArg G hv).trans (e w))) i.castSucc).trans (hor_first (F w) i))

lemma boundary_eq (h : Covers B S) :
    boundary S = range (slice (X := X) 0) ∪ range (slice 1) := by
  ext p
  obtain ⟨c,hc,b,hp⟩ := patches B p
  have ht := ((patch_source _ _ _).mp hp).2
  rw [intrinsicBoundary_iff_chart S (patch c b) (h c hc b) p hp]
  change (patch c b p).val (Fin.last n) = 0 ↔ _
  rw [last]
  constructor
  · intro he
    cases b
    · exact Or.inl ⟨p.1,Prod.ext rfl (Subtype.ext (show p.2.val = 0 from he).symm)⟩
    · exact Or.inr ⟨p.1,Prod.ext rfl (Subtype.ext (sub_eq_zero.mp he))⟩
  · rintro (⟨x,rfl⟩|⟨x,rfl⟩)
    · cases b
      · rfl
      · change (0 : unitInterval) ∈ intervalRightChart.source at ht
        rw [intervalRightChart_source] at ht
        exact (lt_irrefl (0 : ℝ) ht).elim
    · cases b
      · exact (lt_irrefl (1 : ℝ) ht).elim
      · exact sub_self (1 : ℝ)

variable (o : Orientation B)
abbrev Inc (B : Base n X) (S : Bulk n X) (p : X × unitInterval) :=
  TangentData.TangentSpace B p.1 →ₗ[ℝ] TangentData.TangentSpace S p

lemma readTime {p : X × unitInterval} {g : TangentData.SmoothGerm S p}
    (hg : Clock S p g) (L : Inc B S p) (dL : IsDifferential B S (slice p.2) p.1 L)
    (r : DeterminantRay S p)
    {c : Ch n X} {b : Bool}
    (F : TangentData.TangentSpace B p.1 ≃ₗ[ℝ] R n)
    (G : TangentData.TangentSpace S p ≃ₗ[ℝ] R (n+1))
    (hF : IsChartCoordinates B p.1 c F) (hG : IsChartCoordinates S p (patch c b) G) :
    PositiveTime L (fun v => v.val g) (o.val p.1) r ↔
      Module.Ray.map (determinantMap (n+1) G) r =
        Module.Ray.map (extend b n) (Module.Ray.map (determinantMap n F) (o.val p.1)) :=
  criterion (U := TangentData.TangentSpace B p.1) (V := TangentData.TangentSpace S p)
    L _ _ _ b F G (slice_coords (p := p) F G hF hG L dL) (rate hg G hG)

lemma point (h : Covers B S) (p : X × unitInterval) (g : TangentData.SmoothGerm S p)
    (hg : Clock S p g) (L : Inc B S p) (dL : IsDifferential B S (slice p.2) p.1 L) :
    ∃ r : DeterminantRay S p, PositiveTime L (fun v => v.val g) (o.val p.1) r := by
  obtain ⟨c,hc,b,hp⟩ := patches B p
  have hx := ((patch_source _ _ _).mp hp).1
  let F := coordinateDerivationEquiv B p.1 c hc hx
  let G := coordinateDerivationEquiv S p (patch c b) (h c hc b) hp
  obtain ⟨r,hr⟩ := (Module.Ray.map (determinantMap (n+1) G)).surjective
    (Module.Ray.map (extend b n) (Module.Ray.map (determinantMap n F) (o.val p.1)))
  exact ⟨r,(readTime o hg L dL r F G
    (coordinateDerivationEquiv_isChartCoordinates B _ c hc hx)
    (coordinateDerivationEquiv_isChartCoordinates S _ _ (h c hc b) hp)).mpr hr⟩

/-- In each product chart the coordinate ray is the image of the base
coordinate ray under a fixed linear equivalence, so it is locally constant. -/
lemma field (h : Covers B S)
    (g : ∀ p, TangentData.SmoothGerm S p) (hg : ∀ p, Clock S p (g p))
    (L : ∀ p, Inc B S p) (dL : ∀ p, IsDifferential B S (slice p.2) p.1 (L p)) :
    ∃ r : Orientation S, ∀ p, PositiveTime (L p) (fun v => v.val (g p)) (o.val p.1) (r.val p) := by
  choose r hr using fun p => point o h p (g p) (hg p) (L p) (dL p)
  refine ⟨⟨r,?_⟩,hr⟩
  let A : Set (ModelData.ModelChart (n+1) .halfSpace (X × unitInterval)) :=
    {e | ∃ c ∈ B.smoothStructure.val, ∃ b, e = patch c b}
  have sub : A ⊆ S.smoothStructure.val := by
    rintro _ ⟨c,hc,b,rfl⟩
    exact h c hc b
  have cov : ∀ p, ∃ e ∈ A, p ∈ e.source := by
    intro p
    obtain ⟨c,hc,b,hp⟩ := patches B p
    exact ⟨_,⟨c,hc,b,rfl⟩,hp⟩
  apply isContinuousRayField_of_cover A sub cov
  rintro K _ ⟨c,hc,b,rfl⟩
  obtain ⟨H⟩ := TangentBundle.fiberCoordinates_exists B
  let project : (patch c b).source → c.source := fun p =>
    ⟨p.val.1,((patch_source _ _ _).mp p.property).1⟩
  have hp : Continuous project := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have lc := ((o.property H c hc).comp_continuous hp).comp (Module.Ray.map (extend b n))
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  have eq (y : (patch c b).source) :
      Module.Ray.map (determinantCoordinates K (patch c b) (h c hc b) y) (r y.val) =
      Module.Ray.map (extend b n) (Module.Ray.map (determinantCoordinates H c hc (project y))
        (o.val y.val.1)) :=
    (readTime o (hg y.val) (L y.val) (dL y.val) (r y.val)
      (H.equiv c hc y.val.1 (project y).property)
      (K.equiv _ (h c hc b) y.val y.property)
      (H.isCoordinates _ _ _ _) (K.isCoordinates _ _ _ _)).mp (hr y.val)
  filter_upwards [lc.eventually_eq p] with y hy
  exact (eq y).trans (hy.trans (eq p).symm)

/-- An outward vector decreases time at zero and increases time at one. -/
lemma endpointRate (h : Covers B S) {p : X × unitInterval} {g : TangentData.SmoothGerm S p}
    (hg : Clock S p g) (v : TangentData.TangentSpace S p) (hv : NoForward S p v)
    (b : Bool) (he : p.2 = if b then 1 else 0) :
    if b then 0 < v.val g else v.val g < 0 := by
  obtain ⟨c,hc,hx⟩ := B.smoothStructure.property.1.1 p.1
  have hp : p ∈ (patch c b).source := by
    refine (patch_source _ _ _).mpr ⟨hx,?_⟩
    rw [he]
    cases b
    · exact (zero_lt_one : (0 : ℝ) < 1)
    · change (1 : unitInterval) ∈ intervalRightChart.source
      rw [intervalRightChart_source]
      exact (zero_lt_one : (0 : ℝ) < 1)
  have bd : p ∈ boundary S := by
    rw [boundary_eq h]
    cases b
    · exact Or.inl ⟨p.1,Prod.ext rfl he.symm⟩
    · exact Or.inr ⟨p.1,Prod.ext rfl he.symm⟩
  let G := coordinateDerivationEquiv S p (patch c b) (h c hc b) hp
  have hG := coordinateDerivationEquiv_isChartCoordinates S p _ (h c hc b) hp
  have hn : G v (Fin.last n) < 0 := lt_of_not_ge fun hl => hv
    ((boundary_curve_cones S ⟨p,bd⟩ (patch c b) (h c hc b) hp G hG .forward v).mpr hl)
  rw [rate hg G hG]
  cases b
  · exact hn
  · exact neg_pos.mpr hn

lemma reverseWedge {U V : Type u} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (L : U →ₗ[ℝ] V) (v : V) (η : ⋀[ℝ]^n U) :
    normalWedge L (-v) (-η) = normalWedge L v η := by
  apply Subtype.ext
  simp only [coe_normalWedge,map_neg,Submodule.coe_neg,neg_mul,mul_neg,neg_neg]

lemma negativeTime {U V : Type u} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    {L : U →ₗ[ℝ] V} {t : V → ℝ} {a : Module.Ray ℝ (⋀[ℝ]^n U)}
    {r : Module.Ray ℝ (⋀[ℝ]^(n+1) V)} (h : PositiveTime L t a r)
    (v : V) (hv : 0 < t (-v)) (η : ⋀[ℝ]^n U) (he : IsPositive (-a) η) :
    IsPositive r (normalWedge L v η) := by
  have hp := h (-v) hv (-η) ((posOpposite _ _).mp he)
  rw [reverseWedge] at hp
  exact hp

lemma zeroSign (h : Covers B S) (q : Orientation S) (x : X)
    (g : TangentData.SmoothGerm S (x,0)) (hg : Clock S (x,0) g)
    (L : Inc B S (x,0))
    (hq : PositiveTime L (fun v => v.val g) (o.val x) (q.val (x,0))) :
    ∀ v, NoForward S (x,0) v → ∀ η, IsPositive ((opposite o).val x) η →
      IsPositive (q.val (x,0)) (normalWedge L v η) := by
  intro v hv η he
  have hn : v.val g < 0 := endpointRate h hg v hv false rfl
  have ht : 0 < (-v).val g := neg_pos.mpr hn
  exact negativeTime (U := TangentData.TangentSpace B x)
    (V := TangentData.TangentSpace S (x,0)) hq v ht η he

def baseEnd (B : Base n X) (hc : IsClosedManifold B) (o : Orientation B) : Oriented n :=
  ⟨⟨⟨X,.euclidean,B⟩,hc⟩,o⟩

def bulkBody (S : Bulk n X) : Body (n+1) := ⟨X × unitInterval,.halfSpace,S⟩

lemma orientedEnds (h : Covers B S) (hc : IsClosedManifold B) :
    ∃ q : Orientation S,
      PositiveFace (A := (baseEnd B hc o).toClosed) (W := bulkBody S)
        (opposite o) q (slice 0) ∧
      PositiveFace (A := (baseEnd B hc o).toClosed) (W := bulkBody S)
        o q (slice 1) := by
  choose g hg using clock_exists h
  have df (p : X × unitInterval) : ∃ L : Inc B S p, IsDifferential B S (slice p.2) p.1 L :=
    (differential_exists _ _ _ (slice_smooth h p.2) p.1).exists
  choose L dL using df
  obtain ⟨q,hq⟩ := field o h g hg L dL
  have h1 (x : X) : ∀ v, NoForward S (x,1) v → ∀ η, IsPositive (o.val x) η →
      IsPositive (q.val (x,1)) (normalWedge (L (x,1)) v η) := by
    intro v hv η he
    have hn : 0 < v.val (g (x,1)) := endpointRate h (hg (x,1)) v hv true rfl
    exact hq (x,1) v hn η he
  exact ⟨q,fun x => ⟨L (x,0),dL (x,0),zeroSign o h q x _ (hg (x,0)) _ (hq (x,0))⟩,
    fun x => ⟨L (x,1),dL (x,1),h1 x⟩⟩

/-- A time-first cylinder on a Euclidean-model representative. -/
theorem self (hc : IsClosedManifold B) :
    ∃ H : Cobordism (baseEnd B hc o).toClosed (baseEnd B hc o).toClosed,
      ∃ q, compatible (A := baseEnd B hc o) (B := baseEnd B hc o) H q := by
  obtain ⟨S,h⟩ := covers_exists B
  obtain ⟨q,l,r⟩ := orientedEnds o h hc
  let M := baseEnd B hc o
  let W := bulkBody S
  have := hc.1
  obtain ⟨F,G,ef,eg,d,c⟩ := makeEnds (A := M.toClosed) (B := M.toClosed) W
    (slice 0) (slice 1) (slice_param h 0) (slice_param h 1)
    (fun _ _ e => zero_ne_one (congrArg Prod.snd e)) (boundary_eq h)
  have left : PositiveFace (A := M.toClosed) (W := W) (opposite M.orient) q F.map := by
    rw [ef]
    exact l
  have right : PositiveFace (A := M.toClosed) (W := W) M.orient q G.map := by
    rw [eg]
    exact r
  obtain ⟨u,hu,su⟩ := readFace F _ _ left
  exact ⟨⟨W,inferInstanceAs (CompactSpace (X × unitInterval)),F,G,d,c⟩,q,
    ⟨u,hu,incomingSign su⟩,readFace G _ _ right⟩

end Time

theorem orientedRefl (P : range (@orientedClassOf.{u} n)) : orientedCobordant P P := by
  obtain ⟨M,m⟩ := P.property
  obtain ⟨B,hf,hg⟩ := exists_boundaryless_euclidean_smoothManifold M.smooth M.closed.2
  obtain ⟨F,dF,dG⟩ := identity_differential_equiv M.smooth B hf hg
  let o : Orientation B := ⟨fun p => Module.Ray.map (determinantMap n (F p)) (M.orient.val p),
    by
      simpa only [LinearEquiv.symm_symm,id_eq] using
        (pullbackRayField_continuous B M.smooth id hg M.orient (fun p => (F p).symm) dG)⟩
  have hc : IsClosedManifold B := ⟨M.closed.1,intrinsicBoundary_euclidean B⟩
  let N := Time.baseEnd B hc o
  have e : N ∈ P.val := by
    rw [← m]
    exact ⟨id,⟨hf,id,hg,fun _ => rfl,fun _ => rfl⟩,fun x => ⟨F x,dF x,rfl⟩⟩
  exact ⟨N,e,N,e,Time.self o hc⟩

theorem equivalence : equivalenceType.{u} := fun n =>
  ⟨unoriented n,orientedRefl,fun h => orientedSymm h,fun h k => orientedTrans h k⟩

end JointTopology.C3_1
