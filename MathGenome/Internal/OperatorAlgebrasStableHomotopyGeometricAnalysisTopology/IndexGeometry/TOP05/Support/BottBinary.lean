import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BottBinary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottLoopInverse

noncomputable section
namespace IndexGeometry.TOP05.BottBinary
open BottBinarySpec BottLoopInverseSpec BottLoopInverse BottSpaceSpec ThomTowerSpec
open Set Topology JointTopology.Bundles.Grass
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section ProductTopology
variable {X : Type} [TopologicalSpace X] [T2Space X]

private lemma thicken {A K W : Set X} (a : IsCompact A) (k : IsCompact K)
    (w : IsOpen W) (h : A ⊆ W) :
    ∃ C : Set X, IsCompact C ∧ C ⊆ W ∧
      ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ V ∩ (K ∪ A) ⊆ C := by
  obtain ⟨V,T,v,t,av,dt,dis⟩ := SeparatedNhds.of_isCompact_isCompact a
    ((k.union a).diff w) (disjoint_left.mpr fun _ ha hd => hd.2 (h ha))
  refine ⟨(K ∪ A) \ T,(k.union a).diff t,?_,V,v,av,?_⟩
  · intro x hx
    by_contra hn
    exact hx.2 (dt ⟨hx.1,hn⟩)
  · exact fun _ hx => ⟨hx.2,disjoint_left.mp dis hx.1⟩

private def Expands (K A C : Set X) :=
  ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ V ∩ (K ∪ A) ⊆ C

omit [T2Space X] in
private lemma grows {K A C : Set X} (h : Expands K A C) : A ⊆ C := by
  obtain ⟨_,_,hv,hs⟩ := h
  exact fun x hx => hs ⟨hv hx,Or.inr hx⟩

variable [CompactlyGeneratedSpace X] (K : ℕ → Set X) (mono : Monotone K)
  (cof : ∀ S : Set X, IsCompact S → ∃ n, S ⊆ K n)

omit [T2Space X] in
include mono cof in
private lemma open_union (A : ℕ → Set X) (e : ∀ n, Expands (K n) (A n) (A (n+1))) :
    IsOpen (⋃ n, A n) := by
  have m : Monotone A := monotone_nat_of_le_succ fun n => grows (e n)
  apply CompactlyGeneratedSpace.isOpen'
  intro Y _ _ _ f hf
  obtain ⟨n,hn⟩ := cof _ (isCompact_range hf)
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show f y ∈ ⋃ n, A n from hy)
  obtain ⟨V,v,a,c⟩ := e (max i n)
  refine ⟨f ⁻¹' V,?_,v.preimage hf,a (m (le_max_left i n) hi)⟩
  exact fun z hz => mem_iUnion.mpr ⟨_,c ⟨hz,Or.inl
    (mono (le_max_right i n) (hn (mem_range_self z)))⟩⟩

include mono cof in
theorem generated_square (k : ∀ n, IsCompact (K n)) : CompactlyGeneratedSpace (X × X) := by
  apply compactlyGeneratedSpace_of_isClosed_of_t2
  intro S hs
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  rintro ⟨x,y⟩ h
  let R := {p : Set X × Set X // IsCompact p.1 ∧ IsCompact p.2 ∧ p.1 ×ˢ p.2 ⊆ Sᶜ}
  have step (n : ℕ) (p : R) : ∃ q : R, Expands (K n) p.val.1 q.val.1 ∧
      Expands (K n) p.val.2 q.val.2 := by
    obtain ⟨a,b,d⟩ := p.property
    obtain ⟨U,V,u,v,au,bv,r⟩ := generalized_tube_lemma a b
      (hs _ (((k n).union a).prod ((k n).union b))).isOpen_compl
      (fun z hz bad => d hz bad.1)
    obtain ⟨A,ca,ua,ea⟩ := thicken a (k n) u au
    obtain ⟨B,cb,vb,eb⟩ := thicken b (k n) v bv
    refine ⟨⟨(A ∩ (K n ∪ p.val.1),B ∩ (K n ∪ p.val.2)),
      ca.inter_right ((k n).union a).isClosed,cb.inter_right ((k n).union b).isClosed,
      fun z hz bad => r ⟨ua hz.1.1,vb hz.2.1⟩ ⟨bad,hz.1.2,hz.2.2⟩⟩,?_,?_⟩
    · obtain ⟨T,t,i,j⟩ := ea
      exact ⟨T,t,i,fun z hz => ⟨j hz,hz.2⟩⟩
    · obtain ⟨T,t,i,j⟩ := eb
      exact ⟨T,t,i,fun z hz => ⟨j hz,hz.2⟩⟩
  choose next hn using step
  let start : R := ⟨({x},{y}),isCompact_singleton,isCompact_singleton,by
    rintro ⟨a,b⟩ ⟨(ha : a = x),(hb : b = y)⟩
    subst a b
    exact h⟩
  let p : ℕ → R := Nat.rec start next
  let A := fun n => (p n).val.1
  let B := fun n => (p n).val.2
  have ea : ∀ n, Expands (K n) (A n) (A (n+1)) := fun n => (hn n (p n)).1
  have eb : ∀ n, Expands (K n) (B n) (B (n+1)) := fun n => (hn n (p n)).2
  have ma : Monotone A := monotone_nat_of_le_succ fun n => grows (ea n)
  have mb : Monotone B := monotone_nat_of_le_succ fun n => grows (eb n)
  refine ⟨_,?_,(open_union K mono cof A ea).prod (open_union K mono cof B eb),
    mem_iUnion.mpr ⟨0,rfl⟩,mem_iUnion.mpr ⟨0,rfl⟩⟩
  rintro z ⟨ha,hb⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  obtain ⟨j,hj⟩ := mem_iUnion.mp hb
  exact (p (max i j)).property.2.2 ⟨ma (le_max_left i j) hi,mb (le_max_right i j) hj⟩

end ProductTopology

lemma bu_square (B : BU) : CompactlyGeneratedSpace (B.Space × B.Space) := by
  let := B.tower.cw
  let := bu_generated B
  let J (r N : ℕ) (w : Plane ℂ r ↑N) := B.tower.inc r (extendPlane le_top w)
  have c (r N) : IsCompact (range (J r N)) := by
    let := Schubert.compact_planes ℂ r N
    obtain ⟨M,_⟩ := Schubert.ordinary ℂ
    exact isCompact_range ((B.tower.emb r).continuous.comp
      ((M r).stages N).choose_spec.2.2.1.continuous)
  let K (n : ℕ) := ⋃ r ≤ n, ⋃ N ≤ n, range (J r N)
  apply generated_square K
  · intro i j h
    exact iUnion₂_mono' fun r hr => ⟨r,hr.trans h,
      iUnion₂_mono' fun N hN => ⟨N,hN.trans h,Subset.rfl⟩⟩
  · intro S hs
    let := isCompact_iff_compactSpace.mp hs
    obtain ⟨r,g,hg⟩ := B.stages.2.2 S ⟨_,continuous_subtype_val⟩
    obtain ⟨N,q,hq⟩ := Grassmann.reduction.1 ℂ r S g
    refine ⟨max r N,fun x hx => mem_iUnion₂.mpr ⟨r,le_max_left _ _,
      mem_iUnion₂.mpr ⟨N,le_max_right _ _,q ⟨x,hx⟩,?_⟩⟩⟩
    exact (congrArg (B.tower.inc r) (hq ⟨x,hx⟩)).trans (hg ⟨x,hx⟩)
  · exact fun n => (finite_le_nat n).isCompact_biUnion fun r _ =>
      (finite_le_nat n).isCompact_biUnion fun N _ => c r N

attribute [local instance] BottLoopInverse.unionTopology
variable (U : StageUnion)

lemma pair_stage (x y : U.S) :
    ∃ k a b, U.j k a = x ∧ U.j k b = y := by
  obtain ⟨i,a,rfl⟩ := U.cover x
  obtain ⟨j,b,rfl⟩ := U.cover y
  obtain ⟨c,hc⟩ := stage_mono U (le_max_left i j) (mem_range_self a)
  obtain ⟨d,hd⟩ := stage_mono U (le_max_right i j) (mem_range_self b)
  exact ⟨_,c,d,hc,hd⟩

abbrev Operation := ∀ k : ℕ, C(Loops k × Loops k,Loops k)

lemma descend_binary (m : Operation)
    (compat : ∀ k a b, U.i k (m k (a,b)) = m (k+1) (U.i k a,U.i k b)) :
    ∃ M : U.S → U.S → U.S, ∀ k a b, M (U.j k a) (U.j k b) = U.j k (m k (a,b)) := by
  have lift {k n : ℕ} (le : k ≤ n) (a b : Loops k) :
      ∃ c d, U.j n c = U.j k a ∧ U.j n d = U.j k b ∧
        U.j n (m n (c,d)) = U.j k (m k (a,b)) := by
    induction le with
    | refl => exact ⟨a,b,rfl,rfl,rfl⟩
    | @step i _ ih =>
      obtain ⟨c,d,hc,hd,e⟩ := ih
      exact ⟨_,_,(U.compat i c).trans hc,(U.compat i d).trans hd,
        by rw [← compat,U.compat,e]⟩
  choose n a b ha hb using pair_stage U
  refine ⟨fun x y => U.j _ (m (n x y) (a x y,b x y)),?_⟩
  intro k v w
  let x := U.j k v
  let y := U.j k w
  obtain ⟨c,d,hc,hd,e⟩ := lift (le_max_left (n x y) k) (a x y) (b x y)
  obtain ⟨p,q,hp,hq,f⟩ := lift (le_max_right (n x y) k) v w
  have cp := U.inj _ (hc.trans ((ha x y).trans hp.symm))
  have dq := U.inj _ (hd.trans ((hb x y).trans hq.symm))
  rw [cp,dq] at e
  exact e.symm.trans f

private def invert {k : ℕ} (x : G k) : G k :=
  ⟨x.val⁻¹,by
    change (Matrix.conjTranspose x.val.val).det = 1
    rw [Matrix.det_conjTranspose,x.property,star_one]⟩

private lemma invert_base (k) : invert (base k) = base k :=
  Subtype.ext inv_one

private def invLoop (k : ℕ) : C(Loops k,Loops k) :=
  StableUnitary.loopFamily (fun x t => invert (x t))
    (by
      have h : Continuous fun p : Loops k × I => p.1 p.2 := continuous_fst.eval continuous_snd
      exact (continuous_subtype_val.comp h).inv.subtype_mk _)
    (fun x => by rw [Path.source,invert_base])
    (fun x => by rw [Path.target,invert_base])

structure Operations (m : Operation) where
  M : U.S → U.S → U.S
  stage : ∀ k a b, M (U.j k a) (U.j k b) = U.j k (m k (a,b))
  inv : C(U.S,U.S)
  unitL : ∀ x, M U.e x = x
  unitR : ∀ x, M x U.e = x
  cancel : ∀ x y, M x (M (inv x) y) = y
  inverse : ∀ x, M (inv x) x = U.e

lemma operations (m : Operation) (pw : ∀ k a b, Product a b (m k (a,b)))
    (unit : ∀ k a, m k (Path.refl _,a) = a ∧ m k (a,Path.refl _) = a)
    (assoc : ∀ k a b c, m k (m k (a,b),c) = m k (a,m k (b,c)))
    (compat : ∀ k a b, U.i k (m k (a,b)) = m (k+1) (U.i k a,U.i k b)) :
    Nonempty (Operations U m) := by
  obtain ⟨M,hM⟩ := descend_binary U m compat
  have l (k) (a : Loops k) : m k (invLoop k a,a) = Path.refl _ := by
    apply Path.ext
    funext t
    exact Subtype.ext ((pw k _ _ t).trans (inv_mul_cancel (a t).val))
  have r (k) (a : Loops k) : m k (a,invLoop k a) = Path.refl _ := by
    apply Path.ext
    funext t
    exact Subtype.ext ((pw k _ _ t).trans (mul_inv_cancel (a t).val))
  have iu (k) : U.i k (Path.refl _) = Path.refl _ :=
    U.inj _ (by rw [U.compat,U.unit,U.unit])
  have ci (k) (a : Loops k) : invLoop (k+1) (U.i k a) = U.i k (invLoop k a) := by
    have e := compat k a (invLoop k a)
    rw [r,iu] at e
    calc
      _ = m _ (invLoop _ (U.i k a),m _ (U.i k a,U.i k (invLoop k a))) := by
        rw [← e,(unit _ _).2]
      _ = _ := by rw [← assoc,l,(unit _ _).1]
  obtain ⟨i,hi⟩ := descend U
    (fun k => ⟨fun a => U.j k (invLoop k a),(continuous_stage U k).comp (invLoop k).continuous⟩)
    (fun k a => by change U.j _ (invLoop _ _) = _; rw [ci,U.compat]; rfl)
  change ∀ k a, i (U.j k a) = U.j k (invLoop k a) at hi
  refine ⟨M,hM,i,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨k,a,rfl⟩ := U.cover x
    rw [← U.unit k,hM,(unit _ _).1]
  · intro x
    obtain ⟨k,a,rfl⟩ := U.cover x
    rw [← U.unit k,hM,(unit _ _).2]
  · intro x y
    obtain ⟨k,a,b,rfl,rfl⟩ := pair_stage U x y
    rw [hi,hM,hM,← assoc,r,(unit _ _).1]
  · intro x
    obtain ⟨k,a,rfl⟩ := U.cover x
    rw [hi,hM,l,U.unit]

variable {U} {m : Operation}

lemma Operations.cont (o : Operations U m) (c : columns) (l : loopFiber)
    {X : Type} [TopologicalSpace X] [CompactlyGeneratedSpace X] {f g : X → U.S}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => o.M (f x) (g x) := by
  apply continuous_binary U c l (admissible_of_continuous U c l hf)
    (admissible_of_continuous U c l hg) o.M
  intro k
  exact ((continuous_stage U k).comp (m k).continuous).congr fun x => (o.stage k x.1 x.2).symm

section Join
variable {Y : Type}
private def clip (r : ℝ) : I := projIcc 0 1 zero_le_one r
private lemma clip0 : clip 0 = 0 := projIcc_left _
private lemma clip1 : clip 1 = 1 := projIcc_right _

private def splice (a b : I → Y) (t : I) :=
  if (t : ℝ) ≤ 1/2 then a (clip (2*t)) else b (clip (2*t-1))

private lemma splice0 (a b : I → Y) : splice a b 0 = a 0 := by
  norm_num [splice,clip0]
private lemma splice1 (a b : I → Y) : splice a b 1 = b 1 := by
  norm_num [splice,clip1]

private lemma splice_cont [TopologicalSpace Y] {X : Type} [TopologicalSpace X] (a b : X → I → Y)
    (ha : Continuous fun z : I × X => a z.2 z.1)
    (hb : Continuous fun z : I × X => b z.2 z.1)
    (e : ∀ x, a x 1 = b x 0) :
    Continuous fun z : I × X => splice (a z.2) (b z.2) z.1 := by
  have ht : Continuous fun z : I × X => (z.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hc : Continuous clip := continuous_projIcc (h := zero_le_one)
  unfold splice
  apply continuous_if_le ht continuous_const
  · exact (ha.comp ((hc.comp (continuous_const.mul ht)).prodMk continuous_snd)).continuousOn
  · exact (hb.comp ((hc.comp ((continuous_const.mul ht).sub continuous_const)).prodMk
      continuous_snd)).continuousOn
  · intro z hz
    change (z.1 : ℝ) = 1/2 at hz
    rw [hz,show (2:ℝ)*(1/2) = 1 by norm_num,sub_self,clip1,clip0,e]
end Join

variable {B : BU} {L : U.S → B.Space} (o : Operations U m) (R : Inverse B U L)

/-- Correct the product of the two deformations by the inverse deformation
of the product. On either axis the varying factors cancel exactly. -/
def correction (x y : U.S) (t : I) : U.S :=
  o.M (o.M (R.D (t,x)) (R.D (t,y)))
    (o.M (o.inv (R.D (t,o.M x y))) (R.g (L (o.M x y))))

def compareProduct (x y : U.S) : I → B.Space :=
  splice (fun t => L (correction o R x y t)) (fun t => R.H (t,L (o.M x y)))

def unitPath (x : B.Space) : I → B.Space :=
  splice (fun _ => L (R.g x)) (fun t => R.H (t,x))

lemma correction_one (x y : U.S) : correction o R x y 1 = R.g (L (o.M x y)) := by
  simp only [correction,R.right,o.cancel]

lemma comparison_zero (x y : U.S) :
    compareProduct o R x y 0 = L (o.M (R.g (L x)) (R.g (L y))) := by
  rw [compareProduct,splice0]
  simp only [correction,R.left,o.inverse,o.unitR]

lemma comparison_one (x y : U.S) : compareProduct o R x y 1 = L (o.M x y) := by
  rw [compareProduct,splice1,R.finish]

lemma comparison_axes (x : U.S) :
    compareProduct o R U.e x = unitPath R (L x) ∧
    compareProduct o R x U.e = unitPath R (L x) := by
  simp only [compareProduct,unitPath,correction,R.based,o.unitL,o.unitR,o.cancel,and_self]

lemma compare_cont (c : columns) (l : loopFiber) (hL : Continuous L) (k : ℕ) :
    Continuous fun z : I × Loops k × Loops k =>
      compareProduct o R (U.j k z.2.1) (U.j k z.2.2) z.1 := by
  let := loops_first k
  have a : Continuous fun z : I × Loops k × Loops k => U.j k z.2.1 :=
    (continuous_stage U k).comp continuous_snd.fst
  have b : Continuous fun z : I × Loops k × Loops k => U.j k z.2.2 :=
    (continuous_stage U k).comp continuous_snd.snd
  have p := o.cont c l a b
  have d := continuous_deformation U L R
  have g := continuous_inverse_map U L R
  apply splice_cont
    (fun z : Loops k × Loops k => fun t => L (correction o R (U.j k z.1) (U.j k z.2) t))
    (fun z t => R.H (t,L (o.M (U.j k z.1) (U.j k z.2))))
  · exact hL.comp (o.cont c l
      (o.cont c l (d.comp (continuous_fst.prodMk a)) (d.comp (continuous_fst.prodMk b)))
      (o.cont c l (o.inv.continuous.comp (d.comp (continuous_fst.prodMk p)))
        (g.comp (hL.comp p))))
  · exact R.H.continuous.comp (continuous_fst.prodMk (hL.comp p))
  · intro z
    rw [correction_one,R.start]

lemma pad_eq {k} {a : Loops k} {b : Loops (k+1)} (h : Pad a b) :
    ∀ A : StageUnion, A.j (k+1) b = A.j k a := by
  intro A
  have e : b = A.i k a := by
    apply Path.ext
    funext t
    exact Subtype.ext (Subtype.ext ((h t).trans (A.standard k a t).symm))
  rw [e,A.compat]

theorem existence : BottBinarySpec.existence := by
  intro _ c l _ _ _ _ B F U L res R m pw unit assoc compat
  obtain ⟨o⟩ := operations U m pw unit assoc compat
  have hL := continuous_L U F L res
  have g := continuous_inverse_map U L R
  let := bu_square B
  let s : C(B.Space × B.Space,B.Space) := ⟨fun z => L (o.M (R.g z.1) (R.g z.2)),
    hL.comp (o.cont c l (g.comp continuous_fst) (g.comp continuous_snd))⟩
  let u : C(I × B.Space,B.Space) := ⟨fun z => unitPath R z.2 z.1,
    splice_cont (fun x _ => L (R.g x)) (fun x t => R.H (t,x))
      (hL.comp (g.comp continuous_snd)) R.H.continuous (fun x => (R.start x).symm)⟩
  refine ⟨s,u,u,?_,fun k => ⟨_,compare_cont o R c l hL k⟩,?_,?_,?_⟩
  · constructor
    · intro x
      simp only [u,s,ContinuousMap.coe_mk,unitPath,splice0,splice1,R.finish,R.point,
        o.unitL,o.unitR,and_self]
    · intro t
      have e : unitPath R B.pt t = B.pt := by
        unfold unitPath splice
        split
        · rw [R.point,point_L U F L res]
        · exact R.fixed _
      exact ⟨e,e⟩
  · intro k a b
    simp only [s,ContinuousMap.coe_mk,comparison_zero,comparison_one,o.stage,res,and_self]
  · intro k a t
    obtain ⟨hl,hr⟩ := comparison_axes o R (U.j k a)
    rw [res] at hl hr
    simp only [u,ContinuousMap.coe_mk,U.unit,hl,hr,and_self]
  · intro k a b x y hx hy t
    simp only [ContinuousMap.coe_mk,pad_eq hx U,pad_eq hy U]

end IndexGeometry.TOP05.BottBinary
