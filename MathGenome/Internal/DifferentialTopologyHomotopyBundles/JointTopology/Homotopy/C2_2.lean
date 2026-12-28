import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWStep
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HAttConn
import Batteries.Tactic.OpenPrivate

noncomputable section
open P202.Cellular Set Topology P202Specs.Topology
open scoped unitInterval
universe u
namespace JointTopology.Homotopy.C2_2
open HReplacements.Spec HRel.Spec HCWStep.Spec C1_2.Spec
open private embedding slide proj from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCylinder
open private oldSkeleton compareCyl liftClass projWeak from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWStep
set_option maxHeartbeats 800000

theorem attachments : Spec.attachments.{u} :=
  ⟨HAttConn.connectivity,HAttConn.stagedConnectivity⟩

variable {X : Type u} [TopologicalSpace X] [CompactlyGeneratedSpace X]

private structure Stage (X : Type u) [TopologicalSpace X] (n : ℕ) where
  Y : Type u
  [top : TopologicalSpace Y]
  [cw : CWStructure Y]
  f : C(Y,X)
  conn : relativeConnected n (range (cylinderIn f))

attribute [instance] Stage.top Stage.cw

private lemma nextStage {n : ℕ} (S : Stage X n) :
    ∃ (T : Stage X (n+1)) (i : C(S.Y,T.Y)), HCWGlueSpec.SubcomplexMap i ∧
      T.f.comp i = S.f ∧ ∀ m : ℕ, m ≤ n → skeleton T.Y m ⊆ i '' skeleton S.Y m := by
  obtain ⟨_,_,_,a,W,g,_,sub,ext,conn⟩ := HCWStep.step (TopCat.of S.Y) X S.f n S.conn
  let := W.cw
  exact ⟨⟨_,g,conn⟩,_,sub,ext,oldSkeleton a W⟩

private lemma sequence {r : ℕ} (B : Stage X r) :
    ∃ (S : ∀ n : ℕ, Stage X (r+n)), S 0 = B ∧
      ∀ n, ∃ i : C((S n).Y,(S (n+1)).Y), HCWGlueSpec.SubcomplexMap i ∧
        (S (n+1)).f.comp i = (S n).f ∧
        ∀ m : ℕ, m ≤ r+n → skeleton (S (n+1)).Y m ⊆ i '' skeleton (S n).Y m := by
  let S : ∀ n : ℕ, Stage X (r+n) := Nat.rec B (fun _ s => (nextStage s).choose)
  exact ⟨S,rfl,fun n => (nextStage (S n)).choose_spec⟩

omit [CompactlyGeneratedSpace X] in
private lemma colimit (Y : ℕ → Type u) [∀ n, TopologicalSpace (Y n)]
    (i : ∀ n, C(Y n,Y (n+1))) (inj : ∀ n, Function.Injective (i n))
    (f : ∀ n, C(Y n,X)) (hf : ∀ n, (f (n+1)).comp (i n) = f n) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (j : ∀ n, C(Y n,Z)) (g : C(Z,X)),
      (∀ n, Function.Injective (j n)) ∧ (∀ n, (j (n+1)).comp (i n) = j n) ∧
      (∀ z, ∃ n, z ∈ range (j n)) ∧
      (∀ B : Set Z, IsClosed B ↔ ∀ n, IsClosed (j n ⁻¹' B)) ∧
      ∀ n, g.comp (j n) = f n := by
  let h : (Σ n, Y n) → (Σ n, Y n) := fun p => ⟨p.1+1,i p.1 p.2⟩
  have hi : Function.Injective h := by
    rintro ⟨n,x⟩ ⟨m,y⟩ e
    have : n = m := Nat.succ.inj (congrArg Sigma.fst e)
    subst m
    exact congrArg (Sigma.mk n) (inj n (Sigma.mk.inj e).2.eq)
  let R (p q : Σ n, Y n) := h p = q
  let j (n) : C(Y n,Quot R) :=
    ⟨fun x => Quot.mk R ⟨n,x⟩, continuous_quot_mk.comp continuous_sigmaMk⟩
  let F : (Σ n, Y n) → X := fun p => f p.1 p.2
  let g : C(Quot R,X) := ⟨Quot.lift F (by
    rintro ⟨n,x⟩ _ (rfl : h _ = _)
    exact (DFunLike.congr_fun (hf n) x).symm),
    continuous_quot_lift _ (continuous_sigma_iff.mpr fun n => (f n).continuous)⟩
  refine ⟨Quot R,inferInstance,j,g,?_,fun n => ContinuousMap.ext fun x =>
    (Quot.sound (r := R) (show R ⟨n,x⟩ (h ⟨n,x⟩) from rfl)).symm,?_,?_,fun _ => rfl⟩
  · intro n x y e
    let P (p : Σ n, Y n) := ∃ a b : ℕ, h^[a] ⟨n,x⟩ = h^[b] p
    let Q : Quot R → Prop := Quot.lift P (by
      intro p q hp
      change h p = q at hp
      subst q
      apply propext
      constructor
      · rintro ⟨a,b,eq⟩
        exact ⟨a+1,b,by rw [Function.iterate_succ_apply',eq,← Function.iterate_succ_apply' h b,
          Function.iterate_succ_apply]⟩
      · rintro ⟨a,b,eq⟩
        exact ⟨a,b+1,by rw [Function.iterate_succ_apply,eq]⟩)
    have qx : Q (j n x) := ⟨0,0,rfl⟩
    rw [e] at qx
    obtain ⟨a,b,eq⟩ := qx
    have level (k : ℕ) (p : Σ n, Y n) : (h^[k] p).1 = p.1 + k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply']; exact congrArg Nat.succ ih
    have ab := congrArg Sigma.fst eq
    rw [level,level] at ab
    obtain rfl := Nat.add_left_cancel ab
    exact (Sigma.mk.inj (hi.iterate a eq)).2.eq
  · rintro ⟨n,x⟩
    exact ⟨n,x,rfl⟩
  · intro B
    rw [isQuotientMap_quot_mk.isClosed_preimage.symm, isClosed_sigma_iff]
    rfl


variable {r : ℕ} (S : ∀ n : ℕ, Stage X (r+n))
  {Z : Type u} [TopologicalSpace Z] [CWStructure Z]
  (j : ∀ n, C((S n).Y,Z))

omit [CompactlyGeneratedSpace X] in
private lemma bounded (mono : Monotone (fun n => range (j n)))
    (charts : ∀ m (c : Cell Z m), ∃ (n : ℕ) (d : Cell (S n).Y m),
        characteristic Z m c = (j n).comp (characteristic (S n).Y m d))
    (K : Set Z) (hK : IsCompact K) : ∃ n, K ⊆ range (j n) := by
  obtain ⟨A,fin,sub⟩ := CWTopology.compact K hK
  let L := {d : Σ n, Cell Z n | d.2 ∈ A.cells d.1}
  let : Finite L := fin.to_subtype
  have each (p : L) : ∃ n, openCell Z p.val.1 p.val.2 ⊆ range (j n) := by
    obtain ⟨n,d,e⟩ := charts _ p.val.2
    refine ⟨n,?_⟩
    rintro _ ⟨x,rfl⟩
    unfold interiorMap
    rw [e]
    exact ⟨_,rfl⟩
  choose N hN using each
  obtain ⟨b,hb⟩ := (finite_range N).bddAbove
  refine ⟨b,fun z hz => ?_⟩
  have hz' := sub hz
  simp only [Subcomplex.carrier,mem_iUnion] at hz'
  obtain ⟨m,c,h⟩ := hz'
  let p : L := ⟨⟨m,c.val⟩,c.property⟩
  exact mono (hb (mem_range_self p)) (hN p h)

private lemma unionWeak (g : C(Z,X))
    (emb : ∀ n, HCWGlueSpec.SubcomplexMap (j n))
    (ext : ∀ n, g.comp (j n) = (S n).f)
    (mono : Monotone (fun n => range (j n)))
    (charts : ∀ m (c : Cell Z m), ∃ (n : ℕ) (d : Cell (S n).Y m),
        characteristic Z m c = (j n).comp (characteristic (S n).Y m d)) :
    HPi.Spec.weakEquivalence g := by
  let := C1_6.cwGenerated Z
  let : ∀ n, CompactlyGeneratedSpace (S n).Y := fun n => C1_6.cwGenerated _
  let e := (embedding g).toHomeomorph
  have ew : HPi.Spec.weakEquivalence (⟨e,e.continuous⟩ : C(Z,range (cylinderIn g))) := by
    apply HWeakLaws.ofHomotopyInverse
    refine ⟨⟨e.symm,e.symm.continuous⟩,?_,?_⟩
    · exact (show (⟨e.symm,e.symm.continuous⟩ : C(_,Z)).comp ⟨e,e.continuous⟩ =
        ContinuousMap.id _ from ContinuousMap.ext e.symm_apply_apply) ▸
          ContinuousMap.Homotopic.refl _
    · rw [show (⟨e,e.continuous⟩ : C(Z,_)).comp ⟨e.symm,e.symm.continuous⟩ =
        ContinuousMap.id _ from ContinuousMap.ext e.apply_symm_apply]
  let inc : C(range (cylinderIn g),cylinder g) := ⟨Subtype.val, continuous_subtype_val⟩
  suffices hw : HPi.Spec.weakEquivalence inc from
    (HWeakLaws.twoOfThree _ _).1 ((HWeakLaws.twoOfThree _ _).1 ew hw) (projWeak g)
  apply (HRelWeak.vanishing _).mpr
  constructor
  · intro p
    obtain ⟨k,_,ke,kt,_⟩ := compareCyl (S 0).f g (j 0) (ext 0)
    obtain ⟨D,d0,d1,-⟩ := slide g
    obtain ⟨⟨_,z,rfl⟩,h⟩ := (S 0).conn.1 (cylinderTarget (S 0).f (cylinderProj g p))
    refine ⟨base g (j 0 z),Joined.trans (y := cylinderTarget g (cylinderProj g p)) ?_ ?_⟩
    · exact ⟨{ toFun := D p, continuous_toFun := (D p).continuous,
               source' := d0 p, target' := d1 p }⟩
    · change Joined _ (cylinderIn g (j 0 z))
      rw [← ke,← kt]
      exact h.map k.continuous
  intro m
  rintro ⟨_,y,rfl⟩
  suffices null : ∀ c : relativePi m (range (cylinderIn g)) (base g y),
      c = constantClass m _ _ from ⟨fun a b => (null a).trans (null b).symm⟩
  intro c
  induction c using Quotient.inductionOn with
  | h a =>
    let F := e.symm ∘ (topFace a).val
    obtain ⟨b,hb⟩ := bounded S j mono charts _ ((isCompact_range
      (e.symm.continuous.comp (topFace a).val.continuous)).insert y)
    let n := b + (m+1)
    have sub : insert y (range F) ⊆ range (j n) := hb.trans (mono (Nat.le_add_right _ _))
    obtain ⟨z,hz⟩ := sub (mem_insert _ _)
    subst y
    let f := (S n).f
    obtain ⟨k,hk,ke,_,_⟩ := compareCyl f g (j n) (ext n)
    let l := cylinderIn g ∘ j n
    have sl : range l ⊆ range (cylinderIn g) := by
      rintro _ ⟨v,rfl⟩; exact ⟨j n v,rfl⟩
    have top (w) : a.val (w,1) ∈ range l := by
      obtain ⟨v,hv⟩ := sub (mem_insert_of_mem _ (mem_range_self w))
      refine ⟨v,?_⟩
      unfold l Function.comp
      rw [hv]
      exact congrArg Subtype.val (e.apply_symm_apply ((topFace a).val w))
    obtain ⟨t,ht⟩ := liftClass _ (embedding f) l
      ((embedding g).comp (emb n).1.isEmbedding) k hk ke _ sl z a top
    change cls a = _
    refine ht.symm.trans ?_
    rw [((S n).conn.2 m (by unfold n; omega) (base f z)).elim t (constantClass m _ _)]
    apply congrArg (fun b : relativeCube m (range (cylinderIn g)) (base g (j n z)) => cls b)
    apply Subtype.ext
    exact ContinuousMap.ext (fun _ => ke z)


private lemma build (B : Stage X r) : Spec.extension B.f (r+1) := by
  obtain ⟨T,e,step⟩ := sequence B
  choose i sub ext sk using step
  obtain ⟨Y,top,k,g,inj,comm,cov,fin,hg⟩ := colimit (fun n => (T n).Y) i
    (fun n => (sub n).1.injective) (fun n => (T n).f) ext
  obtain ⟨cw,emb,charts⟩ := HCWGlue.unionCW _ i sub Y k inj comm cov fin
  have mono : Monotone (fun n => range (k n)) := by
    apply monotone_nat_of_le_succ
    rintro n _ ⟨x,rfl⟩
    exact ⟨i n x,DFunLike.congr_fun (comm n) x⟩
  have low (n : ℕ) : ∀ x ∈ skeleton (T n).Y r, k n x ∈ range (k 0) := by
    induction n with
    | zero => exact fun x _ => mem_range_self x
    | succ n ih =>
      intro x hx
      obtain ⟨z,hz,rfl⟩ := sk n r (by omega) hx
      rw [← ContinuousMap.comp_apply,comm]
      exact ih z hz
  suffices h : Spec.extension (T 0).f (r+1) by rw [e] at h; exact h
  refine ⟨Y,top,cw,k 0,g,emb 0,?_,hg 0,unionWeak T k g emb hg mono charts⟩
  intro y hy
  simp only [skeletonLT,mem_iUnion,openCell,mem_range] at hy
  obtain ⟨m,hm,c,x,rfl⟩ := hy
  obtain ⟨n,d,eq⟩ := charts m c
  unfold interiorMap
  rw [eq]
  apply low n
  simp only [skeleton,mem_iUnion]
  exact ⟨m,by omega,d,x,rfl⟩

theorem relative : Spec.relative.{u} := by
  intro A X _ _ _ _ f d hd h
  cases d with
  | zero => omega
  | succ r => exact build (r := r) (X := X) ⟨A,f,h⟩


private lemma vertices (A : Type u) [TopologicalSpace A] [DiscreteTopology A] :
    ∃ _ : CWStructure A, skeleton A 0 = univ := by
  let D : CellStructure A :=
    ⟨fun n => { _a : A // n = 0 },fun _ c => ContinuousMap.const _ c.val⟩
  let o : OpenDisk 0 := ⟨0,by simp⟩
  have sk : skeleton A 0 = univ := by
    apply eq_univ_of_forall
    intro x
    simp only [skeleton,mem_iUnion]
    exact ⟨0,by simp,⟨x,rfl⟩,o,rfl⟩
  suffices h : ∃ W : CWStructure A, W.toCellStructure = D by
    obtain ⟨W,e⟩ := h
    refine ⟨W,?_⟩
    rw [e]
    exact sk
  apply P202.Topology.weakCWConstructor
  · intro n c
    obtain rfl : n = 0 := c.property
    exact IsEmbedding.of_subsingleton _
  · rintro ⟨n,c⟩ _ ⟨m,b⟩ _ ne
    obtain rfl : n = 0 := c.property
    obtain rfl : m = 0 := b.property
    apply disjoint_left.mpr
    rintro _ ⟨p,rfl⟩ ⟨q,h⟩
    exact ne (congrArg (Sigma.mk 0) (Subtype.ext (show c.val = b.val from h.symm)))
  · apply eq_univ_of_forall
    intro x
    exact mem_iUnion₂.mpr ⟨0,⟨x,rfl⟩,o,rfl⟩
  · intro n c p _
    obtain rfl : n = 0 := c.property
    have eq : p.val = 0 := Subsingleton.elim _ _
    have h := p.property
    simp [eq] at h
  · intro n c
    obtain rfl : n = 0 := c.property
    refine ⟨{⟨0,c⟩},?_⟩
    rintro _ ⟨p,rfl⟩
    exact mem_iUnion₂.mpr ⟨⟨0,c⟩,Finset.mem_singleton_self _,o,rfl⟩
  · intro B
    exact ⟨fun h n c => h.preimage (characteristic A n c).continuous,
      fun _ => isClosed_discrete _⟩

private lemma start {A : Type u} [TopologicalSpace A] [CWStructure A] (f : C(A,X))
    (bij : Function.Bijective (fun a => ZerothHomotopy.mk (f a))) (d : ℕ)
    (hd : d = 1 ∨ (d = 2 ∧ ∀ x : X, Subsingleton (HPi.Spec.positivePi 0 X x))) :
    relativeConnected (d-1) (range (cylinderIn f)) := by
  let := C1_6.cwGenerated A
  have hw := projWeak f
  constructor
  · intro z
    obtain ⟨a,ha⟩ := bij.2 (ZerothHomotopy.mk (cylinderProj f z))
    refine ⟨base f a,?_⟩
    have eq : ZerothHomotopy.mk z = ZerothHomotopy.mk (cylinderIn f a) :=
      hw.1.1 ha.symm
    exact Quotient.exact eq
  intro m hm x
  rcases hd with rfl|⟨rfl,hπ⟩
  · omega
  obtain rfl : m = 0 := by omega
  let B := range (cylinderIn f)
  have inj : Function.Injective (componentMap (⟨Subtype.val,continuous_subtype_val⟩ :
      C(B,cylinder f))) := by
    intro a b eq
    obtain ⟨⟨_,p,rfl⟩,rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨⟨_,q,rfl⟩,rfl⟩ := ZerothHomotopy.mk_surjective b
    have ep : p = q := bij.1 (congrArg
      (componentMap (⟨_,proj f⟩ : C(cylinder f,X))) eq)
    subst q
    rfl
  have lift (a : relativePi 0 B x) : a ∈ range (C1_2.inc 0 B x) := by
    apply ((HPairLow.tail _ B x).1 _ C1_2.incFormula a).mpr
    apply inj
    exact ((HPairLow.tail _ B x).2.1 _).mp ⟨a,rfl⟩
  constructor
  intro a b
  obtain ⟨p,rfl⟩ := lift a
  obtain ⟨q,rfl⟩ := lift b
  exact congrArg _ ((hw.2 0 x.val).1 ((hπ _).elim _ _))

theorem absolute : Spec.absolute.{u} := by
  intro X _ _ d hd
  let A := PathComponents X
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨W,sk⟩ := vertices A
  choose p hp using (ZerothHomotopy.mk_surjective (X := X))
  let f : C(A,X) := ⟨p,continuous_of_discreteTopology⟩
  have bij : Function.Bijective (fun a => ZerothHomotopy.mk (f a)) := by
    rw [show (fun a => ZerothHomotopy.mk (f a)) = id from funext hp]
    exact Function.bijective_id
  refine ⟨A,_,W,f,sk,bij,relative A X f d ?_ (start f bij d hd)⟩
  rcases hd with rfl|⟨rfl,_⟩ <;> decide

end JointTopology.Homotopy.C2_2
