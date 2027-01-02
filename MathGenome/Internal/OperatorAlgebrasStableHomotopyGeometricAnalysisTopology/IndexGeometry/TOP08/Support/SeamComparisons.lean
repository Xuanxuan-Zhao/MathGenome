import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamComparisons
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ConeSwitch

noncomputable section
namespace IndexGeometry.TOP08.SeamComparisons
open SeamComparisonsSpec SimpleMaps KernelSpec Preferred TubeSpec TubeSpec.Conclusion
open P202.Cellular DeckSpec JointTopology.Homotopy P202Specs.Topology
open KTheoryFoundations.EquivariantPrismChainsSpec KTheoryFoundations.RelativeObstructionStages
open TubeModels ConeSwitch SimpleMaps.Transport SimpleMaps.GeometryRows
open scoped MonoidAlgebra Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

section Algebra
variable {G : Type} [Group G] {s B R L D : Arrow G} {H : Chains G}

lemma square (q : Diagram s B R) (i : ℤ) (x : B.src.V i) :
    q.dst.quot.app i (B.chain.app i x) = R.chain.app i (q.src.quot.app i x) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (q.src.e i).surjective x
  simpa [Seq.quot] using q.right i u v

lemma blocksOf (q : Diagram s B R) (l : Diagram L R D) (f : Map B.dst H)
    (π : Seq s.dst H D.dst)
    (h : ∀ i x y z, f.app i (q.dst.e i (x,l.dst.e i (y,z))) = π.e i (x,z)) :
    Blocks q l f π := by
  refine ⟨h,fun i x => ?_⟩
  rw [← square l,← square q]
  obtain ⟨⟨u,t⟩,ht⟩ := (q.dst.e i).surjective (B.chain.app i x)
  obtain ⟨⟨y,z⟩,rfl⟩ := (l.dst.e i).surjective t
  rw [← ht,h]
  simp [Seq.quot]

lemma singles {C : Chains G} (i : ℤ) (f g : C.V i →ₗ[ℤ[G]] H.V i)
    (h : ∀ j, f (Pi.single j 1) = g (Pi.single j 1)) (x : C.V i) : f x = g x := by
  have e : f = g := by
    apply (Pi.basisFun _ _).ext
    intro j
    rw [Pi.basisFun_apply]
    exact h j
  rw [e]
end Algebra

variable {Y : Type} [TopologicalSpace Y] [CWStructure Y] {b : Y}
  {s B R L D : Arrow (Pi1 Y b)} {H : Chains (Pi1 Y b)}
  {A Q J E : Subcomplex Y} {ω : Orientations}

lemma targetBlocks (q : Diagram s B R) (l : Diagram L R D)
    {a : Disks Y b s.dst} {c : Disks Y b B.dst} {r : Disks Y b R.dst}
    {o : Disks Y b L.dst} {d : Disks Y b D.dst} {t : Disks Y b H}
    (hc : Sublist q.dst a c r) (hd : Sublist l.dst o r d)
    (f : Map B.dst H) (π : Seq s.dst H D.dst) (ht : Sublist π a t d)
    (U : Book ω E.carrierᶜ c) (T : Book ω A.carrierᶜ t) (hf : Push U T id f)
    (ho : ∀ n j z, (o n j z).1 ∈ A.carrier)
    (hs : ∀ i, i < 0 → s.dst.r i = 0)
    (hl : ∀ i, i < 0 → L.dst.r i = 0) (hD : ∀ i, i < 0 → D.dst.r i = 0) :
    Blocks q l f π := by
  apply blocksOf
  intro i x y z
  rcases lt_or_ge i 0 with hi|hi
  · have : IsEmpty (Fin (s.dst.r i)) := by rw [hs i hi]; infer_instance
    have : IsEmpty (Fin (L.dst.r i)) := by rw [hl i hi]; infer_instance
    have : IsEmpty (Fin (D.dst.r i)) := by rw [hD i hi]; infer_instance
    have : Subsingleton (H.V i) := (π.e i).symm.injective.subsingleton
    exact Subsingleton.elim _ _
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = ↑n := ⟨i.toNat,by omega⟩
  let left := (q.dst.e n).toLinearMap ∘ₗ LinearMap.inl _ _ _
  let right := (q.dst.e n).toLinearMap ∘ₗ LinearMap.inr _ _ _
  let old := (l.dst.e n).toLinearMap ∘ₗ LinearMap.inl _ _ _
  let rel := (l.dst.e n).toLinearMap ∘ₗ LinearMap.inr _ _ _
  have h₁ : f.app n (q.dst.e n (x,0)) = π.e n (x,0) := by
    refine singles (C := s.dst) (H := H) n (f.app n ∘ₗ left)
      ((π.e n).toLinearMap ∘ₗ LinearMap.inl _ _ _) ?_ x
    intro j
    obtain ⟨u,hu,eu⟩ := (hc n).1 j
    obtain ⟨v,hv,ev⟩ := (ht n).1 j
    change f.app n (q.dst.e n (Pi.single j 1,0)) = π.e n (Pi.single j 1,0)
    rw [hu,hv]
    exact hf.single n u v (eu.symm.trans ev)
  have h₂ : f.app n (q.dst.e n (0,l.dst.e n (y,0))) = 0 := by
    refine singles (C := L.dst) (H := H) n (f.app n ∘ₗ right ∘ₗ old) 0 ?_ y
    intro j
    obtain ⟨u,hu,eu⟩ := (hd n).1 j
    obtain ⟨v,hv,ev⟩ := (hc n).2 u
    change f.app n (q.dst.e n (0,l.dst.e n (Pi.single j 1,0))) = 0
    rw [hu,hv]
    apply hf.kill
    intro w
    rw [← ev,← eu]
    exact fun h => h (ho n j w)
  have h₃ : f.app n (q.dst.e n (0,l.dst.e n (0,z))) = π.e n (0,z) := by
    refine singles (C := D.dst) (H := H) n (f.app n ∘ₗ right ∘ₗ rel)
      ((π.e n).toLinearMap ∘ₗ LinearMap.inr _ _ _) ?_ z
    intro j
    obtain ⟨u,hu,eu⟩ := (hd n).2 j
    obtain ⟨v,hv,ev⟩ := (hc n).2 u
    obtain ⟨w,hw,ew⟩ := (ht n).2 j
    change f.app n (q.dst.e n (0,l.dst.e n (0,Pi.single j 1))) = π.e n (0,Pi.single j 1)
    rw [hu,hv,hw]
    exact hf.single n v w ((eu.trans ev).symm.trans ew)
  rw [show (y,z) = (y,0) + (0,z) by simp, map_add]
  rw [show (x,l.dst.e n (y,0) + l.dst.e n (0,z)) =
    (x,0) + (0,l.dst.e n (y,0)) + (0,l.dst.e n (0,z)) by simp]
  rw [map_add,map_add,map_add,map_add,h₁,h₂,h₃,add_zero,← map_add]
  simp

section Rows
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Z] {p : C(X,Y)} {t : C(Z,Y)}
    {O : Subcomplex X} {K : Subcomplex Z}
    {u : Choices p b O} {v : Choices t b K}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space t b)]
    {P : Frame p b O ω u} {T : Frame t b K ω v}
    {M N : Chains (Pi1 Y b)}
omit [CWStructure Y] in
lemma rowsOfRealizes (r : Enumeration P M) (d : Enumeration T N)
    (g : C(X,Z)) (f : Map M N)
    (F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space t b))
    (h : Set.MapsTo F.map P.B.carrier T.B.carrier)
    (hg : ∀ w, (F.map w).val = (g w.val.1,w.val.2)) (hf : Realizes r d f F h) :
    rows r d g f := by
  let a : ∀ n, Rows b O n →ₗ[ℤ[Pi1 Y b]] Rows b K n := fun n =>
    (readRows (d.index n)).symm.toLinearMap ∘ₗ f.app n ∘ₗ (readRows (r.index n)).toLinearMap
  have ha (n : ℕ) x : readRows (d.index n) (a n x) = f.app n (readRows (r.index n) x) := by
    simp [a]
  refine ⟨a,⟨⟨F,h,hg,?_⟩,?_⟩,?_⟩
  · intro n x
    apply (readRows (b := b) (d.index n)).injective
    rw [ha]
    exact hf n x
  · intro n x
    apply (readRows (b := b) (d.index n)).injective
    rw [← enumBoundary,ha,ha,← enumBoundary]
    exact f.comm n _
  · intro n i j
    have eq := ha n (Finsupp.single (r.index n i) 1)
    rw [readRows_single] at eq
    exact congrFun eq.symm j
end Rows

lemma restrictionBook {M : Type} [TopologicalSpace M] [CWStructure M]
    {S : Subcomplex M} {h : C(M,Y)} {γ : Bases M b s}
    (hs : Restriction ω h S Q γ) :
    ∃ U : Book ω Q.carrier γ.2, (∀ x, U.p x = U.i x) ∧
      Set.range U.i = Q.carrier ∧ ∀ n j z, (γ.2 n j z).1 ∈ Q.carrier := by
  let := subcomplexCWStructure S
  let := subcomplexCWStructure Q
  obtain ⟨f,_,_,_,_,u,_,_,_,T,_,e,_,_,_,_,he⟩ := hs
  have reg : Region (inclusion Q) (P202.Topology.emptySubcomplex Q) Q.carrier := by
    have hr := within Q (P202.Topology.emptySubcomplex Q) ∅ (by simp)
    rw [Set.sdiff_empty] at hr
    exact hr
  refine ⟨⟨Q,inclusion Q,inclusion Q,_,reg,u,T,e,he⟩,fun _ => rfl,
    Subtype.range_coe,fun n j z => ?_⟩
  rw [he]
  exact (characteristic Q n (e.index n j).val z).property

omit [CWStructure Y] in
lemma inheritAlignment {U V W : Chains (Pi1 Y b)} {p : Seq U V W}
    {a : Disks Y b U} {c : Disks Y b V} {d : Disks Y b W} {σ : Selection b}
    (h : Sublist p a c d) (hc : Aligned σ id c) : Aligned σ id a ∧ Aligned σ id d := by
  constructor
  · intro n j z
    obtain ⟨i,_,e⟩ := (h n).1 j
    rw [e]
    exact hc n i z
  · intro n j z
    obtain ⟨i,_,e⟩ := (h n).2 j
    rw [e]
    exact hc n i z

section Target
variable {u : Choices (ContinuousMap.id Y) b E} {w : Choices (ContinuousMap.id Y) b J}
  [cw : CWStructure (IdSpace b)]
  {U : Frame (ContinuousMap.id Y) b E ω u} {Z : Frame (ContinuousMap.id Y) b J ω w}

lemma identityRows {C K : Chains (Pi1 Y b)} (e : Enumeration U C) (d : Enumeration Z K)
    (f : Map C K) (h : Push (targetBook e) (targetBook d) id f) :
    rows e d (ContinuousMap.id Y) f := by
  obtain ⟨F,hF,hg,hf⟩ := h
  exact rowsOfRealizes e d _ f F hF hg hf

variable [ConnectedSpace Y] [Finite (Σ n, Cell Y n)]
open Set in
lemma targetSequence {M : Type} [TopologicalSpace M] [CWStructure M]
    {S old : Subcomplex M} {h : C(M,Y)} {γ : Bases M b s} {ε : Bases M b L}
    {δ : Bases M b B} {ρ : Bases M b R} {σ : Bases M b D}
    (q : Diagram s B R) (l : Diagram L R D)
    (sep : Disjoint Q.carrier A.carrier) (sk : Q.carrier ⊆ skeleton Y 0)
    {m : ℕ} (v : Fin m → Y) (iv : Function.Injective v) (hq : Q.carrier = range v)
    (hs : Restriction ω h S Q γ) (hl : Restriction ω h old A ε)
    (hc : Compatible q γ δ ρ) (hd : Compatible l ε ρ σ)
    (he : E.carrier = ∅) (hj : J.carrier = Q.carrier ∪ A.carrier)
    (e : Enumeration U B.dst) (d : Enumeration Z D.dst)
    (de : disks id e δ.2) (dd : disks id d σ.2)
    (frames : ∀ (t : Choices (ContinuousMap.id Y) b A),
      Nonempty (Frame (ContinuousMap.id Y) b A ω t)) :
    Stalk s.dst 0 ∧ ∃ (t : Choices (ContinuousMap.id Y) b A)
      (T : Frame (ContinuousMap.id Y) b A ω t) (H : Chains (Pi1 Y b)) (j : Enumeration T H)
      (f : Map B.dst H) (π : Seq s.dst H D.dst) (η : Disks Y b H),
      disks id j η ∧ Sublist π γ.2 η σ.2 ∧ rows e j (ContinuousMap.id Y) f ∧
      rows j d (ContinuousMap.id Y) π.quot ∧ Blocks q l f π := by
  obtain ⟨G,hG,rG,_⟩ := restrictionBook hs
  obtain ⟨O,_,_,ho⟩ := restrictionBook hl
  refine ⟨(vertexRank G.list sk v iv hq).1,?_⟩
  have eqe : δ.2 = targetLabels e := funext fun n => funext fun j => funext (de n j)
  have eqd : σ.2 = targetLabels d := funext fun n => funext fun j => funext (dd n j)
  have hc' := hc.2
  have hd' := hd.2
  rw [eqe] at hc'
  rw [eqd] at hd'
  rw [eqd]
  have hp := ((IndexGeometry.TOP08.Covering.cw Y).2.2.2 b).2.1.1
  obtain ⟨sel,valid,hu⟩ := extendSelection u hp
  have ae : Aligned sel id (targetLabels e) := fun n j z => hu n (e.index n j) z
  obtain ⟨ag,ar⟩ := inheritAlignment hc' ae
  have ad := (inheritAlignment hd' ar).2
  obtain ⟨t,ht⟩ := selectedChoices (ContinuousMap.id Y) A hp valid
  obtain ⟨T⟩ := frames t
  obtain ⟨H,⟨j⟩⟩ := enumerate T
  have aj : Aligned sel id (targetLabels j) := fun n i z => ht n (j.index n i) z
  obtain ⟨f,hf⟩ := horizontal (targetBook e) (targetBook j) id (fun _ => rfl)
    (fun _ => rfl) (by exact Subset.rfl) (fun x _ hx => Set.notMem_empty _ (he.le hx))
  obtain ⟨i,hi⟩ := horizontal G (targetBook j) id hG (fun _ => rfl)
    (by change _ ⊆ range (id : Y → Y); simp) (fun x _ => rG.le (mem_range_self x))
  obtain ⟨p,hp'⟩ := horizontal (targetBook j) (targetBook d) id (fun _ => rfl)
    (fun _ => rfl) (by exact Subset.rfl) (fun x h => fun hx => h (by rw [hj]; exact Or.inr hx))
  have dis : Disjoint Q.carrier J.carrierᶜ := disjoint_left.mpr fun _ h hn =>
    hn (by rw [hj]; exact Or.inl h)
  obtain ⟨π,matchπ,_,pr⟩ := sequenceOf G (targetBook j) (targetBook d)
    (by
      rw [hj]
      ext x
      simp only [mem_compl_iff,mem_union]
      have h : x ∈ Q.carrier → x ∉ A.carrier := fun h => disjoint_left.mp sep h
      tauto)
    dis (by rw [rG]; exact dis) ag aj ad hi hp'
  have eq : π.quot = p := by
    exact (show ∀ f g : Map H D.dst, f.app = g.app → f = g from by
      rintro ⟨_,_⟩ ⟨_,_⟩ h; congr 1) _ _ (funext fun i => LinearMap.ext (pr i))
  refine ⟨t,T,H,j,f,π,targetLabels j,fun _ _ _ => rfl,matchπ,identityRows e j f hf,
    identityRows j d π.quot (eq.symm ▸ hp'),?_⟩
  exact targetBlocks q l hc' hd' f π matchπ (targetBook e) (targetBook j) hf ho
    G.e.negative O.e.negative d.negative

end Target

section Change
open JointTopology.CellComparison DeckChains.Assembly
variable {X : Type} [TopologicalSpace X] [CWStructure X]
    {p : C(X,Y)} {O : Subcomplex X} {u : Choices p b O}
    [c : CWStructure (DeckSpec.Space p b)] (P : Frame p b O ω u)

omit [CWStructure Y] in
lemma transportFrame {p' : C(X,Y)} {u' : Choices p' b O}
    [c' : CWStructure (DeckSpec.Space p' b)] (T : Frame p' b O ω u')
    (I : Over p p' b b (MonoidHom.id _)) (hi : ∀ x, (I.map x).val = x.val)
    (hu : ∀ n j w, I.map ((u n j).val w) = (u' n j).val w) :
    inducedRows P T (ContinuousMap.id X) (fun _ => LinearMap.id) := by
  let F := Over.cell P T I
  let h := Over.stable P T I
  obtain ⟨a,ha,he⟩ := map_rows P T (ContinuousMap.id X) F h hi
  have ea : a = fun _ => LinearMap.id := by
    funext n
    apply Finsupp.lhom_ext
    intro j r
    have e : a n (Finsupp.single j 1) = Finsupp.single j 1 := by
      have hrow : ∀ x, a n x = row P T n n (layerPush P.B T.B F h n) x := by
        intro x
        obtain ⟨z,rfl⟩ := (P.coord n).surjective x
        rw [he,row_apply]
        rfl
      rw [hrow]
      apply map_gen P T F h (fun _ => id)
      intro m k w
      unfold CylinderSpec.disk
      rw [P.chart,T.chart]
      exact hu m k w
    change a n (Finsupp.single j r) = Finsupp.single j r
    simpa only [Finsupp.smul_single,smul_eq_mul,mul_one] using
      (map_smul (a n) r (Finsupp.single j 1)).trans (congrArg (r • ·) e)
  rw [ea] at ha
  exact ha
end Change

section Reframe
variable {X Z W : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Z] {p p' : C(X,Y)} {t t' : C(Z,Y)}
    {O : Subcomplex X} {K : Subcomplex Z}
    {u : Choices p b O} {v : Choices t b K} {u' : Choices p' b O} {v' : Choices t' b K}
    [c : CWStructure (DeckSpec.Space p b)] [d : CWStructure (DeckSpec.Space t b)]
    [c' : CWStructure (DeckSpec.Space p' b)] [d' : CWStructure (DeckSpec.Space t' b)]
    {P : Frame p b O ω u} {T : Frame t b K ω v}

omit [CWStructure Y] in
lemma reframe {M N : Chains (Pi1 Y b)} (r : Enumeration P M) (e : Enumeration T N)
    {i : X → W} {j : Z → Y} {δ : Disks W b M} {η : Disks Y b N} {g : C(X,Z)}
    {f : Map M N} (hr : disks i r δ) (he : disks j e η) (hf : rows r e g f)
    (P' : Frame p' b O ω u') (T' : Frame t' b K ω v')
    (I : Over p' p b b (MonoidHom.id _)) (hi : ∀ x, (I.map x).val = x.val)
    (hu : ∀ n a w, I.map ((u' n a).val w) = (u n a).val w)
    (J : Over t t' b b (MonoidHom.id _)) (hj : ∀ x, (J.map x).val = x.val)
    (hv : ∀ n a w, J.map ((v n a).val w) = (v' n a).val w) :
    ∃ (r' : Enumeration P' M) (e' : Enumeration T' N),
      disks i r' δ ∧ disks j e' η ∧ rows r' e' g f := by
  have a := transportFrame P' P I hi hu
  have b' := transportFrame T T' J hj hv
  let r' : Enumeration P' M := ⟨r.negative,r.index,by
    intro n x y
    exact (r.diff n x y).trans (DFunLike.congr_fun (a.2 n _) _)⟩
  let e' : Enumeration T' N := ⟨e.negative,e.index,by
    intro n x y
    exact (e.diff n x y).trans (DFunLike.congr_fun (b'.2 n _).symm _)⟩
  obtain ⟨m,hm,hf⟩ := hf
  refine ⟨r',e',?_,?_,m,inducedComposite (inducedComposite a hm) b',hf⟩
  · intro n x z
    rw [hr]
    exact Prod.ext rfl (congrArg (@Prod.snd X (HCover.Spec.Total b))
      ((congrArg Subtype.val (hu n (r.index n x) z)).symm.trans (hi _)))
  · intro n x z
    rw [he]
    exact Prod.ext rfl (congrArg (@Prod.snd Z (HCover.Spec.Total b))
      ((hj _).symm.trans (congrArg Subtype.val (hv n (e.index n x) z))))
end Reframe

section Common
variable {M : Type} [TopologicalSpace M] [CWStructure M] {V S old : Subcomplex M}
    {h : C(M,Y)} {γ : Bases M b s} {δ : Bases M b B} {ρ : Bases M b R}
    {ε : Bases M b L} {σ : Bases M b D}

lemma commonPresentation {U : Set M} {N : Set Y} (g : ExteriorMap ω h V U N δ) :
    letI := subcomplexCWStructure V
    let F := h.comp (inclusion V)
    let I := ContinuousMap.id Y
    ∀ [ _c : CWStructure (DeckSpec.Space F b)] [_d : CWStructure (IdSpace b)],
    (∀ (O : Subcomplex V) (u : Choices F b O), Nonempty (Frame F b O ω u)) →
    (∀ (E : Subcomplex Y) (y : Choices I b E), Nonempty (Frame I b E ω y)) →
    ∃ (O : Subcomplex V) (E : Subcomplex Y), O.carrier = (inclusion V) ⁻¹' U ∧ E.carrier = N ∧
      ∃ (u : Choices F b O) (y : Choices I b E) (P : Frame F b O ω u)
        (T : Frame I b E ω y) (r : Enumeration P B.src) (e : Enumeration T B.dst),
        disks Subtype.val r δ.1 ∧ disks id e δ.2 ∧ rows r e F B.chain := by
  let := subcomplexCWStructure V
  intro F I c d fx fy
  obtain ⟨O,E,hO,hE,_,_,u,y,c₀,d₀,P,T,r,e,m,hm,hf,hr,he⟩ := g
  obtain ⟨P'⟩ := fx O u
  obtain ⟨T'⟩ := fy E y
  let a : Over F F b b (MonoidHom.id _) :=
    ⟨ContinuousMap.id _,fun _ => rfl,fun _ _ => rfl⟩
  let a' : Over I I b b (MonoidHom.id _) :=
    ⟨ContinuousMap.id _,fun _ => rfl,fun _ _ => rfl⟩
  refine ⟨O,E,hO,hE,u,y,P',T',?_⟩
  exact reframe (c := c₀) (d := d₀) (c' := c) (d' := d) (i := Subtype.val) (j := id)
    (δ := δ.1) (η := δ.2) (g := F) (f := B.chain) r e hr he ⟨m,hm,hf⟩ P' T'
    a (fun _ => rfl) (fun _ _ _ => rfl) a' (fun _ => rfl) (fun _ _ _ => rfl)

theorem cellular [ConnectedSpace Y] [Finite (Σ n, Cell Y n)]
    (q : Diagram s B R) (l : Diagram L R D)
    (sep : Disjoint Q.carrier A.carrier) (sk : Q.carrier ⊆ skeleton Y 0)
    {m : ℕ} (v : Fin m → Y) (iv : Function.Injective v) (hq : Q.carrier = Set.range v)
    (hs : Restriction ω h S Q γ) (hl : Restriction ω h old A ε)
    (absMap : ExteriorMap ω h V ∅ ∅ δ)
    (relMap : ExteriorMap ω h V (S.carrier ∪ old.carrier) (Q.carrier ∪ A.carrier) σ)
    (hc : Compatible q γ δ ρ) (hd : Compatible l ε ρ σ) :
  letI := subcomplexCWStructure V
  let F := h.comp (inclusion V)
  let I := ContinuousMap.id Y
  Compatible q γ δ ρ ∧ Compatible l ε ρ σ ∧ Stalk s.dst 0 ∧
  ∃ (O K : Subcomplex V) (E J : Subcomplex Y),
    O.carrier = ∅ ∧ K.carrier = (inclusion V) ⁻¹' (S.carrier ∪ old.carrier) ∧
    E.carrier = ∅ ∧ J.carrier = Q.carrier ∪ A.carrier ∧
    ∃ (u : Choices F b O) (w : Choices F b K) (y : Choices I b E)
      (t : Choices I b A) (z : Choices I b J)
      (_ : CWStructure (DeckSpec.Space F b)) (_ : CWStructure (IdSpace b))
      (P : Frame F b O ω u) (C : Frame F b K ω w) (U : Frame I b E ω y)
      (T : Frame I b A ω t) (Z : Frame I b J ω z)
      (H : Chains (Pi1 Y b)) (r₀ : Enumeration P B.src) (d : Enumeration C D.src)
      (e : Enumeration U B.dst) (j : Enumeration T H) (k' : Enumeration Z D.dst)
      (f : SimpleMaps.Map B.dst H) (π : Seq s.dst H D.dst) (η : Disks Y b H),
      disks Subtype.val r₀ δ.1 ∧ disks Subtype.val d σ.1 ∧
      disks id e δ.2 ∧ disks id j η ∧ disks id k' σ.2 ∧
      Sublist π γ.2 η σ.2 ∧ rows r₀ e F B.chain ∧ rows d k' F D.chain ∧
      rows e j I f ∧ rows j k' I π.quot ∧ Blocks q l f π := by
  let := subcomplexCWStructure V
  intro F I
  have hp := ((IndexGeometry.TOP08.Covering.cw Y).2.2.2 b).2.1.1
  obtain ⟨c,fc⟩ := DeckChains.frames F b hp
  obtain ⟨d,fd⟩ := DeckChains.frames I b hp
  have fx := fun O => fc O ω
  have fy := fun E => fd E ω
  obtain ⟨O,E,ho,he,u,y,P,U,r,e,dr,de,br⟩ := commonPresentation absMap fx fy
  obtain ⟨K,J,hk,hj,w,z,C,Z,k',i,dk,di,bd⟩ := commonPresentation relMap fx fy
  obtain ⟨st,t,T,H,j,f,π,η,dj,sub,hf,hπ,blocks⟩ :=
    targetSequence q l sep sk v iv hq hs hl hc hd he hj e i de di (fy A)
  exact ⟨hc,hd,st,O,K,E,J,ho,hk,he,hj,u,w,y,t,z,c,d,P,C,U,T,Z,H,r,k',e,j,i,f,π,η,
    dr,dk,de,dj,di,sub,br,bd,hf,hπ,blocks⟩
end Common

section Singular
open DualCells
open KernelDuality.Faces (Between Good Track component)
variable {X : Type} [TopologicalSpace X] {p : C(X,Y)} {N : Chains (Pi1 Y b)}

omit [CWStructure Y] in
lemma trackOfBetween {u v : Reading (DeckSpec.Space p b) N}
    {a : Track (DeckSpec.Space p b) N} {O : Set X}
    (h : Between u v a)
    (ha : ∀ n j, Good (X := TopCat.of X) (Y := TopCat.of Y) (f := p) (b := b)
      O (component (a n) j)) :
    HomotopyOn p u v a ∧
      ∀ n x, inside (DeckSpec.projection p b ⁻¹' O) x → a n x = 0 := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro n x y g e
    funext j
    exact (ha n j).2 x y g e
  · intro x
    funext j
    apply sub_eq_iff_eq_add'.mpr
    exact congrFun (h.1 j) x
  · intro n x
    funext j
    simp only [Pi.sub_apply,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
    rw [sub_eq_iff_eq_add',← add_assoc]
    exact congrFun (h.2 n j) x
  · intro n x hx
    funext j
    exact (ha n j).1 x hx

omit [CWStructure Y] in
lemma reverseTrack {u v : Reading (DeckSpec.Space p b) N}
    {a : Track (DeckSpec.Space p b) N} (h : HomotopyOn p u v a) :
    HomotopyOn p v u (fun n x => -a n x) := by
  refine ⟨fun n x y g e => ?_,fun x => ?_,fun n x => ?_⟩
  · simp only [h.1 n x y g e,smul_neg]
  · rw [map_neg,← h.2.1,neg_sub]
  · simp only [map_neg,smul_neg,Finset.sum_neg_distrib]
    rw [← neg_add,← h.2.2,neg_sub]

variable [CWStructure X] {O : Subcomplex X} {K : Subcomplex Y}
    {u : Choices p b O} {v : Choices (ContinuousMap.id Y) b K}
    [c : CWStructure (DeckSpec.Space p b)] [d : CWStructure (IdSpace b)]
    {P : Frame p b O ω u} {T : Frame (ContinuousMap.id Y) b K ω v}
    {M : Chains (Pi1 Y b)}

lemma naturalityTrack (r : Enumeration P M) (e : Enumeration T N)
    (f : Map M N) (h : rows r e p f) :
    ∃ a, HomotopyOn p (fun n x => f.app n (read r n x))
      (fun n x => read e n (post (lift p) x)) a ∧
      ∀ n x, inside (DeckSpec.projection p b ⁻¹' O.carrier) x → a n x = 0 := by
  obtain ⟨m,hm,he⟩ := h
  obtain ⟨a,ha,hg,_⟩ := @rowTrack (TopCat.of X) (TopCat.of Y) _ _ (TopCat.ofHom p)
    b O K ω u v c d P T M N r e f m hm he
  have hh := trackOfBetween (p := p) (N := N) (O := O.carrier) ha hg
  exact ⟨_,reverseTrack hh.1,fun n x hx => by rw [hh.2 n x hx,neg_zero]⟩
end Singular

section Seam
open IndexGeometry.GEO12 CoreSpec SeamTopSpec
variable {M : Manifold} [CWStructure M] {k m : ℕ}

lemma markedReading {a : Fin m → Tube M (k+1) (k+1)} {S : Subcomplex M}
    {h : C(M,Y)} {γ : Bases M b s} {c : SeamTopSpec.Product s.ker k m}
    {v : Fin m → Y} {idx : Fin m ≃ Fin (s.dst.r 0)}
    (geo : Geometric a S ω h γ c v idx) : ∃ r, Marked a S ω h γ c v idx r := by
  let := subcomplexCWStructure S
  obtain ⟨u,cw,P,r,eq,cycles⟩ := geo
  refine ⟨read r,u,cw,P,r,eq,⟨fun _ _ => 0,?_,?_,?_⟩,cycles⟩
  · intros; rw [smul_zero]
  · intro x; rw [sub_self,map_zero]
  · intro n x; simp
end Seam

section Adjustment
open CategoryTheory HomologicalComplex JointTopology.CellComparison
variable {X : Type} [TopologicalSpace X] [CWStructure X] {A : Subcomplex X}
    {G : Type} [Group G] {a : Action G A}

/-- Change the inverse by a deck-equivariant homotopy. Both equivariant
inverse laws survive, and the filtered forward map stays fixed. -/
def adjust (P : Comparison a) (H : ∀ i j, (Sing A).X i ⟶ (CCell A).X j)
    (zero : ∀ i j, ¬ (ComplexShape.down ℕ).Rel j i → H i j = 0)
    (eqv : ∀ g i j, (leftS a g).f i ≫ H i j = H i j ≫ leftC a g j) :
    Comparison a := by
  let R := P.e.inv + Homotopy.nullHomotopicMap H
  let h : Homotopy R P.e.inv :=
    ((Homotopy.refl P.e.inv).add (Homotopy.nullHomotopy H zero)).trans
      (Homotopy.ofEq (add_zero _))
  have hh (i j) : h.hom i j = H i j := by
    simp [h,Homotopy.refl,Homotopy.ofEq]
  refine ⟨⟨P.e.hom,R,(h.compLeft P.e.hom).trans P.e.homotopyHomInvId,
    (h.compRight P.e.hom).trans P.e.homotopyInvHomId⟩,P.filtered,P.forward,?_,?_,?_⟩
  · intro g n
    let F := JointTopology.CellChains.chainMapOf A A ℤ ℤ (a.act g) (a.stable g)
    have ec : leftS a g ≫ Homotopy.nullHomotopicMap H =
        Homotopy.nullHomotopicMap H ≫ F := by
      rw [Homotopy.comp_nullHomotopicMap,Homotopy.nullHomotopicMap_comp]
      exact congrArg Homotopy.nullHomotopicMap (funext fun i => funext fun j => eqv g i j)
    simp only [R,add_f_apply,Preadditive.comp_add,Preadditive.add_comp,P.backward]
    congr 1
    exact congrArg (fun f => f.f n) ec
  · intro g i j
    simp only [Homotopy.trans_hom,Homotopy.compLeft_hom,hh,
      Preadditive.comp_add,Preadditive.add_comp,P.cells]
    rw [← Category.assoc,P.forward,Category.assoc,eqv,Category.assoc]
  · intro g i j
    simp only [Homotopy.trans_hom,Homotopy.compRight_hom,hh,
      Preadditive.comp_add,Preadditive.add_comp,P.singular]
    rw [← Category.assoc,eqv,Category.assoc,P.forward,Category.assoc]

/-- Strictify the inverse on a degreewise split invariant subcomplex.
The retraction need not commute with the differentials. -/
lemma prescribe (P : Comparison a) {C : ChainComplex (ModuleCat ℤ) ℕ}
    (i : C ⟶ Sing A) (r : ∀ n, (Sing A).X n ⟶ C.X n)
    (split : ∀ n, i.f n ≫ r n = 𝟙 _)
    (act : G → ∀ n, C.X n ⟶ C.X n)
    (er : ∀ g n, (leftS a g).f n ≫ r n = r n ≫ act g n)
    (u : C ⟶ CCell A) (h : Homotopy u (i ≫ P.e.inv))
    (eh : ∀ g n m, act g n ≫ h.hom n m = h.hom n m ≫ leftC a g m) :
    ∃ Q : Comparison a, Q.e.hom = P.e.hom ∧ i ≫ Q.e.inv = u := by
  let H := fun n m => r n ≫ h.hom n m
  have hz : ∀ n m, ¬ (ComplexShape.down ℕ).Rel m n → H n m = 0 := by
    intro n m e
    simp only [H,h.zero n m e,Limits.comp_zero]
  have he : ∀ g n m, (leftS a g).f n ≫ H n m = H n m ≫ leftC a g m := by
    intro g n m
    dsimp only [H]
    rw [← Category.assoc,er,Category.assoc,eh,Category.assoc]
  refine ⟨adjust P H hz he,rfl,?_⟩
  change i ≫ (P.e.inv + Homotopy.nullHomotopicMap H) = u
  rw [Preadditive.comp_add,Homotopy.comp_nullHomotopicMap]
  have eq : (fun n m => i.f n ≫ H n m) = h.hom := by
    funext n m
    dsimp only [H]
    rw [← Category.assoc,split,Category.id_comp]
  rw [eq]
  exact h.eq_add_nullHomotopicMap.symm

/-- Lift a correction of the projected reading along a graded section.
Where the homotopy is zero the correction can be kept zero as well. -/
lemma prescribeProjection (P : Comparison a) {C : ChainComplex (ModuleCat ℤ) ℕ}
    (q : CCell A ⟶ C) (s : ∀ n, C.X n ⟶ (CCell A).X n)
    (split : ∀ n, s n ≫ q.f n = 𝟙 _)
    (act : G → ∀ n, C.X n ⟶ C.X n)
    (es : ∀ g n, act g n ≫ s n = s n ≫ leftC a g n)
    (u : Sing A ⟶ C) (h : Homotopy u (P.e.inv ≫ q))
    (eh : ∀ g n m, (leftS a g).f n ≫ h.hom n m = h.hom n m ≫ act g m) :
    ∃ Q : Comparison a, Q.e.hom = P.e.hom ∧ Q.e.inv ≫ q = u ∧
      Q.e.inv = P.e.inv + Homotopy.nullHomotopicMap (fun n m => h.hom n m ≫ s m) := by
  let H := fun n m => h.hom n m ≫ s m
  have hz : ∀ n m, ¬ (ComplexShape.down ℕ).Rel m n → H n m = 0 := by
    intro n m e
    simp only [H,h.zero n m e,Limits.zero_comp]
  have he : ∀ g n m, (leftS a g).f n ≫ H n m = H n m ≫ leftC a g m := by
    intro g n m
    dsimp only [H]
    rw [← Category.assoc,eh,Category.assoc,es,Category.assoc]
  refine ⟨adjust P H hz he,rfl,?_,rfl⟩
  change (P.e.inv + Homotopy.nullHomotopicMap H) ≫ q = u
  rw [Preadditive.add_comp,Homotopy.nullHomotopicMap_comp]
  have eq : (fun n m => H n m ≫ q.f m) = h.hom := by
    funext n m
    dsimp only [H]
    rw [Category.assoc,split,Category.comp_id]
  rw [eq]
  exact h.eq_add_nullHomotopicMap.symm
end Adjustment

section Strict
open CategoryTheory HomologicalComplex JointTopology.CellComparison CapSectionSpec
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [CWStructure X] [CWStructure Z]

lemma strictPush {G : Type} [Group G] {A : Subcomplex X} {B : Subcomplex Z}
    {a : Action G A} {d : Action G B} (P : Comparison a) (Q : Comparison d)
    (F : CellularMap X Z) (hF : Set.MapsTo F.map A.carrier B.carrier)
    (equiv : ∀ g x, F.map ((a.act g).map x) = (d.act g).map (F.map x))
    (s : ∀ n, (CCell B).X n ⟶ (CCell A).X n)
    (split : ∀ n, s n ≫ layerPush A B F hF n = 𝟙 _)
    (es : ∀ g n, leftC d g n ≫ s n = s n ≫ leftC a g n) :
    ∃ P' : Comparison a, P'.e.hom = P.e.hom ∧
      ∀ n, P'.e.inv.f n ≫ layerPush A B F hF n =
        (continuousPush A B F.map hF).f n ≫ Q.e.inv.f n := by
  obtain ⟨R,H,hr,eH⟩ := DeckChains.cellular_factor a d (MonoidHom.id _) F hF P Q equiv
  obtain ⟨_,L,eL⟩ := CapSection.transportPush P Q F.map hF equiv
  let J := Homotopy.ofEq (Category.assoc P.e.hom (continuousPush A B F.map hF) Q.e.inv).symm
  let K := L.trans ((J.trans H).compLeft P.e.inv)
  have eK (g : G) i j :
      (leftS a g).f i ≫ K.hom i j = K.hom i j ≫ leftC d g j := by
    simp only [K,J,Homotopy.trans_hom,Homotopy.compLeft_hom,Homotopy.ofEq_hom,Pi.zero_apply,
      zero_add,Preadditive.comp_add,Preadditive.add_comp,eL]
    congr 1
    erw [← Category.assoc,P.backward,Category.assoc,eH]
    rfl
  obtain ⟨P',hf,hp,_⟩ := prescribeProjection P R s (fun n => by rw [hr]; exact split n)
    (leftC d) es _ K eK
  refine ⟨P',hf,fun n => ?_⟩
  rw [← hr,← comp_f,hp,comp_f]

variable {p : C(X,Y)} {O K : Subcomplex X} {u : Choices p b O} {v : Choices p b K}
    [CWStructure (DeckSpec.Space p b)] {P : Frame p b O ω u} {T : Frame p b K ω v}
    {M N : Chains (Pi1 Y b)}

omit [CWStructure Y] in
lemma coordAct (r : Enumeration P M) (n : ℕ) g x :
    coord r n (leftC P.action g n x) = LocalSpec.unitG b g • coord r n x := by
  change readRows _ (P.coord n _) = _ • readRows _ (P.coord n x)
  rw [P.equivariant,map_smul]

def usingComparison (r : Enumeration P M) (C : Comparison P.action) :
    Reading (DeckSpec.Space p b) M :=
  fun n x => coord r n (C.e.inv.f n
    (LocalSpec.Singular.π (TopCat.of (DeckSpec.Space p b)) P.B.carrier n (Finsupp.single x 1)))

def integral {U W : ModuleCat ℤ} (t : U →+ W) : U ⟶ W :=
  ModuleCat.ofHom {
    toFun := t
    map_add' := t.map_add
    map_smul' := by
      intro z x
      exact (congrArg t (int_smul_eq_zsmul (inferInstanceAs (Module ℤ U)) z x)).trans
        ((map_zsmul t z x).trans (int_smul_eq_zsmul
          (inferInstanceAs (Module ℤ W)) z (t x)).symm) }

omit [CWStructure Y] in
set_option maxHeartbeats 500000 in
lemma splitRows (r : Enumeration P M) (e : Enumeration T N)
    (f : Map M N) (F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space p b))
    (hF : Set.MapsTo F.map P.B.carrier T.B.carrier)
    (real : Realizes r e f F hF)
    (s : ∀ n : ℕ, N.V n →ₗ[ℤ[Pi1 Y b]] M.V n)
    (hs : ∀ n : ℕ, ∀ x, f.app n (s n x) = x) :
    ∃ j : ∀ n, (CCell T.B).X n ⟶ (CCell P.B).X n,
      (∀ n, j n ≫ layerPush P.B T.B F hF n = 𝟙 _) ∧
      ∀ g n, leftC T.action g n ≫ j n = j n ≫ leftC P.action g n := by
  let j : ∀ n, (CCell T.B).X n ⟶ (CCell P.B).X n := fun n =>
    let t := (coord r n).symm.toAddMonoidHom.comp
      ((s n).toAddMonoidHom.comp (coord e n).toAddMonoidHom)
    integral t
  have hj (n : ℕ) x : coord r n (j n x) = s n (coord e n x) :=
    (coord r n).apply_symm_apply _
  have split (n : ℕ) : j n ≫ layerPush P.B T.B F hF n = 𝟙 _ := by
    ext x
    apply (coord e n).injective
    change coord e n (layerPush P.B T.B F hF n (j n x)) = coord e n x
    rw [← real,hj,hs]
  have es (g : Pi1 Y b) (n : ℕ) :
      leftC T.action g n ≫ j n = j n ≫ leftC P.action g n := by
    ext x
    apply (coord r n).injective
    change coord r n (j n (leftC T.action g n x)) = coord r n (leftC P.action g n (j n x))
    rw [hj,coordAct,coordAct,hj,map_smul]
  exact ⟨j,split,es⟩

omit [CWStructure Y] in
lemma pushGen (F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space p b))
    (hF : Set.MapsTo F.map P.B.carrier T.B.carrier)
    (idF : F.map = ContinuousMap.id _) (n : ℕ) (x : DualCells.S (DeckSpec.Space p b) n) :
    let W := TopCat.of (DeckSpec.Space p b)
    let z := Finsupp.single x (1 : ℤ)
    (continuousPush P.B T.B F.map hF).f n (LocalSpec.Singular.π W P.B.carrier n z) =
      LocalSpec.Singular.π W T.B.carrier n z := by
  let z := Finsupp.single x (1 : ℤ)
  have hx := congrArg (fun j => j.f n z)
    (P202Specs.RelativeSingularChains.projection_map
      (P202Specs.SingularChains.chainFunctor ℤ ℤ) (continuousPair P.B T.B F.map hF))
  let W := TopCat.of (DeckSpec.Space p b)
  have ex : (continuousPush P.B T.B F.map hF).f n (LocalSpec.Singular.π W P.B.carrier n z) =
      LocalSpec.Singular.π W T.B.carrier n z := by
    change _ = LocalSpec.Singular.π W T.B.carrier n
      (Finsupp.mapDomain (post (n := n) F.map) (Finsupp.single x 1)) at hx
    rw [Finsupp.mapDomain_single] at hx
    have ev : post (ContinuousMap.id _) x = x := by
      change (TopCat.toSSet.map (𝟙 W)).app _ x = _
      rw [TopCat.toSSet.map_id]
      rfl
    exact hx.trans (by rw [idF,ev])
  exact ex

omit [CWStructure Y] in
lemma strictReading (r : Enumeration P M) (e : Enumeration T N)
    (f : Map M N) (h : rows r e (ContinuousMap.id X) f)
    (s : ∀ n : ℕ, N.V n →ₗ[ℤ[Pi1 Y b]] M.V n)
    (hs : ∀ n : ℕ, ∀ x, f.app n (s n x) = x)
    (Q : Comparison T.action) :
    ∃ C : Comparison P.action, C.e.hom = P.cmp.e.hom ∧
      ∀ n x, usingComparison e Q n x = f.app n (usingComparison r C n x) := by
  obtain ⟨m,⟨⟨F,hF,base,hm⟩,_⟩,hf⟩ := h
  have idF : F.map = ContinuousMap.id _ := ContinuousMap.ext fun x => Subtype.ext (base x)
  have equiv (g : Pi1 Y b) x :
      F.map ((P.action.act g).map x) = (T.action.act g).map (F.map x) := by
    rw [idF,P.acts,T.acts]
    rfl
  have real := realizeEntries r e f m F hF hm hf
  obtain ⟨j,split,es⟩ := splitRows r e f F hF real s hs
  obtain ⟨C,eq,ec⟩ := strictPush P.cmp Q F hF equiv j split es
  refine ⟨C,eq,fun n x => ?_⟩
  let z := Finsupp.single x (1 : ℤ)
  let W := TopCat.of (DeckSpec.Space p b)
  have ex := pushGen (P := P) (T := T) F hF idF n x
  unfold usingComparison
  rw [real]
  apply congrArg (coord e n)
  rw [← ex]
  exact congrArg (fun a => a (LocalSpec.Singular.π W P.B.carrier n z)) (ec n).symm
end Strict
section Targets
open JointTopology.CellComparison
variable {u : Choices (ContinuousMap.id Y) b E} {w : Choices (ContinuousMap.id Y) b J}
  {t : Choices (ContinuousMap.id Y) b A} [CWStructure (IdSpace b)]
  {U : Frame (ContinuousMap.id Y) b E ω u} {Z : Frame (ContinuousMap.id Y) b J ω w}
  {T : Frame (ContinuousMap.id Y) b A ω t}

lemma strictTargets (q : Diagram s B R) (l : Diagram L R D)
    (f : Map B.dst H) (π : Seq s.dst H D.dst)
    (e : Enumeration U B.dst) (j : Enumeration T H) (d : Enumeration Z D.dst)
    (hf : rows e j (ContinuousMap.id Y) f) (hp : rows j d (ContinuousMap.id Y) π.quot)
    (hb : Blocks q l f π) :
    ∃ (C : Comparison U.action) (K : Comparison T.action),
      (∀ n x, usingComparison j K n x = f.app n (usingComparison e C n x)) ∧
      ∀ n x, read d n x = π.quot.app n (usingComparison j K n x) := by
  obtain ⟨K,_,hk⟩ := strictReading j d π.quot hp
    (fun n => (π.e n).toLinearMap ∘ₗ LinearMap.inr _ _ _)
    (by intro n x; simp [Seq.quot]) Z.cmp
  let v : ∀ n : ℕ, H.V n →ₗ[ℤ[Pi1 Y b]] B.dst.V n := fun n =>
    (q.dst.e n).toLinearMap ∘ₗ
    (LinearMap.prodMap LinearMap.id ((l.dst.e n).toLinearMap ∘ₗ LinearMap.inr _ _ _)) ∘ₗ
    (π.e n).symm.toLinearMap
  have hv (n : ℕ) (x : H.V n) : f.app n (v n x) = x := by
    obtain ⟨⟨a,c⟩,rfl⟩ := (π.e n).surjective x
    simp [v,hb.1]
  obtain ⟨C,_,hc⟩ := strictReading e j f hf v hv K
  exact ⟨C,K,hc,hk⟩
end Targets
section Source
variable {M : Type} [TopologicalSpace M] [CWStructure M] {V S old : Subcomplex M}
    {h : C(M,Y)} {γ : Bases M b s} {δ : Bases M b B} {ρ : Bases M b R}
    {ε : Bases M b L} {σ : Bases M b D}

lemma restrictionDisks (hs : Restriction ω h S Q γ) :
    ∀ n j z, (γ.1 n j z).1 ∈ S.carrier := by
  let := subcomplexCWStructure S
  let := subcomplexCWStructure Q
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e,_,_,_,_,he,_⟩ := hs
  intro n j z
  rw [he]
  exact (characteristic S n (e.index n j).val z).property

lemma sourceRows (q : Diagram s B R) (l : Diagram L R D)
    (hs : Restriction ω h S Q γ) (hl : Restriction ω h old A ε)
    (hc : Compatible q γ δ ρ) (hd : Compatible l ε ρ σ) :
    letI := subcomplexCWStructure V
    let F := h.comp (inclusion V)
    ∀ {O K : Subcomplex V}, O.carrier = ∅ →
      K.carrier = (inclusion V) ⁻¹' (S.carrier ∪ old.carrier) →
    ∀ {u : Choices F b O} {w : Choices F b K} [CWStructure (DeckSpec.Space F b)]
      {P : Frame F b O ω u} {C : Frame F b K ω w}
      (r : Enumeration P B.src) (d : Enumeration C D.src),
      disks Subtype.val r δ.1 → disks Subtype.val d σ.1 →
      rows r d (ContinuousMap.id V) (SimpleMaps.comp l.src.quot q.src.quot) := by
  let := subcomplexCWStructure V
  intro F O K ho hk u w cw P C r d dr dd
  let R₀ : Book ω (V.carrier \ ∅) δ.1 :=
    ⟨V,inclusion V,F,O,within V O ∅ ho,u,P,r,dr⟩
  let R₁ : Book ω (V.carrier \ (S.carrier ∪ old.carrier)) σ.1 :=
    ⟨V,inclusion V,F,K,within V K _ hk,w,C,d,dd⟩
  obtain ⟨f,hf⟩ := horizontal R₀ R₁ h (fun _ => rfl) (fun _ => rfl)
    (by exact Set.Subset.rfl) (fun x hx => ⟨hx.1,Set.notMem_empty _⟩)
  have eq : f = SimpleMaps.comp l.src.quot q.src.quot := by
    suffices f.app = (SimpleMaps.comp l.src.quot q.src.quot).app by cases f; congr 1
    funext i
    apply LinearMap.ext
    intro x
    rcases lt_or_ge i 0 with hi|hi
    · have : IsEmpty (Fin (D.src.r i)) := by rw [d.negative i hi]; infer_instance
      exact Subsingleton.elim _ _
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = ↑n := ⟨i.toNat,by omega⟩
    obtain ⟨⟨a,b'⟩,rfl⟩ := (q.src.e n).surjective x
    obtain ⟨⟨y,z⟩,rfl⟩ := (l.src.e n).surjective b'
    let left := (q.src.e n).toLinearMap ∘ₗ LinearMap.inl _ _ _
    let right := (q.src.e n).toLinearMap ∘ₗ LinearMap.inr _ _ _
    let fst := (l.src.e n).toLinearMap ∘ₗ LinearMap.inl _ _ _
    let snd := (l.src.e n).toLinearMap ∘ₗ LinearMap.inr _ _ _
    have h₁ : f.app n (q.src.e n (a,0)) = 0 := by
      refine singles (C := s.src) (H := D.src) n (f.app n ∘ₗ left) 0 ?_ a
      intro i
      obtain ⟨j,hj,ej⟩ := (hc.1 n).1 i
      change f.app n (q.src.e n (Pi.single i 1,0)) = 0
      rw [hj]
      apply hf.kill
      intro t ht
      rw [← ej] at ht
      exact ht.2 (Or.inl (restrictionDisks hs n i t))
    have h₂ : f.app n (q.src.e n (0,l.src.e n (y,0))) = 0 := by
      refine singles (C := L.src) (H := D.src) n (f.app n ∘ₗ right ∘ₗ fst) 0 ?_ y
      intro i
      obtain ⟨j,hj,ej⟩ := (hd.1 n).1 i
      obtain ⟨k,hk',ek⟩ := (hc.1 n).2 j
      change f.app n (q.src.e n (0,l.src.e n (Pi.single i 1,0))) = 0
      rw [hj,hk']
      apply hf.kill
      intro t ht
      rw [← ek,← ej] at ht
      exact ht.2 (Or.inr (restrictionDisks hl n i t))
    have h₃ : f.app n (q.src.e n (0,l.src.e n (0,z))) = z := by
      refine singles (C := D.src) (H := D.src) n (f.app n ∘ₗ right ∘ₗ snd) LinearMap.id ?_ z
      intro i
      obtain ⟨j,hj,ej⟩ := (hd.1 n).2 i
      obtain ⟨k,hk',ek⟩ := (hc.1 n).2 j
      change f.app n (q.src.e n (0,l.src.e n (0,Pi.single i 1))) = Pi.single i 1
      rw [hj,hk']
      exact hf.single n k i (ej.trans ek).symm
    simp only [SimpleMaps.comp,Seq.quot,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply,LinearMap.snd_apply]
    rw [show (y,z) = (y,0) + (0,z) by simp, map_add]
    rw [show (a,l.src.e n (y,0) + l.src.e n (0,z)) =
      (a,0) + (0,l.src.e n (y,0)) + (0,l.src.e n (0,z)) by simp]
    rw [map_add,map_add,map_add,map_add,h₁,h₂,h₃,zero_add,zero_add]
  rw [← eq]
  obtain ⟨G,hG,eg,real⟩ := hf
  refine rowsOfRealizes r d _ f G hG ?_ real
  intro x
  exact Prod.ext (Subtype.ext (congrArg Prod.fst (eg x))) (congrArg (@Prod.snd M (HCover.Spec.Total b)) (eg x))
end Source

section Joint
open JointTopology.CellComparison
variable {M : Type} [TopologicalSpace M] [CWStructure M] {V S old : Subcomplex M}
    {h : C(M,Y)} {γ : Bases M b s} {δ : Bases M b B} {ρ : Bases M b R}
    {ε : Bases M b L} {σ : Bases M b D}

def replace {X : Type} [TopologicalSpace X] [CWStructure X] {p : C(X,Y)}
    {O : Subcomplex X} {u : Choices p b O} [CWStructure (DeckSpec.Space p b)]
    (P : Frame p b O ω u) (C : Comparison P.action) : Frame p b O ω u :=
  { P with cmp := C }

def renumber {X : Type} [TopologicalSpace X] [CWStructure X] {p : C(X,Y)}
    {O : Subcomplex X} {u : Choices p b O} [CWStructure (DeckSpec.Space p b)]
    {P : Frame p b O ω u} {Z : Chains (Pi1 Y b)}
    (r : Enumeration P Z) (C : Comparison P.action) : Enumeration (replace P C) Z :=
  ⟨r.negative,r.index,r.diff⟩
theorem joint [ConnectedSpace Y] [Finite (Σ n, Cell Y n)]
    (q : Diagram s B R) (l : Diagram L R D)
    (sep : Disjoint Q.carrier A.carrier) (sk : Q.carrier ⊆ skeleton Y 0)
    {m : ℕ} (v : Fin m → Y) (iv : Function.Injective v) (hq : Q.carrier = Set.range v)
    (hs : Restriction ω h S Q γ) (hl : Restriction ω h old A ε)
    (absMap : ExteriorMap ω h V ∅ ∅ δ)
    (relMap : ExteriorMap ω h V (S.carrier ∪ old.carrier) (Q.carrier ∪ A.carrier) σ)
    (hc : Compatible q γ δ ρ) (hd : Compatible l ε ρ σ) :
  letI := subcomplexCWStructure V
  let F := h.comp (inclusion V)
  let I := ContinuousMap.id Y
  Compatible q γ δ ρ ∧ Compatible l ε ρ σ ∧ Stalk s.dst 0 ∧
  ∃ (O K : Subcomplex V) (E J : Subcomplex Y),
    O.carrier = ∅ ∧ K.carrier = (inclusion V) ⁻¹' (S.carrier ∪ old.carrier) ∧
    E.carrier = ∅ ∧ J.carrier = Q.carrier ∪ A.carrier ∧
    ∃ (u : Choices F b O) (w : Choices F b K) (y : Choices I b E)
      (t : Choices I b A) (z : Choices I b J)
      (_ : CWStructure (DeckSpec.Space F b)) (_ : CWStructure (IdSpace b))
      (P : Frame F b O ω u) (C : Frame F b K ω w) (U : Frame I b E ω y)
      (T : Frame I b A ω t) (Z : Frame I b J ω z)
      (H : Chains (Pi1 Y b)) (r₀ : Enumeration P B.src) (d : Enumeration C D.src)
      (e : Enumeration U B.dst) (j : Enumeration T H) (k' : Enumeration Z D.dst)
      (f : SimpleMaps.Map B.dst H) (π : Seq s.dst H D.dst) (η : Disks Y b H),
      disks Subtype.val r₀ δ.1 ∧ disks Subtype.val d σ.1 ∧
      disks id e δ.2 ∧ disks id j η ∧ disks id k' σ.2 ∧
      Sublist π γ.2 η σ.2 ∧ rows r₀ e F B.chain ∧ rows d k' F D.chain ∧
      rows e j I f ∧ rows j k' I π.quot ∧ Blocks q l f π ∧
      (∀ n x, read d n x = l.src.quot.app n (q.src.quot.app n (read r₀ n x))) ∧
      (∀ n x, read j n x = f.app n (read e n x)) ∧
      (∀ n x, read k' n x = π.quot.app n (read j n x)) ∧
      ∃ N, HomotopyOn F (fun n x => B.chain.app n (read r₀ n x))
        (fun n x => read e n (post (lift F) x)) N := by
  let := subcomplexCWStructure V
  intro F I
  obtain ⟨_,_,st,O,K,E,J,ho,hk,he,hj,u,w,y,t,z,c,d,P,C,U,T,Z,H,r,k',e,j,i,f,π,η,
    dr,dk,de,dj,di,sub,br,bd,hf,hπ,blocks⟩ :=
    cellular q l sep sk v iv hq hs hl absMap relMap hc hd
  have qr := sourceRows q l hs hl hc hd ho hk r k' dr dk
  obtain ⟨Y₀,Y₁,h₀,h₁⟩ := strictTargets q l f π e j i hf hπ blocks
  obtain ⟨V₀,_,h₂⟩ := strictReading r k' _ qr
    (fun n => (q.src.e n).toLinearMap ∘ₗ LinearMap.inr _ _ _ ∘ₗ
      (l.src.e n).toLinearMap ∘ₗ LinearMap.inr _ _ _)
    (by intro n x; simp [Seq.quot,SimpleMaps.comp]) C.cmp
  let r' := renumber r V₀
  let e' := renumber e Y₀
  let j' := renumber j Y₁
  have br' : rows r' e' F B.chain := br
  obtain ⟨N,hN,_⟩ := naturalityTrack r' e' _ br'
  exact ⟨hc,hd,st,O,K,E,J,ho,hk,he,hj,u,w,y,t,z,c,d,replace P V₀,C,replace U Y₀,
    replace T Y₁,Z,H,r',k',e',j',i,f,π,η,dr,dk,de,dj,di,sub,br',bd,hf,hπ,blocks,
    h₂,h₀,h₁,N,hN⟩
end Joint

section Normalized
open JointTopology.CellComparison JointTopology.CellQuotients CategoryTheory
open HomologicalComplex DualCells FlagComparison SmoothPD.Skeletal
open private filteredRep from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelModelRead
variable {X : Type} [TopologicalSpace X] [CWStructure X] {A : Subcomplex X}
    {G : Type} [Group G] {a : Action G A}

lemma inverseOfLeft (P : Comparison a) (v : Sing A ⟶ CCell A)
    (hv : P.e.hom ≫ v = 𝟙 _)
    (ev : ∀ g i, (leftS a g).f i ≫ v.f i = v.f i ≫ leftC a g i) :
    ∃ R : Comparison a, R.e.hom = P.e.hom ∧ R.e.inv = v := by
  let h := (P.e.homotopyInvHomId.compRightId v).symm.trans
    (Homotopy.ofEq (show (P.e.inv ≫ P.e.hom) ≫ v = P.e.inv by
      rw [Category.assoc,hv,Category.comp_id]))
  have e : ∀ g i j, (leftS a g).f i ≫ h.hom i j = h.hom i j ≫ leftC a g j := by
    intro g i j
    simp only [h,Homotopy.trans_hom,Homotopy.symm_hom,Homotopy.ofEq_hom,Pi.zero_apply,
      Homotopy.compRightId_hom,add_zero,Preadditive.comp_neg,Preadditive.neg_comp]
    rw [← Category.assoc,P.singular,Category.assoc,ev,Category.assoc]
  exact ⟨adjust P h.hom h.zero e,rfl,h.eq_add_nullHomotopicMap.symm⟩

lemma normalizedMap (a : Action G A) :
    ∃ v : Sing A ⟶ CCell A,
      ∀ n (x : ZChain X n), v.f n ((FlagCap.projK A.carrier).f n x) = readCell a n x := by
  let p := FlagCap.projK A.carrier
  have lifts (n : ℕ) : ∃ t : (Sing A).X n ⟶ (CCell A).X n,
      ∀ x : ZChain X n, t (p.f n x) = readCell a n x := by
    have sur (x : (Sing A).X n) : ∃ z : ZChain X n, p.f n z = x := FlagCap.proj_surj A.carrier n x
    choose r hr using sur
    have eq (x : ZChain X n) : readCell a n (r (p.f n x)) = readCell a n x := by
      rw [← sub_eq_zero,← map_sub]
      apply read_lower
      have h : supported A.carrier (r (p.f n x) - x) := by
        rw [← FlagCap.proj_zero,map_sub]
        exact sub_eq_zero.mpr (hr _)
      exact fun s hs t => Or.inl (h s hs t)
    let m : (Sing A).X n →+ (CCell A).X n := {
      toFun := fun x => readCell a n (r x)
      map_zero' := by
        have e := eq 0
        rw [map_zero,map_zero] at e
        exact e
      map_add' := by
        intro x y
        obtain ⟨u,rfl⟩ := FlagCap.proj_surj A.carrier n x
        obtain ⟨v,rfl⟩ := FlagCap.proj_surj A.carrier n y
        change readCell a n (r (p.f n u + p.f n v)) = _
        rw [← map_add,eq,map_add,eq,eq] }
    exact ⟨integral m,eq⟩
  choose t ht using lifts
  refine ⟨⟨t,?_⟩,ht⟩
  intro i j hij
  change j + 1 = i at hij
  subst i
  ext x
  obtain ⟨z,rfl⟩ := FlagCap.proj_surj A.carrier (j+1) x
  change (CCell A).d (j+1) j (t (j+1) (p.f (j+1) z)) =
    t j ((FlagCap.relK A.carrier).d (j+1) j ((FlagCap.projK _).f (j+1) z))
  rw [ht,FlagCap.proj_boundary]
  simp only [CCell,JointTopology.CellChains.complex,ChainComplex.of_d]
  exact (read_boundary a z).trans (ht j _).symm

lemma normalized (P : Comparison a) :
    ∃ R : Comparison a, R.e.hom = P.e.hom ∧
      ∀ n (x : ZChain X n), R.e.inv.f n ((FlagCap.projK A.carrier).f n x) = readCell a n x := by
  obtain ⟨v,hv⟩ := normalizedMap a
  have left : P.e.hom ≫ v = 𝟙 _ := by
    ext n x
    obtain ⟨z,hz,e,h⟩ := filteredRep P.filtered (n := n) x
    change v.f n (P.e.hom.f n x) = x
    rw [h,hv,read_fixed a hz,e]
  have equiv : ∀ g n, (leftS a g).f n ≫ v.f n = v.f n ≫ leftC a g n := by
    intro g n
    ext x
    obtain ⟨z,rfl⟩ := FlagCap.proj_surj A.carrier n x
    let p := FlagCap.projK A.carrier
    have he : (leftS a g).f n (p.f n z) = p.f n (actZ a g n z) :=
      congrArg (fun u => u.f n z) (P202Specs.RelativeSingularChains.projection_map
        (P202Specs.SingularChains.chainFunctor ℤ ℤ)
        (JointTopology.CellChains.onTotal A A (a.act g) (a.stable g)))
    change v.f n ((leftS a g).f n (p.f n z)) = leftC a g n (v.f n (p.f n z))
    rw [he]
    exact (hv _ _).trans ((read_equiv a g z).symm.trans (congrArg _ (hv n z).symm))
  obtain ⟨R,hr,er⟩ := inverseOfLeft P v left equiv
  exact ⟨R,hr,er.symm ▸ hv⟩
end Normalized

namespace Skeletal
open DualCells FlagComparison SmoothPD.Skeletal JointTopology.CellComparison
open JointTopology.CellQuotients CategoryTheory HomologicalComplex
open SmoothCapTorsion (pushL push_single)
open SmoothCapTorsion.Cell (push_boundary push_supported)
set_option maxHeartbeats 800000

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {n : ℕ}
abbrev Operator (X : Type) [TopologicalSpace X] :=
  ∀ i : ℕ, ZChain X i →ₗ[ℤ] ZChain X (i+1)

def reduce (H : Operator X) : ∀ i, ZChain X i →ₗ[ℤ] ZChain X i
  | 0 => LinearMap.id - (integralD X 0).comp (H 0)
  | i+1 => LinearMap.id - (H i).comp (integralD X i) - (integralD X (i+1)).comp (H (i+1))

lemma reduce_d (H : Operator X) (x : ZChain X (n+1)) :
    integralD X n (reduce H (n+1) x) = reduce H n (integralD X n x) := by
  cases n <;> simp only [reduce,LinearMap.sub_apply,LinearMap.id_apply,
    LinearMap.comp_apply,map_sub,integralD_squared,map_zero,sub_zero]

def afterOp (H K : Operator X) : Operator X :=
  fun i => H i + (K i).comp (reduce H i)

lemma reduce_after (H K : Operator X) (x : ZChain X n) :
    reduce (afterOp H K) n x = reduce K n (reduce H n x) := by
  cases n with
  | zero =>
    simp only [reduce,afterOp,LinearMap.sub_apply,LinearMap.id_apply,
      LinearMap.add_apply,LinearMap.comp_apply,map_add]
    abel
  | succ n =>
    change x - (H n _ + K n (reduce H n (integralD X n x))) -
      integralD X (n+1) (H (n+1) x + K (n+1) (reduce H (n+1) x)) =
        reduce H (n+1) x - K n (integralD X n (reduce H (n+1) x)) -
          integralD X (n+1) (K (n+1) (reduce H (n+1) x))
    rw [reduce_d,map_add]
    conv_rhs => lhs; lhs; change x - H n (integralD X n x) - integralD X (n+1) (H (n+1) x)
    abel

def Respects (H : Operator X) (i : C(Z,X)) (K : Operator Z) :=
  ∀ n x, H n (pushL i n x) = pushL i (n+1) (K n x)

lemma Respects.reduce_eq {H : Operator X} {i : C(Z,X)} {K : Operator Z}
    (h : Respects H i K) (x : ZChain Z n) :
    reduce H n (pushL i n x) = pushL i n (reduce K n x) := by
  cases n <;> simp only [reduce,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
    push_boundary,h _ _,map_sub]

variable [CWStructure X] [CWStructure Z] {A : Subcomplex X} {B : Subcomplex Z}
    {G : Type} [Group G] (a : Action G A) (d : Action G B)

def basic : Operator X := fun i => (correction a i).H

lemma basic_eq (x : ZChain X n) : reduce (basic a) n x = retract a n x := by
  cases n <;> rfl

def Equivariant (H : Operator X) : Prop :=
  ∀ g, Respects H (a.act g).map H

lemma basic_equiv : Equivariant a (basic a) :=
  fun g n x => (correction a n).equiv g x

lemma equiv_after {H K : Operator X} (u : Equivariant a H) (v : Equivariant a K) :
    Equivariant a (afterOp H K) := by
  intro g n x
  simp only [afterOp,LinearMap.add_apply,LinearMap.comp_apply,(u g).reduce_eq,
    u g _ _, v g _ _,map_add]

def Vanish (H : Operator X) :=
  ∀ n (x : ZChain X n), supported (skeletonLT X (n+1)) x → H n x = 0

lemma basic_vanish : Vanish (basic a) := fun _ _ hx =>
  (correction a _).zero (sup_mono (fun _ h => Or.inr h) hx)

lemma reduce_fixed {H : Operator X} (h : Vanish H) (x : ZChain X n)
    (hx : supported (skeletonLT X (n+1)) x) (hc : relCycle (skeletonLT X n) x) :
    reduce H n x = x := by
  cases n with
  | zero =>
    change x - integralD X 0 (H 0 x) = x
    rw [h _ _ hx,map_zero,sub_zero]
  | succ n =>
    change x - H n (integralD X n x) - integralD X (n+1) (H (n+1) x) = x
    rw [h _ _ hx,h n (integralD X n x) hc,map_zero,sub_zero,sub_zero]

lemma vanish_after {H : Operator X} (h : Vanish H)
    (keep : ∀ n (x : ZChain X n), supported (skeletonLT X (n+2)) x →
      supported (skeletonLT X (n+2)) (H n x)) :
    Vanish (afterOp H (basic a)) := by
  intro n x hx
  change H n x + basic a n (reduce H n x) = 0
  rw [h n x hx,zero_add]
  apply basic_vanish
  cases n with
  | zero =>
    change supported _ (x - integralD X 0 (H 0 x))
    rwa [h _ _ hx,map_zero,sub_zero]
  | succ n =>
    change supported _ (x - H n (integralD X n x) - integralD X (n+1) (H (n+1) x))
    rw [h _ _ hx,map_zero,sub_zero]
    exact sup_sub hx (keep _ _ (FlagCap.integralD_supported hx))

lemma top_basic (ha : A.carrier = ∅) (x : ZChain X n) :
    supported (skeletonLT X (n+1)) (reduce (basic a) n x) := by
  rw [basic_eq]
  have h := retract_top a x
  exact sup_mono (fun _ z => z.elim (fun e => (Set.notMem_empty _ (ha.le e)).elim) id) h

lemma finishRespects {H : Operator X} (i : C(Z,X)) (hd : B.carrier = ∅)
    (hs : ∀ k, Set.MapsTo i (skeletonLT Z k) (skeletonLT X k))
    (h : Respects H i (basic d)) : Respects (afterOp H (basic a)) i (basic d) := by
  intro n x
  simp only [afterOp,LinearMap.add_apply,LinearMap.comp_apply,h.reduce_eq,h n x]
  rw [basic_vanish a _ _ (push_supported i (hs _) (top_basic d hd x)),add_zero]


section Extend
variable (i : C(Z,X))
def extend (K : Operator Z) : Operator X := fun n =>
  Finsupp.linearCombination ℤ fun x =>
    if h : ∃ y : S Z n, SmoothCapTorsion.post i y = x then
      pushL i (n+1) (K n (unitChain h.choose)) else 0

omit [CWStructure X] [CWStructure Z] in
lemma ext_on (inj : Function.Injective i) (K : Operator Z) : Respects (extend i K) i K := by
  intro n x
  apply agree_support ((extend i K n).comp (pushL i n)) ((pushL i (n+1)).comp (K n)) x
  intro s _
  have h : ∃ y : S Z n, SmoothCapTorsion.post i y = SmoothCapTorsion.post i s := ⟨s,rfl⟩
  have he : h.choose = s := by
    apply (P202Specs.SingularChains.simplexEquiv _ _).injective
    apply ContinuousMap.ext
    intro t
    exact inj (congrArg (fun y => DualCells.eval y t) h.choose_spec)
  rw [LinearMap.comp_apply,push_single,extend,Finsupp.linearCombination_single,
    one_smul,dite_eq_left h,he]
  rfl

omit [CWStructure X] [CWStructure Z] in
lemma ext_off (K : Operator Z) (s : S X n)
    (h : ¬∃ y : S Z n, SmoothCapTorsion.post i y = s) : extend i K n (unitChain s) = 0 := by
  rw [unitChain,extend,Finsupp.linearCombination_single,one_smul,dite_eq_right h]

omit [CWStructure X] [CWStructure Z] in
lemma ext_disjoint (K : Operator Z) {W : Type} [TopologicalSpace W] (j : C(W,X))
    (hd : Disjoint (Set.range i) (Set.range j)) (x : ZChain W n) :
    extend i K n (pushL j n x) = 0 := by
  apply agree_support ((extend i K n).comp (pushL j n)) 0 x
  intro s _
  rw [LinearMap.comp_apply,push_single]
  apply ext_off
  rintro ⟨y,hy⟩
  exact Set.disjoint_left.mp hd (Set.mem_range_self (f := i) (DualCells.eval y (base n)))
    ⟨DualCells.eval s (base n),congrArg (fun u => DualCells.eval u (base n)) hy.symm⟩

lemma ext_equiv (inj : Function.Injective i)
    (eq : ∀ g x, i ((d.act g).map x) = (a.act g).map (i x)) :
    Equivariant a (extend i (basic d)) := by
  have et {n : ℕ} (g : G) (x : S Z n) :
      SmoothCapTorsion.post i (tr d g x) = tr a g (SmoothCapTorsion.post i x) :=
    (P202Specs.SingularChains.simplexEquiv _ _).injective
      (ContinuousMap.ext fun t => eq g (DualCells.eval x t))
  have ep (g : G) (m : ℕ) (x : ZChain Z m) :
      pushL i m (actZ d g m x) = actZ a g m (pushL i m x) := by
    rw [actZ,push_comp,actZ,push_comp]
    exact congrArg (fun f => pushL f m x) (ContinuousMap.ext (eq g))
  intro g n x
  let H := extend i (basic d)
  apply agree_support ((H n).comp (actZ a g n)) ((actZ a g _).comp (H n)) x
  intro s _
  by_cases h : ∃ y : S Z n, SmoothCapTorsion.post i y = s
  · obtain ⟨y,rfl⟩ := h
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← push_single,← ep,
      ext_on i inj (basic d) _ _,ext_on i inj (basic d) _ _,basic_equiv d g _ _,ep]
  · have h' : ¬ ∃ y : S Z n, SmoothCapTorsion.post i y = tr a g s := by
      rintro ⟨y,hy⟩
      apply h
      refine ⟨tr d g⁻¹ y,?_⟩
      rw [et,hy,← tr_mul,inv_mul_cancel,tr_one]
    rw [LinearMap.comp_apply,LinearMap.comp_apply,actZ,push_single]
    change extend i (basic d) n (unitChain (tr a g s)) =
      actZ a g _ (extend i (basic d) n (unitChain s))
    rw [ext_off i _ _ h',ext_off i _ _ h,map_zero]

lemma ext_control (inj : Function.Injective i) (hd : B.carrier = ∅)
    (sk : ∀ k z, i z ∈ skeletonLT X k ↔ z ∈ skeletonLT Z k) :
    Vanish (extend i (basic d)) ∧ ∀ n k (x : ZChain X n),
      supported (skeletonLT X k) x → supported (skeletonLT X k) (extend i (basic d) n x) := by
  have dich (n : ℕ) (s : S X n) :
      extend i (basic d) n (unitChain s) = 0 ∨
      ∃ y : S Z n, SmoothCapTorsion.post i y = s ∧
        extend i (basic d) n (unitChain s) = pushL i (n+1) (basic d n (unitChain y)) := by
    by_cases h : ∃ y : S Z n, SmoothCapTorsion.post i y = s
    · obtain ⟨y,rfl⟩ := h
      refine .inr ⟨y,rfl,?_⟩
      unfold unitChain
      rw [← push_single,ext_on i inj _ _ _]
    exact .inl (ext_off i _ _ h)
  constructor
  · intro n x hx
    apply agree_support _ 0 x
    intro s hs
    rcases dich n s with e|⟨y,rfl,e⟩
    · exact e
    have hy : inside (skeletonLT Z (n+1)) y := fun t => (sk _ _).mp (hx _ hs t)
    exact e.trans ((congrArg _ (basic_vanish d n _ (sup_single hy 1))).trans (map_zero _))
  · intro n k x hx t ht
    obtain ⟨s,hs,hst⟩ := map_support _ _ ht
    change t ∈ (extend i (basic d) n (unitChain s)).support at hst
    rcases dich n s with e|⟨y,rfl,e⟩
    · rw [e] at hst; simp at hst
    rw [e] at hst
    have hy : inside (stage B k) y := fun z => Or.inr ((sk _ _).mp (hx _ hs z))
    have hi : Set.MapsTo i (stage B k) (skeletonLT X k) := by
      intro z hz
      exact (sk k z).mpr (hz.resolve_left fun h => Set.notMem_empty _ (hd.le h))
    exact push_supported i hi ((correction d n).keep (sup_single hy 1)) t hst
end Extend


structure Control (H : Operator X) : Prop where
  equiv : Equivariant a H
  zero : Vanish H
  top : ∀ n (x : ZChain X n), supported (skeletonLT X (n+1)) (reduce H n x)

def Keeps (H : Operator X) (U : Set X) :=
  ∀ n (x : ZChain X n), supported U x → supported U (H n x)

omit [CWStructure X] [CWStructure Z] in
lemma simplexLift {i : C(Z,X)} (e : Topology.IsEmbedding i) {s : S X n}
    (h : inside (Set.range i) s) : ∃ t, SmoothCapTorsion.post i t = s := by
  choose f hf using h
  let t : C(DualCells.D n,Z) := ⟨f,e.continuous_iff.mpr (by
    rw [show i ∘ f = DualCells.eval s from funext hf]
    exact (DualCells.eval s).continuous)⟩
  let y := (P202Specs.SingularChains.simplexEquiv (TopCat.of Z) n).symm t
  refine ⟨y,(P202Specs.SingularChains.simplexEquiv _ _).injective (ContinuousMap.ext fun z => ?_)⟩
  change i (DualCells.eval y z) = _
  have hy : DualCells.eval y = t := Equiv.apply_symm_apply _ _
  rw [hy]
  exact hf z

omit [CWStructure X] [CWStructure Z] in
lemma keeps_range {i : C(Z,X)} (e : Topology.IsEmbedding i)
    {H : Operator X} {K : Operator Z} (h : Respects H i K) : Keeps H (Set.range i) := by
  intro n x hx t ht
  obtain ⟨s,hs,hst⟩ := map_support _ _ ht
  obtain ⟨y,rfl⟩ := simplexLift e (hx s hs)
  rw [← push_single,h n _] at hst
  obtain ⟨z,_,hz⟩ := map_support _ _ hst
  rw [push_single] at hz
  exact sup_single (fun u => Set.mem_range_self (f := i) (DualCells.eval z u)) 1 t hz

omit [CWStructure X] in
lemma keeps_union {U V : Set X} (u : IsClosed U) (v : IsClosed V) (dis : Disjoint U V)
    {H : Operator X} (h : Keeps H U) (k : Keeps H V) : Keeps H (U ∪ V) := by
  intro n x hx t ht
  obtain ⟨s,hs,hst⟩ := map_support _ _ ht
  have alt : inside U s ∨ inside V s := by
    by_contra! bad
    obtain ⟨x,xx⟩ := not_forall.mp bad.1
    obtain ⟨y,yy⟩ := not_forall.mp bad.2
    have pc := isPreconnected_range (DualCells.eval s).continuous
    obtain ⟨z,_,zu,zv⟩ := isPreconnected_closed_iff.mp pc U V u v
      (Set.range_subset_iff.mpr (hx s hs))
      ⟨_,Set.mem_range_self y,(hx s hs y).resolve_right yy⟩
      ⟨_,Set.mem_range_self x,(hx s hs x).resolve_left xx⟩
    exact Set.disjoint_left.mp dis zu zv
  rcases alt with hu|hv
  · exact fun z => Or.inl (h n _ (sup_single hu 1) t hst z)
  · exact fun z => Or.inr (k n _ (sup_single hv 1) t hst z)

omit [CWStructure X] in
lemma keeps_empty {H : Operator X} {U : Set X} (hu : U = ∅) : Keeps H U := by
  intro n x hx t ht
  obtain ⟨s,hs,_⟩ := map_support _ _ ht
  exact (Set.notMem_empty _ (hu.le (hx s hs (base n)))).elim

structure Piece (i : C(Z,X)) : Prop where
  empty : B.carrier = ∅
  embed : Topology.IsEmbedding i
  same : ∀ g x, i ((d.act g).map x) = (a.act g).map (i x)
  sk : ∀ k z, i z ∈ skeletonLT X k ↔ z ∈ skeletonLT Z k

variable {a d}
lemma combine {i : C(Z,X)} (h : Piece a d i)
    {W : Type} [TopologicalSpace W] [CWStructure W] {C : Subcomplex W}
    {e : Action G C} {j : C(W,X)} (k : Piece a e j)
    (ha : A.carrier = ∅) (dis : Disjoint (Set.range i) (Set.range j)) :
    ∃ H, Control a H ∧ Respects H i (basic d) ∧ Respects H j (basic e) := by
  let I := extend i (basic d)
  let J := extend j (basic e)
  let T : Operator X := fun n => I n + J n
  have hi := ext_equiv a d i h.embed.injective h.same
  have hj := ext_equiv a e j k.embed.injective k.same
  have ht : Equivariant a T := by
    intro g n x
    simp only [T,I,J,LinearMap.add_apply,hi g n x,hj g n x,map_add]
  obtain ⟨vi,ki⟩ := ext_control d i h.embed.injective h.empty h.sk
  obtain ⟨vj,kj⟩ := ext_control e j k.embed.injective k.empty k.sk
  have vt : Vanish T := by
    intro n x hx
    simp only [T,I,J,LinearMap.add_apply,vi n x hx,vj n x hx,add_zero]
  refine ⟨afterOp T (basic a),⟨equiv_after a ht (basic_equiv a),
    vanish_after a vt (fun n x hx => sup_add (ki n _ x hx) (kj n _ x hx)),
    fun n x => by rw [reduce_after]; exact top_basic a ha _⟩,?_,?_⟩
  · apply finishRespects a d i h.empty (fun m x hx => (h.sk m x).mpr hx)
    intro n x
    simp only [T,I,J,LinearMap.add_apply,ext_disjoint j _ i dis.symm,add_zero]
    exact ext_on i h.embed.injective _ n x
  · apply finishRespects a e j k.empty (fun m x hx => (k.sk m x).mpr hx)
    intro n x
    simp only [T,I,J,LinearMap.add_apply,ext_disjoint i _ j dis,zero_add]
    exact ext_on j k.embed.injective _ n x


lemma onRelative (H : Operator X) (hk : Keeps H A.carrier) (n : ℕ) :
    ∃ t : (Sing A).X n ⟶ (Sing A).X (n+1), ∀ x : ZChain X n,
      t ((FlagCap.projK A.carrier).f n x) = (FlagCap.projK A.carrier).f (n+1) (H n x) := by
  let p := FlagCap.projK A.carrier
  have sur (x : (Sing A).X n) : ∃ z : ZChain X n, p.f n z = x := FlagCap.proj_surj A.carrier n x
  choose r hr using sur
  let f : ZChain X n →+ (Sing A).X (n+1) :=
    (p.f (n+1)).hom.toAddMonoidHom.comp (H n).toAddMonoidHom
  have eq (x : ZChain X n) : f (r (p.f n x)) = f x := by
    rw [← sub_eq_zero,← map_sub]
    apply (FlagCap.proj_zero _ _).mpr
    apply hk
    rw [← FlagCap.proj_zero,map_sub]
    exact sub_eq_zero.mpr (hr _)
  let m : (Sing A).X n →+ (Sing A).X (n+1) := {
    toFun := fun x => f (r x)
    map_zero' := by
      have e := eq 0
      rw [map_zero,map_zero] at e
      exact e
    map_add' := by
      intro x y
      obtain ⟨u,rfl⟩ := FlagCap.proj_surj A.carrier n x
      obtain ⟨v,rfl⟩ := FlagCap.proj_surj A.carrier n y
      change f (r (p.f n u + p.f n v)) = _
      rw [← map_add,eq,map_add,eq,eq] }
  exact ⟨integral m,eq⟩

lemma corrected (P : Comparison a) {H : Operator X} (he : Equivariant a H)
    (hk : Keeps H A.carrier) :
    ∃ R : Comparison a, R.e.hom = P.e.hom ∧
      ∀ n (x : ZChain X n), R.e.inv.f n ((FlagCap.projK A.carrier).f n x) =
        readCell a n (reduce H n x) := by
  obtain ⟨C,hc,ec⟩ := normalized P
  choose t ht using onRelative H hk
  let p := FlagCap.projK A.carrier
  let v : ∀ i j, (Sing A).X i ⟶ (CCell A).X j := fun i j =>
    if h : i+1 = j then h ▸ -(t i ≫ C.e.inv.f (i+1)) else 0
  have vs (i : ℕ) : v i (i+1) = -(t i ≫ C.e.inv.f (i+1)) := by simp [v]
  have vz (i j) (h : ¬ (ComplexShape.down ℕ).Rel j i) : v i j = 0 := by
    exact dite_eq_right (show i+1 ≠ j from h)
  have ve (g : G) (i j : ℕ) : (leftS a g).f i ≫ v i j = v i j ≫ leftC a g j := by
    by_cases h : i+1 = j
    · subst j
      rw [vs,Preadditive.comp_neg,Preadditive.neg_comp,Category.assoc,← C.backward,← Category.assoc,← Category.assoc (t i)]
      apply congrArg (fun k => -(k ≫ C.e.inv.f (i+1)))
      ext x
      obtain ⟨z,rfl⟩ := FlagCap.proj_surj A.carrier i x
      have act (n : ℕ) (z : ZChain X n) :
          (leftS a g).f n (p.f n z) = p.f n (actZ a g n z) :=
        congrArg (fun u => u.f n z) (P202Specs.RelativeSingularChains.projection_map
          (P202Specs.SingularChains.chainFunctor ℤ ℤ)
          (JointTopology.CellChains.onTotal A A (a.act g) (a.stable g)))
      change t i ((leftS a g).f i (p.f i z)) = (leftS a g).f (i+1) (t i (p.f i z))
      rw [act,ht,ht,act]
      exact congrArg _ (he g i z)
    simp only [vz i j h,Limits.comp_zero,Limits.zero_comp]
  refine ⟨adjust C v vz ve,hc,?_⟩
  intro n x
  change (C.e.inv + Homotopy.nullHomotopicMap v).f n (p.f n x) = _
  have ev (i : ℕ) (z : ZChain X i) :
      v i (i+1) (p.f i z) = -readCell a (i+1) (H i z) := by
    rw [vs]
    change -(C.e.inv.f (i+1) (t i (p.f i z))) = _
    rw [ht,ec]
  have bd (i : ℕ) (z : ZChain X (i+1)) :
      (CCell A).d (i+1) i (readCell a (i+1) z) = readCell a i (integralD X i z) := by
    simp only [CCell,JointTopology.CellChains.complex,ChainComplex.of_d]
    exact read_boundary a z
  cases n with
  | zero =>
    rw [add_f_apply,ChainComplex.nullHomotopicMap_f_zero]
    change C.e.inv.f 0 (p.f 0 x) + (CCell A).d 1 0 (v 0 1 (p.f 0 x)) =
      readCell a 0 (x - integralD X 0 (H 0 x))
    rw [ec,ev,map_neg,bd,map_sub,sub_eq_add_neg]
  | succ n =>
    rw [add_f_apply,ChainComplex.nullHomotopicMap_f_succ]
    change C.e.inv.f (n+1) (p.f (n+1) x) +
      (v n (n+1) ((Sing A).d (n+1) n (p.f (n+1) x)) +
      (CCell A).d (n+2) (n+1) (v (n+1) (n+2) (p.f (n+1) x))) =
      readCell a (n+1) (x - H n (integralD X n x) - integralD X (n+1) (H (n+1) x))
    have eq : (Sing A).d (n+1) n (p.f (n+1) x) = p.f n (integralD X n x) :=
      FlagCap.proj_boundary A.carrier x
    rw [eq,ec,ev,ev,map_neg,bd,map_sub,map_sub,sub_eq_add_neg,sub_eq_add_neg]
    exact (add_assoc _ _ _).symm

open SmoothBoundaryOrientation (inc)

lemma read_natural (F : CellularMap X Z) (hF : Set.MapsTo F.map A.carrier B.carrier)
    {x : ZChain X n} (hx : supported (stage A (n+1)) x) (hc : relCycle (stage A n) x) :
    layerPush A B F hF n (readCell a n x) = readCell d n (pushL F.map n x) := by
  obtain ⟨z,rfl⟩ := include_lift hx
  have hz : relCycle (lowerSet A n) z := by
    cases n with
    | zero => trivial
    | succ n =>
      change supported (lowerSet A _) (integralD _ n _)
      rw [lowerSet,restrict_support,include_boundary]
      exact hc
  let f := JointTopology.CellChains.onLayer A B F hF n
  have hd : relCycle (lowerSet B n) (pushL f.map.hom n z) :=
    SmoothCapTorsion.Cell.push_cycle f.map.hom f.mapsTo hz
  have e : includeChain (stage B (n+1)) n (pushL f.map.hom n z) =
      pushL F.map n (includeChain (stage A (n+1)) n z) :=
    (push_comp f.map.hom (inc _) z).trans (push_comp (inc _) F.map z).symm
  rw [← e,read_fixed a hz,read_fixed d hd]
  exact cls_map f z hz hd

lemma reduced_natural {H : Operator X} (top : ∀ k (z : ZChain X k),
    supported (skeletonLT X (k+1)) (reduce H k z))
    (F : CellularMap X Z) (hF : Set.MapsTo F.map A.carrier B.carrier) (x : ZChain X n) :
    layerPush A B F hF n (readCell a n (reduce H n x)) =
      readCell d n (pushL F.map n (reduce H n x)) := by
  apply read_natural
  · exact sup_mono (fun _ h => Or.inr h) (top _ _)
  cases n with
  | zero => trivial
  | succ n =>
    change supported (stage A _) (integralD X n _)
    rw [reduce_d]
    exact sup_mono (fun _ h => Or.inr h) (top _ _)

omit [CWStructure X] in
lemma push_identity (x : ZChain X n) : pushL (ContinuousMap.id X) n x = x := by
  have e : pushL (ContinuousMap.id X) n = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro s m
    change pushL _ _ (Finsupp.single s m) = Finsupp.single s m
    rw [push_single]
    have h : SmoothCapTorsion.post (ContinuousMap.id X) s = s := by
      change (TopCat.toSSet.map (𝟙 (TopCat.of X))).app _ s = _
      rw [TopCat.toSSet.map_id]
      rfl
    rw [h]
  rw [e]
  rfl

section Coordinates
variable {p : C(X,Y)} {O K : Subcomplex X} {u : Choices p b O} {v : Choices p b K}
    [CWStructure (DeckSpec.Space p b)] {P : Frame p b O ω u} {T : Frame p b K ω v}
    {M N : Chains (Pi1 Y b)}

def evaluated (r : Enumeration P M) (H : Operator (DeckSpec.Space p b)) (n : ℕ) :
    ZChain (DeckSpec.Space p b) n →+ M.V n :=
  (coord r n).toAddMonoidHom.comp ((readCell P.action n).comp (reduce H n).toAddMonoidHom)

omit [CWStructure Y] in
lemma install (r : Enumeration P M) {H : Operator (DeckSpec.Space p b)}
    (he : Equivariant P.action H) (hk : Keeps H P.B.carrier) :
    ∃ C : Comparison P.action, C.e.hom = P.cmp.e.hom ∧
      ∀ n x, usingComparison r C n x = evaluated r H n (Finsupp.single x 1) := by
  obtain ⟨C,hc,ec⟩ := corrected P.cmp he hk
  exact ⟨C,hc,fun n x => congrArg (coord r n) (ec n (Finsupp.single x 1))⟩

omit [CWStructure Y] in
lemma strict_eval (r : Enumeration P M) (e : Enumeration T N)
    {H : Operator (DeckSpec.Space p b)}
    (top : ∀ k (z : ZChain (DeckSpec.Space p b) k),
      supported (skeletonLT _ (k+1)) (reduce H k z))
    (f : Map M N) (h : rows r e (ContinuousMap.id X) f)
    (x : ZChain (DeckSpec.Space p b) n) :
    evaluated e H n x = f.app n (evaluated r H n x) := by
  obtain ⟨m,⟨⟨F,hF,base,hm⟩,_⟩,hf⟩ := h
  have idF : F.map = ContinuousMap.id _ := ContinuousMap.ext fun x => Subtype.ext (base x)
  have real := realizeEntries r e f m F hF hm hf
  change coord e n (readCell T.action n (reduce H n x)) =
    f.app n (coord r n (readCell P.action n (reduce H n x)))
  rw [real,reduced_natural (d := T.action) top,idF,push_identity]

omit [CWStructure Y] in
lemma transfer {H : Operator (DeckSpec.Space p b)} (he : Equivariant P.action H)
    (T : Frame p b K ω v) : Equivariant T.action H := by
  intro g
  have e : (T.action.act g).map = (P.action.act g).map := by
    apply ContinuousMap.ext; intro x
    rw [T.acts,P.acts]
  rw [e]
  exact he g
end Coordinates

section Track
variable {p : C(X,Y)} {q : C(Z,Y)} {O : Subcomplex X} {K : Subcomplex Z}
    {u : Choices p b O} {v : Choices q b K}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
    {P : Frame p b O ω u} {T : Frame q b K ω v}
    {M N : Chains (Pi1 Y b)} {H : Operator (DeckSpec.Space p b)}
    {J : Operator (DeckSpec.Space q b)}
    (r : Enumeration P M) (e : Enumeration T N)

omit [CWStructure Y] in
lemma evaluated_d (x : ZChain (DeckSpec.Space p b) (n+1)) :
    M.d n (evaluated r H (n+1) x) = evaluated r H n (integralD _ n x) := by
  change M.d n (coord r (n+1) (readCell P.action (n+1) (reduce H (n+1) x))) =
    coord r n (readCell P.action n (reduce H n (integralD _ n x)))
  rw [coordBoundary,read_boundary,reduce_d]

omit [CWStructure Y] in
lemma evaluated_equiv (he : Equivariant P.action H) (g : Pi1 Y b)
    (x : ZChain (DeckSpec.Space p b) n) :
    evaluated r H n (actZ P.action g n x) = LocalSpec.unitG b g • evaluated r H n x := by
  change coord r n (readCell P.action n (reduce H n (pushL (P.action.act g).map n x))) =
    _ • coord r n (readCell P.action n (reduce H n x))
  rw [(he g).reduce_eq,← coordAct,read_equiv]

omit [CWStructure Y] in
lemma evaluated_map (h : Control P.action H) (j : Vanish J)
    (f : Map M N) (F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b))
    (hF : Set.MapsTo F.map P.B.carrier T.B.carrier) (real : Realizes r e f F hF)
    (x : ZChain (DeckSpec.Space p b) n) :
    f.app n (evaluated r H n x) = evaluated e J n (pushL F.map n (reduce H n x)) := by
  change f.app n (coord r n (readCell P.action n (reduce H n x))) =
    coord e n (readCell T.action n (reduce J n (pushL F.map n (reduce H n x))))
  rw [real,reduced_natural h.top,reduce_fixed j _ (push_supported _ (F.skeletal _) (h.top _ x))]
  cases n with
  | zero => trivial
  | succ n =>
    change supported _ (integralD _ n _)
    rw [push_boundary,reduce_d]
    exact push_supported _ (F.skeletal _) (h.top _ _)

def track (F : C(DeckSpec.Space p b,DeckSpec.Space q b))
    (H : Operator (DeckSpec.Space p b)) (J : Operator (DeckSpec.Space q b))
    (n : ℕ) : ZChain (DeckSpec.Space p b) n →+ N.V (n+1) :=
  -((evaluated e J (n+1)).comp ((pushL F (n+1)).comp (H n)).toAddMonoidHom)

omit [CWStructure Y] in
lemma track_d (F : C(DeckSpec.Space p b,DeckSpec.Space q b))
    (x : ZChain (DeckSpec.Space p b) n) :
    N.d n (track e F H J n x) = -evaluated e J n (pushL F n (integralD _ n (H n x))) := by
  change N.d n (-evaluated e J (n+1) (pushL F (n+1) (H n x))) = _
  rw [map_neg,evaluated_d,push_boundary]

omit [CWStructure Y] in
lemma track_homotopy (h : Control P.action H) (j : Control T.action J)
    (f : Map M N) (F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b))
    (hF : Set.MapsTo F.map P.B.carrier T.B.carrier) (real : Realizes r e f F hF)
    (equiv : ∀ g x, F.map ((P.action.act g).map x) = (T.action.act g).map (F.map x)) :
    HomotopyOn p (fun n x => f.app n (evaluated r H n (Finsupp.single x 1)))
      (fun n x => evaluated e J n (Finsupp.single (post F.map x) 1))
      (fun n x => track e F.map H J n (Finsupp.single x 1)) := by
  refine ⟨?_,?_,?_⟩
  · intro n x y g hy
    have ey : y = tr P.action g x := by
      apply (P202Specs.SingularChains.simplexEquiv _ _).injective
      apply ContinuousMap.ext
      intro t
      change DualCells.eval y t = (P.action.act g).map (DualCells.eval x t)
      rw [P.acts,hy]
    have ep (z : ZChain (DeckSpec.Space p b) (n+1)) :
        pushL F.map (n+1) (actZ P.action g (n+1) z) =
          actZ T.action g (n+1) (pushL F.map (n+1) z) := by
      rw [actZ,push_comp,actZ,push_comp]
      exact congrArg (fun u => pushL u (n+1) z) (ContinuousMap.ext (equiv g))
    change -evaluated e J (n+1) (pushL F.map (n+1) (H n (Finsupp.single y 1))) =
      _ • (-evaluated e J (n+1) (pushL F.map (n+1) (H n (Finsupp.single x 1))))
    rw [ey,tr,← push_single,h.equiv g n,ep,evaluated_equiv e j.equiv,smul_neg]
  · intro x
    dsimp only
    rw [evaluated_map r e h j.zero f F hF real]
    erw [track_d e (n := 0) F.map]
    simp only [reduce,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
      map_sub,push_single]
    change _ - evaluated e J 0 (Finsupp.single (SmoothCapTorsion.post F.map x) 1) = _
    abel
  · intro n x
    have ed : track e F.map H J n (integralD _ n (Finsupp.single x 1)) =
        ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
          track e F.map H J n (Finsupp.single (P202Specs.SingularChains.face i x) 1) := by
      rw [integralD_one,map_sum]
      simp only [map_zsmul]
    dsimp only
    rw [evaluated_map r e h j.zero f F hF real,← ed]
    erw [track_d e (n := n+1) F.map]
    simp only [reduce,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
      map_sub,push_single]
    change _ - evaluated e J (n+1) (Finsupp.single (SmoothCapTorsion.post F.map x) 1) =
      _ + (-evaluated e J (n+1) (pushL F.map (n+1) (H n (integralD _ n (Finsupp.single x 1)))))
    abel

omit [CWStructure Y] in
lemma evaluated_piece (h : P.B.carrier = ∅)
    (f : Map M N) (F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b))
    (hF : Set.MapsTo F.map P.B.carrier T.B.carrier) (real : Realizes r e f F hF)
    (hr : Respects J F.map (basic P.action)) (x : ZChain (DeckSpec.Space p b) n) :
    evaluated e J n (pushL F.map n x) =
      f.app n (coord r n (readCell P.action n x)) := by
  change coord e n (readCell T.action n (reduce J n (pushL F.map n x))) = _
  have ht : ∀ k (z : ZChain (DeckSpec.Space p b) k),
      supported (skeletonLT _ (k+1)) (reduce (basic P.action) k z) :=
    fun _ z => top_basic P.action h z
  rw [hr.reduce_eq,← reduced_natural (a := P.action) ht F hF,← real,basic_eq,
    ← rep_eq P.action x,read_fixed P.action (rep_cycle P.action x)]
  rfl

omit [CWStructure Y] in
lemma evaluated_lower (j : Vanish J)
    {x : ZChain (DeckSpec.Space q b) n} (hx : supported (skeletonLT _ n) x) :
    evaluated e J n x = 0 := by
  have hc : relCycle (skeletonLT _ n) x := by
    cases n with
    | zero => trivial
    | succ n => exact FlagCap.integralD_supported hx
  change coord e n (readCell T.action n (reduce J n x)) = 0
  rw [reduce_fixed j x (sup_mono (P202.Topology.skeletonLT_mono (Nat.le_succ n)) hx) hc,
    read_lower T.action (sup_mono (fun _ h => Or.inr h) hx),map_zero]

omit [CWStructure X] [CWStructure Z] in
lemma range_lift {i : C(Z,X)} (e : Topology.IsEmbedding i)
    {x : ZChain X n} (hx : supported (Set.range i) x) :
    ∃ y : ZChain Z n, pushL i n y = x := by
  have ex (s : S X n) : ∃ z : ZChain Z n, pushL i n z = Finsupp.single s (x s) := by
    by_cases h : s ∈ x.support
    · obtain ⟨y,hy⟩ := simplexLift e (hx s h)
      exact ⟨Finsupp.single y (x s),by rw [push_single,hy]⟩
    · exact ⟨0,by rw [map_zero,Finsupp.notMem_support_iff.mp h,Finsupp.single_zero]⟩
  choose z hz using ex
  refine ⟨∑ s ∈ x.support, z s,?_⟩
  rw [map_sum]
  simp only [hz]
  exact Finsupp.sum_single x

omit [CWStructure Y] in
lemma track_zero (j : Vanish J)
    (F : C(DeckSpec.Space p b,DeckSpec.Space q b)) {U : Set (DeckSpec.Space p b)}
    (keep : Keeps H U) (hF : Set.MapsTo F U (skeletonLT _ 1))
    {x : ZChain (DeckSpec.Space p b) n} (hx : supported U x) :
    track e F H J n x = 0 := by
  change -evaluated e J (n+1) (pushL F (n+1) (H n x)) = 0
  rw [evaluated_lower e j (sup_mono (P202.Topology.skeletonLT_mono (Nat.succ_le_succ
    (Nat.zero_le n))) (push_supported F hF (keep n x hx))),neg_zero]
end Track

open CapSection.Reversed
open private filteredRep from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelModelRead
set_option maxHeartbeats 1600000 in
lemma marked_track {U V : TopCat.{0}} [CWStructure U] {p : C(U,V)} {b : V}
    {O : Subcomplex U} {u : Choices p b O} [CWStructure (DeckSpec.Space p b)]
    {P : Frame p b O ω u} {M : Chains (Pi1 V b)} (r : Enumeration P M) :
    ∃ N, HomotopyOn p (fun n x => coord r n (readCell P.action n (Finsupp.single x 1)))
      (read r) N := by
  obtain ⟨C,_,ec⟩ := normalized P.cmp
  have left : P.cmp.e.hom ≫ C.e.inv = 𝟙 _ := by
    ext n x
    obtain ⟨z,hz,e,h⟩ := filteredRep P.cmp.filtered (n := n) x
    change C.e.inv.f n (P.cmp.e.hom.f n x) = x
    rw [h,ec,read_fixed P.action hz,e]
  let K := (P.cmp.e.homotopyInvHomId.compRightId C.e.inv).symm.trans
    (Homotopy.ofEq (show (P.cmp.e.inv ≫ P.cmp.e.hom) ≫ C.e.inv = P.cmp.e.inv by
      rw [Category.assoc,left,Category.comp_id]))
  have eK (g : Pi1 V b) i j :
      (leftS P.action g).f i ≫ K.hom i j = K.hom i j ≫ leftC P.action g j := by
    simp only [K,Homotopy.trans_hom,Homotopy.symm_hom,Homotopy.ofEq_hom,Pi.zero_apply,
      Homotopy.compRightId_hom,add_zero,Preadditive.comp_neg,Preadditive.neg_comp]
    rw [← Category.assoc,P.cmp.singular,Category.assoc,C.backward,Category.assoc]
  let W := fun i : ℕ => test P P r (K.hom i (i+1))
  have ev (i : ℕ) (x : S (DeckSpec.Space p b) i) :
      readCell P.action i (Finsupp.single x 1) = C.e.inv.f i (gen P x) :=
    (ec i _).symm
  refine ⟨W,fun i x y g h => test_equiv P P r _ (fun k => eK k i (i+1)) x y g h,?_,?_⟩
  · intro x
    change coord r 0 (readCell P.action 0 (Finsupp.single x 1)) -
      coord r 0 (P.cmp.e.inv.f 0 (gen P x)) = M.d (0 : ℕ) (W 0 x)
    unfold W test
    rw [sub_eq_iff_eq_add,ev,coord_boundary,← map_add]
    apply congrArg
    have ht := K.comm 0
    rw [dNext_eq_zero _ _ (by simp),zero_add,
      prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl)] at ht
    exact congrArg (fun j => j (gen P x)) ht
  · intro i x
    change coord r (i+1) (readCell P.action (i+1) (Finsupp.single x 1)) -
      coord r (i+1) (P.cmp.e.inv.f (i+1) (gen P x)) =
        M.d (i+1 : ℕ) (W (i+1) x) + testDiff (W i) x
    unfold W
    rw [test_diff]
    unfold test
    rw [sub_eq_iff_eq_add,ev,coord_boundary,← map_add,← map_add]
    apply congrArg
    have ht := K.comm (i+1)
    rw [dNext_nat,prevD_eq _ (show (ComplexShape.down ℕ).Rel (i+1+1) (i+1) from rfl)] at ht
    refine (congrArg (fun j => j (gen P x)) ht).trans ?_
    change K.hom i (i+1) ((Sing P.B).d (i+1) i (gen P x)) +
      (CCell P.B).d (i+1+1) (i+1) (K.hom (i+1) (i+1+1) (gen P x)) +
      P.cmp.e.inv.f (i+1) (gen P x) = _
    rw [add_comm (K.hom i (i+1) _)]

open IndexGeometry.GEO12 CoreSpec SeamTopSpec
lemma marked_skeletal {M : Manifold} [CWStructure M] {k m : ℕ}
    {a : Fin m → Tube M (k+1) (k+1)} {S : Subcomplex M}
    {h : C(M,Y)} {γ : Bases M b s} {c : SeamTopSpec.Product s.ker k m}
    {v : Fin m → Y} {idx : Fin m ≃ Fin (s.dst.r 0)}
    (geo : Geometric a S ω h γ c v idx) :
    letI := subcomplexCWStructure S
    let p := h.comp (inclusion S)
    let O := P202.Topology.emptySubcomplex S
    ∃ (u : Choices p b O) (_ : CWStructure (DeckSpec.Space p b))
      (P : Frame p b O ω u) (r : Enumeration P s.src),
      disks Subtype.val r γ.1 ∧
      Marked a S ω h γ c v idx (fun n x => coord r n (readCell P.action n (Finsupp.single x 1))) := by
  let := subcomplexCWStructure S
  obtain ⟨u,cw,P,r,eq,cycles⟩ := geo
  exact ⟨u,cw,P,r,eq,u,cw,P,r,eq,marked_track (U := TopCat.of S) (V := TopCat.of Y) r,cycles⟩

section Embeddings
open private skeletal from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks
variable {U V : Set X} {C D : Chains (Pi1 Y b)} {α : Disks X b C} {β : Disks X b D}
  (L : Book ω U α) (R : Book ω V β)

omit [CWStructure Y] in
lemma loc_embedding : Topology.IsEmbedding L.loc :=
  (L.region.embedding.prodMap Topology.IsEmbedding.id).comp Topology.IsEmbedding.subtypeVal

omit [CWStructure Y] in
lemma loc_stage (k : ℕ) (x : DeckSpec.Space L.p b) :
    x ∈ skeletonLT _ k ↔ (L.loc x).1 ∈ skeletonLT X k := by
  rw [skeletal L.P]
  cases k with
  | zero => simp [skeletonLT]
  | succ k =>
    simpa [Book.loc,skeleton,skeletonLT,Nat.lt_succ_iff] using L.region.skeletal k x.val.1

omit [CWStructure Y] in
lemma book_piece (p : X → Y) (hl : ∀ x, L.p x = p (L.i x))
    (hr : ∀ x, R.p x = p (R.i x)) (hu : Set.range L.i = U)
    (F : C(DeckSpec.Space L.p b,DeckSpec.Space R.p b))
    (eq : ∀ x, R.loc (F x) = L.loc x) :
    Piece R.P.action L.P.action F ∧ Set.range F = {x | (R.loc x).1 ∈ U} := by
  have emb : Topology.IsEmbedding F := by
    apply Topology.IsEmbedding.of_comp F.continuous (loc_embedding R).continuous
    rw [show R.loc ∘ F = L.loc from funext eq]
    exact loc_embedding L
  have empty : L.A.carrier = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x
    exact (L.region.support x).mp (hu.le (Set.mem_range_self x))
  refine ⟨⟨by rw [L.P.carrier,empty,Set.preimage_empty],emb,?_,?_⟩,?_⟩
  · intro g x
    apply R.inj
    rw [L.P.acts,R.P.acts,eq]
    exact congrArg (fun z => (z.1,HCover.Spec.prepend g z.2)) (eq x).symm
  · intro k x
    rw [loc_stage R,loc_stage L,eq]
  · ext x
    change (∃ z, F z = x) ↔ (R.loc x).1 ∈ U
    constructor
    · rintro ⟨z,rfl⟩
      rw [eq]
      exact hu.le (Set.mem_range_self _)
    · intro hx
      obtain ⟨z,hz⟩ := hu.ge hx
      have ez : L.p z = R.p x.val.1 := by rw [hl,hr,hz]; rfl
      let y : DeckSpec.Space L.p b := ⟨(z,x.val.2),ez.trans x.property⟩
      exact ⟨y,R.inj ((eq y).trans (Prod.ext hz rfl))⟩

omit [CWStructure Y] in
lemma piece_map (p : X → Y) (hl : ∀ x, L.p x = p (L.i x))
    (hr : ∀ x, R.p x = p (R.i x)) (hu : Set.range L.i = U)
    (sub : U ⊆ Set.range R.i)
    (m : ∀ n : ℕ, C.V n →ₗ[ℤ[Pi1 Y b]] D.V n)
    (matchLabel : ∀ n j, ∃ k, m n (Pi.single j 1) = Pi.single k 1 ∧ α n j = β n k) :
    ∃ (F : CellularMap (DeckSpec.Space L.p b) (DeckSpec.Space R.p b))
      (h : Set.MapsTo F.map L.P.B.carrier R.P.B.carrier) (f : Map C D),
      Piece R.P.action L.P.action F.map ∧ Set.range F.map = {x | (R.loc x).1 ∈ U} ∧
      (∀ x, R.loc (F.map x) = L.loc x) ∧ Realizes L.e R.e f F h ∧
      ∀ (n : ℕ) x, f.app n x = m n x := by
  obtain ⟨f,hf⟩ := horizontal L R p hl hr (hu.le.trans sub)
    (fun x _ => hu.le (Set.mem_range_self x))
  have hm (n : ℕ) x : f.app n x = m n x := by
    apply singles (C := C) (H := D)
    intro j
    obtain ⟨k,e,hk⟩ := matchLabel n j
    exact (hf.single n j k hk).trans e.symm
  obtain ⟨F,h,eq,real⟩ := hf
  obtain ⟨hp,he⟩ := book_piece L R p hl hr hu F.map eq
  exact ⟨F,h,f,hp,he,eq,real,hm⟩

variable {W : Set X} {K E T : Chains (Pi1 Y b)}
    {δ : Disks X b K} {ε : Disks X b E} {σ : Disks X b T}

def overLoc (U : Set X) : Set (DeckSpec.Space R.p b) := {x | (R.loc x).1 ∈ U}

omit [CWStructure Y] in
lemma two_pieces (O : Book ω W ε) (p : X → Y)
    (hl : ∀ x, L.p x = p (L.i x)) (hr : ∀ x, R.p x = p (R.i x))
    (ho : ∀ x, O.p x = p (O.i x))
    (hu : Set.range L.i = U) (hw : Set.range O.i = W)
    (sub : U ⊆ Set.range R.i) (sub' : W ⊆ Set.range R.i) (dis : Disjoint U W)
    (empty : R.P.B.carrier = ∅)
    (q : Seq C D K) (l : Seq E K T) (hq : Sublist q α β δ) (hs : Sublist l ε δ σ) :
    ∃ H : Operator (DeckSpec.Space R.p b), Control R.P.action H ∧
      Keeps H (overLoc R U) ∧ Keeps H (overLoc R W) ∧
      (∀ n (x : S (DeckSpec.Space R.p b) n), inside (overLoc R U) x →
        ∃ y : S (DeckSpec.Space L.p b) n, (∀ t, L.loc (DualCells.eval y t) = R.loc (DualCells.eval x t)) ∧
          evaluated R.e H n (Finsupp.single x 1) =
            q.e n (coord L.e n (readCell L.P.action n (Finsupp.single y 1)),0)) ∧
      ∀ n (x : ZChain (DeckSpec.Space R.p b) n), supported (overLoc R W) x →
        ∃ y, evaluated R.e H n x = q.e n (0,l.e n (y,0)) := by
  obtain ⟨F,hF,f,pf,rf,ef,realF,mf⟩ := piece_map L R p hl hr hu sub
    (fun n => (q.e n).toLinearMap ∘ₗ LinearMap.inl _ _ _) (fun n => (hq n).1)
  obtain ⟨G,hG,g,pg,rg,_,realG,mg⟩ := piece_map O R p ho hr hw sub'
    (fun n => (q.e n).toLinearMap ∘ₗ LinearMap.inr _ _ _ ∘ₗ
      (l.e n).toLinearMap ∘ₗ LinearMap.inl _ _ _) (by
      intro n j
      obtain ⟨i,hi,ei⟩ := (hs n).1 j
      obtain ⟨k,hk,ek⟩ := (hq n).2 i
      refine ⟨k,?_,ei.trans ek⟩
      change q.e n (0,l.e n (Pi.single j 1,0)) = _
      rw [hi,hk])
  change Set.range F.map = overLoc R U at rf
  change Set.range G.map = overLoc R W at rg
  have dj : Disjoint (Set.range F.map) (Set.range G.map) := by
    rw [rf,rg]
    exact Set.disjoint_left.mpr fun _ a b => Set.disjoint_left.mp dis a b
  obtain ⟨H,c,u,v⟩ := combine pf pg empty dj
  refine ⟨H,c,rf ▸ keeps_range pf.embed u,rg ▸ keeps_range pg.embed v,?_,?_⟩
  · intro n x hx
    rw [← rf] at hx
    obtain ⟨y,rfl⟩ := simplexLift pf.embed hx
    refine ⟨y,fun t => (ef (DualCells.eval y t)).symm,?_⟩
    rw [← push_single,evaluated_piece L.e R.e pf.empty f F hF realF u,mf]
    rfl
  · intro n x hx
    rw [← rg] at hx
    obtain ⟨y,rfl⟩ := range_lift pg.embed hx
    refine ⟨coord O.e n (readCell O.P.action n y),?_⟩
    rw [evaluated_piece O.e R.e pg.empty g G hG realG v,mg]
    rfl

omit [CWStructure Y] in
lemma vertex_read (j : Fin (C.r 0)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ (g : Pi1 Y b) (x : S (DeckSpec.Space L.p b) 0),
      (∀ t z, L.loc (DualCells.eval x t) = ((α 0 j z).1,HCover.Spec.prepend g (α 0 j z).2)) →
      coord L.e 0 (readCell L.P.action 0 (Finsupp.single x 1)) =
        LocalSpec.unitG b g • (ε • Pi.single j 1) := by
  let s : S (P202.Cellular.Disk 0) 0 := (P202Specs.SingularChains.simplexEquiv _ _).symm
    (ContinuousMap.const _ (⟨0,Metric.mem_closedBall_self zero_le_one⟩ : P202.Cellular.Disk 0))
  let i := L.P.idx 0 ⟨L.e.index 0 j,L.l 0 (L.e.index 0 j)⟩
  let F := characteristic (DeckSpec.Space L.p b) 0 i.val
  let y := SmoothCapTorsion.post F s
  let v := coord L.e 0 (readCell L.P.action 0 (Finsupp.single y 1))
  obtain ⟨z,_,hz⟩ := read_disk L.P.action (ω 0) i
  have he : coord L.e 0 (readCell L.P.action 0 (pushL F 0 z)) = Pi.single j 1 :=
    (congrArg (coord L.e 0) hz).trans (L.generator 0 j)
  rw [TubeTarget.Models.point_multiple s z,map_zsmul,map_zsmul,map_zsmul,push_single] at he
  change z s • v = Pi.single j 1 at he
  have hm : z s * (v j).coeff 1 = 1 := by
    have h := congrArg (fun w : C.V 0 => (w j).coeff 1) he
    change (z s • v j).coeff 1 = ((Pi.single j 1 : C.V 0) j).coeff 1 at h
    rw [MonoidAlgebra.coeff_smul_apply,Pi.single_eq_same] at h
    simpa [MonoidAlgebra.one_def] using h
  have hs := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hm)
  have hv : v = z s • Pi.single j 1 := by
    rw [← he,smul_smul]
    rcases hs with h|h <;> simp [h]
  refine ⟨z s,hs,fun g x hx => ?_⟩
  have ex : x = tr L.P.action g y := by
    apply (P202Specs.SingularChains.simplexEquiv _ _).injective
    apply ContinuousMap.ext
    intro t
    change DualCells.eval x t = (L.P.action.act g).map (F (DualCells.eval s t))
    rw [L.P.acts]
    apply L.inj
    rw [hx t (DualCells.eval s t),← L.disk]
    rfl
  rw [ex,tr,← push_single,← hv]
  unfold v
  rw [← coordAct,read_equiv]

omit [CWStructure Y] in
lemma labels_sub (hu : Set.range L.i = U)
    (matchLabel : ∀ n j, ∃ k, α n j = β n k) : U ⊆ Set.range R.i := by
  have empty : L.A.carrier = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x
    exact (L.region.support x).mp (hu.le (Set.mem_range_self x))
  intro x hx
  obtain ⟨y,rfl⟩ := hu.ge hx
  have hy : y ∈ ⋃ n, ⋃ c : Cell L.X n, openCell L.X n c := by
    rw [CWStructure.cover]; trivial
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hy
  obtain ⟨c,z,hz⟩ := Set.mem_iUnion.mp hn
  obtain ⟨j,rfl⟩ := ((L.e.index n).trans (DeckChains.Assembly.absCell empty n)).surjective c
  obtain ⟨k,hk⟩ := matchLabel n j
  let w := interiorInclusion n z
  have he : (α n j w).1 = L.i y := by
    rw [L.label]
    exact congrArg L.i hz
  rw [← he,hk,R.label]
  exact Set.mem_range_self _
end Embeddings

section Books
variable {M : Type} [TopologicalSpace M] [CWStructure M] {S : Subcomplex M}
    {h : C(M,Y)} {γ : Bases M b s}

lemma sourceBook (hs : Restriction ω h S Q γ) :
    Set.MapsTo h S.carrier Q.carrier ∧
    ∃ U : Book ω S.carrier γ.1, (∀ x, U.p x = h (U.i x)) ∧ Set.range U.i = S.carrier := by
  let := subcomplexCWStructure S
  let := subcomplexCWStructure Q
  obtain ⟨f,hf,_,_,u,_,_,_,P,_,e,_,_,_,_,he,_⟩ := hs
  have reg : Region (inclusion S) (P202.Topology.emptySubcomplex S) S.carrier := by
    have hr := within S (P202.Topology.emptySubcomplex S) ∅ (by simp)
    rw [Set.sdiff_empty] at hr
    exact hr
  refine ⟨fun x hx => ?_,⟨S,inclusion S,(inclusion Q).comp f,_,reg,u,P,e,he⟩,hf,Subtype.range_coe⟩
  exact (hf ⟨x,hx⟩) ▸ (f ⟨x,hx⟩).property
end Books

end Skeletal
open Skeletal JointTopology.CellComparison SmoothPD.Skeletal DualCells
open private skeletal from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks
open IndexGeometry.GEO12 CoreSpec SeamTopSpec
set_option maxHeartbeats 1800000
section Concrete
variable {M : Manifold} [CWStructure M] {S V old : Subcomplex M}
    {h : C(M,Y)} {γ : Bases M b s} {δ : Bases M b B} {ρ : Bases M b R}
    {ε : Bases M b L} {σ : Bases M b D}

lemma onTarget (q : Diagram s B R) (l : Diagram L R D)
    (sep : Disjoint Q.carrier A.carrier) (hs : Restriction ω h S Q γ)
    (hl : Restriction ω h old A ε) (hc : Compatible q γ δ ρ) (hd : Compatible l ε ρ σ)
    {m : ℕ} (v : Fin m → Y) (idx : Fin m ≃ Fin (s.dst.r 0)) (hv : ∀ i, v i ∈ Q.carrier)
    {y : Choices (ContinuousMap.id Y) b E} [CWStructure (IdSpace b)]
    {P : Frame (ContinuousMap.id Y) b E ω y} (e : Enumeration P B.dst)
    (he : E.carrier = ∅) (de : disks id e δ.2) :
    let aboveSet := fun U => DeckSpec.projection (ContinuousMap.id Y) b ⁻¹' U
    ∃ H : Operator (IdSpace b), Control P.action H ∧
      Keeps H (aboveSet Q.carrier) ∧ Keeps H (aboveSet A.carrier) ∧
      (∀ n (x : ZChain (IdSpace b) n), supported (aboveSet A.carrier) x →
        ∃ y, evaluated e H n x = q.dst.e n (0,l.dst.e n (y,0))) ∧
      (∀ n x, inside (aboveSet Q.carrier) x →
        ∃ y, evaluated e H n (Finsupp.single x 1) = q.dst.e n (y,0)) ∧
      ∀ i, ∃ a : ℤ, (a = 1 ∨ a = -1) ∧
        ∀ (w : IdSpace b), (∀ t, γ.2 0 (idx i) t = w.val) → w.val.1 = v i →
        ∀ g x, (∀ t, DualCells.eval x t = DeckSpec.move g w) →
          evaluated e H 0 (Finsupp.single x 1) =
            LocalSpec.unitG b g • q.dst.e 0 (a • Pi.single (idx i) 1,0) := by
  intro aboveSet
  obtain ⟨U,hu,ru,_⟩ := restrictionBook hs
  obtain ⟨O,ho,ro,_⟩ := restrictionBook hl
  let T : Book ω E.carrierᶜ δ.2 :=
    ⟨Y,ContinuousMap.id Y,ContinuousMap.id Y,E,whole E,y,P,e,de⟩
  have empty : P.B.carrier = ∅ := by rw [P.carrier,he,Set.preimage_empty]
  obtain ⟨H,c,k₁,k₂,onQ,onA⟩ := two_pieces U T O id hu (fun _ => rfl) ho ru ro
    (fun x _ => ⟨x,rfl⟩) (fun x _ => ⟨x,rfl⟩) sep empty q.dst l.dst hc.2 hd.2
  refine ⟨H,c,k₁,k₂,onA,?_,?_⟩
  · intro n x hx
    obtain ⟨t,_,ht⟩ := onQ n x hx
    exact ⟨_,ht⟩
  · intro i
    obtain ⟨a,ha,ev⟩ := vertex_read U (idx i)
    refine ⟨a,ha,?_⟩
    intro w hw ew g x ex
    have hx : inside (aboveSet Q.carrier) x := by
      intro t
      rw [ex]
      change w.val.1 ∈ Q.carrier
      rw [ew]
      exact hv i
    obtain ⟨t,et,ht⟩ := onQ 0 x hx
    rw [ht,ev g t,← map_smul,Prod.smul_mk,smul_zero]
    · rfl
    intro u z
    rw [et,ex,hw]
    rfl

lemma onSource (q : Diagram s B R) (l : Diagram L R D)
    (sep : Disjoint Q.carrier A.carrier) (hs : Restriction ω h S Q γ)
    (hl : Restriction ω h old A ε) (hc : Compatible q γ δ ρ) (hd : Compatible l ε ρ σ)
    {k m : ℕ} {a : Fin m → Tube M (k+1) (k+1)}
    {c : SeamTopSpec.Product s.ker k m} {v : Fin m → Y} {idx : Fin m ≃ Fin (s.dst.r 0)}
    (geo : Geometric a S ω h γ c v idx) :
    letI := subcomplexCWStructure V
    let F := h.comp (inclusion V)
    let W := DeckSpec.Space F b
    let aboveSet := fun (E : Set M) => {x : W | x.val.1.val ∈ E}
    ∀ {O : Subcomplex V} {u : Choices F b O} [CWStructure W]
      {P : Frame F b O ω u} (r : Enumeration P B.src), O.carrier = ∅ →
      disks Subtype.val r δ.1 →
    ∃ H : Operator W, Control P.action H ∧
      Keeps H (aboveSet S.carrier) ∧ Keeps H (aboveSet old.carrier) ∧
      ∃ rS, Marked a S ω h γ c v idx rS ∧
      (∀ (n : ℕ) (x : DualCells.S W n), inside (aboveSet S.carrier) x →
        ∃ y, (∀ t, ((DualCells.eval y t).val.1.val,(DualCells.eval y t).val.2) =
          ((DualCells.eval x t).val.1.val,(DualCells.eval x t).val.2)) ∧
          evaluated r H n (Finsupp.single x 1) = q.src.e n (rS n y,0)) ∧
      ∀ n (x : ZChain W n), supported (aboveSet old.carrier) x →
        ∃ y, evaluated r H n x = q.src.e n (0,l.src.e n (y,0)) := by
  let := subcomplexCWStructure V
  let := subcomplexCWStructure S
  intro F W aboveSet O u cw P r ho dr
  obtain ⟨t,d,T,e,de,mark⟩ := marked_skeletal geo
  have reg : Region (inclusion S) (P202.Topology.emptySubcomplex S) S.carrier := by
    have hr := within S (P202.Topology.emptySubcomplex S) ∅ (by simp)
    rw [Set.sdiff_empty] at hr
    exact hr
  let U : Book ω S.carrier γ.1 :=
    ⟨S,inclusion S,h.comp (inclusion S),_,reg,t,T,e,de⟩
  let Z : Book ω (V.carrier \ ∅) δ.1 :=
    ⟨V,inclusion V,F,O,within V O ∅ ho,u,P,r,dr⟩
  obtain ⟨od,G,hg,rg⟩ := sourceBook hl
  have ru : Set.range U.i = S.carrier := Subtype.range_coe
  have su := labels_sub U Z ru (by
    intro n j
    obtain ⟨i,_,hi⟩ := (hc.1 n).1 j
    exact ⟨i,hi⟩)
  have sg := labels_sub G Z rg (by
    intro n j
    obtain ⟨i,_,hi⟩ := (hd.1 n).1 j
    obtain ⟨k,_,hk⟩ := (hc.1 n).2 i
    exact ⟨k,hi.trans hk⟩)
  have dis : Disjoint S.carrier old.carrier :=
    Set.disjoint_left.mpr fun _ a d => Set.disjoint_left.mp sep ((sourceBook hs).1 a) (od d)
  have empty : P.B.carrier = ∅ := by rw [P.carrier,ho,Set.preimage_empty]
  obtain ⟨H,c,k₁,k₂,onS,onO⟩ := two_pieces U Z G h (fun _ => rfl) (fun _ => rfl) hg
    ru rg su sg dis empty q.src l.src hc.1 hd.1
  exact ⟨H,c,k₁,k₂,_,mark,onS,onO⟩
end Concrete

section Final
open SmoothCapTorsion (pushL)
open SmoothCapTorsion.Cell (push_supported)
variable {X : Type} [TopologicalSpace X] [CWStructure X] {p : C(X,Y)}
    {O : Subcomplex X} {u : Choices p b O} {y : Choices (ContinuousMap.id Y) b E}
    [cw : CWStructure (DeckSpec.Space p b)] [cy : CWStructure (IdSpace b)]
    {P : Frame p b O ω u} {U : Frame (ContinuousMap.id Y) b E ω y}
    {I : Operator (DeckSpec.Space p b)} {J : Operator (IdSpace b)}

lemma along_lift (r : Enumeration P B.src) (e : Enumeration U B.dst)
    (h : rows r e p B.chain) (c : Control P.action I) (d : Control U.action J) :
    HomotopyOn p (fun n x => B.chain.app n (evaluated r I n (Finsupp.single x 1)))
      (fun n x => evaluated e J n (Finsupp.single (SeamComparisonsSpec.post (lift p) x) 1))
      (fun n x => track e (lift p) I J n (Finsupp.single x 1)) := by
  obtain ⟨m,⟨⟨F,hF,base,hm⟩,_⟩,hf⟩ := h
  have eq : F.map = lift (b := b) p := ContinuousMap.ext fun x => Subtype.ext (base x)
  have equiv (g : Pi1 Y b) x :
      F.map ((P.action.act g).map x) = (U.action.act g).map (F.map x) := by
    rw [eq,P.acts,U.acts]
    rfl
  have ht := track_homotopy r e c d B.chain F hF (realizeEntries r e _ m F hF hm hf) equiv
  rw [eq] at ht
  exact ht
end Final
lemma keep_pair {X : Type} [TopologicalSpace X] {I : Operator X}
    (p : X → Y) (cp : Continuous p) (sep : Disjoint Q.carrier A.carrier)
    (u : Keeps I (p ⁻¹' Q.carrier)) (v : Keeps I (p ⁻¹' A.carrier)) :
    Keeps I (p ⁻¹' (Q.carrier ∪ A.carrier)) :=
  keeps_union ((P202.Topology.subcomplexClosed Q).preimage cp)
    ((P202.Topology.subcomplexClosed A).preimage cp) (sep.preimage p) u v

open SmoothCapTorsion.Cell (push_supported)
set_option maxHeartbeats 6000000 in
theorem comparisons : SeamComparisonsSpec.statement := by
  intro Y _ _ _ _ X ξ k m hk hm A Q z simple sep sk P₀ a v iv hq inj g h hg deg J₀ fix bd T₀
  letI := T₀.cw
  intro fin U₀ S V hu hs₀ hv b ω s B R L D γ δ ρ ε σ q l hs absMap mid hl relMap hc hd
    r₁ j₁ ind ind' tor subD subB c₀ idx geo
  letI := subcomplexCWStructure V
  let F := h.comp (inclusion V)
  let W := DeckSpec.Space F b
  let above := fun (E : Set P₀.M) => {x : W | x.val.1.val ∈ E}
  let targ := fun (E : Set Y) => DeckSpec.projection (ContinuousMap.id Y) b ⁻¹' E
  obtain ⟨_,_,st,O,K,E,J,ho,hk',he,hj,u,w,y,t,z',c,d,P,C,U,T,Z,H,r,k',e,j,i,f,π,η,
    dr,dk,de,dj,di,sub,br,bd',hf,hπ,blocks⟩ :=
    cellular q l sep sk v iv hq hs hl absMap relMap hc hd
  have qr := sourceRows q l hs hl hc hd ho hk' r k' dr dk
  obtain ⟨I,ci,ki,oi,rS,marked,son,old⟩ := onSource q l sep hs hl hc hd geo r ho dr
  obtain ⟨G,cg,kg,og,ona,onq,sign⟩ := onTarget q l sep hs hl hc hd v idx
    (fun i => hq.ge (Set.mem_range_self i)) e he de
  have dis : Disjoint S.carrier T₀.sub.carrier :=
    Set.disjoint_left.mpr fun _ x y => Set.disjoint_left.mp sep
      ((sourceBook hs).1 x) ((sourceBook hl).1 y)
  have ik : Keeps I C.B.carrier := by
    rw [C.carrier,hk']
    exact keep_pair (fun x : W => x.val.1.val) (by fun_prop) dis ki oi
  have gj : Keeps G Z.B.carrier := by
    rw [Z.carrier,hj]
    exact keep_pair (fun x : IdSpace b => x.val.1) (by fun_prop) sep kg og
  obtain ⟨V₀,_,v₀⟩ := install r ci.equiv (keeps_empty (by rw [P.carrier,ho,Set.preimage_empty]))
  obtain ⟨V₁,_,v₁⟩ := install k' (transfer ci.equiv C) ik
  obtain ⟨Y₀,_,y₀⟩ := install e cg.equiv (keeps_empty (by rw [U.carrier,he,Set.preimage_empty]))
  obtain ⟨Y₁,_,y₁⟩ := install j (transfer cg.equiv T) (by rw [T.carrier]; exact og)
  obtain ⟨Y₂,_,y₂⟩ := install i (transfer cg.equiv Z) gj
  refine ⟨hc,hd,st,O,K,E,J,ho,hk',he,hj,u,w,y,t,z',c,d,replace P V₀,replace C V₁,
    replace U Y₀,replace T Y₁,replace Z Y₂,H,renumber r V₀,renumber k' V₁,renumber e Y₀,
    renumber j Y₁,renumber i Y₂,f,π,η,dr,dk,de,dj,di,sub,br,bd',hf,hπ,blocks,
    ?_,?_,?_,rS,marked,?_⟩
  · intro n x
    change usingComparison k' V₁ n x = l.src.quot.app n (q.src.quot.app n (usingComparison r V₀ n x))
    rw [v₁,v₀]
    exact strict_eval r k' ci.top _ qr _
  · intro n x
    change usingComparison j Y₁ n x = f.app n (usingComparison e Y₀ n x)
    rw [y₁,y₀]
    exact strict_eval e j cg.top _ hf _
  · intro n x
    change usingComparison i Y₂ n x = π.quot.app n (usingComparison j Y₁ n x)
    rw [y₂,y₁]
    exact strict_eval j i cg.top _ hπ _
  · change Support S V T₀.sub A Q h q l γ v idx rS (usingComparison r V₀) (usingComparison e Y₀)
    have vr : usingComparison r V₀ = fun n x => evaluated r I n (Finsupp.single x 1) :=
      funext fun n => funext (v₀ n)
    have yr : usingComparison e Y₀ = fun n x => evaluated e G n (Finsupp.single x 1) :=
      funext fun n => funext (y₀ n)
    rw [vr,yr]
    refine ⟨son,fun n x hx => old n _ (FlagComparison.sup_single hx 1),fun n x hx => ona n _ (FlagComparison.sup_single hx 1),
      onq,sign,_,along_lift r e br ci cg,?_,?_⟩
    · have sh : Set.MapsTo (lift (b := b) F) (above S.carrier) (skeletonLT _ 1) := by
        intro x hx
        apply (skeletal U 1 _).mpr
        have hq' := sk ((sourceBook hs).1 (show x.val.1.val ∈ S.carrier from hx))
        change h x.val.1.val ∈ skeletonLT Y 1
        simpa [skeleton,skeletonLT,Nat.lt_succ_iff] using hq'
      intro n x hx
      exact track_zero e cg.zero _ ki sh (FlagComparison.sup_single hx 1)
    · intro n x hx
      have ah : Set.MapsTo (lift (b := b) F) (above T₀.sub.carrier) (targ A.carrier) :=
        fun _ ht => (sourceBook hl).1 ht
      obtain ⟨a',ha'⟩ := ona (n+1) _ (push_supported _ ah (oi n _ (FlagComparison.sup_single hx 1)))
      refine ⟨-a',?_⟩
      change -evaluated e G (n+1) (SmoothCapTorsion.pushL (lift F) (n+1) (I n (Finsupp.single x 1))) = _
      rw [ha',← map_neg,Prod.neg_mk,neg_zero,← map_neg,Prod.neg_mk,neg_zero]
      rfl
end IndexGeometry.TOP08.SeamComparisons
