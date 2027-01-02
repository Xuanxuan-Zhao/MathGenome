import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ConeSwitch

noncomputable section
namespace IndexGeometry.TOP08.SeamProduct
open SimpleMaps KernelSpec Preferred KernelGeneratorsSpec TubeSpec SeamTopSpec TubeLocalKernels
open scoped MonoidAlgebra
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [Group G] {C D H T J : Chains G} {k m : ℕ}

lemma blockBasis (s : Seq H J T) {i : ℤ} (h : T.r i = 0) :
    ∃ e : Fin (H.r i) ≃ Fin (J.r i), ∀ j,
      s.e i (Pi.single j 1,0) = Pi.single (e j) 1 := by
  have : IsEmpty (Fin (T.r i)) := by rw [h]; infer_instance
  obtain ⟨e,he,_⟩ := s.basis i
  exact ⟨(Equiv.sumEmpty _ _).symm.trans e,he⟩

lemma topBasis (s : Seq H J T) {i : ℤ} (h : H.r i = 0) :
    ∃ e : Fin (T.r i) ≃ Fin (J.r i), ∀ j,
      s.e i (0,Pi.single j 1) = Pi.single (e j) 1 := by
  have : IsEmpty (Fin (H.r i)) := by rw [h]; infer_instance
  obtain ⟨e,_,he⟩ := s.basis i
  exact ⟨(Equiv.emptySum _ _).symm.trans e,he⟩

lemma simpleBlocks (hk : 2 ≤ k) (p : Map C D) (hp : torsion p 0)
    (off : ∀ i : ℤ, i ≠ k → i ≠ (2*(k : ℤ)) → D.r i = 0)
    (x : Fin (m+m) → C.V k) (y : Fin m → C.V (2*(k : ℤ)))
    (hx : ∀ i, out C k (x i) = 0) (hy : ∀ i, out C (2*(k : ℤ)) (y i) = 0)
    (a : Fin (m+m) ≃ Fin (D.r k)) (b : Fin m ≃ Fin (D.r (2*(k : ℤ))))
    (ha : ∀ i, ∃ w : Transport.Weight G, p.app k (x i) = Transport.unit w • Pi.single (a i) 1)
    (hb : ∀ i, ∃ w : Transport.Weight G, p.app (2*(k : ℤ)) (y i) = Transport.unit w • Pi.single (b i) 1) :
    ∃ c : Product C k m,
      (∀ i, c.middle (Pi.single i 1) = x i) ∧ ∀ i, c.fund i = y i := by
  classical
  obtain ⟨H,f,e,hH,dH,hf⟩ := concentrated C _ _ x hx
  obtain ⟨T,g,u,hT,dT,hg⟩ := concentrated C _ _ y hy
  obtain ⟨J,s,hs⟩ := sumWithStalk T (A := H) (k := k) hH
  have dz (i) : J.d i = 0 := by
    apply LinearMap.ext
    intro z
    obtain ⟨⟨l,r⟩,rfl⟩ := (s.e (i+1)).surjective z
    rw [hs,dT]
    exact map_zero _
  let F : Map J C := {
    app := fun i => ((g.app i).coprod (f.app i)) ∘ₗ (s.e i).symm.toLinearMap
    comm := by
      intro i z
      obtain ⟨⟨l,r⟩,rfl⟩ := (s.e (i+1)).surjective z
      simp [dz,LinearMap.coprod_apply,f.comm,g.comm,dH,dT] }
  have left (i) : F.app k (s.e k (0,Pi.single (e i) 1)) = x i := by
    simp [F,LinearMap.coprod_apply,hf]
  have right (i) : F.app (2*(k : ℤ)) (s.e (2*(k : ℤ)) (Pi.single (u i) 1,0)) = y i := by
    simp only [F,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,LinearMap.coprod_apply,map_zero,add_zero,hg]
  have ht : torsion F 0 := by
    apply simpleOfProjection p F hp
    have all (n : ℤ) : ∃ v : Fin (J.r n) ≃ Fin (D.r n),
        ∀ i, ∃ w : Transport.Weight G, p.app n (F.app n (Pi.single i 1)) = Transport.unit w • Pi.single (v i) 1 := by
      by_cases h : n = k
      · subst n
        obtain ⟨r,hr⟩ := topBasis s (hT k (by omega))
        refine ⟨(e.trans r).symm.trans a,fun j => ?_⟩
        obtain ⟨i,rfl⟩ := (e.trans r).surjective j
        simp only [Equiv.trans_apply,Equiv.symm_trans_apply,Equiv.symm_apply_apply,← hr,left]
        exact ha i
      by_cases l : n = (2*(k : ℤ))
      · subst n
        obtain ⟨r,hr⟩ := blockBasis s (hH (2*(k : ℤ)) (by omega))
        refine ⟨(u.trans r).symm.trans b,fun j => ?_⟩
        obtain ⟨i,rfl⟩ := (u.trans r).surjective j
        simp only [Equiv.trans_apply,Equiv.symm_trans_apply,Equiv.symm_apply_apply,← hr,right]
        exact hb i
      obtain ⟨r,_⟩ := topBasis s (hT n l)
      have : IsEmpty (Fin (H.r n)) := by rw [hH n h]; infer_instance
      exact ⟨r.symm.trans (finCongr ((hH n h).trans (off n h l).symm)),fun i => isEmptyElim (r.symm i)⟩
    choose v hv using all
    choose w hw using hv
    exact Transport.monoTorsion _ v w hw
  refine ⟨⟨T,H,J,hT,hH,u,e,s,dz,F,ht⟩,fun i => ?_,right⟩
  change F.app k (s.e k (0,Pi.single i 1 ∘ e.symm)) = _
  have eq : (Pi.single i (1 : ℤ[G]) ∘ e.symm) = Pi.single (e i) 1 := by
    ext1 j
    simp [Pi.single_apply,Equiv.symm_apply_eq]
  rw [eq,left]

lemma naturalBlocks {n : ℤ} (hn : n = 2*(k : ℤ)) (hk : 2 ≤ k) (p : Map C D) (hp : torsion p 0)
    (off : ∀ i : ℤ, i ≠ k → i ≠ n → D.r i = 0)
    (x : Fin (m+m) → C.V k) (y : Fin m → C.V n)
    (hx : ∀ i, out C k (x i) = 0) (hy : ∀ i, out C n (y i) = 0)
    (a : Fin (m+m) ≃ Fin (D.r k)) (b : Fin m ≃ Fin (D.r n))
    (ha : ∀ i, ∃ w : Transport.Weight G, p.app k (x i) = Transport.unit w • Pi.single (a i) 1)
    (hb : ∀ i, ∃ w : Transport.Weight G, p.app n (y i) = Transport.unit w • Pi.single (b i) 1) :
    ∃ c : Product C k m,
      (∀ i, c.middle (Pi.single i 1) = x i) ∧ ∀ i, c.fund i = reindex C hn (y i) := by
  subst n
  exact simpleBlocks hk p hp off x y hx hy a b ha hb

structure CellRanks (C : Chains G) (k m : ℕ) where
  mid : Fin (m+m) ≃ Fin (C.r k)
  top : Fin m ≃ Fin (C.r (2*k : ℕ))
  off : ∀ i, i ≠ 0 → i ≠ (k : ℤ) → i ≠ (2*k : ℕ) → C.r i = 0

lemma CellRanks.closed (r : CellRanks C k m) (hk : 2 ≤ k) (n : ℤ) (x : C.V n) :
    out C n x = 0 := by
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, n = i+1 := ⟨n-1,by omega⟩
  rw [out_zero]
  by_cases h : i = 0 ∨ i = k ∨ i = (2*k : ℕ)
  · have : IsEmpty (Fin (C.r (i+1))) := by rw [r.off _ (by omega) (by omega) (by omega)]; infer_instance
    rw [Subsingleton.elim x 0,map_zero]
  · have : IsEmpty (Fin (C.r i)) := by rw [r.off _ (by omega) (by omega) (by omega)]; infer_instance
    exact Subsingleton.elim _ _

lemma cancelSeam (U : Arrow G) (r : CellRanks U.src k m) (hk : 2 ≤ k)
    (supp : ∀ i, i ≠ 0 → U.dst.r i = 0)
    (j : Fin (U.dst.r 0) ≃ Fin (U.src.r 0)) (u : Fin (U.dst.r 0) → Transport.Weight G)
    (hj : ∀ i, U.chain.app 0 (Pi.single (j i) 1) = Transport.unit (u i) • Pi.single i 1) :
    ∃ (D : Chains G) (p : Map U.ker D), torsion p 0 ∧
      (∀ i : ℤ, i ≠ k → i ≠ (2*k : ℕ) → D.r i = 0) ∧
      ∀ i : ℤ, i ≠ 0 → ∃ e : Fin (U.src.r i) ≃ Fin (D.r i),
        ∀ l, p.app i (U.model.e i (0,Pi.single l 1)) = Pi.single (e l) 1 := by
  obtain ⟨P,p,hp,eq,ha,_⟩ := vertexCut U.chain
    (fun i hi => r.off i (by omega) (by omega) (by omega)) supp j u j.injective hj U.model
  refine ⟨_,p,hp,?_,?_⟩
  · intro i hi ht
    change P.b i = 0
    have hr := P.ranks i
    rw [ha] at hr
    by_cases h : i = 0
    · subst i
      have := Fin.equiv_iff_eq.mp ⟨j⟩
      omega
    · rw [r.off i h hi ht] at hr
      omega
  · intro i hi
    have : IsEmpty (Fin (P.a i)) := by rw [ha,supp _ hi]; infer_instance
    obtain ⟨σ,_,hσ⟩ := P.basis i
    let t : Fin (P.b i) ≃ Fin (U.src.r i) := (Equiv.emptySum _ _).symm.trans σ
    refine ⟨t.symm,fun l => ?_⟩
    obtain ⟨l,rfl⟩ := t.surjective l
    rw [eq]
    change P.proj i (Pi.single (t l) 1) = (Pi.single (t.symm (t l)) 1 : Fin (P.b i) → ℤ[G])
    rw [Equiv.symm_apply_apply]
    change P.proj i (Pi.single (σ (.inr l)) 1) = _
    rw [← hσ]
    simp [Kernel.Cut.proj]

lemma readCycle (g : Map C H) (q : Map H C) (hq : Homotopic (comp q g) (identity C))
    (p : Map C D) (n : ℤ) (hd : D.r (n+1) = 0) (x : C.V n) (hx : out C n x = 0)
    (y : H.V n) (hy : ∃ w, y = g.app n x + H.d n w) :
    out H n y = 0 ∧ (comp p q).app n y = p.app n x := by
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, n = i+1 := ⟨n-1,by omega⟩
  obtain ⟨w,rfl⟩ := hy
  have hz := (out_zero C i x).mp hx
  constructor
  · rw [out_zero,map_add,g.comm,hz,H.dd,map_zero,add_zero]
  · obtain ⟨s,hs⟩ := hq
    have eq : x = q.app (i+1) (g.app (i+1) x) + C.d (i+1) (s (i+1) x) := by
      simpa only [comp,identity,LinearMap.comp_apply,LinearMap.id_apply,hz,map_zero,add_zero] using hs i x
    have : IsEmpty (Fin (D.r (i+1+1))) := by rw [hd]; infer_instance
    have kill (z) : p.app (i+1) (C.d (i+1) z) = 0 := by
      rw [← p.comm,Subsingleton.elim (p.app (i+1+1) z) 0,map_zero]
    have he := congrArg (p.app (i+1)) eq
    rw [map_add,kill,add_zero] at he
    simp only [comp,LinearMap.comp_apply,map_add,← q.comm,kill,add_zero,he.symm]

theorem reduction (U : Arrow G) (r : CellRanks C k m) (hk : 2 ≤ k)
    (j : Map C U.src) (hj : torsion j 0)
    (supp : ∀ i, i ≠ 0 → U.dst.r i = 0)
    (v : Fin (U.dst.r 0) ≃ Fin (C.r 0)) (u : Fin (U.dst.r 0) → Transport.Weight G)
    (hv : ∀ i, U.chain.app 0 (j.app 0 (Pi.single (v i) 1)) = Transport.unit (u i) • Pi.single i 1)
    (x : Fin (m+m) → U.src.V k) (y : Fin m → U.src.V (2*k : ℕ))
    (hx : ∀ i, ∃ u : Transport.Weight G, ∃ z, x i = Transport.unit u • j.app k (Pi.single (r.mid i) 1) + U.src.d k z)
    (hy : ∀ i, ∃ u : Transport.Weight G, ∃ z, y i = Transport.unit u • j.app (2*k : ℕ) (Pi.single (r.top i) 1) + U.src.d (2*k : ℕ) z) :
    ∃ c : Product U.ker k m,
      (∀ i, c.middle (Pi.single i 1) = U.model.e k (0,x i)) ∧
      ∀ i, c.fund i = reindex U.ker (by omega : ((2*k : ℕ) : ℤ) = 2*k) (U.model.e (2*k : ℕ) (0,y i)) := by
  obtain ⟨K,⟨l⟩⟩ := Kernel.existsFiberProof (comp U.chain j)
  obtain ⟨g,hg,eq⟩ := transfer U j hj l
  let V : Arrow G := ⟨C,U.dst,comp U.chain j,K,l⟩
  obtain ⟨D,p,hp,off,cols⟩ := cancelSeam V r hk supp v u hv
  obtain ⟨q,hq,hq'⟩ := (torsionExistsIff g).mp ⟨0,hg⟩
  have ht : torsion (comp p q) 0 := by
    simpa only [add_zero] using chainCompositionProof _ _ _ _ (chainInverseProof _ _ hq hq' hg) hp
  have read (n : ℤ) (hn : n = k ∨ n = (2*k : ℕ)) :
      ∃ e : Fin (C.r n) ≃ Fin (D.r n), ∀ i (z : U.src.V n),
        (∃ u : Transport.Weight G, ∃ w, z = Transport.unit u • j.app n (Pi.single i 1) + U.src.d n w) →
        out U.ker n (U.model.e n (0,z)) = 0 ∧
        ∃ u : Transport.Weight G, (comp p q).app n (U.model.e n (0,z)) = Transport.unit u • Pi.single (e i) 1 := by
    obtain ⟨e,he⟩ := cols n (by omega)
    refine ⟨e,fun i z hz => ?_⟩
    have : IsEmpty (Fin (U.dst.r n)) := by rw [supp n (by omega)]; infer_instance
    have hc := liftCycle V n (Pi.single i 1) (r.closed hk n _) (Subsingleton.elim _ _)
    obtain ⟨u,w,rfl⟩ := hz
    have hb : ∃ t, U.model.e n (0,Transport.unit u • j.app n (Pi.single i 1) + U.src.d n w) = g.app n (Transport.unit u • l.e n (0,Pi.single i 1)) + U.ker.d n t := by
      refine ⟨U.model.e (n+1) (0,w),?_⟩
      rw [map_smul,eq,U.model.bd,← map_smul (U.model.e n),← map_add]
      have : IsEmpty (Fin (U.dst.r (n+1))) := by rw [supp _ (by omega)]; infer_instance
      exact congrArg (U.model.e n) (Prod.ext (Subsingleton.elim _ _) rfl)
    have h := readCycle g q hq p n (off _ (by omega) (by omega)) _ (by rw [map_smul,hc,smul_zero]) _ hb
    refine ⟨h.1,u,h.2.trans ?_⟩
    rw [map_smul]
    exact congrArg (fun t => Transport.unit u • t) (he i)
  obtain ⟨a,ha⟩ := read k (.inl rfl)
  obtain ⟨b,hb⟩ := read (2*k : ℕ) (.inr rfl)
  exact naturalBlocks (n := (2*k : ℕ)) (by omega) hk _ ht off _ _ (fun i => (ha _ _ (hx i)).1) (fun i => (hb _ _ (hy i)).1)
    (r.mid.trans a) (r.top.trans b) (fun i => (ha _ _ (hx i)).2) (fun i => (hb _ _ (hy i)).2)

open IndexGeometry.GEO12 NormalMapSpec CoreSpec TubeSpec.Conclusion TubeModelsSpec
open P202.Cellular P202Specs.Topology JointTopology.Homotopy DeckSpec Set
open KTheoryFoundations.RelativeObstructionStages KTheoryFoundations.EquivariantPrismChainsSpec
open P202.Topology SimpleMaps.Transport SimpleMaps.GeometryRows
variable {N : Manifold} [CWStructure N] {Y : Type} [TopologicalSpace Y] [CWStructure Y]
  {b : Y} {S : Subcomplex N} {Q : Subcomplex Y} {h : C(N,Y)}
  {ω : Orientations} {s : Arrow (Pi1 Y b)} {γ : Bases N b s}

abbrev PairSphere (k : ℕ) := CoreSpec.Sphere (k+1) × CoreSpec.Sphere (k+1)

lemma seamChart (a : Fin m → Tube N (k+1) (k+1)) (hs : S.carrier = seam a)
    (inj : Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2)) :
    ∃ e : (Fin m × PairSphere k) ≃ₜ S, ∀ i x y,
      (e (i,x,y)).val = attach (a i) (x,rim y) := by
  let j (z : Fin m × PairSphere k) := attach (a z.1) (z.2.1,rim z.2.2)
  have hj : Continuous j := continuous_prod_of_discrete_left.mpr fun i =>
    (a i).embedded.continuous.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  have hi : Function.Injective j := by
    rintro ⟨i,x,y⟩ ⟨l,z,w⟩ he
    have hh := @inj (i,x,rim y) (l,z,rim w) he
    obtain ⟨rfl,hpair⟩ := Prod.mk.inj hh
    obtain ⟨rfl,hrim⟩ := Prod.mk.inj hpair
    have : y = w := Subtype.ext (congrArg (fun u : CoreSpec.Disk (k+1) => u.val) hrim)
    cases this
    rfl
  exact ⟨(hj.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hs.symm),fun _ _ _ => rfl⟩

abbrev marked (γ : Bases N b s) : Marked N b := ⟨s,γ.1,γ.2⟩

lemma vertexLifts (t : Restriction ω h S Q γ) (v : Fin m → Y)
    (iv : Function.Injective v) (hv : Q.carrier = range v) (hq : Q.carrier ⊆ skeleton Y 0) :
    ∃ (idx : Fin m ≃ Fin (s.dst.r 0)) (w : Fin m → HCover.Spec.Total b),
      (∀ i z, γ.2 0 (idx i) z = (v i,w i)) ∧
      ∀ i, v i = SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Y b)) (w i) := by
  let := subcomplexCWStructure S
  let := subcomplexCWStructure Q
  let z : P202.Cellular.Disk 0 := ⟨0,by simp⟩
  obtain ⟨inj,mem⟩ := targetVertices (T := marked γ) t z
  obtain ⟨f,hf,hc,_,l,r,cx,cy,P,R,e,d,a,ha,hrow,ls,lt⟩ := t
  have hit (i) : ∃ j, (γ.2 0 j z).1 = v i := by
    have hi : v i ∈ Q.carrier := by rw [hv]; exact mem_range_self i
    obtain ⟨c,he⟩ := atVertex (hq hi)
    let u : OpenDisk 0 := ⟨0,by simp⟩
    have hc : c.val ∈ Q.cells 0 := (DeckChains.cell_mem Q c.val u).mpr (by
      change characteristic Y 0 c.val (interiorInclusion 0 u) ∈ Q.carrier
      rw [he]
      exact hi)
    let q : Cell Q 0 := ⟨c.val,hc⟩
    let j : RelCell (emptySubcomplex Q) 0 := ⟨q,by simp [emptySubcomplex]⟩
    refine ⟨(d.index 0).symm j,?_⟩
    rw [lt,Equiv.apply_symm_apply]
    exact he z
  choose j hj using hit
  have bij : Function.Bijective j := by
    constructor
    · intro i l h
      apply iv
      rw [← hj,← hj,h]
    · intro l
      obtain ⟨i,hi⟩ := (show (γ.2 0 l z).1 ∈ range v by rw [← hv]; exact mem l)
      exact ⟨i,inj ((hj i).trans hi)⟩
  refine ⟨Equiv.ofBijective _ bij,fun i => (γ.2 0 (j i) z).2,fun i x => ?_,fun i => ?_⟩
  · rw [Subsingleton.elim x z]
    exact Prod.ext (hj i) rfl
  · dsimp only
    rw [← hj i,lt]
    have eq := (r 0 (d.index 0 (j i))).property z
    have hh := ((r 0 (d.index 0 (j i))).val z).property
    exact (congrArg (TubeSpec.Conclusion.inclusion Q) eq.symm).trans hh

open P202.Topology.MappingCylinder
open scoped unitInterval

/-- Compare an auxiliary finite CW structure with the actual seam, retaining
the lift of every marked vertex and the original cellular frame. -/
theorem compareSeam [ConnectedSpace Y] [Finite (Σ n, Cell N n)]
    (a : Fin m → Tube N (k+1) (k+1)) (hs : S.carrier = seam a)
    (inj : Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2))
    (t : Restriction ω h S Q γ) (v : Fin m → Y)
    (iv : Function.Injective v) (hv : Q.carrier = range v) (hq : Q.carrier ⊆ skeleton Y 0)
    (hh : ∀ i z, h (attach (a i) z) = v i)
    [CWStructure (Fin m × PairSphere k)] [Finite (Σ n, Cell (Fin m × PairSphere k) n)] :
    letI := subcomplexCWStructure S
    let p := h.comp (TubeSpec.Conclusion.inclusion S)
    let W := Fin m × PairSphere k
    ∃ (idx : Fin m ≃ Fin (s.dst.r 0)) (w : Fin m → HCover.Spec.Total b)
      (f : C(W,S)) (_ : IsCellular f) (H : C(unitInterval × W,S))
      (C : Chains (Pi1 Y b)) (j : SimpleMaps.Map C s.src)
      (η : Orient) (l : Choices (p.comp f) b (emptySubcomplex W))
      (r : Choices p b (emptySubcomplex S))
      (_ : CWStructure (DeckSpec.Space (p.comp f) b)) (_ : CWStructure (DeckSpec.Space p b))
      (P : Frame (p.comp f) b (emptySubcomplex W) η l)
      (R : Frame p b (emptySubcomplex S) ω r)
      (e : Enumeration P C) (d : Enumeration R s.src)
      (F : CellularMap (DeckSpec.Space (p.comp f) b) (DeckSpec.Space p b))
      (hF : MapsTo F.map P.B.carrier R.B.carrier),
      (∀ i z, γ.2 0 (idx i) z = (v i,w i)) ∧
      (∀ i, v i = SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Y b)) (w i)) ∧
      (∀ i x y, (H (0,i,x,y)).val = attach (a i) (x,rim y)) ∧
      (∀ z, H (1,z) = f z) ∧ (∀ t i z, p (H (t,i,z)) = v i) ∧
      torsion j 0 ∧ Realizes e d j F hF ∧ (∀ x, (F.map x).val = (f x.val.1,x.val.2)) ∧
      ∀ n i z, γ.1 n i z = (TubeSpec.Conclusion.inclusion S (characteristic S n (d.index n i).val z),
        ((r n (d.index n i)).val z).val.2) := by
  let := subcomplexCWStructure S
  have : Finite (Σ n, Cell S n) := Finite.of_injective
    (fun c : Σ n, S.cells n => (⟨c.1,c.2.val⟩ : Σ n, Cell N n))
    (Function.Injective.sigma_map Function.injective_id fun _ => Subtype.val_injective)
  obtain ⟨idx,w,lab,hw⟩ := vertexLifts t v iv hv hq
  obtain ⟨u,hu⟩ := seamChart a hs inj
  let p := h.comp (TubeSpec.Conclusion.inclusion S)
  have hp (x : S) : p x = v (u.symm x).1 := by
    obtain ⟨⟨i,x,y⟩,rfl⟩ := u.surjective x
    change h (u (i,x,y)).val = _
    rw [hu,hh,u.symm_apply_apply]
  let L : C(S,HCover.Spec.Total b) := ⟨fun x => w (u.symm x).1,
    (continuous_of_discreteTopology (f := w)).comp (continuous_fst.comp u.symm.continuous)⟩
  let U := u.toHomotopyEquiv
  obtain ⟨f,hf,⟨K⟩⟩ := cellularApproximation (emptySubcomplex _) U.toFun
    (by intro _ x hx; simpa using hx.1)
  let H := K.toHomotopy
  let E := Transport.replace U (k := f) ⟨H⟩
  obtain ⟨r,cz,R,d,ls⟩ := sourceFrame (T := marked γ) t
  obtain ⟨C,j,η,l,cx,P,e,F,hF,hj,hr,eq⟩ := simpleInFrame (cz := cz) E hf b L
    (fun x => (hp x).trans (hw _)) R d
  refine ⟨idx,w,f,hf,H.toContinuousMap,C,j,η,l,r,cx,cz,P,R,e,d,F,hF,
    lab,hw,?_,H.apply_one,?_,hj,hr,eq,ls⟩
  · intro i x y
    exact (congrArg Subtype.val (H.apply_zero _)).trans (hu i x y)
  · intro t i z
    let c := fun s : unitInterval => (u.symm (H (s,i,z))).1
    have hc : Continuous c := continuous_fst.comp (u.symm.continuous.comp
      (H.continuous.comp (continuous_id.prodMk continuous_const)))
    have he : c t = c 0 := (isPreconnected_range hc).subsingleton
      (mem_range_self t) (mem_range_self 0)
    have h0 : c 0 = i := by
      unfold c
      rw [H.apply_zero]
      exact congrArg Prod.fst (u.symm_apply_apply (i,z))
    exact (hp _).trans (congrArg v (he.trans h0))

theorem vertexColumns (t : Restriction ω h S Q γ) (v : Fin m → Y)
    (idx : Fin m ≃ Fin (s.dst.r 0)) (w : Fin m → HCover.Spec.Total b)
    (lab : ∀ i z, γ.2 0 (idx i) z = (v i,w i))
    {C : Chains (Pi1 Y b)} (j : SimpleMaps.Map C s.src)
    (base : Fin m ≃ Fin (C.r 0))
    (cols : ∀ i, ∃ (l : Fin (s.src.r 0)) (u : Weight (Pi1 Y b)),
      j.app 0 (Pi.single (base i) 1) = Transport.unit u • Pi.single l 1 ∧
      ∀ z, h (γ.1 0 l z).1 = v i) :
    ∃ u : Fin (s.dst.r 0) → Weight (Pi1 Y b), ∀ i,
      s.chain.app 0 (j.app 0 (Pi.single ((idx.symm.trans base) i) 1)) =
        Transport.unit (u i) • Pi.single i 1 := by
  let z : P202.Cellular.Disk 0 := ⟨0,by simp⟩
  have ht : Part ω h S Q (marked γ) := t
  obtain ⟨inj,_⟩ := targetVertices ht z
  suffices ∀ i, ∃ u : Weight (Pi1 Y b),
      s.chain.app 0 (j.app 0 (Pi.single ((idx.symm.trans base) i) 1)) =
        Transport.unit u • Pi.single i 1 by exact Classical.axiomOfChoice this
  intro l
  obtain ⟨i,rfl⟩ := idx.surjective l
  obtain ⟨a,u,hu,ha⟩ := cols i
  obtain ⟨r,g,hg,hr⟩ := partVertex ht a
  have he : r = idx i := inj ((hr z).trans ((ha z).trans (congrArg Prod.fst (lab i z)).symm))
  subst r
  refine ⟨(u.1,u.2*g),?_⟩
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply,hu,map_smul]
  change s.chain.app 0 (Pi.single a 1) = _ at hg
  rw [hg,smul_smul]
  simp [Transport.unit,MonoidAlgebra.single_mul_single]

def Column {C D : Chains G} (j : SimpleMaps.Map C D) (n : ℕ)
    (i : Fin (C.r n)) (x : D.V n) : Prop :=
  ∃ u : Weight G, ∃ z, x = Transport.unit u • j.app n (Pi.single i 1) + D.d n z

open P202Specs.RelativeSingularChains P202Specs.SingularChains CategoryTheory
open DualCells (ZChain relCycle)
open KernelDualitySpec (readFace)

section Reading
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [CWStructure Z]
  {p : C(Z,Y)} {r : Choices p b (emptySubcomplex Z)}
  [CWStructure (DeckSpec.Space p b)] {R : Frame p b (emptySubcomplex Z) ω r}
  {D : Chains (Pi1 Y b)}

def Lifted (d : Enumeration R D) (n : ℕ) (ι : Z → N) (g : X → N × HCover.Spec.Total b)
    (x : D.V n) : Prop :=
  ∃ v : C(X,DeckSpec.Space p b), (∀ t, (ι (v t).val.1,(v t).val.2) = g t) ∧
    TubeLocalKernels.Represents d ∅ v n x

lemma expandRead (d : Enumeration R D) (n : ℕ) (z : ZChain (DeckSpec.Space p b) n)
    (j : Fin (D.r n)) :
    coord d n (R.cmp.e.inv.f n ((FlagCap.projK R.B.carrier).f n z)) j =
      z.sum fun t g => g • readFace (X := TopCat.of Z) (Y := TopCat.of Y) d n t j := by
  conv_lhs => rw [← z.sum_single,Finsupp.sum,map_sum,map_sum,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  have he : Finsupp.single t (z t) = z t • Finsupp.single t (1 : ℤ) := by
    exact (Finsupp.smul_single_one t (z t)).symm
  rw [he,map_zsmul,map_zsmul,map_zsmul,Pi.smul_apply]
  rfl

lemma representRead (d : Enumeration R D) (n : ℕ) (v : C(X,DeckSpec.Space p b))
    (x : D.V n) (hx : TubeLocalKernels.Represents d ∅ v n x) :
    ∃ z : ZChain X n, Generator z ∧ x = fun j =>
      (SmoothPDSpec.push v n z).sum fun t g =>
        g • readFace (X := TopCat.of Z) (Y := TopCat.of Y) d n t j := by
  obtain ⟨hv,u,o,hu,hx⟩ := hx
  let A : Pair := ⟨TopCat.of X,∅⟩
  let L := nonnegative ℤ ℤ A
  let V : A ⟶ JointTopology.CellChains.total R.B := ⟨TopCat.ofHom v,hv⟩
  obtain ⟨z,hz⟩ := FlagCap.proj_surj (∅ : Set X) n (L.iCycles n u)
  refine ⟨z,⟨?_,u,o,hz.symm,hu⟩,?_⟩
  · cases n with
    | zero => trivial
    | succ n =>
      apply (FlagCap.proj_zero (∅ : Set X) _).mp
      refine (FlagCap.proj_boundary (∅ : Set X) z).symm.trans ?_
      rw [hz]
      exact ConcreteCategory.congr_hom (L.iCycles_d (n+1) n) u
  · have h := congrArg (fun f => f.f n z) (projection_map (chainFunctor ℤ ℤ) V)
    change ((relativeFunctor (chainFunctor ℤ ℤ)).map V).f n
      ((FlagCap.projK (∅ : Set X)).f n z) = (FlagCap.projK R.B.carrier).f n
        (SmoothPDSpec.push v n z) at h
    rw [hz] at h
    funext j
    rw [← expandRead,← h]
    exact congrFun hx j
end Reading

lemma reindexModel (s : Arrow G) {i j : ℤ} (h : i = j) (x : s.src.V i) :
    reindex s.ker h (s.model.e i (0,x)) = s.model.e j (0,reindex s.src h x) := by
  subst j
  rfl

theorem assemble (a : Fin m → Tube N (k+1) (k+1)) (hk : 2 ≤ k)
    (t : Restriction ω h S Q γ) (v : Fin m → Y) (hq : Q.carrier ⊆ skeleton Y 0)
    (idx : Fin m ≃ Fin (s.dst.r 0)) (w : Fin m → HCover.Spec.Total b)
    (lab : ∀ i z, γ.2 0 (idx i) z = (v i,w i))
    {C : Chains (Pi1 Y b)} (j : SimpleMaps.Map C s.src) (hj : torsion j 0)
    (base : Fin m ≃ Fin (C.r 0)) (r : CellRanks C k m)
    (cols : ∀ i, ∃ (l : Fin (s.src.r 0)) (u : Weight (Pi1 Y b)),
      j.app 0 (Pi.single (base i) 1) = Transport.unit u • Pi.single l 1 ∧
      ∀ z, h (γ.1 0 l z).1 = v i) :
    letI := subcomplexCWStructure S
    let p := h.comp (TubeSpec.Conclusion.inclusion S)
    ∀ {l : Choices p b (emptySubcomplex S)} [CWStructure (DeckSpec.Space p b)]
      {P : Frame p b (emptySubcomplex S) ω l} (e : Enumeration P s.src),
      (∀ n i z, γ.1 n i z = (TubeSpec.Conclusion.inclusion S (characteristic S n (e.index n i).val z),
        ((l n (e.index n i)).val z).val.2)) →
      (∀ i, ∃ (u : CoreSpec.Sphere (k+1)) (x y : s.src.V k) (z : s.src.V (2*k : ℕ)),
        Lifted (N := N) e k Subtype.val (fun t => (attach (a i) (u,rim t),w i)) x ∧
        Lifted (N := N) e k Subtype.val (fun t => (attach (a i) (t,rim u),w i)) y ∧
        Lifted (N := N) e (2*k) Subtype.val (fun t : PairSphere k =>
          (attach (a i) (t.1,rim t.2),w i)) z ∧
        Column j k (r.mid (Fin.castAdd m i)) x ∧ Column j k (r.mid (Fin.natAdd m i)) y ∧
        Column j (2*k) (r.top i) z) →
      ∃ c : Product s.ker k m, Geometric a S ω h γ c v idx := by
  intro p l cw P e ls gens
  choose u x y z gx gy gz cx cy cz using gens
  obtain ⟨d,hd⟩ := vertexColumns t v idx w lab j base cols
  let X : Fin (m+m) → s.src.V k := Fin.append x y
  have hX : ∀ i, Column j k (r.mid i) (X i) := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro l
      simpa [X] using cx l
    · intro l
      simpa only [X,Fin.append_right] using cy l
  obtain ⟨c,cm,ct⟩ := reduction s r hk j hj (partRanks (T := marked γ) t hq).2
    (idx.symm.trans base) d hd X z hX cz
  refine ⟨c,l,cw,P,e,ls,fun i => ?_⟩
  obtain ⟨L,hL,rz⟩ := gz i
  obtain ⟨M,hM,rx⟩ := gx i
  obtain ⟨B,hB,ry⟩ := gy i
  have em : M = L.comp (⟨fun t => (u i,t),continuous_const.prodMk continuous_id⟩ :
      C(CoreSpec.Sphere (k+1),PairSphere k)) := by
    apply ContinuousMap.ext
    intro t
    have he := (hM t).trans (hL (u i,t)).symm
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Prod.mk.inj he).2)
  have eb : B = L.comp (⟨fun t => (t,u i),continuous_id.prodMk continuous_const⟩ :
      C(CoreSpec.Sphere (k+1),PairSphere k)) := by
    apply ContinuousMap.ext
    intro t
    have he := (hB t).trans (hL (t,u i)).symm
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Prod.mk.inj he).2)
  let := subcomplexCWStructure S
  subst M B
  obtain ⟨a',ga,ea⟩ := representRead e _ _ _ rx
  obtain ⟨b',gb,eb'⟩ := representRead e _ _ _ ry
  obtain ⟨z',gc,ec⟩ := representRead e _ _ _ rz
  refine ⟨w i,L,u i,a',b',z',lab i,hL,ga,gb,gc,?_,?_,?_⟩
  · rw [cm,show X (Fin.castAdd m i) = x i from Fin.append_left x y i,ea]
  · rw [cm,show X (Fin.natAdd m i) = y i from Fin.append_right x y i,eb']
  · rw [ct,reindexModel,ec]

namespace Disks
open DiskCylinder
local notation "Ball" => P202.Cellular.Disk

def split (k : ℕ) : UnitCube (k+k) ≃ₜ UnitCube k × UnitCube k where
  toFun z := (fun i => z (Fin.castAdd k i),fun i => z (Fin.natAdd k i))
  invFun p := Fin.append p.1 p.2
  left_inv z := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro l; exact Fin.append_left _ _ l
    · intro l; exact Fin.append_right _ _ l
  right_inv p := Prod.ext (funext (Fin.append_left _ _)) (funext (Fin.append_right _ _))
  continuous_toFun := (continuous_pi fun _ => continuous_apply _).prodMk
    (continuous_pi fun _ => continuous_apply _)
  continuous_invFun := by
    apply continuous_pi
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro l
      simp only [Fin.append_left]
      exact (continuous_apply _).comp continuous_fst
    · intro l
      simp only [Fin.append_right]
      exact (continuous_apply _).comp continuous_snd

lemma splitBd (k : ℕ) (z : UnitCube (k+k)) :
    z ∈ CubeBoundary (k+k) ↔
      (split k z).1 ∈ CubeBoundary k ∨ (split k z).2 ∈ CubeBoundary k := by
  constructor
  · rintro ⟨i,hi⟩
    refine Fin.addCases (m := k) (n := k)
      (motive := fun j => (z j = 0 ∨ z j = 1) → _)
      (fun j h => Or.inl ⟨j,h⟩) (fun j h => Or.inr ⟨j,h⟩) i hi
  · rintro (⟨i,h⟩|⟨i,h⟩)
    · exact ⟨Fin.castAdd k i,h⟩
    · exact ⟨Fin.natAdd k i,h⟩

lemma diskPair (k : ℕ) :
    ∃ e : Ball (2*k) ≃ₜ Ball k × Ball k, ∀ z,
      ‖z.val‖ = 1 ↔ ‖(e z).1.val‖ = 1 ∨ ‖(e z).2.val‖ = 1 := by
  rw [two_mul]
  let e := ((cube (k+k)).trans (split k)).trans ((cube k).symm.prodCongr (cube k).symm)
  refine ⟨e,fun z => ?_⟩
  rw [← cube_boundary,splitBd,← cube_boundary,← cube_boundary]
  change _ ↔ cube k ((cube k).symm _) ∈ CubeBoundary k ∨ cube k ((cube k).symm _) ∈ CubeBoundary k
  rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
  rfl

def inside {n : ℕ} (z : OpenDisk n) : Ball n := interiorInclusion n z

lemma insideNorm {n : ℕ} (z : OpenDisk n) : ‖(inside z).val‖ ≠ 1 := by
  exact ne_of_lt (by simpa only [inside,interiorInclusion,Metric.mem_ball,dist_zero_right] using z.property)

def inner {n : ℕ} (z : Ball n) (h : ‖z.val‖ ≠ 1) : OpenDisk n :=
  ⟨z.val,by simpa only [Metric.mem_ball,dist_zero_right] using
    lt_of_le_of_ne (show ‖z.val‖ ≤ 1 by simpa only [Metric.mem_closedBall,dist_zero_right] using z.property) h⟩

lemma openPair (k : ℕ) (e : Ball (2*k) ≃ₜ Ball k × Ball k)
    (he : ∀ z, ‖z.val‖ = 1 ↔ ‖(e z).1.val‖ = 1 ∨ ‖(e z).2.val‖ = 1) :
    ∃ u : OpenDisk (2*k) ≃ₜ OpenDisk k × OpenDisk k, ∀ z,
      e (inside z) = (inside (u z).1,inside (u z).2) := by
  have h (z : OpenDisk (2*k)) := not_or.mp (mt (he (inside z)).mpr (insideNorm z))
  have g (p : OpenDisk k × OpenDisk k) : ‖(e.symm (inside p.1,inside p.2)).val‖ ≠ 1 := by
    rw [Ne,he,e.apply_symm_apply]
    exact not_or.mpr ⟨insideNorm _,insideNorm _⟩
  refine ⟨{
    toFun := fun z => (inner _ (h z).1,inner _ (h z).2)
    invFun := fun p => inner _ (g p)
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ },fun _ => rfl⟩
  · intro z
    exact Subtype.ext (congrArg (fun q : Ball (2*k) => q.val) (e.symm_apply_apply (inside z)))
  · intro p
    have eq := e.apply_symm_apply (inside p.1,inside p.2)
    exact Prod.ext (Subtype.ext (congrArg (fun a => a.1.val) eq))
      (Subtype.ext (congrArg (fun a => a.2.val) eq))
  · have hc : Continuous (fun z : OpenDisk (2*k) => e (inside z)) :=
      e.continuous.comp (continuous_subtype_val.subtype_mk _)
    exact (hc.fst.subtype_val.subtype_mk _).prodMk (hc.snd.subtype_val.subtype_mk _)
  · have hc : Continuous (fun p : OpenDisk k × OpenDisk k => e.symm (inside p.1,inside p.2)) :=
      e.symm.continuous.comp ((continuous_fst.subtype_val.subtype_mk _).prodMk
        (continuous_snd.subtype_val.subtype_mk _))
    exact hc.subtype_val.subtype_mk _
end Disks

namespace Four
open Topology Disks
inductive Tile (k : ℕ) : ℕ → Type
  | pt : Tile k 0
  | rim : Tile k k
  | core : Tile k k
  | both : Tile k (2*k)

def code : (Σ n, Tile k n) → Bool × Bool
  | ⟨_,.pt⟩ => (false,false)
  | ⟨_,.rim⟩ => (false,true)
  | ⟨_,.core⟩ => (true,false)
  | ⟨_,.both⟩ => (true,true)

lemma uniqueCode : Function.Injective (code (k := k)) := by
  rintro ⟨n,c⟩ ⟨m,d⟩ h
  cases c <;> cases d <;> simp_all [code]

instance : Finite (Σ n, Tile k n) := Finite.of_injective _ uniqueCode

variable {X : Type} [TopologicalSpace X] [CWStructure X]
local notation "Ball" => P202.Cellular.Disk

structure Charts (X : Type) [TopologicalSpace X] [CWStructure X] (k : ℕ) where
  p : X
  c : Cell X k
  body : openCell X k c = {p}ᶜ
  edge : ∀ z, boundaryMap X k c z = p
  e : Ball (2*k) ≃ₜ Ball k × Ball k
  he : ∀ z, ‖z.val‖ = 1 ↔ ‖(e z).1.val‖ = 1 ∨ ‖(e z).2.val‖ = 1
  u : OpenDisk (2*k) ≃ₜ OpenDisk k × OpenDisk k
  hu : ∀ z, e (inside z) = (inside (u z).1,inside (u z).2)

variable (A : Charts X k)

def chart : (n : ℕ) → Tile k n → C(Ball n,X × X)
  | _,.pt => ContinuousMap.const _ (A.p,A.p)
  | _,.rim => ⟨fun z => (A.p,characteristic X k A.c z),
      continuous_const.prodMk (characteristic X k A.c).continuous⟩
  | _,.core => ⟨fun z => (characteristic X k A.c z,A.p),
      (characteristic X k A.c).continuous.prodMk continuous_const⟩
  | _,.both => ⟨fun z => (characteristic X k A.c (A.e z).1,characteristic X k A.c (A.e z).2),
      ((characteristic X k A.c).continuous.comp A.e.continuous.fst).prodMk
        ((characteristic X k A.c).continuous.comp A.e.continuous.snd)⟩

lemma pairEval (z : OpenDisk (2*k)) : chart A _ .both (inside z) =
    (interiorMap X k A.c (A.u z).1,interiorMap X k A.c (A.u z).2) := by
  change (characteristic X k A.c (A.e (inside z)).1,characteristic X k A.c (A.e (inside z)).2) = _
  rw [A.hu]
  rfl

open scoped Classical in
def tag (p : X) (x : X × X) := (decide (x.1 ≠ p),decide (x.2 ≠ p))

lemma tagChart (n) (c : Tile k n) (z : OpenDisk n) :
    tag A.p (chart A n c (inside z)) = code ⟨n,c⟩ := by
  classical
  have hn (w : OpenDisk k) : interiorMap X k A.c w ≠ A.p :=
    show interiorMap X k A.c w ∈ {A.p}ᶜ from A.body ▸
      (show interiorMap X k A.c w ∈ openCell X k A.c from ⟨w,rfl⟩)
  cases c
  · change tag A.p (A.p,A.p) = _
    simp [tag,code]
  · change tag A.p (A.p,interiorMap X k A.c z) = _
    simp [tag,code,hn]
  · change tag A.p (interiorMap X k A.c z,A.p) = _
    simp [tag,code,hn]
  · rw [pairEval]
    simp [tag,code,hn]

lemma coverChart (x : X × X) :
    ∃ (n : ℕ) (c : Tile k n) (z : OpenDisk n), chart A n c (inside z) = x := by
  have hit (a : X) (ha : a ≠ A.p) : a ∈ openCell X k A.c := by
    rw [A.body]; exact ha
  rcases x with ⟨x,y⟩
  by_cases hx : x = A.p
  · subst x
    by_cases hy : y = A.p
    · subst y; exact ⟨0,.pt,⟨0,by simp⟩,rfl⟩
    obtain ⟨z,rfl⟩ := hit _ hy
    exact ⟨k,.rim,z,rfl⟩
  obtain ⟨z,rfl⟩ := hit _ hx
  by_cases hy : y = A.p
  · subst y; exact ⟨k,.core,z,rfl⟩
  obtain ⟨w,rfl⟩ := hit _ hy
  exact ⟨_,.both,A.u.symm (z,w),by rw [pairEval,A.u.apply_symm_apply]⟩

lemma chartEmbedding (n) (c : Tile k n) :
    IsEmbedding (fun z : OpenDisk n => chart A n c (inside z)) := by
  have h := CWStructure.interior_embedding k A.c
  cases c
  · exact IsEmbedding.of_subsingleton _
  · exact (isEmbedding_prodMkRight A.p).comp h
  · exact (isEmbedding_prodMkLeft A.p).comp h
  · simp_rw [pairEval]
    exact (h.prodMap h).comp A.u.isEmbedding

lemma lands (hk : 2 ≤ k) (n) (c : Tile k n) (z : P202.Cellular.Sphere n) :
    ∃ (d : ℕ) (_ : d < n) (l : Tile k d) (w : OpenDisk d),
      chart A d l (inside w) = chart A n c (boundaryInclusion n z) := by
  have pt : ∃ w : OpenDisk 0, chart A 0 .pt (inside w) = (A.p,A.p) := ⟨⟨0,by simp⟩,rfl⟩
  cases c
  · have h : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using z.property
    rw [Subsingleton.elim z.val 0,norm_zero] at h
    exact (zero_ne_one h).elim
  · refine ⟨0,by omega,.pt,pt.choose,?_⟩
    exact Prod.ext rfl (A.edge z).symm
  · refine ⟨0,by omega,.pt,pt.choose,?_⟩
    exact Prod.ext (A.edge z).symm rfl
  · let q := boundaryInclusion (2*k) z
    obtain ⟨d,l,w,hw⟩ := coverChart A (chart A _ .both q)
    refine ⟨d,?_,l,w,hw⟩
    have edge (x : Ball k) (hx : ‖x.val‖ = 1) : characteristic X k A.c x = A.p :=
      A.edge ⟨x.val,by simpa only [Metric.mem_sphere,dist_zero_right] using hx⟩
    have hz : ‖q.val‖ = 1 := by simpa only [q,boundaryInclusion,Metric.mem_sphere,dist_zero_right] using z.property
    have ht := tagChart A d l w
    rw [hw] at ht
    cases l
    · omega
    · omega
    · omega
    · change tag A.p (characteristic X k A.c (A.e q).1,characteristic X k A.c (A.e q).2) =
        (true,true) at ht
      rcases (A.he q).mp hz with h | h <;> simp [tag,edge _ h] at ht

@[instance_reducible] def productCW (A : Charts X k) (hk : 2 ≤ k) : CWStructure (X × X) := by
  classical
  letI : CellStructure (X × X) := ⟨Tile k,chart A⟩
  have : Finite (Σ n, Cell (X × X) n) := inferInstanceAs (Finite (Σ n, Tile k n))
  have all : (⋃ n, ⋃ c : Cell (X × X) n, openCell (X × X) n c) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,c,z,hz⟩ := coverChart A x
    exact mem_iUnion₂.mpr ⟨n,c,z,hz⟩
  refine cwStructureOfWeak (chartEmbedding A) ?_ all ?_ ?_ ?_
  · rintro ⟨n,c⟩ _ ⟨d,l⟩ _ h
    apply disjoint_left.mpr
    rintro x ⟨z,rfl⟩ ⟨w,hw⟩
    change chart A d l (inside w) = chart A n c (inside z) at hw
    apply h
    exact uniqueCode ((tagChart A n c z).symm.trans
      ((congrArg (tag A.p) hw.symm).trans (tagChart A d l w)))
  · intro n c z _
    obtain ⟨d,hd,l,w,he⟩ := lands A hk n c z
    exact mem_iUnion₂.mpr ⟨d,hd,mem_iUnion.mpr ⟨l,w,he⟩⟩
  · intro n c
    let := Fintype.ofFinite (Σ n, Cell (X × X) n)
    refine ⟨Finset.univ,fun x _ => ?_⟩
    obtain ⟨d,l,z,hz⟩ := coverChart A x
    exact mem_iUnion₂.mpr ⟨⟨d,l⟩,Finset.mem_univ _,z,hz⟩
  · intro B
    refine ⟨fun h n c => h.preimage (chart A n c).continuous,fun h => ?_⟩
    have eq : B = ⋃ i : Σ n, Tile k n,
        chart A i.1 i.2 '' (chart A i.1 i.2 ⁻¹' B) := by
      ext x
      constructor
      · intro hx
        obtain ⟨n,c,z,rfl⟩ := coverChart A x
        exact mem_iUnion.mpr ⟨⟨n,c⟩,inside z,hx,rfl⟩
      · intro hx
        obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
        exact hy
    rw [eq]
    exact isClosed_iUnion_of_finite fun i =>
      ((h i.1 i.2).isCompact.image (chart A i.1 i.2).continuous).isClosed

lemma tileCases (_hk : 2 ≤ k) (n) (c : Tile k n) :
    (⟨n,c⟩ : Σ d, Tile k d) = ⟨0,.pt⟩ ∨ (⟨n,c⟩ : Σ d, Tile k d) = ⟨k,.rim⟩ ∨
    (⟨n,c⟩ : Σ d, Tile k d) = ⟨k,.core⟩ ∨ (⟨n,c⟩ : Σ d, Tile k d) = ⟨2*k,.both⟩ := by
  cases c <;> simp

lemma tileOff (n : ℕ) (h0 : n ≠ 0) (hk : n ≠ k) (ht : n ≠ 2*k) :
    IsEmpty (Tile k n) := by
  constructor
  intro c
  cases c <;> contradiction

lemma tilePoint (hk : 2 ≤ k) (c : Tile k 0) : c = .pt := by
  rcases tileCases hk _ c with h|h|h|h
  · exact eq_of_heq (Sigma.mk.inj h).2
  all_goals have := congrArg Sigma.fst h; dsimp at this; omega

lemma tileTop (hk : 2 ≤ k) (c : Tile k (2*k)) : c = .both := by
  rcases tileCases hk _ c with h|h|h|h
  case inr.inr.inr => exact eq_of_heq (Sigma.mk.inj h).2
  all_goals have := congrArg Sigma.fst h; dsimp at this; omega

lemma tileMiddle (hk : 2 ≤ k) (c : Tile k k) : c = .rim ∨ c = .core := by
  rcases tileCases hk _ c with h|h|h|h
  · have := congrArg Sigma.fst h; dsimp at this; omega
  · exact Or.inl (eq_of_heq (Sigma.mk.inj h).2)
  · exact Or.inr (eq_of_heq (Sigma.mk.inj h).2)
  · have := congrArg Sigma.fst h; dsimp at this; omega

end Four

open JointTopology.CellComparison JointTopology.CellChains P202Specs.RelativeSingularChains
open P202Specs.CellularChains JointTopology.CellQuotients CategoryTheory HomologicalComplex
open P202Specs.PrismHomotopy P202.PrismHomotopy P202Specs.SingularChains

section Isolated
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [CWStructure X] [CWStructure Z]

/-- An isolated cell with adjacent chain groups zero, allowing cells
in other positive dimensions. -/
lemma isolatedGenerator (A : Subcomplex X) (n : ℕ) (η : Orient)
    (t : Index A (n+1)) (ht : ∀ i, i = t) (hn : IsEmpty (Cell X n))
    (hs : IsEmpty (Cell X (n+2))) (q : Comparison (trivialCells A)) :
    ∃ (z : (Sing A).cycles (n+1)) (o : ℤ ≃ₗ[ℤ] (Sing A).homology (n+1)),
      (Sing A).homologyπ _ z = o 1 ∧ (Sing A).iCycles _ z =
        q.e.hom.f _ (diskClass A (n+1) t (η _)) := by
  let L := CCell A
  have := noCells A n hn η
  have := noCells A (n+2) hs η
  have hi := L.isIso_iCycles (n+1) n (by apply ComplexShape.next_eq'; rfl)
    (by ext x; exact Subsingleton.elim _ _)
  have hp := L.isIso_homologyπ (n+2) (n+1) (by simp)
    (by ext x; rw [Subsingleton.elim x 0]; simp)
  obtain ⟨basis,hbasis⟩ := DeckChains.diskBasis A (n+1) (η _)
  let : Unique (Index A (n+1)) := ⟨⟨t⟩,ht⟩
  let b := (Module.Basis.singleton (Index A (n+1)) ℤ).equiv basis (Equiv.refl _)
  let i := (asIso (L.iCycles (n+1))).toLinearEquiv
  let z := i.symm (b 1)
  have hz : L.iCycles (n+1) z = diskClass A (n+1) t (η _) := by
    refine (i.apply_symm_apply _).trans ?_
    rw [← hbasis,← Module.Basis.singleton_apply (Index A (n+1)) ℤ t]
    exact Module.Basis.equiv_apply _ _ _ _
  let e := (asIso (L.homologyπ (n+1))) ≪≫ q.e.toHomologyIso (n+1)
  refine ⟨cyclesMap q.e.hom _ z,(b.trans i.symm).trans e.toLinearEquiv,?_,?_⟩
  · exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (homologyπ_naturality q.e.hom (n+1)).symm) z
  · rw [← hz]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (cyclesMap_i q.e.hom (n+1))) z

lemma isolatedBoundary {A : Subcomplex X} {B : Subcomplex Z}
    {f g : CCell A ⟶ CCell B} (H : _root_.Homotopy f g)
    (n : ℕ) [Subsingleton ((CCell A).X n)] (x : (CCell A).X (n+1)) :
    ∃ y, f.f (n+1) x = (CCell B).d (n+2) (n+1) y + g.f (n+1) x := by
  refine ⟨H.hom (n+1) (n+2) x,?_⟩
  have h := H.comm (n+1)
  have step (d : ℕ) : (ComplexShape.down ℕ).Rel (d+1) d := rfl
  rw [dNext_eq _ (step n),prevD_eq _ (step (n+1))] at h
  rw [h]
  change H.hom n (n+1) ((CCell A).d (n+1) n x) + _ + _ = _
  rw [Subsingleton.elim ((CCell A).d (n+1) n x) 0,map_zero,zero_add]
  rfl

variable {p : C(Z,Y)} {r : Choices p b (emptySubcomplex Z)}
    [CWStructure (DeckSpec.Space p b)] {R : Frame p b (emptySubcomplex Z) ω r}
    {D : Chains (Pi1 Y b)}

omit [CWStructure Y] in
lemma isolatedDisk (d : Enumeration R D) (G : CellularMap X (DeckSpec.Space p b))
    (hG : MapsTo G.map (emptySubcomplex X).carrier R.B.carrier)
    (v : C(X,DeckSpec.Space p b)) (hv : MapsTo v (emptySubcomplex X).carrier R.B.carrier)
    (K : PairHomotopy (⟨TopCat.ofHom v,hv⟩ : total (emptySubcomplex X) ⟶ total R.B)
      (onTotal _ _ G hG))
    (n : ℕ) (hn : 2 ≤ n) (em : IsEmpty (Cell X (n-1))) (ep : IsEmpty (Cell X (n+1)))
    (η : Orient) (t : Index (emptySubcomplex X) n) (ht : ∀ c, c = t) :
    ∃ x, Represents d ∅ v n x ∧ ∃ y, x =
      coord d n (layerPush _ _ G hG n (diskClass _ n t (η n))) + D.d n y := by
  obtain ⟨a,rfl⟩ : ∃ a, n = a+1 := ⟨n-1,by omega⟩
  let A := emptySubcomplex X
  let V : total A ⟶ total R.B := ⟨TopCat.ofHom v,hv⟩
  let q := (existsComparison (trivialCells A)).1.some
  obtain ⟨z,o,hz,he⟩ := isolatedGenerator A a η t ht em ep q
  let x := R.cmp.e.inv.f (a+1) (((relativeFunctor (chainFunctor ℤ ℤ)).map V).f (a+1)
    ((Sing A).iCycles (a+1) z))
  refine ⟨coord d (a+1) x,?_,?_⟩
  · rw [← show (emptySubcomplex X).carrier = ∅ from emptySubcomplex_carrier]
    exact ⟨hv,z,o,hz,rfl⟩
  obtain ⟨L,H,hL,_⟩ := DeckChains.cellular_factor (trivialCells A) R.action (1 : Unit →* Pi1 Y b)
    G hG q R.cmp (by intro _ x; exact (R.action.one _).symm)
  let prism := quotientPrism (chainFunctor ℤ ℤ) (g := onTotal A R.B G hG) (f := V)
    (chainPrism ℤ ℤ K.homotopy) (chainPrism ℤ ℤ (restrictHomotopy K))
    (chainPrism_subspace ℤ ℤ K)
  have := noCells A a em η
  obtain ⟨y,hy⟩ := isolatedBoundary
    ((prism.symm.compLeft q.e.hom).compRight R.cmp.e.inv |>.trans H)
    a (diskClass A _ t (η _))
  refine ⟨coord d (a+2) y,?_⟩
  erw [coordBoundary,← map_add]
  apply congrArg (coord d (a+1))
  unfold x
  rw [he,← hL]
  refine hy.trans ?_
  rw [add_comm ((CCell R.B).d (a+2) (a+1) y)]
  exact congrArg (fun z => L.f (a+1) (diskClass A (a+1) t (η _)) + z) (DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ChainComplex.of_d (group R.B ℤ ℤ) (JointTopology.CellChains.boundary R.B ℤ ℤ) (a+1))) y)

open private skeletal from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks

omit [CWStructure Y] in
lemma prescribedLift (R : Frame p b (emptySubcomplex Z) ω r)
    (H : C(unitInterval × X,Z)) (w : HCover.Spec.Total b)
    (hp : ∀ t x, p (H (t,x)) = SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Y b)) w)
    (cell : ∀ n x, x ∈ skeletonLT X n → H (1,x) ∈ skeletonLT Z n) :
    ∃ (v : C(X,DeckSpec.Space p b)) (G : CellularMap X (DeckSpec.Space p b))
      (hv : MapsTo v (emptySubcomplex X).carrier R.B.carrier)
      (hG : MapsTo G.map (emptySubcomplex X).carrier R.B.carrier),
      (∀ x, (v x).val = (H (0,x),w)) ∧ (∀ x, (G.map x).val = (H (1,x),w)) ∧
      Nonempty (PairHomotopy (⟨TopCat.ofHom v,hv⟩ : total (emptySubcomplex X) ⟶ total R.B)
        (onTotal _ _ G hG)) := by
  let L : C(unitInterval × X,DeckSpec.Space p b) :=
    ⟨fun u => ⟨(H u,w),hp _ _⟩,(H.continuous.prodMk continuous_const).subtype_mk _⟩
  let slice (t : unitInterval) : C(X,DeckSpec.Space p b) :=
    ⟨fun x => L (t,x),L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let G : CellularMap X (DeckSpec.Space p b) :=
    ⟨slice 1,fun n x hx => (skeletal R n _).mpr (cell _ _ hx)⟩
  have maps (t) : MapsTo (slice t) (emptySubcomplex X).carrier R.B.carrier := by
    simp [emptySubcomplex_carrier,MapsTo]
  refine ⟨slice 0,G,maps 0,maps 1,fun _ => rfl,fun _ => rfl,
    ⟨⟨⟨L,fun _ => rfl,fun _ => rfl⟩,?_⟩⟩⟩
  intro t x
  have hx : x.val ∈ (emptySubcomplex X).carrier := x.property
  rw [emptySubcomplex_carrier] at hx
  exact hx.elim

variable {W : Type} [TopologicalSpace W] [CWStructure W] {f : C(W,Z)}
    {η : Orient} {l : Choices (p.comp f) b (emptySubcomplex W)}
    [CWStructure (DeckSpec.Space (p.comp f) b)]
    {P : Frame (p.comp f) b (emptySubcomplex W) η l}
    {C : Chains (Pi1 Y b)} {e : Enumeration P C} {d : Enumeration R D}
    {j : SimpleMaps.Map C D}
    {F : CellularMap (DeckSpec.Space (p.comp f) b) (DeckSpec.Space p b)}
    {hF : MapsTo F.map P.B.carrier R.B.carrier}

lemma readTranslated [ConnectedSpace Y] (real : Realizes e d j F hF)
    (eq : ∀ x, (F.map x).val = (f x.val.1,x.val.2))
    (G : CellularMap X (DeckSpec.Space p b))
    (hG : MapsTo G.map (emptySubcomplex X).carrier R.B.carrier)
    (n : ℕ) (t : Index (emptySubcomplex X) n) (c : RelCell (emptySubcomplex W) n)
    (disk : ∀ z, (G.map (characteristic X n t.val z)).val.1 = f (characteristic W n c.val z)) :
    ∃ u : Weight (Pi1 Y b),
      coord d n (layerPush _ _ G hG n (diskClass _ n t (η n))) =
        Transport.unit u • j.app n (Pi.single ((e.index n).symm c) 1) := by
  let i := P.idx n ⟨c,l n c⟩
  let L := F.map.comp (l n c).val
  let M := G.map.comp (characteristic X n t.val)
  have first (z) : (L z).val.1 = (M z).val.1 := by
    change (F.map _).val.1 = _
    rw [eq]
    exact (congrArg f ((l n c).property z)).trans (disk z).symm
  let z : P202.Cellular.Disk n := ⟨0,by simp⟩
  obtain ⟨u,hu,_⟩ := HCover.simplyTransitive (L z).val.2 (M z).val.2
    ((L z).property.symm.trans ((congrArg p (first z)).trans (M z).property))
  let a := R.action.act u
  have : PreconnectedSpace (P202.Cellular.Disk n) := isPreconnected_iff_preconnectedSpace.mp
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).isPreconnected
  have cov := P202.Topology.covering_to_library
    (Covering.pullCovering p (((IndexGeometry.TOP08.Covering.cw Y).2.2.2 b).2.1.1))
  have same : (fun z => a.map (L z)) = fun z => M z := by
    apply cov.eq_of_comp_eq (a.map.continuous.comp L.continuous) M.continuous _ z
    · unfold a
      rw [Function.comp_apply,R.acts]
      exact Subtype.ext (Prod.ext (first z) hu)
    · funext x
      change (a.map (L x)).val.1 = _
      unfold a
      rw [R.acts]
      exact first x
  have he : diskMap _ n t ≫ onLayer _ R.B G hG n =
      diskMap P.B n i ≫ onLayer P.B R.B F hF n ≫ onLayer R.B R.B a (R.action.stable u) n := by
    apply PairMap.ext
    ext v
    apply Subtype.ext
    change G.map (characteristic _ n t.val v.down) =
      a.map (F.map (characteristic _ n i.val v.down))
    unfold i
    rw [P.chart]
    exact (congrFun same v.down).symm
  have nat : layerPush _ R.B G hG n (diskClass _ n t (η n)) =
      leftC R.action u n (layerPush P.B R.B F hF n (diskClass _ n i (η n))) := by
    have h' := congrArg (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map he
    simp only [Functor.map_comp] at h'
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h') (η n 1)
  refine ⟨(1,u),?_⟩
  erw [← diskColumn e n c,real,nat]
  change readRows _ (R.coord n _) = _
  rw [R.equivariant,map_smul]
  rfl

omit [CWStructure N] in
lemma liftedColumn [ConnectedSpace Y] (real : Realizes e d j F hF)
    (eq : ∀ x, (F.map x).val = (f x.val.1,x.val.2)) (hf : IsCellular f)
    (H : C(unitInterval × W,Z)) (hend : ∀ z, H (1,z) = f z)
    (w : HCover.Spec.Total b) (u : C(X,W))
    (hp : ∀ t x, p (H (t,u x)) = SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Y b)) w)
    (cell : ∀ n x, x ∈ skeletonLT X n → u x ∈ skeletonLT W n)
    (n : ℕ) (hn : 2 ≤ n) (em : IsEmpty (Cell X (n-1))) (ep : IsEmpty (Cell X (n+1)))
    (t : Index (emptySubcomplex X) n) (ht : ∀ c, c = t)
    (c : RelCell (emptySubcomplex W) n)
    (disk : ∀ z, u (characteristic X n t.val z) = characteristic W n c.val z)
    (ι : Z → N) (g : X → N) (h0 : ∀ x, ι (H (0,u x)) = g x) :
    ∃ x, Lifted (N := N) d n ι (fun t => (g t,w)) x ∧ Column j n ((e.index n).symm c) x := by
  let K : C(unitInterval × X,Z) := ⟨fun z => H (z.1,u z.2),
    H.continuous.comp (continuous_fst.prodMk (u.continuous.comp continuous_snd))⟩
  have kc (m x) (hx : x ∈ skeletonLT X m) : K (1,x) ∈ skeletonLT Z m := by
    change H (1,u x) ∈ _
    rw [hend]
    exact Cells.cellular_skeletonLT f hf (cell m x hx)
  obtain ⟨v,G,hv,hG,ev,eG,⟨hK⟩⟩ := prescribedLift R K w hp kc
  obtain ⟨x,⟨h,z,o,hz,hx⟩,y,hy⟩ := isolatedDisk d G hG v hv hK n hn em ep η t ht
  obtain ⟨a,ha⟩ := readTranslated real eq G hG n t c (by
    intro z
    rw [eG]
    change H (1,u _) = _
    rw [disk,hend])
  refine ⟨x,⟨v,?_,h,z,o,hz,hx⟩,a,y,?_⟩
  · intro l
    rw [ev]
    exact Prod.ext (h0 l) rfl
  · rw [hy,ha]

lemma mappedVertex (real : Realizes e d j F hF)
    (eq : ∀ x, (F.map x).val = (f x.val.1,x.val.2)) (hf : IsCellular f)
    (c : RelCell (emptySubcomplex W) 0) :
    ∃ (v : Fin (D.r 0)) (u : Weight (Pi1 Y b)),
      j.app 0 (Pi.single ((e.index 0).symm c) 1) = Transport.unit u • Pi.single v 1 ∧
      ∀ z, characteristic Z 0 (d.index 0 v).val z = f (characteristic W 0 c.val z) := by
  let z : OpenDisk 0 := ⟨0,by simp⟩
  have hz : interiorMap W 0 c.val z ∈ skeleton W 0 :=
    mem_iUnion₂.mpr ⟨0,le_rfl,mem_iUnion.mpr ⟨c.val,z,rfl⟩⟩
  obtain ⟨v,hv⟩ := atVertex (hf 0 hz)
  have hv' (x) : f (characteristic W 0 c.val x) = characteristic Z 0 v.val x := by
    rw [hv,Subsingleton.elim x (interiorInclusion 0 z)]
    rfl
  obtain ⟨u,hu⟩ := vertexImage real eq c v hv'
  exact ⟨(d.index 0).symm v,u,hu,fun x => by rw [Equiv.apply_symm_apply,hv']⟩

end Isolated

open Four

def middleTiles (m : ℕ) (hk : 2 ≤ k) : Fin (m+m) ≃ Fin m × Tile k k := by
  let j : Fin m ⊕ Fin m → Fin m × Tile k k :=
    Sum.elim (fun i => (i,.rim)) (fun i => (i,.core))
  have hj : Function.Bijective j := by
    constructor
    · rintro (i|i) (l|l) h <;> simp_all [j]
    · rintro ⟨i,c⟩
      rcases tileMiddle hk c with rfl|rfl
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr i,rfl⟩
  exact finSumFinEquiv.symm.trans (Equiv.ofBijective j hj)

lemma midRim (hk : 2 ≤ k) (i : Fin m) :
    middleTiles m hk (Fin.castAdd m i) = (i,.rim) := by
  unfold middleTiles
  rw [Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd]
  rfl

lemma midCore (hk : 2 ≤ k) (i : Fin m) :
    middleTiles m hk (Fin.natAdd m i) = (i,.core) := by
  unfold middleTiles
  rw [Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd]
  rfl

def singleTile {d : ℕ} (m : ℕ) (c : Tile k d) (h : ∀ u, u = c) :
    Fin m ≃ Fin m × Tile k d where
  toFun i := (i,c)
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv x := Prod.ext rfl (h x.2).symm

def relIndex (X : Type) [TopologicalSpace X] [CWStructure X] (n : ℕ) :
    Cell X n ≃ RelCell (emptySubcomplex X) n where
  toFun i := ⟨i,by simp [emptySubcomplex]⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

omit [CWStructure Y] in
lemma dimensionOff {X : Type} [TopologicalSpace X] [CWStructure X]
    {p : C(X,Y)} {l : Choices p b (emptySubcomplex X)}
    [CWStructure (DeckSpec.Space p b)] {P : Frame p b (emptySubcomplex X) ω l}
    {C : Chains (Pi1 Y b)} (e : Enumeration P C)
    (em : ∀ n, n ≠ 0 → n ≠ k → n ≠ 2*k → IsEmpty (Cell X n)) :
    ∀ i, i ≠ 0 → i ≠ (k : ℤ) → i ≠ (2*k : ℕ) → C.r i = 0 := by
  intro i h0 hk ht
  rcases lt_or_gt_of_ne h0 with hn | hn
  · exact e.negative i hn
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat,by omega⟩
  exact Nat.eq_zero_of_not_pos fun hp =>
    (em n (by omega) (by omega) (by omega)).false (e.index n ⟨0,hp⟩).val

lemma factorCell {X : Type} [TopologicalSpace X] [CWStructure X]
    (A : Charts X k) (hk : 2 ≤ k) (v : Cell X 0)
    (hv : ∀ c, c = v) (hv' : openCell X 0 v = {A.p})
    (ht : ∀ c, c = A.c) (em : ∀ n, n ≠ 0 → n ≠ k → IsEmpty (Cell X n)) :
    letI := productCW A hk
    ∀ n x, x ∈ skeletonLT X n →
      (A.p,x) ∈ skeletonLT (X × X) n ∧ (x,A.p) ∈ skeletonLT (X × X) n := by
  let := productCW A hk
  intro n x hx
  obtain ⟨d,hd,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨c,hx⟩ := mem_iUnion.mp hx
  by_cases hd0 : d = 0
  · subst d
    rw [hv c,hv'] at hx
    obtain rfl : x = A.p := hx
    have hh : (A.p,A.p) ∈ skeletonLT (X × X) n :=
      mem_iUnion₂.mpr ⟨0,hd,mem_iUnion.mpr ⟨Tile.pt,⟨0,by simp⟩,rfl⟩⟩
    exact ⟨hh,hh⟩
  by_cases hdk : d = k
  · subst d
    rw [ht c] at hx
    obtain ⟨z,rfl⟩ := hx
    exact ⟨mem_iUnion₂.mpr ⟨k,hd,mem_iUnion.mpr ⟨Tile.rim,z,rfl⟩⟩,
      mem_iUnion₂.mpr ⟨k,hd,mem_iUnion.mpr ⟨Tile.core,z,rfl⟩⟩⟩
  exact (em d hd0 hdk).false c |>.elim

lemma copyCell {X : Type} [TopologicalSpace X] [CWStructure X] [Finite (Σ n, Cell X n)]
    (i : Fin m) (n) (x : X) (hx : x ∈ skeletonLT X n) :
    letI := copies m X
    (i,x) ∈ skeletonLT (Fin m × X) n := by
  let := copies m X
  obtain ⟨d,hd,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨c,z,rfl⟩ := mem_iUnion.mp hx
  exact mem_iUnion₂.mpr ⟨d,hd,mem_iUnion.mpr ⟨(i,c),z,rfl⟩⟩

set_option maxHeartbeats 9000000 in
theorem geometricProduct [ConnectedSpace Y] [Finite (Σ n, Cell N n)]
    (hk : 2 ≤ k) (a : Fin m → Tube N (k+1) (k+1)) (hs : S.carrier = seam a)
    (inj : Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2))
    (t : Restriction ω h S Q γ) (v : Fin m → Y)
    (iv : Function.Injective v) (hv : Q.carrier = range v) (hq : Q.carrier ⊆ skeleton Y 0)
    (hh : ∀ i z, h (attach (a i) z) = v i) :
    ∃ (c : Product s.ker k m) (idx : Fin m ≃ Fin (s.dst.r 0)),
      Geometric a S ω h γ c v idx := by
  let := subcomplexCWStructure S
  let X := CoreSpec.Sphere (k+1)
  obtain ⟨p,⟨cw,o,top,ho,hp,em,body,edge,_⟩,_⟩ := HSphereConn.sphere k (by omega)
  have ht (l : Cell X k) : l = top () := by
    obtain ⟨⟨⟩,rfl⟩ := top.surjective l
    rfl
  obtain ⟨pair,hpair⟩ := Disks.diskPair k
  obtain ⟨u,hu⟩ := Disks.openPair k pair hpair
  let A : Charts X k := ⟨p,top (),body (),edge (),pair,hpair,u,hu⟩
  let := productCW A hk
  have : Finite (Σ n, Cell (PairSphere k) n) := inferInstanceAs (Finite (Σ n, Tile k n))
  let W := Fin m × PairSphere k
  let := copies m (PairSphere k)
  have : Finite (Σ n, Cell W n) := copiesFinite m (PairSphere k)
  obtain ⟨idx,w,f,hf,H,C,j,η,l,r,cx,cz,P,R,e,d,F,hF,lab,hw,h0,h1,con,hj,real,eq,ls⟩ :=
    compareSeam a hs inj t v iv hv hq hh
  let ix (n) : (Fin m × Tile k n) ≃ Fin (C.r n) :=
    (relIndex W n).trans (e.index n).symm
  let base := (singleTile m .pt (tilePoint hk)).trans (ix 0)
  let ranks : CellRanks C k m := {
    mid := (middleTiles m hk).trans (ix k)
    top := (singleTile m .both (tileTop hk)).trans (ix (2*k))
    off := dimensionOff e fun n hn hd ht =>
      ⟨fun c => (tileOff n hn hd ht).false (show Fin m × Tile k n from c).2⟩ }
  have cols (i) : ∃ (b' : Fin (s.src.r 0)) (g : Weight (Pi1 Y b)),
      j.app 0 (Pi.single (base i) 1) = Transport.unit g • Pi.single b' 1 ∧
      ∀ z, h (γ.1 0 b' z).1 = v i := by
    obtain ⟨b',g,hg,hb⟩ := mappedVertex real eq hf (relIndex W 0 (i,Tile.pt))
    refine ⟨b',g,hg,fun z => ?_⟩
    rw [ls,hb,← h1]
    exact con 1 i (p,p)
  suffices ∃ c : Product s.ker k m, Geometric a S ω h γ c v idx by
    obtain ⟨c,hc⟩ := this
    exact ⟨c,idx,hc⟩
  refine assemble a hk t v hq idx w lab j hj base ranks cols d ls ?_
  intro i
  let tX := relIndex X k A.c
  have singleX (c : Index (emptySubcomplex X) k) : c = tX := Subtype.ext (ht c.val)
  have lo := em (k-1) (by omega) (by omega)
  have hi := em (k+1) (by omega) (by omega)
  let right : C(X,W) := ⟨fun x => (i,p,x),continuous_const.prodMk (continuous_const.prodMk continuous_id)⟩
  let left : C(X,W) := ⟨fun x => (i,x,p),continuous_const.prodMk (continuous_id.prodMk continuous_const)⟩
  let both : C(PairSphere k,W) := ⟨fun x => (i,x),continuous_const.prodMk continuous_id⟩
  have sc := factorCell A hk o ho hp ht em
  obtain ⟨x,gx,hx⟩ := liftedColumn (N := N) real eq hf H h1 (w i) right
    (fun t x => (con t i (p,x)).trans (hw i))
    (fun n x hx => copyCell i n _ (sc n x hx).1)
    k hk lo hi tX singleX (relIndex W k (i,Tile.rim)) (fun _ => rfl)
    Subtype.val (fun x => attach (a i) (p,rim x)) (fun x => h0 i p x)
  obtain ⟨y,gy,hy⟩ := liftedColumn (N := N) real eq hf H h1 (w i) left
    (fun t x => (con t i (x,p)).trans (hw i))
    (fun n x hx => copyCell i n _ (sc n x hx).2)
    k hk lo hi tX singleX (relIndex W k (i,Tile.core)) (fun _ => rfl)
    Subtype.val (fun x => attach (a i) (x,rim p)) (fun x => h0 i x p)
  let tP := relIndex (PairSphere k) (2*k) Tile.both
  have singleP (c : Index (emptySubcomplex (PairSphere k)) (2*k)) : c = tP :=
    Subtype.ext (tileTop hk c.val)
  obtain ⟨z,gz,hz⟩ := liftedColumn (N := N) real eq hf H h1 (w i) both
    (fun t x => (con t i x).trans (hw i)) (copyCell i)
    (2*k) (by omega) (tileOff _ (by omega) (by omega) (by omega))
    (tileOff _ (by omega) (by omega) (by omega)) tP singleP
    (relIndex W (2*k) (i,Tile.both)) (fun _ => rfl)
    Subtype.val (fun x => attach (a i) (x.1,rim x.2)) (fun x => h0 i x.1 x.2)
  refine ⟨p,x,y,z,gx,gy,gz,?_,?_,hz⟩
  · change Column j k (ix k (middleTiles m hk (Fin.castAdd m i))) x
    rw [midRim]
    exact hx
  · change Column j k (ix k (middleTiles m hk (Fin.natAdd m i))) y
    rw [midCore]
    exact hy

theorem seamProduct : SeamProductSpec.statement := by
  intro Y _ _ _ _ X ξ k m hk _ A Q z _ _ hq P a v iv hv inj g h hg _ J fixed _ T
  let := T.cw
  intro fin U S V _ hs _ b ω s B R L D γ δ ρ ε sig q l t _ _ _ _ _ _ r j _ _ _ _ _
  exact geometricProduct hk a hs inj t v iv hv hq fun i x =>
    (J.apply_one _).symm.trans ((fixed 1 i x).trans (hg i x))

end IndexGeometry.TOP08.SeamProduct
