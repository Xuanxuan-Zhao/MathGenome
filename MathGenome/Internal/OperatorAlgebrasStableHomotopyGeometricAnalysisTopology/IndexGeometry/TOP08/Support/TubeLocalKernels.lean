import Mathlib.Analysis.Convex.Contractible
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSphereConn
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TubeLocalKernels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Kernel

noncomputable section
namespace IndexGeometry.TOP08.TubeLocalKernels
open SimpleMaps KernelSpec KernelGeneratorsSpec TubeSpec TubeLocalKernelsSpec
open scoped MonoidAlgebra
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] {A C D R K : Chains G}

lemma vanishes_iff (C : Chains G) (i : ℤ) :
    Subsingleton (homology C (i+1)) ↔ Fills C i := by
  rw [homology,Submodule.Quotient.subsingleton_iff,LinearMap.range_eq_top]
  constructor
  · intro h x hx
    obtain ⟨w,hw⟩ := h ⟨x,(out_zero C i x).mpr hx⟩
    exact ⟨w,congrArg Subtype.val hw⟩
  · intro h z
    obtain ⟨w,hw⟩ := h z.val ((out_zero C i _).mp z.property)
    exact ⟨w,Subtype.ext hw⟩

lemma pullVanish (p : Map C D) (hp : torsion p 0) (j : ℤ)
    (h : Subsingleton (homology D j)) : Subsingleton (homology C j) := by
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, j = i+1 := ⟨j-1,by omega⟩
  obtain ⟨q,⟨s,hs⟩,_⟩ := (torsionExistsIff p).mp ⟨0,hp⟩
  apply (vanishes_iff C i).mpr
  intro x hx
  obtain ⟨w,hw⟩ := (vanishes_iff D i).mp h (p.app (i+1) x) (by rw [p.comm,hx,map_zero])
  refine ⟨q.app (i+1+1) w + s (i+1) x,?_⟩
  rw [map_add,q.comm,hw]
  simpa [identity,comp,hx] using (hs i x).symm

lemma reductionVanish {U : Arrow G} {m k : ℕ} {c : Fin m → U.src.V k}
    (h : Reduction U k c) (j : ℤ) (hj : j ≠ (k : ℤ)) :
    Subsingleton (homology U.ker j) := by
  obtain ⟨D,f,_,hd,_,_,ht⟩ := h
  obtain ⟨g,hg,hg'⟩ := (torsionExistsIff f).mp ⟨0,ht⟩
  apply pullVanish g (chainInverseProof f g hg hg' ht)
  have : IsEmpty (Fin (D.r j)) := by rw [hd j hj]; infer_instance
  infer_instance

/-- Cancel the selected vertex in each component against its target.
The remaining complex has the original relative cellular basis. -/
theorem cancel (s : KernelSpec.Seq A C R) (f : Map C D) (u : Map A D)
    (hu : torsion u 0) (h : ∀ i x, f.app i (s.e i (x,0)) = u.app i x)
    (k : Fiber f K) :
    ∃ p : Map K R, torsion p 0 ∧ ∀ i y x, p.app i (k.e i (y,x)) = s.quot.app i x := by
  obtain ⟨L,⟨l⟩⟩ := Kernel.existsFiberProof u
  let e := fun i => (((l.e i).symm.prodCongr (LinearEquiv.refl ℤ[G] (R.V i))).trans
    ((LinearEquiv.prodAssoc _ _ _ _).trans
      (((LinearEquiv.refl ℤ[G] (D.V (i+1))).prodCongr (s.e i)).trans (k.e i))))
  have eq (i : ℤ) y x z : e i (l.e i (y,x),z) = k.e i (y,s.e i (x,z)) := by simp [e]
  have std (i : ℤ) : Standard (e i) := by
    obtain ⟨p,py,px⟩ := l.basis i
    obtain ⟨q,qx,qz⟩ := s.basis i
    obtain ⟨r,ry,rx⟩ := k.basis i
    let σ := (Equiv.sumCongr p.symm (Equiv.refl _)).trans
      ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) q).trans r))
    refine ⟨σ,?_,?_⟩
    · intro j
      obtain ⟨j,rfl⟩ := p.surjective j
      cases j with
      | inl j =>
        have z : s.e i (0,0) = 0 := map_zero _
        rw [← py,eq,z,ry]; simp [σ]
      | inr j => rw [← px,eq,qx,rx]; simp [σ]
    · intro j
      have z : l.e i (0,0) = 0 := map_zero _
      rw [← z,eq,qz,rx]; simp [σ]
  have proj (i : ℤ) y x : ((e i).symm (k.e i (y,x))).2 = s.quot.app i x := by
    obtain ⟨⟨x,z⟩,rfl⟩ := (s.e i).surjective x
    rw [← eq,LinearEquiv.symm_apply_apply]
    simp [KernelSpec.Seq.quot]
  let t : KernelSpec.Seq L K R := {
    e := e
    basis := std
    inc := by
      intro i w
      obtain ⟨⟨y,x⟩,rfl⟩ := (l.e (i+1)).surjective w
      rw [eq,k.bd,s.inc,h,l.bd,eq]
    proj := by
      intro i w z
      obtain ⟨⟨y,x⟩,rfl⟩ := (l.e (i+1)).surjective w
      rw [eq,k.bd,proj]
      exact s.proj i x z }
  exact ⟨t.quot,Kernel.deletionProof u hu l t,proj⟩

open TubeModelsSpec P202.Cellular P202Specs.Topology Set
open KTheoryFoundations.RelativeObstructionStages

variable {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y]
  [CWStructure M] [CWStructure Y] {b : Y} {W : Subcomplex M}
  {Q : Subcomplex Y} {ω : Orient} {g : C(M,Y)} {T : Marked M b}

lemma onlyVertices (hq : Q.carrier ⊆ skeleton Y 0) (n : ℕ) (hn : 0 < n) :
    IsEmpty (Q.cells n) := by
  constructor
  rintro ⟨c,hc⟩
  let z : OpenDisk n := ⟨0, by simp⟩
  have h := hq ((DeckChains.cell_mem Q c z).mp hc)
  obtain ⟨m,hm,h⟩ := mem_iUnion₂.mp h
  obtain ⟨d,w,hw⟩ := mem_iUnion.mp h
  have e : (⟨m,d⟩ : Σ j, Cell Y j) = ⟨n,c⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _
      ⟨w,hw⟩ ⟨z,rfl⟩
  have : m = n := congrArg Sigma.fst e
  omega

lemma partRanks (t : Part ω g W Q T) (hq : Q.carrier ⊆ skeleton Y 0) :
    (∀ i, i < 0 → T.src.r i = 0) ∧ (∀ i, i ≠ 0 → T.dst.r i = 0) := by
  letI := subcomplexCWStructure W
  letI := subcomplexCWStructure Q
  obtain ⟨f,_,_,_,l,r,cw,cw',P,R,e,d,_⟩ := t
  refine ⟨e.negative,fun i hi => ?_⟩
  rcases lt_or_gt_of_ne hi with hn|hn
  · exact d.negative i hn
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = ↑n := ⟨i.toNat,by omega⟩
  apply Nat.eq_zero_of_not_pos
  intro hp
  exact (onlyVertices hq n (by omega)).false (d.index n ⟨0,hp⟩).val

lemma partKilled (t : Part ω g W Q T) (hq : Q.carrier ⊆ skeleton Y 0)
    (i : ℤ) (hi : i ≠ 0) (x : T.src.V i) : T.chain.app i x = 0 := by
  have : IsEmpty (Fin (T.dst.r i)) := by rw [(partRanks t hq).2 i hi]; infer_instance
  exact Subsingleton.elim _ _

lemma partNegative (t : Part ω g W Q T) (hq : Q.carrier ⊆ skeleton Y 0)
    (i : ℤ) (hi : i < -1) : Subsingleton (homology T.ker i) := by
  obtain ⟨a,d⟩ := partRanks t hq
  have : IsEmpty (Fin (T.src.r i)) := by rw [a i (by omega)]; infer_instance
  have : IsEmpty (Fin (T.dst.r (i+1))) := by rw [d _ (by omega)]; infer_instance
  have : Subsingleton (T.ker.V i) := (T.model.e i).symm.injective.subsingleton
  infer_instance

open P202.Topology DeckSpec JointTopology.Homotopy JointTopology.CellComparison
open JointTopology.CellChains P202Specs.RelativeSingularChains P202Specs.CellularChains
open JointTopology.CellQuotients CategoryTheory KTheoryFoundations.EquivariantPrismChainsSpec

lemma vertexPreimage [Finite Y] (f : C(M,Y)) (hf : Function.Surjective f)
    (d : Cell Y 0) : ∃ c : Cell M 0, ∀ z, f (characteristic M 0 c z) = characteristic Y 0 d z := by
  let z : OpenDisk 0 := ⟨0,by simp⟩
  let y := interiorMap Y 0 d z
  obtain ⟨x,hx⟩ := hf y
  obtain ⟨a,ha,⟨H⟩⟩ := cellularApproximation (emptySubcomplex Y) (ContinuousMap.const Y x)
    (by intro n u hu; simpa using hu.1)
  have hy : y ∈ skeleton Y 0 := mem_iUnion₂.mpr ⟨0,le_rfl,mem_iUnion.mpr ⟨d,z,rfl⟩⟩
  obtain ⟨n,hn,h⟩ := mem_iUnion₂.mp (ha 0 hy)
  obtain rfl : n = 0 := by omega
  obtain ⟨c,w,hw⟩ := mem_iUnion.mp h
  let v := fun t : unitInterval => f (H (t,y))
  have hv : Continuous v := f.continuous.comp (H.continuous.comp
    (continuous_id.prodMk continuous_const))
  let : DiscreteTopology Y := discreteTopology_iff_forall_isClosed.mpr (·.toFinite.isClosed)
  have eq : v 1 = v 0 := (isPreconnected_range hv).subsingleton
    (mem_range_self 1) (mem_range_self 0)
  change f (H (1,y)) = f (H (0,y)) at eq
  rw [H.apply_one,H.apply_zero,ContinuousMap.const_apply,hx,← hw] at eq
  refine ⟨c,fun u => ?_⟩
  exact (congrArg (fun t => f (characteristic M 0 c t))
    (Subsingleton.elim u (interiorInclusion 0 w))).trans
      (eq.trans (congrArg (characteristic Y 0 d) (Subsingleton.elim (interiorInclusion 0 z) u)))

lemma vertexRows {Z : Type} [TopologicalSpace Z] {b : Z} {f : C(M,Y)} {q : C(Y,Z)}
    {l : Choices (q.comp f) b (emptySubcomplex M)} {r : Choices q b (emptySubcomplex Y)}
    [CWStructure (DeckSpec.Space (q.comp f) b)] [CWStructure (DeckSpec.Space q b)]
    (P : Frame (q.comp f) b (emptySubcomplex M) ω l)
    (R : Frame q b (emptySubcomplex Y) ω r)
    {a : ∀ n, Rows b (emptySubcomplex M) n →ₗ[ℤ[Pi1 Z b]] Rows b (emptySubcomplex Y) n}
    (ha : inducedRows P R f a) (c : RelCell (emptySubcomplex M) 0)
    (d : RelCell (emptySubcomplex Y) 0)
    (hd : ∀ z, f (characteristic M 0 c.val z) = characteristic Y 0 d.val z) :
    ∃ u : Pi1 Z b, a 0 (Finsupp.single c 1) =
      MonoidAlgebra.single u (1 : ℤ) • Finsupp.single d 1 := by
  obtain ⟨⟨F,h,hF,he⟩,_⟩ := ha
  let z : Disk 0 := ⟨0,by simp⟩
  have first (t) : (F.map ((l 0 c).val t)).val.1 = ((r 0 d).val t).val.1 := by
    rw [hF]
    exact (congrArg f ((l 0 c).property t)).trans ((hd t).trans ((r 0 d).property t).symm)
  obtain ⟨u,hu,_⟩ := HCover.simplyTransitive ((r 0 d).val z).val.2
    (F.map ((l 0 c).val z)).val.2 (((r 0 d).val z).property.symm.trans
      ((congrArg q (first z).symm).trans (F.map ((l 0 c).val z)).property))
  refine ⟨u,?_⟩
  let H := relativeHomologyFunctor ℤ ℤ (0 : ℤ)
  let i := diskMap P.B 0 (P.idx 0 ⟨c,l 0 c⟩)
  let j := diskMap R.B 0 (R.idx 0 ⟨d,r 0 d⟩)
  have eq : i ≫ onLayer P.B R.B F h 0 =
      j ≫ onLayer R.B R.B (R.action.act u) (R.action.stable u) 0 := by
    apply PairMap.ext
    ext t
    apply Subtype.ext
    change F.map (characteristic _ 0 (P.idx 0 ⟨c,l 0 c⟩).val t.down) =
      (R.action.act u).map (characteristic _ 0 (R.idx 0 ⟨d,r 0 d⟩).val t.down)
    rw [P.chart,R.chart,R.acts,Subsingleton.elim t.down z]
    exact Subtype.ext (Prod.ext (first z) hu.symm)
  have nat : layerPush P.B R.B F h 0 (H.map i (ω 0 1)) =
      leftC R.action u 0 (H.map j (ω 0 1)) := by
    have h' := congrArg H.map eq
    simp only [Functor.map_comp] at h'
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h') (ω 0 1)
  have src : P.coord 0 (H.map i (ω 0 1)) = Finsupp.single c 1 := P.gen 0 c
  have dst : R.coord 0 (H.map j (ω 0 1)) = Finsupp.single d 1 := R.gen 0 d
  rw [← src,he,nat,R.equivariant,dst]

lemma selected (t : Part ω g W Q T) (fin : Q.carrier.Finite)
    (onto : Q.carrier ⊆ g '' W.carrier) :
    ∃ (j : Fin (T.dst.r 0) → Fin (T.src.r 0)) (u : Fin (T.dst.r 0) → Pi1 Y b),
      Function.Injective j ∧ ∀ i, T.chain.app 0 (Pi.single (j i) 1) =
        MonoidAlgebra.single (u i) (1 : ℤ) • Pi.single i 1 := by
  letI := subcomplexCWStructure W
  letI := subcomplexCWStructure Q
  have : Finite Q := fin
  obtain ⟨f,hf,_,_,l,r,cw,cw',P,R,e,d,a,ha,hrow,_⟩ := t
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,he⟩ := onto y.property
    exact ⟨⟨x,hx⟩,Subtype.ext ((hf _).trans he)⟩
  choose c hc using fun i : Fin (T.dst.r 0) =>
    vertexPreimage f sur (d.index 0 i).val
  let v := fun i => (⟨c i,by simp [emptySubcomplex]⟩ : RelCell (emptySubcomplex W) 0)
  choose u hu using fun i => vertexRows P R ha (v i) (d.index 0 i) (hc i)
  refine ⟨fun i => (e.index 0).symm (v i),u,?_,?_⟩
  · intro i j hij
    have hh : c i = c j := congrArg Subtype.val ((e.index 0).symm.injective hij)
    apply (d.index 0).injective
    apply Subtype.ext
    apply DeckChains.cell_inj
    intro z
    rw [← hc,← hc,hh]
  · intro i
    funext j
    change T.chain.app ((0 : ℕ) : ℤ) (Pi.single ((e.index 0).symm (v i)) 1) j = _
    rw [hrow,Equiv.apply_symm_apply,hu]
    by_cases h : i = j
    · subst j; simp
    · simp [Finsupp.single_apply,Pi.single_apply,h,Ne.symm h]

open private joinRows joinBasis from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps

/-- The partition is made before cancellation, so the quotient retains
exactly the complementary cells, including the other vertices. -/
theorem vertexCut (f : SimpleMaps.Map C D) (neg : ∀ i, i < 0 → C.r i = 0)
    (supp : ∀ i, i ≠ 0 → D.r i = 0) (j : Fin (D.r 0) → Fin (C.r 0))
    (u : Fin (D.r 0) → Transport.Weight G) (inj : Function.Injective j)
    (hj : ∀ i, f.app 0 (Pi.single (j i) 1) = Transport.unit (u i) • Pi.single i 1)
    (k : Fiber f K) :
    ∃ (P : Kernel.Cut C) (p : SimpleMaps.Map K P.quotient), torsion p 0 ∧
      (∀ i y x, p.app i (k.e i (y,x)) = P.proj i x) ∧
      (∀ i, P.a i = D.r i) ∧
      (∀ i : Fin (D.r 0), ∃ v, P.incl 0 (Pi.single v 1) = Pi.single (j i) 1) := by
  classical
  have all (s : ℤ) : ∃ (v : Fin (D.r s) → Fin (C.r s)) (w : Fin (D.r s) → Transport.Weight G),
      Function.Injective v ∧ (∀ i, f.app s (Pi.single (v i) 1) =
        Transport.unit (w i) • Pi.single i 1) ∧
      ∀ e : s = 0, ∀ i, v (Fin.cast (congrArg D.r e.symm) i) =
        Fin.cast (congrArg C.r e.symm) (j i) := by
    by_cases h : s = 0
    · subst s; exact ⟨j,u,inj,hj,fun _ _ => rfl⟩
    have : IsEmpty (Fin (D.r s)) := by rw [supp s h]; infer_instance
    exact ⟨isEmptyElim,isEmptyElim,fun i => isEmptyElim i,fun i => isEmptyElim i,
      fun e => (h e).elim⟩
  choose v w hv hw he using all
  let L := fun s => {a // a ∉ Set.range (v s)}
  let σ (s : ℤ) : Fin (D.r s) ⊕ Fin (Fintype.card (L s)) ≃ Fin (C.r s) :=
    (Equiv.sumCongr (Equiv.ofInjective (v s) (hv s)) (Fintype.equivFin (L s)).symm).trans
      (Equiv.sumCompl (· ∈ Set.range (v s)))
  let P : Kernel.Cut C := {
    a := D.r
    b := fun i => Fintype.card (L i)
    e := fun i => joinRows (σ i)
    basis := fun i => ⟨σ i,joinBasis (σ i)⟩
    closed := by
      intro i x
      by_cases h : i < 0
      · have : IsEmpty (Fin (C.r i)) := by rw [neg i h]; infer_instance
        rw [Subsingleton.elim (C.d i _) 0,map_zero]; rfl
      · have : IsEmpty (Fin (D.r (i+1))) := by rw [supp _ (by omega)]; infer_instance
        have hz : joinRows (G := G) (σ (i+1)) (0,0) = 0 := map_zero _
        rw [Subsingleton.elim x 0,hz,map_zero,map_zero]; rfl }
  have basis (s) (i : Fin (D.r s)) : P.incl s (Pi.single i 1) = Pi.single (v s i) 1 :=
    (joinBasis (σ s)).1 i
  let a : SimpleMaps.Map P.sub D := {
    app := fun i => f.app i ∘ₗ P.incl i
    comm := by intro i x; simp only [LinearMap.comp_apply,f.comm,Kernel.Cut.sub,P.restrict_eq] }
  have ha : torsion a 0 := by
    apply Transport.monoTorsion a (fun _ => Equiv.refl _) (fun s i => w s i)
    intro s i
    change f.app s (P.incl s (Pi.single i 1)) = _
    rw [basis]
    exact hw s i
  obtain ⟨p,hp,eq⟩ := cancel P.sequence f a ha (fun _ _ => rfl) k
  refine ⟨P,p,hp,eq,fun _ => rfl,fun i => ⟨i,?_⟩⟩
  exact (basis 0 i).trans (congrArg (fun t => Pi.single t (1 : ℤ[G])) (he 0 rfl i))

def Cancelled (U : Arrow G) : Prop :=
  ∃ (P : Kernel.Cut U.src) (p : SimpleMaps.Map U.ker P.quotient), torsion p 0 ∧
    (∀ i y x, p.app i (U.model.e i (y,x)) = P.proj i x) ∧
    (∀ i, P.a i = U.dst.r i) ∧
    (∀ i, i < 0 → P.quotient.r i = 0) ∧
    ∃ (j : Fin (U.dst.r 0) → Fin (U.src.r 0)) (u : Fin (U.dst.r 0) → G),
      Function.Injective j ∧ ∀ i, U.chain.app 0 (Pi.single (j i) 1) =
        MonoidAlgebra.single (u i) (1 : ℤ) • Pi.single i 1 ∧
        ∃ v, P.incl 0 (Pi.single v 1) = Pi.single (j i) 1

theorem partCancel (t : Part ω g W Q T) (fin : Q.carrier.Finite)
    (onto : Q.carrier ⊆ g '' W.carrier) (hq : Q.carrier ⊆ skeleton Y 0) :
    Cancelled T.toArrow := by
  obtain ⟨j,u,inj,hj⟩ := selected t fin onto
  obtain ⟨neg,supp⟩ := partRanks t hq
  obtain ⟨P,p,hp,eq,r,s⟩ := vertexCut T.chain neg supp j (fun i => (1,u i)) inj hj T.model
  refine ⟨P,p,hp,eq,r,?_,j,u,inj,fun i => ⟨hj i,s i⟩⟩
  intro i hi
  change P.b i = 0
  have := P.ranks i
  have := neg i hi
  omega

lemma negative {U : Arrow G} (h : Cancelled U) (i : ℤ) (hi : i < 0) :
    Subsingleton (homology U.ker i) := by
  obtain ⟨P,p,hp,_,_,neg,_⟩ := h
  apply pullVanish p hp
  have : IsEmpty (Fin (P.quotient.r i)) := by rw [neg i hi]; infer_instance
  infer_instance

open IndexGeometry.GEO12 NormalMapSpec CoreSpec TubeAdaptedSpec
variable {N : Manifold} {m k : ℕ} {a : Fin m → Tube N (k+1) (k+1)}
  {A : Adapted a} {B : Subcomplex Y} {g' : C(N,Y)}

theorem bothCancel (L : Models A Q B b g') (y : Fin m → Y)
    (hy : Q.carrier = range y) (hq : Q.carrier ⊆ skeleton Y 0)
    (hg : ∀ i z, g' (attach (a i) z) = y i) :
    letI := A.pair.cw
    Cancelled L.data.u.toArrow ∧ Cancelled L.data.s.toArrow := by
  letI := A.pair.cw
  have fin : Q.carrier.Finite := hy.symm ▸ finite_range y
  obtain ⟨z⟩ : Nonempty (CoreSpec.Sphere (k+1)) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  have h (i w) : L.h (attach (a i) w) = y i :=
    (L.H.apply_one _).symm.trans ((L.fixed 1 i w).trans (hg i w))
  refine ⟨partCancel L.data.tubes fin ?_ hq,partCancel L.data.seam fin ?_ hq⟩
  · rw [hy,A.tube_eq]
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨(i,z,center _),rfl⟩,h i (z,center _)⟩
  · rw [hy,A.seam_eq]
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨(i,z,z),rfl⟩,h i (z,rim z)⟩

open P202Specs.SingularChains HomologicalComplex
open P202.Homology.CellularDegrees.PositiveComparison

theorem orientedSphere (k : ℕ) (hk : 0 < k) :
    let S := nonnegative ℤ ℤ (spherePair k)
    ∃ (z : S.cycles k) (o : ℤ ≃ₗ[ℤ] S.homology k), S.homologyπ k z = o 1 := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
  let P := spherePair (n+1)
  let S := nonnegative ℤ ℤ P
  obtain ⟨e⟩ := (P202.SpheresDisks.sphereHomology ℤ ℤ (n+1) (n+1)).1 rfl
  have hi := reducedToOrdinary_homology_isIso ℤ ℤ P.space n
  have : IsEmpty P.sub := ⟨fun x => x.property⟩
  have hp := P202.Homology.emptySubspace_projection_isIso ℤ ℤ P
  let a := asIso (homologyMap (reducedToOrdinary ℤ ℤ P.space) ((n+1 : ℕ) : ℤ))
  let b := (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℤ)
    ((n+1 : ℕ) : ℤ)).mapIso (asIso (P202Specs.RelativeSingularChains.projection
      (ordinaryFunctor ℤ ℤ) P))
  let c := P202.Homology.CoefficientExtension.ordinaryRelativeHomologyIso ℤ ℤ P (n+1)
  let o : ℤ ≃ₗ[ℤ] S.homology (n+1) := e.symm.trans (a ≪≫ b ≪≫ c).toLinearEquiv
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (S.homologyπ (n+1))).mp inferInstance (o 1)
  exact ⟨z,o,hz⟩

lemma geometricClosed (U : Marked N b) (h : C(N,Y)) (c : Fin m → U.src.V k)
    (hc : Geometric A ω h U c) (hk : 0 < k) (i : Fin m) :
    out U.src k (c i) = 0 := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
  letI := A.pair.cw
  letI := subcomplexCWStructure A.U
  obtain ⟨l,cw,P,e,_,hc⟩ := hc
  obtain ⟨w,v,hv,z,o,_,_,eq⟩ := hc i
  let S := nonnegative ℤ ℤ (spherePair (n+1))
  let F : spherePair (n+1) ⟶ total P.B := ⟨TopCat.ofHom v,hv⟩
  let J := (relativeFunctor (chainFunctor ℤ ℤ)).map F ≫ P.cmp.e.inv
  let x := J.f (n+1) (S.iCycles (n+1) z)
  have he : c i = Transport.coord e (n+1) x := funext eq
  have hx : boundary P.B ℤ ℤ n x = 0 := by
    have hh : S.iCycles (n+1) ≫ J.f (n+1) ≫ (CCell P.B).d (n+1) n = 0 := by
      erw [J.comm,← Category.assoc,S.iCycles_d,Limits.zero_comp]
    simp only [CCell,JointTopology.CellChains.complex,ChainComplex.of_d] at hh
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hh) z
  rw [he]
  apply (out_zero U.src n _).mpr
  rw [Transport.coordBoundary,hx,map_zero]


lemma sourceFrame (t : Part ω g W Q T) :
    letI := subcomplexCWStructure W
    let p := g.comp (TubeModelsSpec.inc W)
    let B := emptySubcomplex W
    ∃ (l : Choices p b B) (_ : CWStructure (DeckSpec.Space p b))
      (P : Frame p b B ω l) (e : Enumeration P T.src),
      ∀ n j z, T.source n j z = (TubeModelsSpec.inc W (characteristic W n (e.index n j).val z),
        ((l n (e.index n j)).val z).val.2) := by
  letI := subcomplexCWStructure W
  letI := subcomplexCWStructure Q
  obtain ⟨f,hf,_,_,l,r,cw,cw',P,R,e,d,a,ha,hrow,lab,_⟩ := t
  have hp : g.comp (TubeModelsSpec.inc W) = (TubeModelsSpec.inc Q).comp f := ContinuousMap.ext fun x => (hf x).symm
  dsimp only
  rw [hp]
  exact ⟨l,cw,P,e,lab⟩

set_option maxHeartbeats 4500000 in
theorem centerCycles [ConnectedSpace Y] (L : Models A Q B b g') (hk : 0 < k)
    (hq : Q.carrier ⊆ skeleton Y 0) (y : Fin m → Y)
    (hg : ∀ i z, g' (attach (a i) z) = y i) :
    letI := A.pair.cw
    ∃ c : Fin m → L.data.u.src.V k, Geometric A L.data.ω L.h L.data.u c ∧
      (∀ i, out L.data.u.src k (c i) = 0) ∧ (∀ i, L.data.u.chain.app k (c i) = 0) := by
  letI := A.pair.cw
  letI := subcomplexCWStructure A.U
  let := (IndexGeometry.TOP08.Covering.cw Y).2.1
  let p := L.h.comp (TubeModelsSpec.inc A.U)
  obtain ⟨l,cw,P,e,lab⟩ := sourceFrame L.data.tubes
  obtain ⟨z,o,hz⟩ := orientedSphere k hk
  let w (i : Fin m) : HCover.Spec.Total b :=
    SubgroupCover.mkClass ⊥ ((.mk (PathConnectedSpace.somePath b (y i))) : PathClass b (y i))
  have mem (i : Fin m) (x : CoreSpec.Sphere (k+1)) : attach (a i) (x,CoreSpec.center (k+1)) ∈ A.U.carrier := by
    rw [A.tube_eq]
    exact ⟨(i,x,CoreSpec.center (k+1)),rfl⟩
  let d (i : Fin m) : C(CoreSpec.Sphere (k+1),A.U) :=
    ⟨fun x => ⟨attach (a i) (x,CoreSpec.center (k+1)),mem i x⟩,
      ((a i).embedded.continuous.comp (continuous_id.prodMk (continuous_const (y := CoreSpec.center (k+1))))).subtype_mk (mem i)⟩
  have hd (i x) : p (d i x) = SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Y b)) (w i) :=
    (L.H.apply_one (attach (a i) (x,CoreSpec.center (k+1)))).symm.trans ((L.fixed 1 i (x,CoreSpec.center (k+1))).trans (hg i (x,CoreSpec.center (k+1))))
  let v (i : Fin m) : C(CoreSpec.Sphere (k+1),DeckSpec.Space p b) :=
    ⟨fun x => ⟨(d i x,w i),hd i x⟩,((d i).continuous.prodMk (continuous_const (y := w i))).subtype_mk _⟩
  let F (i : Fin m) : spherePair k ⟶ total P.B := ⟨TopCat.ofHom (v i),fun _ h => h.elim⟩
  let S := nonnegative ℤ ℤ (spherePair k)
  let c (i : Fin m) := Transport.coord e k (P.cmp.e.inv.f k
    (((relativeFunctor (chainFunctor ℤ ℤ)).map (F i)).f k (S.iCycles k z)))
  have hc : Geometric A L.data.ω L.h L.data.u c :=
    ⟨l,cw,P,e,lab,fun i => ⟨w i,v i,fun _ h => h.elim,z,o,fun _ => rfl,hz,fun _ => rfl⟩⟩
  exact ⟨c,hc,geometricClosed _ _ _ hc hk,fun i => partKilled L.data.tubes hq k (by omega) (c i)⟩

theorem coordinates (A : Adapted a)
    (inj : Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2)) :
    letI := A.pair.cw
    ∃ (u : (Fin m × Face (k+1) (k+1)) ≃ₜ A.U)
      (s : (Fin m × CoreSpec.Sphere (k+1) × CoreSpec.Sphere (k+1)) ≃ₜ A.S),
      (∀ i x z, (u (i,x,z)).val = attach (a i) (x,z)) ∧
      ∀ i x z, (s (i,x,z)).val = attach (a i) (x,rim z) := by
  letI := A.pair.cw
  let j (z : Fin m × Face (k+1) (k+1)) := attach (a z.1) z.2
  have cj : Continuous j := continuous_prod_of_discrete_left.mpr fun i => (a i).embedded.continuous
  let r (z : Fin m × CoreSpec.Sphere (k+1) × CoreSpec.Sphere (k+1)) :=
    (z.1,z.2.1,rim z.2.2)
  have cr : Continuous r := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).subtype_mk _))
  have ir : Function.Injective r := by
    rintro ⟨i,x,z⟩ ⟨i',x',z'⟩ h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    have : z = z' := Subtype.ext (congrArg (fun t : CoreSpec.Disk (k+1) => t.val) h)
    cases this
    rfl
  let u := (cj.isClosedEmbedding inj).isEmbedding.toHomeomorph
  let s := ((cj.comp cr).isClosedEmbedding (inj.comp ir)).isEmbedding.toHomeomorph
  exact ⟨u.trans (Homeomorph.setCongr A.tube_eq.symm),
    s.trans (Homeomorph.setCongr A.seam_eq.symm),fun _ _ _ => rfl,fun _ _ _ => rfl⟩

lemma simpleOfProjection {E : Chains G} (p : SimpleMaps.Map C D) (f : SimpleMaps.Map E C)
    (hp : torsion p 0) (h : torsion (SimpleMaps.comp p f) 0) : torsion f 0 := by
  obtain ⟨q,hq,hq'⟩ := (torsionExistsIff p).mp ⟨0,hp⟩
  have ht := chainCompositionProof _ _ _ _ h (chainInverseProof _ _ hq hq' hp)
  rw [zero_add] at ht
  apply (chainHomotopyProof _ f _ 0).mp ht
  obtain ⟨s,hs⟩ := hq
  refine ⟨fun i => s i ∘ₗ f.app i,?_⟩
  intro i x
  simpa only [SimpleMaps.comp,identity,LinearMap.id_apply,LinearMap.comp_apply,f.comm]
    using hs i (f.app (i+1) x)

/-- An arbitrary family of closed chains defines the comparison from
a complex with exactly one basis element per tube, all in degree k. -/
lemma concentrated (K : Chains G) (m : ℕ) (j : ℤ) (x : Fin m → K.V j)
    (hx : ∀ i, out K j (x i) = 0) :
    ∃ (E : Chains G) (f : SimpleMaps.Map E K) (e : Fin m ≃ Fin (E.r j)),
      (∀ i, i ≠ j → E.r i = 0) ∧ (∀ i, E.d i = 0) ∧
      ∀ i, f.app j (Pi.single (e i) 1) = x i := by
  let E : Chains G := {
    r := fun i => if i = j then m else 0
    bounded := ⟨j,j,fun i hi => ite_eq_right (by omega)⟩
    d := fun _ => 0
    dd := fun _ _ => rfl }
  let e : Fin m ≃ Fin (E.r j) := finCongr (by simp [E])
  let X : E.V j →ₗ[ℤ[G]] K.V j :=
    ∑ i, (LinearMap.proj (e i) : E.V j →ₗ[ℤ[G]] ℤ[G]).smulRight (x i)
  have basis (i) : X (Pi.single (e i) 1) = x i := by
    simp [X,LinearMap.sum_apply,Pi.single_apply,ite_smul]
  have closed (v) : out K j (X v) = 0 := by
    simp [X,LinearMap.sum_apply,map_sum,hx]
  have app (i : ℤ) : ∃ a : E.V i →ₗ[ℤ[G]] K.V i,
      (∀ v, out K i (a v) = 0) ∧ (∀ h : i = j, h ▸ a = X) := by
    by_cases hi : i = j
    · subst i; exact ⟨X,closed,fun _ => rfl⟩
    · exact ⟨0,by simp,fun h => (hi h).elim⟩
  choose a ha he using app
  let f : SimpleMaps.Map E K := {
    app := a
    comm := by
      intro i v
      rw [(out_zero K i _).mp (ha (i+1) v)]
      exact (map_zero (a i)).symm }
  refine ⟨E,f,e,fun i hi => ite_eq_right hi,fun _ => rfl,fun i => ?_⟩
  have eq : a j = X := he j rfl
  change a j _ = _
  rw [eq,basis]


def CenterMap (U : Arrow G) (k : ℕ) (c : Fin m → U.src.V k)
    {D : Chains G} (f : SimpleMaps.Map D U.ker) : Prop :=
  ∃ e : Fin m ≃ Fin (D.r k), (∀ n, n ≠ (k : ℤ) → D.r n = 0) ∧ (∀ n, D.d n = 0) ∧
    ∀ i, f.app k (Pi.single (e i) 1) = U.model.e k (0,c i)

lemma liftCycle (U : Arrow G) (j : ℤ) (x : U.src.V j)
    (hx : out U.src j x = 0) (hf : U.chain.app j x = 0) :
    out U.ker j (U.model.e j (0,x)) = 0 := by
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, j = i+1 := ⟨j-1,by omega⟩
  rw [out_zero,U.model.bd,(out_zero _ _ _).mp hx,hf,map_zero,zero_add,neg_zero]
  exact map_zero _

theorem centerMap [ConnectedSpace Y] (L : Models A Q B b g') (hk : 0 < k)
    (hq : Q.carrier ⊆ skeleton Y 0) (y : Fin m → Y)
    (hg : ∀ i z, g' (attach (a i) z) = y i) :
    letI := A.pair.cw
    let U := L.data.u
    ∃ (c : Fin m → U.src.V k) (D : Chains (Pi1 Y b)) (f : SimpleMaps.Map D U.ker),
      Geometric A L.data.ω L.h U c ∧ CenterMap U.toArrow k c f ∧
      (torsion f 0 → Nonempty (Centers A L.data.ω L.h U)) := by
  letI := A.pair.cw
  obtain ⟨c,hc,hz,hf⟩ := centerCycles L hk hq y hg
  let U := L.data.u
  obtain ⟨D,f,e,hs,hd,hb⟩ := concentrated U.ker m k
    (fun i => U.model.e k (0,c i)) (fun i => liftCycle U.toArrow k _ (hz i) (hf i))
  exact ⟨c,D,f,hc,⟨e,hs,hd,hb⟩,fun ht => ⟨⟨c,hz,hf,hc,⟨D,f,e,hs,hd,hb,ht⟩⟩⟩⟩

section Low
open P202.Homology.CellLocalization P202.Topology.MappingCylinder
open scoped unitInterval

lemma lowFiber {U : Arrow G} (j : ℤ) (ht : U.dst.r (j+1+1) = 0)
    (v : SimpleMaps.Map U.src U.src) (s : SimpleMaps.Map U.dst U.src)
    (hv : SimpleMaps.Homotopic v (identity U.src))
    (he : ∀ x, v.app (j+1) x = s.app (j+1) (U.chain.app (j+1) x)) :
    Subsingleton (homology U.ker (j+1)) := by
  have : IsEmpty (Fin (U.dst.r (j+1+1))) := by rw [ht]; infer_instance
  obtain ⟨h,hh⟩ := hv
  apply (vanishes_iff _ _).mpr
  intro z hz
  obtain ⟨⟨y,x⟩,rfl⟩ := (U.model.e (j+1)).surjective z
  rw [Subsingleton.elim y 0] at hz ⊢
  rw [U.model.bd,← (U.model.e j).map_zero] at hz
  have H := (U.model.e j).injective hz
  have hx : U.src.d j x = 0 := congrArg Prod.snd H
  have hf : U.chain.app (j+1) x = 0 := by
    simpa using congrArg Prod.fst H
  have hb : x = U.src.d (j+1) (h (j+1) x) := by
    simpa [identity,he,hf,hx] using hh j x
  refine ⟨U.model.e (j+1+1) (0,h (j+1) x),?_⟩
  rw [U.model.bd,← hb]
  exact congrArg (U.model.e (j+1)) (Prod.ext (Subsingleton.elim _ _) rfl)

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [CWStructure X]
  [CWStructure Z]

def Compression (f : C(X,Z)) (k : ℕ) : Prop :=
  ∃ (s : C(Z,X)) (v : C(X,X)), IsCellular s ∧ IsCellular v ∧
    (∀ z, f (s z) = z) ∧ (∀ x ∈ skeletonLT X k, v x = s (f x)) ∧
    Nonempty (v.Homotopy (ContinuousMap.id X))

open private liftMap skeletal from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks
open SimpleMaps.Transport

lemma lowComparison [Finite Z] {f : C(X,Z)} {q : C(Z,Y)}
    {l : Choices (q.comp f) b (emptySubcomplex X)} {r : Choices q b (emptySubcomplex Z)}
    [CWStructure (DeckSpec.Space (q.comp f) b)] [CWStructure (DeckSpec.Space q b)]
    (P : Frame (q.comp f) b (emptySubcomplex X) ω l)
    (R : Frame q b (emptySubcomplex Z) ω r)
    {U V : Chains (Pi1 Y b)} (e : Enumeration P U) (d : Enumeration R V)
    (a : SimpleMaps.Map U V)
    (F : CellularMap (DeckSpec.Space (q.comp f) b) (DeckSpec.Space q b))
    (h : MapsTo F.map P.B.carrier R.B.carrier)
    (hF : ∀ x, (F.map x).val = (f x.val.1,x.val.2))
    (ha : Realizes e d a F h) (hc : Compression f k) :
    ∃ (u : SimpleMaps.Map U U) (t : SimpleMaps.Map V U),
      SimpleMaps.Homotopic u (identity U) ∧
      ∀ n : ℕ, n < k → ∀ x, u.app n x = t.app n (a.app n x) := by
  obtain ⟨s,v,hs,hv,sec,eq,⟨H⟩⟩ := hc
  have stays (τ : I) (x : X) : f (H (τ,x)) = f x := by
    let g : I → Z := fun t => f (H (t,x))
    have cg : Continuous g := f.continuous.comp (H.continuous.comp
      (continuous_id.prodMk continuous_const))
    exact ((isPreconnected_range cg).subsingleton (mem_range_self τ) (mem_range_self 1)).trans
      (congrArg f (H.apply_one x))
  have fv (x) : f (v x) = f x := (congrArg f (H.apply_zero x)).symm.trans (stays 0 x)
  let S := liftMap R P s (fun z => congrArg q (sec z))
    (fun _ _ hx => Cells.cellular_skeletonLT s hs hx)
  let W := liftMap P P v (fun x => congrArg q (fv x))
    (fun _ _ hx => Cells.cellular_skeletonLT v hv hx)
  have pe : P.B.carrier = ∅ := by rw [P.carrier,emptySubcomplex_carrier,preimage_empty]
  have re : R.B.carrier = ∅ := by rw [R.carrier,emptySubcomplex_carrier,preimage_empty]
  have hS : MapsTo S.map R.B.carrier P.B.carrier := by simp [re,pe]
  have hW : MapsTo W.map P.B.carrier P.B.carrier := by simp [pe]
  obtain ⟨u,hu⟩ := realize e e W hW (fun _ _ => rfl)
  obtain ⟨t,ht⟩ := realize d e S hS (fun _ _ => rfl)
  have ht' := realizeComp e d e ha ht
  refine ⟨u,t,?_,?_⟩
  · let p := q.comp f
    let J : C(I × DeckSpec.Space p b,DeckSpec.Space p b) :=
      ⟨fun z => ⟨(H (z.1,z.2.val.1),z.2.val.2),
        (congrArg q (stays z.1 z.2.val.1)).trans z.2.property⟩,
        ((H.continuous.comp (continuous_fst.prodMk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    let idP := CellularMap.id (DeckSpec.Space p b)
    have hi : MapsTo idP.map P.B.carrier P.B.carrier := fun _ hx => hx
    have hid : Realizes e e (identity U) idP hi := by
      intro n x
      have eqI : onLayer P.B P.B idP hi n = 𝟙 _ :=
        PairMap.ext _ _ (by ext; rfl)
      unfold layerPush
      rw [eqI,CategoryTheory.Functor.map_id]
      rfl
    let L : P202Specs.PrismHomotopy.PairHomotopy (onTotal P.B P.B W hW)
        (onTotal P.B P.B idP hi) :=
      ⟨⟨J,fun x => Subtype.ext (Prod.ext (H.apply_zero x.val.1) rfl),
        fun x => Subtype.ext (Prod.ext (H.apply_one x.val.1) rfl)⟩,by
        intro _ x
        have hx : x.val ∈ P.B.carrier := x.property
        rw [pe] at hx
        exact hx.elim⟩
    apply realizeHomotopy e e hu hid L
    intro g τ x
    rw [P.acts,P.acts]
    rfl
  · intro n hn x
    obtain ⟨z,rfl⟩ := (coord e n).surjective x
    have same : onLayer P.B P.B W hW n = onLayer P.B P.B (S.comp F) (hS.comp h) n := by
      apply PairMap.ext
      ext x
      apply Subtype.ext
      have hx : x.val ∈ stage P.B (n+1) := x.property
      have hx' : x.val ∈ skeletonLT (DeckSpec.Space (q.comp f) b) (n+1) := by
        simpa [stage,pe] using hx
      have hh := eq x.val.val.1 (skeletonLT_mono hn ((skeletal P _ _).mp hx'))
      change W.map x.val = S.map (F.map x.val)
      apply Subtype.ext
      change (v x.val.val.1,x.val.val.2) = (s (F.map x.val).val.1,(F.map x.val).val.2)
      rw [hF,hh]
    change _ = (SimpleMaps.comp t a).app n _
    rw [hu,ht']
    unfold layerPush
    rw [same]

def Shrinks (X : Type) [TopologicalSpace X] [CWStructure X] (k : ℕ)
    (D : Type) [TopologicalSpace D] : Prop :=
  ∀ g : C(X,D), ∃ p : D, ∃ h : C(X,D), Nonempty (g.Homotopy h) ∧
    ∀ x ∈ skeletonLT X k, h x = p

lemma sphereShrinks (X : Type) [TopologicalSpace X] [CWStructure X] (hk : 0 < k) :
    Shrinks X k (CoreSpec.Sphere (k+1)) := by
  obtain ⟨p,⟨cw,v,e,_,_,_,_,_,sk⟩,_⟩ := HSphereConn.sphere k hk
  intro g
  obtain ⟨h,hh,⟨H⟩⟩ := cellularApproximation (emptySubcomplex X) g
    (by intro _ x hx; simpa using hx.1)
  refine ⟨p,h,⟨H.toHomotopy⟩,?_⟩
  intro x hx
  obtain ⟨n,hn,c⟩ := mem_iUnion₂.mp hx
  have hy := hh n (mem_iUnion₂.mpr ⟨n,le_rfl,c⟩ : x ∈ skeleton X n)
  rw [sk n hn] at hy
  exact hy

lemma diskShrinks (X : Type) [TopologicalSpace X] [CWStructure X] (k : ℕ) :
    Shrinks X k (CoreSpec.Disk (k+1)) := by
  let D := CoreSpec.Disk (k+1)
  have : ContractibleSpace D := (convex_closedBall (0 : CoreSpec.E (k+1)) (1 : ℝ)).contractibleSpace
    ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  intro g
  obtain ⟨p,hp⟩ := (id_nullhomotopic D).comp_left g
  exact ⟨p,ContinuousMap.const _ p,hp,fun _ _ => rfl⟩

lemma compressSection [Finite Z] (f : C(X,Z)) (hf : IsCellular f)
    (s : C(Z,X)) (hs : ∀ z, f (s z) = z)
    (h : C(X,X)) (H : (ContinuousMap.id X).Homotopy h)
    (he : ∀ x ∈ skeletonLT X k, h x = s (f x)) : Compression f k := by
  obtain ⟨a,ha,⟨L⟩⟩ := cellularApproximation (emptySubcomplex Z) s
    (by intro _ x hx; simpa using hx.1)
  have fa (z) : f (a z) = z := by
    let v : I → Z := fun t => f (L (t,z))
    have hv : Continuous v := f.continuous.comp (L.continuous.comp
      (continuous_id.prodMk continuous_const))
    have eq : v 1 = v 0 := (isPreconnected_range hv).subsingleton
      (mem_range_self 1) (mem_range_self 0)
    change f (L (1,z)) = f (L (0,z)) at eq
    rwa [L.apply_one,L.apply_zero,hs] at eq
  let D := skeletalSubcomplex X k
  let i := TubeModelsSpec.inc D
  have sk : D.carrier = skeletonLT X k := skeletalSubcomplex_carrier X k
  have eq : (s.comp f).comp i = h.comp i := ContinuousMap.ext fun x =>
    (he x.val (sk ▸ x.property)).symm
  let J : (h.comp i).Homotopy ((a.comp f).comp i) :=
    (L.toHomotopy.compContinuousMap (f.comp i)).cast eq rfl
  obtain ⟨g,G,hg⟩ := cwHomotopyExtension X X D h ((a.comp f).comp i) J
  have ga (x : X) (hx : x ∈ D.carrier) : g x = a (f x) :=
    (G.apply_one _).symm.trans ((hg 1 ⟨x,hx⟩).trans (J.apply_one _))
  have hon : IsCellularOn g D := by
    intro n x hx
    rw [ga x hx.1]
    exact ha n (hf n hx.2)
  obtain ⟨v,hv,⟨V⟩⟩ := cellularApproximation D g hon
  refine ⟨a,v,ha,hv,fa,?_,⟨((H.trans G).trans V.toHomotopy).symm⟩⟩
  intro x hx
  have hx' : x ∈ D.carrier := sk.symm ▸ hx
  exact (V.apply_one _).symm.trans ((V.eq_fst 1 hx').trans (ga x hx'))

lemma compressProduct [Finite Z] {E J : Type} [TopologicalSpace E] [TopologicalSpace J]
    (f : C(X,Z)) (hf : IsCellular f) (e : (Z × E × J) ≃ₜ X)
    (ef : ∀ z x y, f (e (z,x,y)) = z) (hE : Shrinks X k E) (hJ : Shrinks X k J) :
    Compression f k := by
  let d : C(X,E) := ⟨fun x => (e.symm x).2.1,continuous_fst.comp (continuous_snd.comp e.symm.continuous)⟩
  let r : C(X,J) := ⟨fun x => (e.symm x).2.2,continuous_snd.comp (continuous_snd.comp e.symm.continuous)⟩
  obtain ⟨p,u,⟨U⟩,hu⟩ := hE d
  obtain ⟨q,v,⟨V⟩,hv⟩ := hJ r
  let s : C(Z,X) := ⟨fun z => e (z,p,q),e.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let h : C(X,X) := ⟨fun x => e (f x,u x,v x),
    e.continuous.comp (f.continuous.prodMk (u.continuous.prodMk v.continuous))⟩
  have fe (x) : f x = (e.symm x).1 := by
    obtain ⟨⟨z,x,y⟩,rfl⟩ := e.surjective x
    rw [e.symm_apply_apply,ef]
  let H : (ContinuousMap.id X).Homotopy h :=
    ⟨⟨fun z => e (f z.2,U z,V z),e.continuous.comp
      ((f.continuous.comp continuous_snd).prodMk (U.continuous.prodMk V.continuous))⟩,by
        intro x
        change e (f x,U (0,x),V (0,x)) = x
        rw [U.apply_zero,V.apply_zero,fe]
        exact e.apply_symm_apply x,by
        intro x
        change e (f x,U (1,x),V (1,x)) = e (f x,u x,v x)
        rw [U.apply_one,V.apply_one]⟩
  apply compressSection f hf s (fun z => ef z p q) h H
  intro x hx
  change e (f x,u x,v x) = e (f x,p,q)
  rw [hu x hx,hv x hx]


lemma productVanish (t : Part ω g W Q T) (y : Fin m → Y) (inj : Function.Injective y)
    (hy : Q.carrier = range y) (hq : Q.carrier ⊆ skeleton Y 0)
    {E J : Type} [TopologicalSpace E] [TopologicalSpace J]
    (u : (Fin m × E × J) ≃ₜ W) (hu : ∀ i x z, g (u (i,x,z)).val = y i)
    (hE : letI := subcomplexCWStructure W; Shrinks W k E)
    (hJ : letI := subcomplexCWStructure W; Shrinks W k J)
    (hc : Cancelled T.toArrow) (i : ℤ) (hi : i < k) :
    Subsingleton (KernelGeneratorsSpec.homology T.ker i) := by
  by_cases hn : i < 0
  · exact negative hc i hn
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat,by omega⟩
  have supp := (partRanks t hq).2
  letI := subcomplexCWStructure W
  letI := subcomplexCWStructure Q
  have : Finite Q := (show Q.carrier.Finite by rw [hy]; exact finite_range _)
  obtain ⟨f,hf,hcell,_,l,r,cw,cw',P,R,e,d,a,⟨⟨F,h,hF,hm⟩,_⟩,hrow,_⟩ := t
  let ι := (Equiv.ofInjective y inj).trans (Homeomorph.setCongr hy.symm).toEquiv
  let j : Q ≃ₜ Fin m := ⟨ι.symm,continuous_of_discreteTopology,continuous_of_discreteTopology⟩
  let w := (j.prodCongr (Homeomorph.refl (E × J))).trans u
  have hw (z : Q) (x : E) (v : J) : f (w (z,x,v)) = z := by
    apply Subtype.ext
    rw [hf]
    exact (hu (ι.symm z) x v).trans (congrArg Subtype.val (ι.apply_symm_apply z))
  have comp := compressProduct f hcell w hw hE hJ
  have hr := realizeEntries e d T.chain a F h hm hrow
  obtain ⟨v,s,H,eq⟩ := lowComparison P R e d T.chain F h hF hr comp
  have helper (j : ℤ) (hj : j+1 = n) : Subsingleton (KernelGeneratorsSpec.homology T.ker (j+1)) := by
    apply lowFiber (U := T.toArrow) j (supp _ (by omega)) v s H
    rw [hj]
    exact eq n (by omega)
  simpa using helper (n-1) (by omega)

theorem low (L : Models A Q B b g') (hk : 0 < k)
    (inj : Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2))
    (y : Fin m → Y) (iy : Function.Injective y)
    (hy : Q.carrier = range y) (hq : Q.carrier ⊆ skeleton Y 0)
    (hg : ∀ i z, g' (attach (a i) z) = y i) :
    letI := A.pair.cw
    (∀ i : ℤ, i < k → Subsingleton (KernelGeneratorsSpec.homology L.data.u.ker i)) ∧
    (∀ i : ℤ, i < k → Subsingleton (KernelGeneratorsSpec.homology L.data.s.ker i)) := by
  letI := A.pair.cw
  obtain ⟨cu,cs⟩ := bothCancel L y hy hq hg
  obtain ⟨u,s,hu,hs⟩ := coordinates A inj
  have h (i w) : L.h (attach (a i) w) = y i :=
    (L.H.apply_one _).symm.trans ((L.fixed 1 i w).trans (hg i w))
  constructor
  · letI := subcomplexCWStructure A.U
    exact productVanish L.data.tubes y iy hy hq u (fun i x z => by rw [hu,h])
      (sphereShrinks _ hk) (diskShrinks _ k) cu
  · letI := subcomplexCWStructure A.S
    exact productVanish L.data.seam y iy hy hq s (fun i x z => by rw [hs,h])
      (sphereShrinks _ hk) (sphereShrinks _ hk) cs

end Low

section Simple
open P202.Topology.MappingCylinder SimpleMaps.Transport SimpleMaps.GeometryRows
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Z] [Finite (Σ n, Cell X n)] [Finite (Σ n, Cell Z n)]
    (f : ContinuousMap.HomotopyEquiv X Z) (hf : IsCellular f.toFun)

include hf in
set_option maxHeartbeats 3500000 in
lemma cylinderValue [ConnectedSpace Y] (p : C(Z,Y)) (b : Y) :
    ∃ (C D : Chains (Pi1 Y b)) (a : SimpleMaps.Map C D) (w : Wh (Pi1 Y b)),
      torsion a w ∧
      (letI := Cells.cwStructure f.toFun hf
       SimpleSpec.relative (bottomSubcomplex f.toFun hf) (p.comp (retract f.toFun)) b w) ∧
      ∃ (η : Orient) (l : Choices (p.comp f.toFun) b (emptySubcomplex X))
        (r : Choices p b (emptySubcomplex Z))
        (_ : CWStructure (DeckSpec.Space (p.comp f.toFun) b)) (_ : CWStructure (DeckSpec.Space p b))
        (P : Frame (p.comp f.toFun) b (emptySubcomplex X) η l)
        (R : Frame p b (emptySubcomplex Z) η r)
        (e : Enumeration P C) (d : Enumeration R D)
        (F : CellularMap (DeckSpec.Space (p.comp f.toFun) b) (DeckSpec.Space p b))
        (h : MapsTo F.map P.B.carrier R.B.carrier),
        Realizes e d a F h ∧ ∀ x, (F.map x).val = (f.toFun x.val.1,x.val.2) := by
  have hp := ((IndexGeometry.TOP08.Covering.cw Y).2.2.2 b).2.1.1
  obtain ⟨η,cones⟩ := DeckChains.coneCoordinates.{0}
  obtain ⟨cx,l,⟨P⟩⟩ := frameExists (p.comp f.toFun) b (emptySubcomplex X) hp η
  obtain ⟨cz,r,⟨R⟩⟩ := frameExists p b (emptySubcomplex Z) hp η
  obtain ⟨C,⟨e⟩⟩ := enumerate P
  obtain ⟨D,⟨d⟩⟩ := enumerate R
  obtain ⟨cw,s,Q,i,j,m,E₀,E,hm,_,_,_,_,b₀,bi,bj,d₀,ds⟩ :=
    cones f.toFun hf p b _ _ hp emptySubcomplex_carrier emptySubcomplex_carrier l r P R
  obtain ⟨a,ha⟩ := enumerateMap e d m hm.2
  obtain ⟨K,hK⟩ := Kernel.existsFiberProof a
  have rel : Relative f.toFun p b (emptySubcomplex X) (emptySubcomplex Z) a K :=
    ⟨hK,η,l,r,cx,cz,P,R,e,d,m,hm,ha⟩
  obtain ⟨w,hw,_⟩ := chainExistenceProof a (Kernel.ambientEquivalence f p b a rel hf)
  obtain ⟨F,h,hF,hm'⟩ := hm.1
  refine ⟨C,D,a,w,hw,?_,η,l,r,cx,cz,P,R,e,d,F,h,realizeEntries e d a m F h hm' ha,hF⟩
  obtain ⟨T,c,L,V,hv⟩ := hw
  letI := Cells.cwStructure f.toFun hf
  exact ⟨T,conePresents e d Q m a ha i j E₀ E b₀ bi bj d₀ ds c,L,V,hv⟩

include hf in
lemma liftedZero [ConnectedSpace Y] {p : C(Z,Y)} (b : Y)
    (s : C(Z,HCover.Spec.Total b))
    (hs : ∀ x, p x = SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Y b)) (s x))
    (w : Wh (Pi1 Y b))
    (hw : letI := Cells.cwStructure f.toFun hf
          SimpleSpec.relative (bottomSubcomplex f.toFun hf) (p.comp (retract f.toFun)) b w) :
    w = 0 := by
  obtain ⟨z,⟨cw,_⟩,conn⟩ := HSphereConn.sphere 2 (by decide)
  have := conn.2.1 (by decide)
  have := conn.2.2 0 (by decide) z
  have : Subsingleton (Pi1 _ z) := (higherPiOneEquiv z).surjective.subsingleton
  have := MatrixCriterion.trivialProof (Pi1 _ z)
  let q := ContinuousMap.const Z z
  obtain ⟨_,_,_,v,_,hv,_⟩ := cylinderValue f hf q z
  letI := Cells.cwStructure f.toFun hf
  let j := retract f.toFun
  let a : Over (q.comp j) (p.comp j) z b 1 := {
    map := ⟨fun x => ⟨(x.val.1,s (j x.val.1)),hs _⟩,by fun_prop⟩
    base := fun _ => rfl
    equiv := by
      intro g x
      apply Subtype.ext
      exact Prod.ext rfl (HCover.prepend_one _).symm }
  have hp := ((IndexGeometry.TOP08.Covering.cw Y).2.2.2 b).2.1.1
  have eq := relativeMap a hp hv hw
  rw [Subsingleton.elim v 0,map_zero] at eq
  exact eq.symm

include hf in
set_option maxHeartbeats 3500000 in
theorem simpleInFrame [ConnectedSpace Y] {p : C(Z,Y)} (b : Y)
    (s : C(Z,HCover.Spec.Total b))
    (hs : ∀ x, p x = SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Y b)) (s x))
    [cz : CWStructure (DeckSpec.Space p b)] {r : Choices p b (emptySubcomplex Z)}
    (R : Frame p b (emptySubcomplex Z) ω r) {D : Chains (Pi1 Y b)} (d : Enumeration R D) :
    ∃ (C : Chains (Pi1 Y b)) (a : SimpleMaps.Map C D) (η : Orient)
      (l : Choices (p.comp f.toFun) b (emptySubcomplex X))
      (_ : CWStructure (DeckSpec.Space (p.comp f.toFun) b))
      (P : Frame (p.comp f.toFun) b (emptySubcomplex X) η l)
      (e : Enumeration P C)
      (F : CellularMap (DeckSpec.Space (p.comp f.toFun) b) (DeckSpec.Space p b))
      (h : MapsTo F.map P.B.carrier R.B.carrier),
      torsion a 0 ∧ Realizes e d a F h ∧ ∀ x, (F.map x).val = (f.toFun x.val.1,x.val.2) := by
  obtain ⟨C,V,a,w,ha,hw,η,l,t,cx,cv,P,T,e,j,F,h,hF,eq⟩ := cylinderValue f hf p b
  obtain rfl := liftedZero f hf b s hs w hw
  let idp : Over p p b b (MonoidHom.id _) :=
    ⟨ContinuousMap.id _,fun _ => rfl,fun _ _ => rfl⟩
  have hp := ((IndexGeometry.TOP08.Covering.cw Y).2.2.2 b).2.1.1
  obtain ⟨u,hu,eu,wu,bu⟩ := @overMonomial Z Y _ _ _ _ _ b cv cz _ _ _ _ _ _ _ _ _ j d idp hp
  have simple := chainCompositionProof _ _ _ _ ha (monoTorsion _ eu wu bu)
  rw [zero_add] at simple
  have comp := @realizeComp X Z Y _ _ _ _ _ _ _ b cx cv _ _ _ _ _ _ _ _ _ _ e j
    Z _ _ _ cz _ _ _ _ _ d _ _ _ _ _ _ hF hu
  exact ⟨C,_,η,l,cx,P,e,_,_,simple,comp,eq⟩
end Simple

section Copies
open Topology
variable (m : ℕ) (X : Type) [TopologicalSpace X] [CWStructure X]

@[instance_reducible] def copies [Finite (Σ n, Cell X n)] : CWStructure (Fin m × X) := by
  classical
  letI : CellStructure (Fin m × X) :=
    ⟨fun n => Fin m × Cell X n,fun n c => ⟨fun z => (c.1,characteristic X n c.2 z),
      continuous_const.prodMk (characteristic X n c.2).continuous⟩⟩
  have all : (⋃ n, ⋃ c : Cell (Fin m × X) n, openCell (Fin m × X) n c) = univ := by
    apply eq_univ_of_forall
    rintro ⟨i,x⟩
    obtain ⟨n,c,z,hz⟩ := mem_iUnion₂.mp
      (show x ∈ ⋃ n, ⋃ c, openCell X n c by rw [CWStructure.cover]; trivial)
    exact mem_iUnion₂.mpr ⟨n,(i,c),z,Prod.ext rfl hz⟩
  have : Finite (Σ n, Cell (Fin m × X) n) := Finite.of_surjective
    (fun z : Fin m × (Σ n, Cell X n) => (⟨z.2.1,(z.1,z.2.2)⟩ : Σ n, Cell (Fin m × X) n))
    (by rintro ⟨n,i,c⟩; exact ⟨(i,⟨n,c⟩),rfl⟩)
  refine cwStructureOfWeak ?_ ?_ all ?_ ?_ ?_
  · rintro n ⟨i,c⟩
    exact (isEmbedding_prodMkRight i).comp (CWStructure.interior_embedding n c)
  · rintro ⟨n,i,c⟩ _ ⟨r,j,d⟩ _ ne
    apply disjoint_left.mpr
    rintro x ⟨z,rfl⟩ ⟨w,hw⟩
    change (j,interiorMap X r d w) = (i,interiorMap X n c z) at hw
    obtain ⟨rfl,he⟩ := Prod.mk.inj hw
    have eq : (⟨r,d⟩ : Σ l, Cell X l) = ⟨n,c⟩ :=
      CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _
        ⟨w,he⟩ ⟨z,rfl⟩
    cases eq
    exact ne rfl
  · rintro n ⟨i,c⟩ z _
    obtain ⟨l,hl,h⟩ := mem_iUnion₂.mp (CWStructure.boundary_lands n c (mem_univ z))
    obtain ⟨d,w,hw⟩ := mem_iUnion.mp h
    exact mem_iUnion₂.mpr ⟨l,hl,mem_iUnion.mpr ⟨(i,d),w,Prod.ext rfl hw⟩⟩
  · intro n c
    letI := Fintype.ofFinite (Σ n, Cell (Fin m × X) n)
    refine ⟨Finset.univ,fun x _ => ?_⟩
    obtain ⟨l,d,hd⟩ := mem_iUnion₂.mp (show x ∈ ⋃ n, ⋃ c, openCell (Fin m × X) n c by rw [all]; trivial)
    exact mem_iUnion₂.mpr ⟨⟨l,d⟩,Finset.mem_univ _,hd⟩
  · intro D
    refine ⟨fun h n c => h.preimage (characteristic _ n c).continuous,fun h => ?_⟩
    have hc (i : Fin m) : IsClosed (Prod.mk i ⁻¹' D : Set X) :=
      (CWStructure.weak_topology _).mpr fun n c => h n (i,c)
    have eq : D = ⋃ i : Fin m, ({i} : Set (Fin m)) ×ˢ (Prod.mk i ⁻¹' D : Set X) := by
      ext ⟨i,x⟩
      simp
    rw [eq]
    exact isClosed_iUnion_of_finite fun i => isClosed_singleton.prod (hc i)

lemma copiesFinite [Finite (Σ n, Cell X n)] :
    letI := copies m X
    Finite (Σ n, Cell (Fin m × X) n) := by
  letI := copies m X
  exact Finite.of_surjective
    (fun z : Fin m × (Σ n, Cell X n) => (⟨z.2.1,(z.1,z.2.2)⟩ : Σ n, Cell (Fin m × X) n))
    (by rintro ⟨n,i,c⟩; exact ⟨(i,⟨n,c⟩),rfl⟩)

lemma sparseFinite (k : ℕ) (v : Cell X 0) (hv : ∀ c : Cell X 0, c = v)
    (e : Unit ≃ Cell X k) (empty : ∀ n, n ≠ 0 → n ≠ k → IsEmpty (Cell X n)) :
    Finite (Σ n, Cell X n) := by
  let f : Bool → Σ n, Cell X n := fun b => if b then ⟨0,v⟩ else ⟨k,e ()⟩
  apply Finite.of_surjective f
  rintro ⟨n,c⟩
  by_cases h : n = 0
  · subst n; rw [hv c]; exact ⟨true,rfl⟩
  by_cases l : n = k
  · subst n
    obtain ⟨⟨⟩,rfl⟩ := e.surjective c
    exact ⟨false,rfl⟩
  exact (empty n h l).false c |>.elim
end Copies

section Minimal
open SimpleMaps.Transport
open scoped unitInterval

abbrev Middle (m k : ℕ) := Fin m × CoreSpec.Sphere (k+1)

def zeroSection (m k : ℕ) : C(Middle m k,Fin m × Face (k+1) (k+1)) :=
  ⟨fun z => (z.1,z.2,CoreSpec.center (k+1)),by fun_prop⟩

set_option synthInstance.maxHeartbeats 120000 in
def diskEquiv (m k : ℕ) : ContinuousMap.HomotopyEquiv (Middle m k)
    (Fin m × Face (k+1) (k+1)) where
  toFun := zeroSection m k
  invFun := ⟨fun z => (z.1,z.2.1),by fun_prop⟩
  left_inv := .refl _
  right_inv := by
    have h (t : I) (v : CoreSpec.Disk (k+1)) :
        t.val • v.val ∈ Metric.closedBall (0 : CoreSpec.E (k+1)) 1 := by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg t.property.1]
      exact mul_le_one₀ t.property.2 (norm_nonneg _) (by simpa only [Metric.mem_closedBall,dist_zero_right] using v.property)
    refine ⟨⟨⟨fun z => (z.2.1,z.2.2.1,⟨z.1.val • z.2.2.2.val,h _ _⟩),by unfold CoreSpec.E; fun_prop⟩,?_,?_⟩⟩
    · intro z
      exact Prod.ext rfl (Prod.ext rfl (Subtype.ext (zero_smul ℝ _)))
    · intro z
      exact Prod.ext rfl (Prod.ext rfl (Subtype.ext (one_smul ℝ _)))

variable {Z : Type} [TopologicalSpace Z] [CWStructure Z]

def coreIn (u : (Fin m × Face (k+1) (k+1)) ≃ₜ Z) : C(Middle m k,Z) :=
  (⟨u,u.continuous⟩ : C(_,Z)).comp (zeroSection m k)

lemma approxCore [CWStructure (Middle m k)] (u : (Fin m × Face (k+1) (k+1)) ≃ₜ Z) :
    ∃ f : ContinuousMap.HomotopyEquiv (Middle m k) Z, IsCellular f.toFun ∧
      Nonempty ((coreIn u).Homotopy f.toFun) := by
  let e := (diskEquiv m k).trans u.toHomotopyEquiv
  obtain ⟨v,hv,⟨V⟩⟩ := cellularApproximation (emptySubcomplex _) (coreIn u)
    (by intro _ x hx; simpa using hx.1)
  exact ⟨Transport.replace e (k := v) ⟨V.toHomotopy⟩,hv,⟨V.toHomotopy⟩⟩

lemma constantLift [ConnectedSpace Y] (u : (Fin m × Face (k+1) (k+1)) ≃ₜ Z)
    (p : C(Z,Y)) (y : Fin m → Y) (hp : ∀ i x z, p (u (i,x,z)) = y i) (b : Y) :
    ∃ s : C(Z,HCover.Spec.Total b),
      ∀ x, p x = SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Y b)) (s x) := by
  let := (IndexGeometry.TOP08.Covering.cw Y).2.1
  let w (i : Fin m) : HCover.Spec.Total b :=
    SubgroupCover.mkClass ⊥ ((.mk (PathConnectedSpace.somePath b (y i))) : PathClass b (y i))
  refine ⟨⟨fun x => w (u.symm x).1,(continuous_of_discreteTopology (f := w)).comp
    (continuous_fst.comp u.symm.continuous)⟩,?_⟩
  intro x
  obtain ⟨⟨i,x,z⟩,rfl⟩ := u.surjective x
  change p (u (i,x,z)) = y (u.symm (u (i,x,z))).1
  rw [hp,u.symm_apply_apply]

structure Sparse (m k : ℕ) (C : Chains G) where
  base : Fin m ≃ Fin (C.r 0)
  top : Fin m ≃ Fin (C.r k)
  off : ∀ i, i ≠ 0 → i ≠ (k : ℤ) → C.r i = 0

lemma Sparse.zero {C : Chains G} (s : Sparse m k C) (hk : 2 ≤ k) (i : ℤ) :
    C.d i = 0 := by
  by_cases h : i = 0 ∨ i = k
  · have : IsEmpty (Fin (C.r (i+1))) := by rw [s.off _ (by omega) (by omega)]; infer_instance
    apply LinearMap.ext
    intro x
    rw [Subsingleton.elim x 0,map_zero]
    rfl
  · have : IsEmpty (Fin (C.r i)) := by rw [s.off _ (by omega) (by omega)]; infer_instance
    exact Subsingleton.elim _ _

variable [sx : CWStructure (CoreSpec.Sphere (k+1))]
  [fs : Finite (Σ n, Cell (CoreSpec.Sphere (k+1)) n)]

local instance midCW : CWStructure (Middle m k) := copies m (CoreSpec.Sphere (k+1))

def copyIndex (n : ℕ) (v : Cell (CoreSpec.Sphere (k+1)) n)
    (hv : ∀ c : Cell (CoreSpec.Sphere (k+1)) n, c = v) :
    Fin m ≃ RelCell (emptySubcomplex (Middle m k)) n where
  toFun i := ⟨(i,v),by simp [emptySubcomplex]⟩
  invFun c := (show Fin m × Cell (CoreSpec.Sphere (k+1)) n from c.val).1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i,c⟩,h⟩
    exact Subtype.ext (Prod.ext rfl (hv c).symm)

def sparseModel {p : C(Middle m k,Y)} [CWStructure (DeckSpec.Space p b)]
    {l : Choices p b (emptySubcomplex (Middle m k))}
    {P : Frame p b (emptySubcomplex (Middle m k)) ω l} {C : Chains (Pi1 Y b)}
    (e : Enumeration P C)
    (v : Cell (CoreSpec.Sphere (k+1)) 0) (hv : ∀ c : Cell (CoreSpec.Sphere (k+1)) 0, c = v)
    (t : Cell (CoreSpec.Sphere (k+1)) k) (ht : ∀ c : Cell (CoreSpec.Sphere (k+1)) k, c = t)
    (em : ∀ n, n ≠ 0 → n ≠ k → IsEmpty (Cell (CoreSpec.Sphere (k+1)) n)) :
    Sparse m k C where
  base := (copyIndex 0 v hv).trans (e.index 0).symm
  top := (copyIndex k t ht).trans (e.index k).symm
  off := by
    intro i h0 hk
    rcases lt_or_gt_of_ne h0 with hn | hn
    · exact e.negative i hn
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat,by omega⟩
    apply Nat.eq_zero_of_not_pos
    intro hp
    let j := (e.index n ⟨0,hp⟩).val
    exact (em n (by omega) (by omega)).false
      (show Fin m × Cell (CoreSpec.Sphere (k+1)) n from j).2

end Minimal

open SimpleMaps.Transport
attribute [local instance] midCW
set_option maxHeartbeats 2500000

/-- The simple comparison with the actual source has one vertex and
one k-cell per summand. Keep the parametrized lift for identifying
the top columns. -/
structure CoreModel (A : Adapted a) (ω : Orient) (h : C(N,Y)) (U : Marked N b) where
  sphereCW : CWStructure (CoreSpec.Sphere (k+1))
  fin : letI := sphereCW
        Finite (Σ n, Cell (CoreSpec.Sphere (k+1)) n)
  v : letI := sphereCW
      Cell (CoreSpec.Sphere (k+1)) 0
  hv : letI := sphereCW
       ∀ c : Cell (CoreSpec.Sphere (k+1)) 0, c = v
  t : letI := sphereCW
      Cell (CoreSpec.Sphere (k+1)) k
  ht : letI := sphereCW
       ∀ c : Cell (CoreSpec.Sphere (k+1)) k, c = t
  em : letI := sphereCW
       ∀ n, n ≠ 0 → n ≠ k → IsEmpty (Cell (CoreSpec.Sphere (k+1)) n)
  u : letI := A.pair.cw
      (Fin m × Face (k+1) (k+1)) ≃ₜ A.U
  tube : letI := A.pair.cw
         ∀ i x z, (u (i,x,z)).val = attach (a i) (x,z)
  f : letI := A.pair.cw
      C(Middle m k,A.U)
  cell : letI := A.pair.cw
         letI := subcomplexCWStructure A.U
         letI := sphereCW
         letI := fin
         IsCellular f
  H : letI := A.pair.cw
      (coreIn u).Homotopy f
  C : Chains (Pi1 Y b)
  map : SimpleMaps.Map C U.src
  simple : torsion map 0
  based :
    letI := A.pair.cw
    letI := subcomplexCWStructure A.U
    letI := sphereCW
    letI := fin
    let p := h.comp (TubeModelsSpec.inc A.U)
    ∃ (η : Orient) (l : Choices (p.comp f) b (emptySubcomplex (Middle m k)))
      (r : Choices p b (emptySubcomplex A.U))
      (_ : CWStructure (DeckSpec.Space (p.comp f) b)) (_ : CWStructure (DeckSpec.Space p b))
      (P : Frame (p.comp f) b (emptySubcomplex (Middle m k)) η l)
      (R : Frame p b (emptySubcomplex A.U) ω r)
      (e : Enumeration P C) (d : Enumeration R U.src)
      (F : CellularMap (DeckSpec.Space (p.comp f) b) (DeckSpec.Space p b))
      (hF : MapsTo F.map P.B.carrier R.B.carrier),
      Realizes e d map F hF ∧ (∀ x, (F.map x).val = (f x.val.1,x.val.2)) ∧
      ∀ n j z, U.source n j z = (TubeModelsSpec.inc A.U (characteristic A.U n (d.index n j).val z),
        ((r n (d.index n j)).val z).val.2)

theorem coreModel [ConnectedSpace Y] (L : Models A Q B b g') (hk : 0 < k)
    (inj : Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2))
    (y : Fin m → Y) (hg : ∀ i z, g' (attach (a i) z) = y i) :
    letI := A.pair.cw
    Nonempty (CoreModel A L.data.ω L.h L.data.u) := by
  letI := A.pair.cw
  letI := subcomplexCWStructure A.U
  obtain ⟨_,⟨cw,v,top,hv,_,em,_⟩,_⟩ := HSphereConn.sphere k hk
  have fin := sparseFinite _ k v hv top em
  have ht (c : Cell (CoreSpec.Sphere (k+1)) k) : c = top () := by
    obtain ⟨⟨⟩,rfl⟩ := top.surjective c
    rfl
  have : Finite (Σ n, Cell (Middle m k) n) := copiesFinite m (CoreSpec.Sphere (k+1))
  have : Finite (Σ n, Cell A.U n) := by
    have := A.finite
    exact Finite.of_injective (fun c : Σ n, A.U.cells n => (⟨c.1,c.2.val⟩ : Σ n, Cell N n))
      (Function.Injective.sigma_map Function.injective_id fun _ => Subtype.val_injective)
  obtain ⟨u,_,hu,_⟩ := coordinates A inj
  obtain ⟨f,hf,⟨H⟩⟩ := approxCore u
  let p := L.h.comp (TubeModelsSpec.inc A.U)
  have hp (i x z) : p (u (i,x,z)) = y i := by
    change L.h (u (i,x,z)).val = _
    rw [hu]
    exact (L.H.apply_one _).symm.trans ((L.fixed 1 i _).trans (hg i _))
  obtain ⟨w,hw⟩ := constantLift u p y hp b
  obtain ⟨r,cz,R,d,lab⟩ := sourceFrame L.data.tubes
  obtain ⟨C,j,η,l,cx,P,e,F,hF,hj,hr,eq⟩ := simpleInFrame f hf b w hw R d
  exact ⟨⟨cw,fin,v,hv,top (),ht,em,u,hu,f.toFun,hf,H,C,j,hj,
    η,l,r,cx,cz,P,R,e,d,F,hF,hr,eq,lab⟩⟩

theorem sparseReduction (U : Arrow G) (s : Sparse m k U.src) (hk : 2 ≤ k)
    (supp : ∀ i, i ≠ 0 → U.dst.r i = 0)
    (j : Fin (U.dst.r 0) ≃ Fin (U.src.r 0)) (u : Fin (U.dst.r 0) → Transport.Weight G)
    (hj : ∀ i, U.chain.app 0 (Pi.single (j i) 1) =
      Transport.unit (u i) • Pi.single i 1) :
    Reduction U k (fun i => Pi.single (s.top i) 1) := by
  classical
  obtain ⟨P,p,hp,eq,ha,_⟩ := vertexCut U.chain
    (fun i hi => s.off i (by omega) (by omega)) supp j u j.injective hj U.model
  have off (i : ℤ) (hi : i ≠ k) : P.quotient.r i = 0 := by
    change P.b i = 0
    have hr := P.ranks i
    rw [ha] at hr
    by_cases h : i = 0
    · subst i
      have := Fin.equiv_iff_eq.mp ⟨j⟩
      omega
    · rw [s.off i h hi] at hr
      omega
  have : IsEmpty (Fin (U.dst.r k)) := by rw [supp _ (by omega)]; infer_instance
  have : IsEmpty (Fin (P.a k)) := by rw [ha]; infer_instance
  obtain ⟨σ,_,hσ⟩ := P.basis k
  let t : Fin (P.b k) ≃ Fin (U.src.r k) := (Equiv.emptySum _ _).symm.trans σ
  have proj (i) : P.proj k (Pi.single (t i) 1) = Pi.single i 1 := by
    change P.proj k (Pi.single (σ (.inr i)) 1) = _
    rw [← hσ]
    simp [Kernel.Cut.proj]
  have hz (x : U.src.V k) : out U.src k x = 0 := by
    generalize he : (k : ℤ) = n at x ⊢
    obtain ⟨i,rfl⟩ : ∃ i : ℤ, n = i+1 := ⟨n-1,by omega⟩
    rw [out_zero,s.zero hk]; rfl
  obtain ⟨E,f,e,he,hd,hf⟩ := concentrated U.ker m k
    (fun i => U.model.e k (0,Pi.single (s.top i) 1))
    (fun i => liftCycle U _ _ (hz _) (Subsingleton.elim _ _))
  refine ⟨E,f,e,he,hd,hf,simpleOfProjection p f hp ?_⟩
  let a : Fin (E.r k) ≃ Fin (P.quotient.r k) := e.symm.trans (s.top.trans t.symm)
  have all (n : ℤ) : ∃ b : Fin (E.r n) ≃ Fin (P.quotient.r n),
      ∀ i, p.app n (f.app n (Pi.single i 1)) = Pi.single (b i) 1 := by
    by_cases h : n = k
    · subst n
      refine ⟨a,fun i => ?_⟩
      obtain ⟨i,rfl⟩ := e.surjective i
      rw [hf,eq]
      simp only [a,Equiv.trans_apply,Equiv.symm_apply_apply]
      have ht := proj (t.symm (s.top i))
      rw [Equiv.apply_symm_apply] at ht
      exact ht
    · have : IsEmpty (Fin (E.r n)) := by rw [he n h]; infer_instance
      exact ⟨finCongr ((he n h).trans (off n h).symm),fun i => isEmptyElim i⟩
  choose b hb using all
  apply Transport.monoTorsion _ b (fun _ _ => (1,1))
  intro n i
  simpa [SimpleMaps.comp,Transport.unit,← MonoidAlgebra.one_def] using hb n i

end IndexGeometry.TOP08.TubeLocalKernels

namespace IndexGeometry.TOP08.TubeLocalKernels
open SimpleMaps KernelSpec SimpleMaps.Double BasedComplex DeckSpec
open scoped MonoidAlgebra
open private joinRows joinBasis shiftExists succAll addition stdStack from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
open private middleExact idZero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Kernel
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [Group G] {C D K : Chains G}

private abbrev underlying (A : BasedComplex G) : Chains G where
  r := A.r
  bounded := A.bounded
  d := A.d
  dd := by
    intro i x
    rw [← LinearMap.mem_ker,A.exactAt]
    exact ⟨x,rfl⟩

private def coneFiber {f : Map C D} {A : BasedComplex G} (a : Cone f A) :
    Fiber f (Kernel.desuspend (underlying A)) where
  e := a.e
  basis := a.basis
  bd := by
    intro i y x
    change -(A.d _ _) = _
    rw [a.boundary,← map_neg]
    simp

private theorem fiberExtension {A B : BasedComplex G} {f : Map C D} (l : Fiber f K)
    (s : Seq (Kernel.desuspend (underlying A)) K (Kernel.desuspend (underlying B)))
    (L : A.Split) (R : B.Split) (P : Presentation L) (Q : Presentation R) :
    torsion f (value L P + value R Q) := by
  let r := fun i => A.r i + B.r i
  let e := fun i => joinRows (G := G)
    (finSumFinEquiv : Fin (A.r i) ⊕ Fin (B.r i) ≃ Fin (r i))
  let w := fun i => (s.e i).symm.trans (e (i+1))
  have we (i : ℤ) x y : w i (s.e i (x,y)) = e (i+1) (x,y) := by simp [w]
  obtain ⟨d,hd⟩ := shiftExists
    (fun i => (Fin (r (i+1)) → ℤ[G]) →ₗ[ℤ[G]] (Fin (r i) → ℤ[G]))
    (fun i => (w i).toLinearMap ∘ₗ (-K.d i) ∘ₗ (w (i+1)).symm.toLinearMap)
  have dw (i : ℤ) x : d (i+1) (w (i+1) x) = w i (-K.d i x) := by
    rw [hd]
    change w i (-(K.d i ((w (i+1)).symm (w (i+1) x)))) = _
    rw [LinearEquiv.symm_apply_apply]
  have dd : ∀ i x, d i (d (i+1) x) = 0 := by
    apply succAll
    intro i x
    obtain ⟨x,rfl⟩ := (w (i+1+1)).surjective x
    rw [dw,dw,map_neg (K.d i),K.dd]
    simp
  have ci : ∀ i x, d i (e (i+1) (x,0)) = e i (A.d i x,0) := by
    apply succAll
    intro i x
    rw [← we,dw,s.inc,← map_neg]
    simp only [Prod.neg_mk,neg_zero,we,Kernel.desuspend,underlying,LinearMap.neg_apply,neg_neg]
  have cq : ∀ i x y, ((e i).symm (d i (e (i+1) (x,y)))).2 = B.d i y := by
    apply succAll
    intro i x y
    rw [← we,dw]
    simp only [w,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,map_neg,Prod.snd_neg,
      s.proj,Kernel.desuspend,underlying,LinearMap.neg_apply,neg_neg]
  have hr : ∃ a b : ℤ, ∀ i, i < a ∨ b < i → r i = 0 := by
    obtain ⟨u,v,ha⟩ := A.bounded
    obtain ⟨x,y,hb⟩ := B.bounded
    exact ⟨min u x,max v y,fun i hi => by simp [r,ha i (by omega),hb i (by omega)]⟩
  let T := BasedComplex.ofBounded r hr d (middleExact (A := A) (B := B) d e dd ci cq)
  obtain ⟨O⟩ := hasSplit T
  obtain ⟨W⟩ := hasPresentation O
  refine ⟨T,⟨fun i => (l.e i).trans (w i),?_,?_⟩,O,W,?_⟩
  · intro i
    obtain ⟨a,al,ar⟩ := s.basis i
    obtain ⟨b,bl,br⟩ := l.basis i
    let t := a.symm.trans finSumFinEquiv
    have wt (j) : w i (Pi.single j 1) = Pi.single (t j) 1 := by
      obtain ⟨j,rfl⟩ := a.surjective j
      simp only [t,Equiv.trans_apply,Equiv.symm_apply_apply]
      cases j with
      | inl j => rw [← al,we]; exact (joinBasis _).1 j
      | inr j => rw [← ar,we]; exact (joinBasis _).2 j
    exact ⟨b.trans t,fun j => by rw [LinearEquiv.trans_apply,bl]; exact wt _,
      fun j => by rw [LinearEquiv.trans_apply,br]; exact wt _⟩
  · intro i y x
    change d (i+1) (w (i+1) (l.e (i+1) (y,x))) = w i (l.e i _)
    rw [dw,l.bd,← map_neg (l.e i)]
    simp
  · exact addition (A := A) (B := B) (T := T) e ci cq
      (stdStack _ _ (fun _ => ⟨_,joinBasis _⟩)) L O R P W Q


open TubeSpec TubeLocalKernelsSpec

private def fiberSeq {f : Map C D} (l : Fiber f K) :
    KernelSpec.Seq (Kernel.desuspend D) K C where
  e := l.e
  basis := l.basis
  inc := by
    intro i x
    rw [l.bd,map_zero,map_zero,add_zero]
    rfl
  proj := by
    intro i x y
    rw [l.bd,LinearEquiv.symm_apply_apply]

theorem transfer (U : Arrow G) (j : Map C U.src) (hj : torsion j 0)
    (l : Fiber (comp U.chain j) K) :
    ∃ g : Map K U.ker, torsion g 0 ∧
    ∀ i y x, g.app i (l.e i (y,x)) = U.model.e i (y,j.app i x) := by
  let g' := fun i => (U.model.e i).toLinearMap ∘ₗ
    (LinearMap.id.prodMap (j.app i)) ∘ₗ (l.e i).symm.toLinearMap
  have eq (i : ℤ) y x : g' i (l.e i (y,x)) = U.model.e i (y,j.app i x) := by
    simp [g']
  let g : Map K U.ker := ⟨g',by
    intro i v
    obtain ⟨⟨y,x⟩,rfl⟩ := (l.e (i+1)).surjective v
    rw [eq,l.bd,eq,U.model.bd,j.comm]
    rfl⟩
  obtain ⟨A,a,L,P,ha⟩ := idZero (Kernel.desuspend U.dst)
  obtain ⟨B,b,R,Q,hb⟩ := hj
  obtain ⟨F,⟨h⟩⟩ := Kernel.existsFiberProof g
  obtain ⟨s,_⟩ := Kernel.sequencesProof (fiberSeq l) (fiberSeq U.model)
    (identity _) g j (by
      intro i x
      change g' i (l.e i (x,0)) = U.model.e i (x,0)
      rw [eq,map_zero]) (by
      intro i x y
      change ((U.model.e i).symm (g' i (l.e i (x,y)))).2 = _
      rw [eq,LinearEquiv.symm_apply_apply]) (coneFiber a) h (coneFiber b)
  refine ⟨g,?_,eq⟩
  simpa only [ha,hb,add_zero] using fiberExtension h s L R P Q

theorem coreReduction {m k : ℕ} (U : Arrow G) (j : Map C U.src) (hj : torsion j 0)
    (s : Sparse m k C) (hk : 2 ≤ k) (supp : ∀ i, i ≠ 0 → U.dst.r i = 0)
    (v : Fin (U.dst.r 0) ≃ Fin (C.r 0)) (u : Fin (U.dst.r 0) → Transport.Weight G)
    (hv : ∀ i, U.chain.app 0 (j.app 0 (Pi.single (v i) 1)) =
      Transport.unit (u i) • Pi.single i 1) :
    Reduction U k (fun i => j.app k (Pi.single (s.top i) 1)) := by
  obtain ⟨K,⟨l⟩⟩ := Kernel.existsFiberProof (comp U.chain j)
  obtain ⟨g,hg,eq⟩ := transfer U j hj l
  let V : Arrow G := ⟨C,U.dst,comp U.chain j,K,l⟩
  obtain ⟨E,f,e,he,hd,hf,ht⟩ := sparseReduction V s hk supp v u hv
  refine ⟨E,comp g f,e,he,hd,fun i => ?_,?_⟩
  · change g.app _ (f.app _ _) = _
    rw [hf]
    exact eq _ _ _
  · simpa only [add_zero] using chainCompositionProof _ _ _ _ ht hg

/-- Replacing the top columns by homologous cycles preserves the ordered reduction. -/
theorem boundaryReduction {m k : ℕ} (U : Arrow G) {x c : Fin m → U.src.V k}
    (h : Reduction U k x) (hk : 0 < k)
    (supp : ∀ i, i ≠ 0 → U.dst.r i = 0)
    (hb : ∀ i, ∃ z, c i = x i + U.src.d k z) :
    Reduction U k c := by
  obtain ⟨E,f,e,off,hd,hf,ht⟩ := h
  choose z hz using hb
  let w := fun i => U.model.e (k+1) (0,z i)
  let H : E.V k →ₗ[ℤ[G]] U.ker.V (k+1) :=
    ∑ i, (LinearMap.proj (e i) : E.V k →ₗ[ℤ[G]] ℤ[G]).smulRight (w i)
  have basis (i) : H (Pi.single (e i) 1) = w i := by
    simp [H,LinearMap.sum_apply,Pi.single_apply,ite_smul]
  have ex (n : ℤ) : ∃ a : E.V n →ₗ[ℤ[G]] U.ker.V (n+1), ∀ h : n = k, h ▸ a = H := by
    by_cases h : n = k
    · subst n; exact ⟨H,fun _ => rfl⟩
    · exact ⟨0,fun p => (h p).elim⟩
  choose a ha using ex
  let g : Map E U.ker := {
    app := fun i => f.app i + U.ker.d i ∘ₗ a i
    comm := by
      intro i v
      simp only [LinearMap.add_apply,LinearMap.comp_apply,map_add,f.comm,U.ker.dd,hd,LinearMap.zero_apply,map_zero,add_zero] }
  refine ⟨E,g,e,off,hd,?_,(chainHomotopyProof f g ?_ 0).mp ht⟩
  · intro i
    have eq : a k = H := ha k rfl
    have : IsEmpty (Fin (U.dst.r (k+1))) := by rw [supp _ (by omega)]; infer_instance
    simp only [g,LinearMap.add_apply,LinearMap.comp_apply,eq,hf,basis,w,U.model.bd,hz]
    rw [← map_add]
    exact congrArg (U.model.e k) (Prod.ext (Subsingleton.elim _ _) rfl)
  · exact ⟨a,fun i v => by simp [g,hd]⟩
end IndexGeometry.TOP08.TubeLocalKernels

namespace IndexGeometry.TOP08.TubeLocalKernels
open SimpleMaps TubeSpec TubeModelsSpec TubeLocalKernelsSpec P202.Cellular P202Specs.Topology
open KTheoryFoundations.RelativeObstructionStages KTheoryFoundations.EquivariantPrismChainsSpec
open P202.Topology DeckSpec JointTopology.Homotopy JointTopology.CellComparison
open JointTopology.CellChains P202Specs.RelativeSingularChains P202Specs.CellularChains
open JointTopology.CellQuotients CategoryTheory Set SimpleMaps.Transport SimpleMaps.GeometryRows
open IndexGeometry.GEO12 NormalMapSpec CoreSpec TubeAdaptedSpec
open scoped MonoidAlgebra
open private orient from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftRealization
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

variable {X Z Y : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Z] [CWStructure Y] {b : Y} {ω η : Orient}

lemma atVertex {x : X} (hx : x ∈ skeleton X 0) :
    ∃ c : RelCell (emptySubcomplex X) 0, ∀ z, characteristic X 0 c.val z = x := by
  obtain ⟨n,hn,h⟩ := mem_iUnion₂.mp hx
  obtain rfl : n = 0 := by omega
  obtain ⟨c,w,hw⟩ := mem_iUnion.mp h
  exact ⟨⟨c,by simp [emptySubcomplex]⟩,fun z =>
    (congrArg (characteristic X 0 c) (Subsingleton.elim z (interiorInclusion 0 w))).trans hw⟩

lemma diskColumn {p : C(X,Y)} {l : Choices p b (emptySubcomplex X)}
    [CWStructure (DeckSpec.Space p b)] {P : Frame p b (emptySubcomplex X) ω l}
    {C : Chains (Pi1 Y b)} (e : Enumeration P C) (n : ℕ)
    (i : RelCell (emptySubcomplex X) n) :
    coord e n (diskClass P.B n (P.idx n ⟨i,l n i⟩) (ω n)) =
      Pi.single ((e.index n).symm i) 1 := by
  change readRows _ (P.coord n _) = _
  erw [P.gen n i,← readRows_single (b := b) (e.index n),Equiv.apply_symm_apply]

lemma vertexImage {p : C(Z,Y)} {f : C(X,Z)}
    {l : Choices (p.comp f) b (emptySubcomplex X)} {r : Choices p b (emptySubcomplex Z)}
    [CWStructure (DeckSpec.Space (p.comp f) b)] [CWStructure (DeckSpec.Space p b)]
    {P : Frame (p.comp f) b (emptySubcomplex X) η l}
    {R : Frame p b (emptySubcomplex Z) ω r}
    {C D : Chains (Pi1 Y b)} {e : Enumeration P C} {d : Enumeration R D}
    {j : SimpleMaps.Map C D}
    {F : CellularMap (DeckSpec.Space (p.comp f) b) (DeckSpec.Space p b)}
    {h : MapsTo F.map P.B.carrier R.B.carrier}
    (real : Realizes e d j F h) (eq : ∀ x, (F.map x).val = (f x.val.1,x.val.2))
    (c : RelCell (emptySubcomplex X) 0) (a : RelCell (emptySubcomplex Z) 0)
    (ha : ∀ z, f (characteristic X 0 c.val z) = characteristic Z 0 a.val z) :
    ∃ w : Weight (Pi1 Y b), j.app 0 (Pi.single ((e.index 0).symm c) 1) =
      Transport.unit w • Pi.single ((d.index 0).symm a) 1 := by
  let z : P202.Cellular.Disk 0 := ⟨0,by simp⟩
  have first (t) : (F.map ((l 0 c).val t)).val.1 = ((r 0 a).val t).val.1 := by
    rw [eq]
    exact (congrArg f ((l 0 c).property t)).trans ((ha t).trans ((r 0 a).property t).symm)
  obtain ⟨u,hu,_⟩ := HCover.simplyTransitive ((r 0 a).val z).val.2
    (F.map ((l 0 c).val z)).val.2 (((r 0 a).val z).property.symm.trans
      ((congrArg p (first z).symm).trans (F.map ((l 0 c).val z)).property))
  obtain ⟨s,hs⟩ := orient (η 0) (ω 0)
  refine ⟨(s,u),?_⟩
  let i := P.idx 0 ⟨c,l 0 c⟩
  let t := R.idx 0 ⟨a,r 0 a⟩
  have nat : layerPush P.B R.B F h 0 (diskClass P.B 0 i (η 0)) =
      leftC R.action u 0 (diskClass R.B 0 t (η 0)) := by
    let H := relativeHomologyFunctor ℤ ℤ (0 : ℤ)
    have he : diskMap P.B 0 i ≫ onLayer P.B R.B F h 0 =
        diskMap R.B 0 t ≫ onLayer R.B R.B (R.action.act u) (R.action.stable u) 0 := by
      apply PairMap.ext
      ext v
      apply Subtype.ext
      change F.map (characteristic _ 0 i.val v.down) =
        (R.action.act u).map (characteristic _ 0 t.val v.down)
      unfold i t
      rw [P.chart,R.chart,R.acts,Subsingleton.elim v.down z]
      exact Subtype.ext (Prod.ext (first z) hu.symm)
    have h' := congrArg H.map he
    simp only [Functor.map_comp] at h'
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h') (η 0 1)
  have sign : diskClass R.B 0 t (η 0) = (s : ℤ) • diskClass R.B 0 t (ω 0) := by
    unfold diskClass
    rw [hs]
    exact map_zsmul _ _ _
  have gen : R.coord 0 (diskClass R.B 0 t (ω 0)) = Finsupp.single a 1 := R.gen 0 a
  erw [← diskColumn e 0 c,real 0,nat]
  change readRows (d.index 0) (R.coord 0 _) = _
  rw [sign,map_zsmul,map_zsmul,R.equivariant,gen,← readRows_single (b := b) (d.index 0),
    Equiv.apply_symm_apply,← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one,Finsupp.smul_single]
  simp [Transport.unit]


lemma partVertex {W : Subcomplex X} {Q : Subcomplex Y} {T : Marked X b} {g : C(X,Y)}
    (t : Part ω g W Q T) (j : Fin (T.src.r 0)) :
    ∃ (i : Fin (T.dst.r 0)) (u : Pi1 Y b),
      T.chain.app 0 (Pi.single j 1) = MonoidAlgebra.single u (1 : ℤ) • Pi.single i 1 ∧
      ∀ z, (T.target 0 i z).1 = g (T.source 0 j z).1 := by
  letI := subcomplexCWStructure W
  letI := subcomplexCWStructure Q
  obtain ⟨f,hf,hcell,_,l,r,cw,cw',P,R,e,d,a,ha,hrow,ls,lt⟩ := t
  let z : OpenDisk 0 := ⟨0,by simp⟩
  let c := e.index 0 j
  have hz : interiorMap W 0 c.val z ∈ skeleton W 0 :=
    mem_iUnion₂.mpr ⟨0,le_rfl,mem_iUnion.mpr ⟨c.val,z,rfl⟩⟩
  obtain ⟨v,hv⟩ := atVertex (hcell 0 hz)
  have eq (x) : f (characteristic W 0 c.val x) = characteristic Q 0 v.val x := by
    rw [hv,Subsingleton.elim x (interiorInclusion 0 z)]
    rfl
  obtain ⟨u,hu⟩ := vertexRows P R ha c v eq
  let i := (d.index 0).symm v
  have di : d.index 0 i = v := Equiv.apply_symm_apply _ _
  refine ⟨i,u,?_,?_⟩
  · funext k
    change T.chain.app ((0 : ℕ) : ℤ) (Pi.single j 1) k = _
    rw [hrow,show e.index 0 j = c from rfl,hu,← di]
    by_cases h : i = k
    · subst k; simp
    · simp [Finsupp.single_apply,Pi.single_apply,h,Ne.symm h]
  · intro x
    rw [lt,ls,di,← eq]
    exact hf _

lemma targetVertices {W : Subcomplex X} {Q : Subcomplex Y} {T : Marked X b} {g : C(X,Y)}
    (t : Part ω g W Q T) (z : P202.Cellular.Disk 0) :
    Function.Injective (fun j => (T.target 0 j z).1) ∧
    ∀ j, (T.target 0 j z).1 ∈ Q.carrier := by
  letI := subcomplexCWStructure W
  letI := subcomplexCWStructure Q
  obtain ⟨f,hf,hcell,_,l,r,cw,cw',P,R,e,d,a,ha,hrow,ls,lt⟩ := t
  constructor
  · intro i j h
    dsimp only at h
    rw [lt,lt] at h
    apply (d.index 0).injective
    apply Subtype.ext
    apply DeckChains.cell_inj
    intro x
    rw [Subsingleton.elim x z]
    exact Subtype.ext h
  · intro j
    rw [lt]
    exact (characteristic Q 0 (d.index 0 j).val z).property

variable {N : Manifold} {m k : ℕ} {a : Fin m → Tube N (k+1) (k+1)}
  {A : Adapted a} {B Q : Subcomplex Y} {g : C(N,Y)}
attribute [local instance] midCW

lemma coreConstant (L : Models A Q B b g) (M : letI := A.pair.cw; CoreModel A L.data.ω L.h L.data.u)
    (y : Fin m → Y) (hg : ∀ i z, g (attach (a i) z) = y i) :
    letI := A.pair.cw
    ∀ t i x, L.h (M.H (t,(i,x))).val = y i := by
  letI := A.pair.cw
  intro t i x
  let v := fun s : unitInterval => (M.u.symm (M.H (s,(i,x)))).1
  have hv : Continuous v := continuous_fst.comp (M.u.symm.continuous.comp
    (M.H.continuous.comp (continuous_id.prodMk continuous_const)))
  have eq : v t = v 0 := (isPreconnected_range hv).subsingleton
    (mem_range_self t) (mem_range_self 0)
  have h0 : v 0 = i := by
    unfold v
    rw [M.H.apply_zero]
    exact congrArg Prod.fst (M.u.symm_apply_apply (i,x,CoreSpec.center (k+1)))
  have aux (w : A.U) : L.h w.val = y (M.u.symm w).1 := by
    obtain ⟨⟨j,x,z⟩,rfl⟩ := M.u.surjective w
    rw [M.tube,M.u.symm_apply_apply]
    exact (L.H.apply_one _).symm.trans ((L.fixed 1 j _).trans (hg j _))
  exact (aux _).trans (congrArg y (eq.trans h0))

lemma orderedReduction {W : Subcomplex X} {T : Marked X b} {h : C(X,Y)}
    (t : Part ω h W Q T) {C : Chains (Pi1 Y b)} (j : SimpleMaps.Map C T.src)
    (hj : torsion j 0) (s : Sparse m k C) (hk : 2 ≤ k)
    (y : Fin m → Y) (iy : Function.Injective y) (hy : Q.carrier = range y)
    (hq : Q.carrier ⊆ skeleton Y 0)
    (cols : ∀ i, ∃ (v : Fin (T.src.r 0)) (w : Weight (Pi1 Y b)),
      j.app 0 (Pi.single (s.base i) 1) = Transport.unit w • Pi.single v 1 ∧
      ∀ z, h (T.source 0 v z).1 = y i) :
    Reduction T.toArrow k (fun i => j.app k (Pi.single (s.top i) 1)) := by
  choose v w hv hw using cols
  choose a u ha hu using fun i => partVertex t (v i)
  let z : P202.Cellular.Disk 0 := ⟨0,by simp⟩
  obtain ⟨inj,mem⟩ := targetVertices t z
  have eq (i) : (T.target 0 (a i) z).1 = y i := (hu i z).trans (hw i z)
  have bij : Function.Bijective a := by
    constructor
    · intro i l e
      apply iy
      rw [← eq,← eq,e]
    · intro l
      obtain ⟨i,hi⟩ := (show (T.target 0 l z).1 ∈ range y by rw [← hy]; exact mem l)
      exact ⟨i,inj ((eq i).trans hi)⟩
  let E := Equiv.ofBijective a bij
  apply coreReduction T.toArrow j hj s hk (partRanks t hq).2 (E.symm.trans s.base)
    (fun l => ((w (E.symm l)).1,(w (E.symm l)).2 * u (E.symm l)))
  intro l
  obtain ⟨i,rfl⟩ := E.surjective l
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  rw [hv,map_smul,ha,smul_smul]
  simp [Transport.unit,MonoidAlgebra.single_mul_single,E]

lemma throughCore (L : Models A Q B b g) (M : letI := A.pair.cw; CoreModel A L.data.ω L.h L.data.u)
    (hk : 2 ≤ k) (y : Fin m → Y) (iy : Function.Injective y) (hy : Q.carrier = range y)
    (hq : Q.carrier ⊆ skeleton Y 0) (hg : ∀ i z, g (attach (a i) z) = y i) :
    letI := A.pair.cw
    letI := subcomplexCWStructure A.U
    letI := M.sphereCW
    letI := M.fin
    let p := L.h.comp (TubeModelsSpec.inc A.U)
    ∀ {η : Orient} {l : Choices (p.comp M.f) b (emptySubcomplex (Middle m k))}
      {r : Choices p b (emptySubcomplex A.U)}
      [cx : CWStructure (DeckSpec.Space (p.comp M.f) b)] [cz : CWStructure (DeckSpec.Space p b)]
      {P : Frame (p.comp M.f) b (emptySubcomplex (Middle m k)) η l}
      {R : Frame p b (emptySubcomplex A.U) L.data.ω r}
      {e : Enumeration P M.C} {d : Enumeration R L.data.u.src}
      {F : CellularMap (DeckSpec.Space (p.comp M.f) b) (DeckSpec.Space p b)}
      {hF : MapsTo F.map P.B.carrier R.B.carrier},
      Realizes e d M.map F hF → (∀ x, (F.map x).val = (M.f x.val.1,x.val.2)) →
      (∀ n j z, L.data.u.source n j z = (TubeModelsSpec.inc A.U (characteristic A.U n (d.index n j).val z),
        ((r n (d.index n j)).val z).val.2)) →
      Reduction L.data.u.toArrow k (fun i => M.map.app k
        (Pi.single ((e.index k).symm (copyIndex k M.t M.ht i)) 1)) := by
  letI := A.pair.cw
  letI := subcomplexCWStructure A.U
  letI := M.sphereCW
  letI := M.fin
  intro p η l r cx cz P R e d F hF real eq lab
  apply orderedReduction L.data.tubes M.map M.simple (sparseModel e M.v M.hv M.t M.ht M.em)
    hk y iy hy hq
  intro i
  let c := copyIndex 0 M.v M.hv i
  let z : OpenDisk 0 := ⟨0,by simp⟩
  have hz : interiorMap (Middle m k) 0 c.val z ∈ skeleton (Middle m k) 0 :=
    mem_iUnion₂.mpr ⟨0,le_rfl,mem_iUnion.mpr ⟨c.val,z,rfl⟩⟩
  obtain ⟨v,hv⟩ := atVertex (M.cell 0 hz)
  have he (x) : M.f (characteristic (Middle m k) 0 c.val x) = characteristic A.U 0 v.val x := by
    rw [hv,Subsingleton.elim x (interiorInclusion 0 z)]
    rfl
  obtain ⟨w,hw⟩ := vertexImage real eq c v he
  refine ⟨(d.index 0).symm v,w,hw,fun x => ?_⟩
  rw [lab,Equiv.apply_symm_apply,← he]
  have h := coreConstant L M y hg 1 i (characteristic _ 0 M.v x)
  rw [M.H.apply_one] at h
  exact h
open HomologicalComplex P202Specs.SingularChains

lemma noCells (A : Subcomplex X) (n : ℕ) (h : IsEmpty (Cell X n)) (ω : Orient) :
    Subsingleton ((CCell A).X n) := by
  obtain ⟨d,_⟩ := DeckChains.diskBasis A n (ω n)
  have : IsEmpty (Index A n) := ⟨fun c => h.false c.val⟩
  exact d.repr.injective.subsingleton

lemma topGenerator {k : ℕ} (A : Subcomplex X) (a : JointTopology.CellComparison.Action Unit A)
    (q : Comparison a) (ω : Orient) (t : Index A k) (ht : ∀ c : Index A k, c = t)
    (hk : 2 ≤ k) (em : ∀ n, n ≠ 0 → n ≠ k → IsEmpty (Cell X n)) :
    ∃ (z : (Sing A).cycles k) (o : ℤ ≃ₗ[ℤ] (Sing A).homology k),
      (Sing A).homologyπ k z = o 1 ∧ (Sing A).iCycles k z =
        q.e.hom.f k (diskClass A k t (ω k)) := by
  let C := CCell A
  have hn := noCells A (k-1) (em _ (by omega) (by omega)) ω
  have hp := noCells A (k+1) (em _ (by omega) (by omega)) ω
  have hi := C.isIso_iCycles k (k-1) (by apply ComplexShape.next_eq'; change k-1+1 = k; omega) (by
    ext x; exact Subsingleton.elim _ _)
  have hπ := C.isIso_homologyπ (k+1) k (by simp) (by
    ext x; rw [Subsingleton.elim x 0]; simp)
  obtain ⟨d,hd⟩ := DeckChains.diskBasis A k (ω k)
  letI : Unique (Index A k) := ⟨⟨t⟩,ht⟩
  let u : ℤ ≃ₗ[ℤ] C.X k := (Module.Basis.singleton (Index A k) ℤ).equiv d (Equiv.refl _)
  have hu : u 1 = diskClass A k t (ω k) := by
    rw [← hd,← Module.Basis.singleton_apply (Index A k) ℤ t]
    exact Module.Basis.equiv_apply _ _ _ _
  let v := u.trans (asIso (C.iCycles k)).symm.toLinearEquiv
  let w := (asIso (C.homologyπ k)) ≪≫ q.e.toHomologyIso k
  refine ⟨cyclesMap q.e.hom k (v 1),v.trans w.toLinearEquiv,?_,?_⟩
  · exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (homologyπ_naturality q.e.hom k).symm) (v 1)
  · have hv : C.iCycles k (v 1) = diskClass A k t (ω k) :=
      ((asIso (C.iCycles k)).toLinearEquiv.apply_symm_apply (u 1)).trans hu
    rw [← hv]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (cyclesMap_i q.e.hom k)) (v 1)

open P202Specs.PrismHomotopy P202.PrismHomotopy

def trivialCells (A : Subcomplex X) : JointTopology.CellComparison.Action Unit A :=
  ⟨fun _ => CellularMap.id X,fun _ => rfl,fun _ _ _ => rfl,fun _ _ h => h,
    fun _ _ => Equiv.refl _,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

lemma homotopyBoundary {A : Subcomplex X} {B : Subcomplex Z}
    {f g : CCell A ⟶ CCell B} (H : _root_.Homotopy f g)
    (k : ℕ) (hk : 2 ≤ k) (em : ∀ n, n ≠ 0 → n ≠ k → IsEmpty (Cell X n))
    (ω : Orient) (x : (CCell A).X k) :
    ∃ y, f.f k x = (CCell B).d (k+1) k y + g.f k x := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
  have hs := noCells A n (em _ (by omega) (by omega)) ω
  have hz : (CCell A).d (n+1) n x = 0 := Subsingleton.elim _ _
  have rel (i : ℕ) : (ComplexShape.down ℕ).Rel (i+1) i := rfl
  have eq := H.comm (n+1)
  rw [dNext_eq _ (rel n),prevD_eq _ (rel (n+1))] at eq
  refine ⟨H.hom (n+1) (n+2) x,?_⟩
  rw [eq]
  change H.hom n (n+1) ((CCell A).d (n+1) n x) +
    (CCell B).d (n+2) (n+1) (H.hom (n+1) (n+2) x) + g.f (n+1) x = _
  rw [hz,map_zero,zero_add]

lemma compareDisk {A : Subcomplex X} {B : Subcomplex Z} {G : Type} [Group G]
    {a : JointTopology.CellComparison.Action G B} (R : Comparison a)
    (F : CellularMap X Z) (hF : MapsTo F.map A.carrier B.carrier)
    (v : total A ⟶ total B) (K : PairHomotopy v (onTotal A B F hF))
    (k : ℕ) (hk : 2 ≤ k) (em : ∀ n, n ≠ 0 → n ≠ k → IsEmpty (Cell X n))
    (ω : Orient) (t : Index A k) (ht : ∀ c : Index A k, c = t) :
    ∃ (z : (Sing A).cycles k) (o : ℤ ≃ₗ[ℤ] (Sing A).homology k) (y : group B ℤ ℤ (k+1)),
      (Sing A).homologyπ k z = o 1 ∧
      R.e.inv.f k (((relativeFunctor (chainFunctor ℤ ℤ)).map v).f k ((Sing A).iCycles k z)) =
        (CCell B).d (k+1) k y + (show (CCell B).X k from layerPush A B F hF k (diskClass A k t (ω k))) := by
  let q := (existsComparison (trivialCells A)).1.some
  obtain ⟨z,o,hz,hx⟩ := topGenerator A _ q ω t ht hk em
  obtain ⟨D,H,hD,_⟩ := DeckChains.cellular_factor (trivialCells A) a (1 : Unit →* G)
    F hF q R (by intro r x; exact (a.one _).symm)
  let P := quotientPrism (chainFunctor ℤ ℤ) (g := onTotal A B F hF) (f := v)
    (chainPrism ℤ ℤ K.homotopy) (chainPrism ℤ ℤ (restrictHomotopy K))
    (chainPrism_subspace ℤ ℤ K)
  let T := ((P.symm.compLeft q.e.hom).compRight R.e.inv).trans H
  obtain ⟨y,hy⟩ := homotopyBoundary T k hk em ω (diskClass A k t (ω k))
  refine ⟨z,o,y,hz,?_⟩
  rw [hx,← hD]
  exact hy

open private skeletal from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks

lemma liftCenter [ConnectedSpace Y] {p : C(Z,Y)}
    {r : Choices p b (emptySubcomplex Z)} [CWStructure (DeckSpec.Space p b)]
    (R : Frame p b (emptySubcomplex Z) ω r)
    (H : C(unitInterval × X,Z)) (y : Y) (hp : ∀ t x, p (H (t,x)) = y)
    (cell : ∀ n x, x ∈ skeletonLT X n → H (1,x) ∈ skeletonLT Z n)
    {k : ℕ} (t : Index (emptySubcomplex X) k)
    (D : C(P202.Cellular.Disk k,DeckSpec.Space p b))
    (hd : ∀ z, (D z).val.1 = H (1,characteristic X k t.val z)) :
    ∃ (w : HCover.Spec.Total b) (v : C(X,DeckSpec.Space p b))
      (h : MapsTo v (emptySubcomplex X).carrier R.B.carrier)
      (G : CellularMap X (DeckSpec.Space p b))
      (hG : MapsTo G.map (emptySubcomplex X).carrier R.B.carrier),
      (∀ x, (v x).val = (H (0,x),w)) ∧
      (∀ z, G.map (characteristic X k t.val z) = D z) ∧
      Nonempty (PairHomotopy (⟨TopCat.ofHom v,h⟩ : total (emptySubcomplex X) ⟶ total R.B)
        (onTotal _ _ G hG)) := by
  let z : P202.Cellular.Disk k := ⟨0,by simp⟩
  let w := (D z).val.2
  have hw : y = SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Y b)) w := by
    have h := (D z).property
    rw [hd,hp] at h
    exact h
  let T : C(unitInterval × X,DeckSpec.Space p b) :=
    ⟨fun u => ⟨(H u,w),(hp u.1 u.2).trans hw⟩,
      (H.continuous.prodMk (continuous_const (y := w))).subtype_mk _⟩
  let v : C(X,DeckSpec.Space p b) := ⟨fun x => T (0,x),T.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  let G : CellularMap X (DeckSpec.Space p b) :=
    ⟨⟨fun x => T (1,x),T.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun n x hx => (skeletal R n _).mpr (cell _ _ hx)⟩
  refine ⟨w,v,by simp [emptySubcomplex_carrier,MapsTo],G,by simp [emptySubcomplex_carrier,MapsTo],fun _ => rfl,?_,
    ⟨⟨⟨T,fun _ => rfl,fun _ => rfl⟩,by intro t x; have hx : x.val ∈ (emptySubcomplex X).carrier := x.property; rw [emptySubcomplex_carrier] at hx; exact hx.elim⟩⟩⟩
  have : PreconnectedSpace (P202.Cellular.Disk k) := isPreconnected_iff_preconnectedSpace.mp
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1).isPreconnected
  have cov := P202.Topology.covering_to_library
    (Covering.pullCovering p (((IndexGeometry.TOP08.Covering.cw Y).2.2.2 b).2.1.1))
  have eq : (fun x => G.map (characteristic X k t.val x)) = fun x => D x := by
    apply cov.eq_of_comp_eq (G.map.continuous.comp (characteristic X k t.val).continuous)
      D.continuous _ z
    · exact Subtype.ext (Prod.ext (hd z).symm rfl)
    · funext x
      exact (hd x).symm
  exact congrFun eq

def Represents {p : C(Z,Y)} {r : Choices p b (emptySubcomplex Z)}
    [CWStructure (DeckSpec.Space p b)]
    {R : Frame p b (emptySubcomplex Z) ω r} {D : Chains (Pi1 Y b)}
    (d : Enumeration R D) (S : Set X) (v : C(X,DeckSpec.Space p b))
    (k : ℕ) (x : D.V k) : Prop :=
  let A : Pair := ⟨TopCat.of X,S⟩
  let L := nonnegative ℤ ℤ A
  ∃ (hv : MapsTo v S R.B.carrier) (z : L.cycles k) (o : ℤ ≃ₗ[ℤ] L.homology k),
    L.homologyπ k z = o 1 ∧
    let V : A ⟶ total R.B := ⟨TopCat.ofHom v,hv⟩
    x = coord d k (R.cmp.e.inv.f k (((relativeFunctor (chainFunctor ℤ ℤ)).map V).f k (L.iCycles k z)))

lemma diskRepresentative {p : C(Z,Y)} {r : Choices p b (emptySubcomplex Z)}
    [CWStructure (DeckSpec.Space p b)]
    {R : Frame p b (emptySubcomplex Z) ω r} {D : Chains (Pi1 Y b)}
    (d : Enumeration R D)
    (G : CellularMap X (DeckSpec.Space p b))
    (hG : MapsTo G.map (emptySubcomplex X).carrier R.B.carrier)
    (v : C(X,DeckSpec.Space p b)) (h : MapsTo v (emptySubcomplex X).carrier R.B.carrier)
    (K : PairHomotopy (⟨TopCat.ofHom v,h⟩ : total (emptySubcomplex X) ⟶ total R.B)
        (onTotal _ _ G hG))
    (k : ℕ) (hk : 2 ≤ k) (em : ∀ n, n ≠ 0 → n ≠ k → IsEmpty (Cell X n))
    (η : Orient) (t : Index (emptySubcomplex X) k) (ht : ∀ c : Index (emptySubcomplex X) k, c = t) :
    ∃ x, Represents d ∅ v k x ∧ ∃ y, x =
      coord d k (layerPush _ _ G hG k (diskClass _ k t (η k))) + D.d k y := by
  obtain ⟨z,o,y,hz,hy⟩ := compareDisk R.cmp G hG _ K k hk em η t ht
  let V : total (emptySubcomplex X) ⟶ total R.B := ⟨TopCat.ofHom v,h⟩
  refine ⟨coord d k (R.cmp.e.inv.f k (((relativeFunctor (chainFunctor ℤ ℤ)).map V).f k
    ((Sing (emptySubcomplex X)).iCycles k z))),?_,coord d (k+1) y,?_⟩
  · rw [← show (emptySubcomplex X).carrier = ∅ from emptySubcomplex_carrier]
    exact ⟨h,z,o,hz,rfl⟩
  · erw [hy,coordBoundary,← map_add]
    apply congrArg (coord d k)
    rw [add_comm]
    simp only [CCell,JointTopology.CellChains.complex,ChainComplex.of_d]

lemma column [ConnectedSpace Y] {W : Type} [TopologicalSpace W] [CWStructure W]
    {p : C(Z,Y)} {f : C(W,Z)}
    {l : Choices (p.comp f) b (emptySubcomplex W)} {r : Choices p b (emptySubcomplex Z)}
    [CWStructure (DeckSpec.Space (p.comp f) b)] [CWStructure (DeckSpec.Space p b)]
    {P : Frame (p.comp f) b (emptySubcomplex W) η l}
    {R : Frame p b (emptySubcomplex Z) ω r}
    {C D : Chains (Pi1 Y b)} {e : Enumeration P C} {d : Enumeration R D}
    {j : SimpleMaps.Map C D}
    {F : CellularMap (DeckSpec.Space (p.comp f) b) (DeckSpec.Space p b)}
    {h : MapsTo F.map P.B.carrier R.B.carrier}
    (real : Realizes e d j F h) (eq : ∀ x, (F.map x).val = (f x.val.1,x.val.2))
    (H : C(unitInterval × X,Z)) (y : Y) (hp : ∀ t x, p (H (t,x)) = y)
    (cell : ∀ n x, x ∈ skeletonLT X n → H (1,x) ∈ skeletonLT Z n)
    {k : ℕ} (hk : 2 ≤ k) (em : ∀ n, n ≠ 0 → n ≠ k → IsEmpty (Cell X n))
    (t : Index (emptySubcomplex X) k) (ht : ∀ c : Index (emptySubcomplex X) k, c = t)
    (c : RelCell (emptySubcomplex W) k)
    (disk : ∀ z, f (characteristic W k c.val z) = H (1,characteristic X k t.val z)) :
    ∃ (w : HCover.Spec.Total b) (v : C(X,DeckSpec.Space p b)) (x : D.V k),
      (∀ u, (v u).val = (H (0,u),w)) ∧ Represents d ∅ v k x ∧
      ∃ y, x = j.app k (Pi.single ((e.index k).symm c) 1) + D.d k y := by
  let a := P.idx k ⟨c,l k c⟩
  let L := F.map.comp (l k c).val
  have hd (z) : (L z).val.1 = H (1,characteristic X k t.val z) := by
    change (F.map _).val.1 = _
    rw [eq]
    exact (congrArg f ((l k c).property z)).trans (disk z)
  obtain ⟨w,v,hv,G,hG,hw,hD,⟨K⟩⟩ := liftCenter R H y hp cell t L hd
  obtain ⟨x,hx,z,hz⟩ := diskRepresentative d G hG v hv K k hk em η t ht
  have he : diskMap _ k t ≫ onLayer _ R.B G hG k = diskMap _ k a ≫ onLayer P.B R.B F h k := by
    apply PairMap.ext
    ext u
    apply Subtype.ext
    change G.map (characteristic X k t.val u.down) = F.map (characteristic _ k a.val u.down)
    unfold a
    rw [P.chart]
    exact hD _
  have hh : layerPush _ R.B G hG k (diskClass _ k t (η k)) =
      layerPush P.B R.B F h k (diskClass _ k a (η k)) := by
    have h' := congrArg (relativeHomologyFunctor ℤ ℤ (k : ℤ)).map he
    simp only [Functor.map_comp] at h'
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h') (η k 1)
  refine ⟨w,v,x,hw,hx,z,?_⟩
  rw [hz,hh,← diskColumn e k c,real]

open P202.Topology.MappingCylinder
set_option maxHeartbeats 5000000 in
lemma centers {N : Manifold} {m k : ℕ} {a : Fin m → Tube N (k+1) (k+1)}
    {A : Adapted a} {B Q : Subcomplex Y} {g : C(N,Y)} [ConnectedSpace Y]
    (L : Models A Q B b g) (M : letI := A.pair.cw; CoreModel A L.data.ω L.h L.data.u)
    (hk : 2 ≤ k) (y : Fin m → Y) (iy : Function.Injective y) (hy : Q.carrier = range y)
    (hq : Q.carrier ⊆ skeleton Y 0) (hg : ∀ i z, g (attach (a i) z) = y i) :
    letI := A.pair.cw
    Nonempty (Centers A L.data.ω L.h L.data.u) := by
  letI := A.pair.cw
  letI := subcomplexCWStructure A.U
  letI := M.sphereCW
  letI := M.fin
  obtain ⟨η,l,r,cx,cz,P,R,e,d,F,hF,real,eq,lab⟩ := M.based
  have red := throughCore L M hk y iy hy hq hg real eq lab
  let t : Index (emptySubcomplex (CoreSpec.Sphere (k+1))) k :=
    ⟨M.t,by simp [emptySubcomplex]⟩
  have ht (c : Index (emptySubcomplex (CoreSpec.Sphere (k+1))) k) : c = t :=
    Subtype.ext (M.ht c.val)
  let H (i : Fin m) : C(unitInterval × CoreSpec.Sphere (k+1),A.U) :=
    ⟨fun z => M.H (z.1,(i,z.2)),M.H.continuous.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩
  have he (i x) : H i (1,x) = M.f (i,x) := M.H.apply_one _
  have cell (i : Fin m) (n x) (hx : x ∈ skeletonLT (CoreSpec.Sphere (k+1)) n) :
      H i (1,x) ∈ skeletonLT A.U n := by
    rw [he]
    apply Cells.cellular_skeletonLT M.f M.cell
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨c,z,rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨j,hj,mem_iUnion.mpr ⟨(i,c),z,rfl⟩⟩
  choose w v c hv hc hb using fun i => column real eq (H i) (y i)
    (fun t x => coreConstant L M y hg t i x) (cell i) hk M.em t ht
    (copyIndex k M.t M.ht i) (fun z => (he i (characteristic _ k M.t z)).symm)
  have geo : Geometric A L.data.ω L.h L.data.u c := by
    refine ⟨r,cz,R,d,lab,fun i => ?_⟩
    obtain ⟨h,z,o,hz,hc'⟩ := hc i
    refine ⟨w i,v i,h,z,o,?_,hz,fun j => congrFun hc' j⟩
    intro x
    rw [hv]
    have h0 : H i (0,x) = M.u (i,x,CoreSpec.center (k+1)) := M.H.apply_zero _
    rw [h0]
    exact Prod.ext (M.tube i x _) rfl
  exact ⟨⟨c,geometricClosed _ _ _ geo (by omega),
    fun i => partKilled L.data.tubes hq k (by omega) (c i),geo,
    boundaryReduction _ red (by omega) (partRanks L.data.tubes hq).2 hb⟩⟩

theorem localKernels : TubeLocalKernelsSpec.localKernels := by
  intro N m k a A Y _ _ _ _ Q B b g T hk inj y iy hy hq hg
  letI := A.pair.cw
  obtain ⟨hu,hs⟩ := low T (by omega) inj y iy hy hq hg
  obtain ⟨M⟩ := coreModel T (by omega) inj y hg
  exact ⟨hu,hs,centers T M hk y iy hy hq hg⟩

end IndexGeometry.TOP08.TubeLocalKernels
