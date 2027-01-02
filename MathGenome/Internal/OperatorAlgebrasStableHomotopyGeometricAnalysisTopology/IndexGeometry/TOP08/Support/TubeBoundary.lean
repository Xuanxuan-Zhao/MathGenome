import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TubeBoundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TubeModels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelBlockSum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Subdivision

noncomputable section
namespace IndexGeometry.TOP08.TubeBoundary
open P202.Cellular P202Specs.Topology P202.Topology P202.Topology.MappingCylinder
open JointTopology.Homotopy HCover.Spec SubgroupCover
open SimpleMaps SimpleMaps.Transport SimpleMaps.GeometryRows DeckSpec KernelSpec
open KTheoryFoundations.RelativeObstructionStages TubeModelsSpec
open scoped MonoidAlgebra
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
section
open Path.Homotopic.Quotient P202.Topology.SubgroupCoverConstruction
variable {b c : Z}
def shift (h : PathClass c b) (x : Total b) : Total c :=
  mkClass ⊥ (h.trans x.2.out)

lemma shift_mk (h : PathClass c b) {z : Z} (a : PathClass b z) :
    shift h (mkClass ⊥ a) = mkClass ⊥ (h.trans a) := by
  have e : (Quotient.mk (classSetoid b ⊥ z) a).out = a :=
    HCover.class_injective (congrArg (Sigma.mk z) (Quotient.out_eq _))
  change mkClass ⊥ (h.trans (Quotient.mk (classSetoid b ⊥ z) a).out) = _
  rw [e]

lemma continuous_shift (h : PathClass c b) : Continuous (shift h) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨z,a,U,hU,hz,rfl⟩
  suffices shift h ⁻¹' sheet ⊥ a U = sheet ⊥ (h.symm.trans a) U by
    rw [this]; exact sheet_isOpen ⊥ _ hU hz
  ext q
  obtain ⟨⟨w,d⟩,rfl⟩ := (HCover.identification b).2 q
  change (∃ η : SourcePath z w, (∀ t, η t ∈ U) ∧
    mkClass ⊥ (a.trans (Path.Homotopic.Quotient.mk η)) = shift h (mkClass ⊥ d)) ↔
    ∃ η : SourcePath z w, (∀ t, η t ∈ U) ∧
    mkClass ⊥ ((h.symm.trans a).trans (Path.Homotopic.Quotient.mk η)) = mkClass ⊥ d
  apply exists_congr
  intro η
  apply and_congr_right
  intro _
  rw [shift_mk,trans_assoc,HCover.class_injective.eq_iff,HCover.class_injective.eq_iff]
  constructor
  · intro e; rw [e,← trans_assoc,symm_trans,refl_trans]
  · intro e; rw [← e,← trans_assoc,trans_symm,refl_trans]

def conjugate (h : PathClass c b) : Pi1 Z b →* Pi1 Z c where
  toFun g := ofClass (h.trans ((pathClass g).trans h.symm))
  map_one' := by
    change ofClass (h.trans ((Path.Homotopic.Quotient.refl b).trans h.symm)) = _
    rw [refl_trans,trans_symm]; rfl
  map_mul' g k := by
    change ofClass (h.trans (((pathClass g).trans (pathClass k)).trans h.symm)) =
      ofClass ((h.trans ((pathClass g).trans h.symm)).trans
        (h.trans ((pathClass k).trans h.symm)))
    simp only [trans_assoc,← trans_assoc h.symm h,symm_trans,refl_trans]

lemma changeBase (p : C(X,Z)) (h : PathClass c b) :
    Nonempty (Over p p b c (conjugate h)) := by
  refine ⟨⟨⟨fun z => ⟨(z.val.1,shift h z.val.2),z.property⟩,
    (continuous_fst.comp continuous_subtype_val |>.prodMk
      ((continuous_shift h).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩,
    fun _ => rfl,?_⟩⟩
  intro g x
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change shift h (prepend g x.val.2) = prepend (conjugate h g) (shift h x.val.2)
  generalize x.val.2 = y
  obtain ⟨⟨w,d⟩,rfl⟩ := (HCover.identification b).2 y
  change shift h (prepend g (mkClass ⊥ d)) = prepend _ (shift h (mkClass ⊥ d))
  rw [HCover.prependClass,shift_mk,shift_mk,HCover.prependClass]
  change _ = mkClass ⊥ ((h.trans ((pathClass g).trans h.symm)).trans (h.trans d))
  rw [trans_assoc,trans_assoc,← trans_assoc h.symm h,symm_trans,refl_trans]
end

variable [CWStructure X] [CWStructure Y] [CWStructure Z]

lemma baseZero {f : C(X,Y)} {b : Y} (h : SimpleSpec.torsion f b 0) (c : Y) :
    SimpleSpec.torsion f c 0 := by
  obtain ⟨fx,fy,cx,cy,⟨e,rfl⟩,g,hg,H,r⟩ := h
  let k := replace e H
  letI := Cells.cwStructure g hg
  letI := (IndexGeometry.TOP08.Covering.cw Y).2.1
  obtain ⟨t,ht,_⟩ := existenceProof k c
  obtain ⟨_,_,a,ha⟩ := (cylinderProof k hg c).1
  have d := ((cylinderProof k hg c).2 a ha).2 t
  obtain ⟨F⟩ := changeBase (retract g) (Path.Homotopic.Quotient.mk
    (PathConnectedSpace.somePath c b))
  have eq := relativeMap F ((IndexGeometry.TOP08.Covering.cw Y).2.2.2 c).2.1.1 r
    (d.1.mpr (d.2.mpr ht))
  rw [map_zero] at eq
  exact (invarianceProof _ _ H c 0).mpr (eq.symm ▸ ht)

lemma subEq {A B : Subcomplex X} (h : A.carrier = B.carrier) : A = B := by
  have e : A.cells = B.cells := by
    funext n
    ext i
    rw [DeckChains.cell_mem A i (TubeModels.origin n),h,DeckChains.cell_mem B i (TubeModels.origin n)]
  cases A; cases B; congr

lemma simpleComp {f : C(X,Y)} {g : C(Y,Z)} (hf : SimpleSpec.simple f)
    (hg : SimpleSpec.simple g) : SimpleSpec.simple (g.comp f) := by
  obtain ⟨fx,_,⟨u,rfl⟩,F⟩ := hf
  obtain ⟨_,fz,⟨v,rfl⟩,G⟩ := hg
  refine ⟨fx,fz,⟨u.trans v,rfl⟩,fun z => ?_⟩
  obtain ⟨D,E,hE,hD,d,b,hd,td⟩ := G z
  letI := subcomplexCWStructure D
  letI := subcomplexCWStructure E
  have hb : D.carrier = connectedComponent (v.invFun z) := by
    have mem : v.invFun z ∈ D.carrier := by
      rw [hD,hE]
      obtain ⟨R⟩ := v.right_inv
      let p := (R.evalAt z).symm
      have hh := p.continuous.mapsTo_connectedComponent 0 (show (1 : unitInterval) ∈ connectedComponent 0 by simp [PreconnectedSpace.connectedComponent_eq_univ])
      rw [p.source,p.target] at hh
      exact hh
    refine Set.Subset.antisymm ((isConnected_iff_connectedSpace.mpr td.2.2.1).subset_connectedComponent mem) ?_
    rw [hD,hE] at mem ⊢
    exact (v.toFun.continuous.mapsTo_connectedComponent _).mono_right (connectedComponent_eq mem).symm.le
  obtain ⟨A,B,hB,hA,a,c,ha,ta⟩ := F (v.invFun z)
  obtain rfl := subEq (hB.trans hb.symm)
  letI := subcomplexCWStructure A
  refine ⟨A,E,hE,by rw [hA,hD]; rfl,d.comp a,d c,fun x => ?_,?_⟩
  · exact (hd _).trans (congrArg v.toFun (ha x))
  · simpa using compositionProof a d c 0 0 ta (baseZero td (d c))

variable [ConnectedSpace Z]

/-- A connected block with the basepoint in the ambient space. The
coefficient comparison factors through the component inclusion followed
by the change of basepoint on the ambient cover. -/
lemma block {f : C(X,Y)} (hf : IsCellular f) {y : Y} (ht : SimpleSpec.torsion f y 0)
    (p : C(Y,Z)) (b : Z) :
    ∃ (C D K : Chains (Pi1 Z b)) (a : Map C D),
      Relative f p b (emptySubcomplex X) (emptySubcomplex Y) a K ∧ torsion a 0 := by
  obtain ⟨fx,fy,cx,cy,⟨u,rfl⟩,_⟩ := id ht
  have hp := ((IndexGeometry.TOP08.Covering.cw Z).2.2.2 b).2.1.1
  obtain ⟨ω,hw⟩ := DeckChains.coneCoordinates.{0}
  obtain ⟨W,l,⟨P⟩⟩ := frameExists (p.comp u.toFun) b (emptySubcomplex X) hp ω
  obtain ⟨W',k,⟨Q⟩⟩ := frameExists p b (emptySubcomplex Y) hp ω
  obtain ⟨C,⟨e⟩⟩ := enumerate P
  obtain ⟨D,⟨d⟩⟩ := enumerate Q
  obtain ⟨cw,_,M,t,r,m,E₀,E,hm,_,_,_,_,h₀,h₁,h₂,d₀,ds⟩ :=
    hw u.toFun hf p b _ _ hp emptySubcomplex_carrier emptySubcomplex_carrier l k P Q
  obtain ⟨a,ha⟩ := enumerateMap e d m hm.2
  obtain ⟨K,hK⟩ := Kernel.existsFiberProof a
  have H : Relative u.toFun p b (emptySubcomplex X) (emptySubcomplex Y) a K :=
    ⟨hK,ω,l,k,W,W',P,Q,e,d,m,hm,ha⟩
  refine ⟨C,D,K,a,H,?_⟩
  obtain ⟨w,hw,_⟩ := chainExistenceProof a (Kernel.ambientEquivalence u p b a H hf)
  suffices w = 0 by exact this ▸ hw
  obtain ⟨T,c,L,V,hv⟩ := hw
  let _ := Cells.cwStructure u.toFun hf
  have rt : SimpleSpec.relative (bottomSubcomplex u.toFun hf)
      (p.comp (retract u.toFun)) b w :=
    ⟨T,conePresents e d M m a ha t r E₀ E h₀ h₁ h₂ d₀ ds c,L,V,hv⟩
  obtain ⟨_,_,z,hz⟩ := (cylinderProof u hf y).1
  have h := ((cylinderProof u hf y).2 z hz).2 0
  letI := (IndexGeometry.TOP08.Covering.cw Z).2.1
  obtain ⟨F⟩ := post (p := retract u.toFun) (b := y) p
  let path := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b (p y))
  obtain ⟨L⟩ := changeBase (p.comp (retract u.toFun)) path
  let R : Over (retract u.toFun) (p.comp (retract u.toFun)) y b
      ((conjugate path).comp (inducedAt p y)) :=
    ⟨L.map.comp F.map,fun x => (L.base _).trans (F.base x),fun g x => by
      simp only [ContinuousMap.comp_apply,F.equiv,L.equiv,MonoidHom.comp_apply]⟩
  exact (relativeMap R hp (h.1.mpr (h.2.mpr ht)) rt).symm.trans (map_zero _)

section
open KernelBlockSum
variable {G I : Type} [Group G] {C D : I → Chains G} {M N : Chains G}
  {p : ∀ i, Map (C i) M} {r : ∀ i, Map (D i) N}

lemma byBlocks (P : Partition p) (s : ℤ) {V : Type} [AddCommGroup V] [Module ℤ[G] V]
    (u v : M.V s →ₗ[ℤ[G]] V)
    (h : ∀ i x, u ((p i).app s x) = v ((p i).app s x)) : u = v := by
  apply (Pi.basisFun ℤ[G] (Fin (M.r s))).ext
  intro j
  obtain ⟨⟨i,a⟩,rfl⟩ := (P.idx s).surjective j
  have e := h i (unit (P.w s i a)⁻¹ • Pi.single a 1)
  rw [map_smul,P.basis,smul_smul,show unit (P.w s i a)⁻¹ * unit (P.w s i a) = 1 by
    simpa only [inv_inv] using timesInv (P.w s i a)⁻¹,one_smul] at e
  simpa using e

def proj (P : Partition p) (i : I) (s : ℤ) : M.V s →ₗ[ℤ[G]] (C i).V s :=
  LinearMap.pi fun j => (LinearMap.proj (P.idx s ⟨i,j⟩)).smulRight (unit (P.w s i j)⁻¹)

lemma proj_self (P : Partition p) (i : I) (s : ℤ) (x) :
    proj P i s ((p i).app s x) = x := by
  suffices (proj P i s).comp ((p i).app s) = LinearMap.id from DFunLike.congr_fun this x
  apply (Pi.basisFun ℤ[G] _).ext
  intro j
  funext k
  by_cases h : j = k
  · subst k
    simp [proj,P.basis,timesInv]
  · simp [proj,P.basis,h,Ne.symm h]

lemma proj_other (P : Partition p) {i j : I} (ne : i ≠ j) (s : ℤ) (x) :
    proj P i s ((p j).app s x) = 0 := by
  suffices (proj P i s).comp ((p j).app s) = 0 from DFunLike.congr_fun this x
  apply (Pi.basisFun ℤ[G] _).ext
  intro a
  funext k
  simp [proj,P.basis,ne,Ne.symm ne]

def projectBlock (P : Partition p) (i : I) : Map M (C i) where
  app := proj P i
  comm s x := by
    apply DFunLike.congr_fun (byBlocks P (s+1) (((C i).d s).comp (proj P i (s+1)))
      ((proj P i s).comp (M.d s)) ?_) x
    intro j y
    by_cases h : i = j
    · subst j; simp [proj_self,(p i).comm]
    · simp [proj_other P h,(p j).comm]

lemma sumSimple [Finite I] (P : Partition p) (R : Partition r)
    (f : Map M N) (h : ∀ i, Map (C i) (D i)) (hh : ∀ i, torsion (h i) 0)
    (comm : ∀ i s x, f.app s ((p i).app s x) = (r i).app s ((h i).app s x)) :
    torsion f 0 := by
  obtain ⟨A,B,a,b,l,m,u,hm,hl,hu,hmu⟩ := assemble I (projectBlock P) r h hh
  have right : torsion u 0 := by
    apply KernelBlockSum.mono
    intro t
    refine ⟨(b t).symm.trans (R.idx t),fun j =>
      R.w t ((b t).symm j).1 ((b t).symm j).2,?_⟩
    intro j
    obtain ⟨⟨i,k⟩,rfl⟩ := (b t).surjective j
    simp only [hu,R.basis,Equiv.trans_apply,Equiv.symm_apply_apply]
    erw [(b t).symm_apply_apply]
  have hlp (s : ℤ) (i : I) j :
      l.app s ((p i).app s (Pi.single j 1)) = Pi.single (a s ⟨i,j⟩) 1 := by
    funext k
    obtain ⟨⟨d,c⟩,rfl⟩ := (a s).surjective k
    rw [hl]
    by_cases hd : d = i
    · subst d; simp [projectBlock,proj_self,Pi.single_apply]
    · simp [projectBlock,proj_other P hd,hd]
  have left : torsion l 0 := by
    apply KernelBlockSum.mono
    intro s
    refine ⟨(P.idx s).symm.trans (a s),fun j =>
      (P.w s ((P.idx s).symm j).1 ((P.idx s).symm j).2)⁻¹,?_⟩
    intro j
    obtain ⟨⟨i,k⟩,rfl⟩ := (P.idx s).surjective j
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,← hlp,P.basis,map_smul,smul_smul]
    erw [(P.idx s).symm_apply_apply]
    rw [show unit (P.w s i k)⁻¹ * unit (P.w s i k) = 1 by
      simpa only [inv_inv] using timesInv (P.w s i k)⁻¹,one_smul]
  have eq : f = comp (comp u m) l := by
    suffices f.app = (comp (comp u m) l).app by cases f; congr
    funext s
    apply byBlocks P
    intro i x
    suffices (f.app s).comp ((p i).app s) =
        ((comp (comp u m) l).app s).comp ((p i).app s) from DFunLike.congr_fun this x
    apply (Pi.basisFun ℤ[G] _).ext
    intro j
    simp only [Pi.basisFun_apply,LinearMap.comp_apply,comm,comp,hlp,hmu]
  rw [eq]
  exact KernelBlockSum.simpleComp left (KernelBlockSum.simpleComp hm right)
end

section
variable {b : Z} {p : C(X,Z)} {q : C(Y,Z)} {C D : Chains (Pi1 Z b)}

structure Chart (p : C(X,Z)) (C : Chains (Pi1 Z b)) where
  ω : Orient
  l : Choices p b (emptySubcomplex X)
  cover : CWStructure (DeckSpec.Space p b)
  P : letI := cover
      Frame p b (emptySubcomplex X) ω l
  e : letI := cover
      Enumeration P C

def Chart.cells (U : Chart p C) (n : ℕ) : Fin (C.r n) ≃ Cell X n :=
  letI := U.cover
  (U.e.index n).trans (DeckChains.Assembly.absCell emptySubcomplex_carrier n)

def Reads (U : Chart p C) (V : Chart q D) (f : C(X,Y)) (a : Map C D) : Prop :=
  letI := U.cover
  letI := V.cover
  ∃ (F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b))
    (h : Set.MapsTo F.map U.P.B.carrier V.P.B.carrier),
    (∀ w, (F.map w).val = (f w.val.1,w.val.2)) ∧ Realizes U.e V.e a F h

lemma ofRelative {f : C(X,Y)} {K : Chains (Pi1 Z b)} {a : Map C D}
    (h : Relative f q b (emptySubcomplex X) (emptySubcomplex Y) a K) :
    ∃ (U : Chart (q.comp f) C) (V : Chart q D), Reads U V f a := by
  obtain ⟨_,ω,l,k,W,W',P,Q,e,d,m,⟨⟨F,hF,valF,hm⟩,_⟩,entries⟩ := h
  exact ⟨⟨ω,l,W,P,e⟩,⟨ω,k,W',Q,d⟩,F,hF,valF,realizeEntries e d a m F hF hm entries⟩

lemma Reads.comp {T : Type} [TopologicalSpace T] [CWStructure T] {r : C(T,Z)}
    {E : Chains (Pi1 Z b)} {U : Chart p C} {V : Chart q D} {W : Chart r E}
    {f : C(X,Y)} {g : C(Y,T)} {a : Map C D} {d : Map D E}
    (ha : Reads U V f a) (hd : Reads V W g d) : Reads U W (g.comp f) (SimpleMaps.comp d a) := by
  letI := U.cover
  letI := V.cover
  letI := W.cover
  obtain ⟨F,hF,eF,u⟩ := ha
  obtain ⟨H,hH,eH,v⟩ := hd
  refine ⟨H.comp F,hH.comp hF,?_,realizeComp U.e V.e W.e u v⟩
  intro x
  change (H.map (F.map x)).val = _
  rw [eH,eF]
  rfl

lemma Reads.unique {U : Chart p C} {V : Chart q D}
    {f : C(X,Y)} {a d : Map C D} (h : Reads U V f a) (k : Reads U V f d) :
    ∀ i x, a.app i x = d.app i x := by
  letI := U.cover
  letI := V.cover
  obtain ⟨F,hF,eF,u⟩ := h
  obtain ⟨H,hH,eH,v⟩ := k
  have e : F = H := by
    have em : F.map = H.map := ContinuousMap.ext fun x => Subtype.ext ((eF x).trans (eH x).symm)
    cases F; cases H; congr
  subst H
  rintro (n|n) x
  · obtain ⟨y,rfl⟩ := (coord U.e n).surjective x
    exact (u n y).trans (v n y).symm
  · funext j
    have := V.e.negative (Int.negSucc n) (by omega)
    have := j.isLt
    omega

open private skeletal from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks
open private orient from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftRealization

lemma readsOf (U : Chart p C) (V : Chart q D) (f : C(X,Y)) (hf : IsCellular f)
    (e : ∀ x, q (f x) = p x) : ∃ a, Reads U V f a := by
  letI := U.cover
  letI := V.cover
  let F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b) :=
    ⟨⟨fun z => ⟨(f z.val.1,z.val.2),(e _).trans z.property⟩,
      ((f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩,
      fun n z hz => (skeletal V.P n _).mpr
        (Cells.cellular_skeletonLT f hf ((skeletal U.P n z).mp hz))⟩
  have h : Set.MapsTo F.map U.P.B.carrier V.P.B.carrier := by
    rw [U.P.carrier,emptySubcomplex_carrier,Set.preimage_empty]
    exact Set.mapsTo_empty _ _
  obtain ⟨a,ha⟩ := realize U.e V.e F h (fun _ _ => rfl)
  exact ⟨a,F,h,fun _ => rfl,ha⟩

open JointTopology.CellComparison JointTopology.CellChains KTheoryFoundations.EquivariantPrismChainsSpec

lemma Reads.basis {U : Chart p C} {V : Chart q D} {f : C(X,Y)} {a : Map C D}
    (ha : Reads U V f a) (n : ℕ) (i : Fin (C.r n)) (j : Fin (D.r n))
    (he : ∀ z, f (characteristic X n (U.cells n i) z) = characteristic Y n (V.cells n j) z) :
    ∃ w : Weight (Pi1 Z b), a.app n (Pi.single i 1) = unit w • Pi.single j 1 := by
  letI := U.cover
  letI := V.cover
  obtain ⟨F,h,e,H⟩ := ha
  let u := U.e.index n i
  let v := V.e.index n j
  let t : Lift q b v.val :=
    ⟨F.map.comp (U.l n u).val,fun z => by
      change (F.map _).val.1 = _
      rw [e]
      exact (congrArg f ((U.l n u).property z)).trans (he z)⟩
  have hp := ((IndexGeometry.TOP08.Covering.cw Z).2.2.2 b).2.1.1
  obtain ⟨g,hg⟩ := (DeckChains.translate_bijective hp (V.l n v)).surjective t
  obtain ⟨s,hs⟩ := orient (U.ω n) (V.ω n)
  let x := U.P.idx n ⟨u,U.l n u⟩
  let y := V.P.idx n ⟨v,V.l n v⟩
  have eq : layerPush U.P.B V.P.B F h n (diskClass U.P.B n x (U.ω n)) =
      leftC V.P.action g n (diskClass V.P.B n y (U.ω n)) := by
    apply Eq.trans (b := diskClass V.P.B n (V.P.idx n ⟨v,t⟩) (U.ω n))
    · apply DeckChains.push_disk
      intro z
      unfold x
      rw [U.P.chart,V.P.chart]
      rfl
    · symm
      apply DeckChains.push_disk
      intro z
      unfold y
      rw [V.P.chart,V.P.chart,V.P.acts]
      exact congrArg (fun r : Lift q b v.val => r.val z) hg
  have sign : diskClass V.P.B n y (U.ω n) = (s : ℤ) • diskClass V.P.B n y (V.ω n) := by
    unfold diskClass
    rw [hs]
    exact map_zsmul _ _ _
  have src : coord U.e n (diskClass U.P.B n x (U.ω n)) = Pi.single i 1 := by
    change readRows _ (U.P.coord n _) = _
    unfold diskClass x u
    rw [U.P.gen,readRows_single]
  refine ⟨(s,g),?_⟩
  rw [← src,H,eq,sign]
  change readRows _ (V.P.coord n _) = _
  have dst : V.P.coord n (diskClass V.P.B n y (V.ω n)) = Finsupp.single v 1 := V.P.gen n v
  rw [map_zsmul,map_zsmul,V.P.equivariant,dst,Finsupp.smul_single,smul_eq_mul,mul_one,Finsupp.smul_single,
    ← readRows_single (b := b) (V.e.index n) j,← map_smul,Finsupp.smul_single]
  simp [unit,v]
end

section
variable {I : Type} {b : Z} {p : C(X,Z)} {C : Chains (Pi1 Z b)}
    {D : I → Chains (Pi1 Z b)}

def splitCells (A : I → Subcomplex X) (H : ∀ x, ∃! i, x ∈ (A i).carrier) (n : ℕ) :
    (Σ i, (A i).cells n) ≃ Cell X n := by
  have h (c : Cell X n) : ∃! i, c ∈ (A i).cells n := by
    simp only [fun i => DeckChains.cell_mem (A i) c (TubeModels.origin n)]
    exact H _
  refine Equiv.ofBijective (fun z => z.2.val) ⟨?_,?_⟩
  · rintro ⟨i,c,hc⟩ ⟨j,d,hd⟩ (e : c = d)
    subst d
    obtain rfl := (h c).unique hc hd
    rfl
  · intro c
    obtain ⟨i,hi,_⟩ := h c
    exact ⟨⟨i,c,hi⟩,rfl⟩

lemma partition (A : I → Subcomplex X) (H : ∀ x, ∃! i, x ∈ (A i).carrier)
    (U : Chart p C) (q : ∀ i, C(A i,Z))
    (V : ∀ i, letI := subcomplexCWStructure (A i)
              Chart (q i) (D i))
    (a : ∀ i, Map (D i) C)
    (ha : ∀ i, letI := subcomplexCWStructure (A i)
               Reads (V i) U (inc (A i)) (a i)) :
    Nonempty (KernelBlockSum.Partition a) := by
  letI := U.cover
  let cells (n : ℕ) (i : I) : Fin ((D i).r n) ≃ (A i).cells n :=
    letI := subcomplexCWStructure (A i)
    (V i).cells n
  have neg (n : ℕ) (i : I) (j : Fin ((D i).r (.negSucc n))) : False := by
    letI := subcomplexCWStructure (A i)
    letI := (V i).cover
    have := (V i).e.negative (.negSucc n) (by omega)
    have := j.isLt
    omega
  let idx : KernelBlockSum.Ix D C
    | .ofNat n => (Equiv.sigmaCongrRight (cells n)).trans
        ((splitCells A H n).trans (U.cells n).symm)
    | .negSucc n => by
      letI : IsEmpty (Σ i, Fin ((D i).r (.negSucc n))) := ⟨fun z => neg n z.1 z.2⟩
      letI : IsEmpty (Fin (C.r (.negSucc n))) := by
        rw [U.e.negative _ (by omega)]
        infer_instance
      exact Equiv.equivOfIsEmpty _ _
  have basis (s : ℤ) (i : I) (j : Fin ((D i).r s)) :
      ∃ w : Weight (Pi1 Z b), (a i).app s (Pi.single j 1) =
        unit w • Pi.single (idx s ⟨i,j⟩) 1 := by
    cases s with
    | negSucc n => exact (neg n i j).elim
    | ofNat n =>
      letI := subcomplexCWStructure (A i)
      apply (ha i).basis n
      intro z
      have e : U.cells n (idx (.ofNat n) ⟨i,j⟩) = (cells n i j).val :=
        (U.cells n).apply_symm_apply _
      rw [e]
      rfl
  choose w hw using basis
  exact ⟨⟨idx,w,hw⟩⟩
end

lemma finiteComponents {I : Type} [Finite (Σ n, Cell Y n)] (B : I → Subcomplex Y)
    (h : Function.Injective fun i => (B i).carrier) : Finite I := by
  apply Finite.of_injective (fun i => {c : Σ n, Cell Y n | c.2 ∈ (B i).cells c.1})
  intro i j e
  apply h
  have eq : (B i).cells = (B j).cells := by
    funext n
    ext c
    exact Set.ext_iff.mp e ⟨n,c⟩
  change (B i).carrier = (B j).carrier
  unfold Subcomplex.carrier
  rw [eq]

lemma restrictBlock {f : C(X,Y)} (hf : IsCellular f) (p : C(Y,Z)) (b : Z)
    (A : Subcomplex X) (B : Subcomplex Y) (k : C(A,B))
    (hk : ∀ x, (k x).val = f x.val) (y : B)
    (ht : letI := subcomplexCWStructure A
          letI := subcomplexCWStructure B
          SimpleSpec.torsion k y 0)
    {C D : Chains (Pi1 Z b)} (U : Chart (p.comp f) C) (V : Chart p D)
    {a : Map C D} (ha : Reads U V f a) :
    letI := subcomplexCWStructure A
    letI := subcomplexCWStructure B
    ∃ (L R : Chains (Pi1 Z b)) (d : Map L R)
      (S : Chart ((p.comp (inc B)).comp k) L) (T : Chart (p.comp (inc B)) R)
      (l : Map L C) (r : Map R D),
      Reads S U (inc A) l ∧ Reads T V (inc B) r ∧ torsion d 0 ∧
      ∀ s x, a.app s (l.app s x) = r.app s (d.app s x) := by
  letI := subcomplexCWStructure A
  letI := subcomplexCWStructure B
  have cell : IsCellular k := by
    intro n x hx
    rw [TubeModels.skel,hk]
    exact hf n ((TubeModels.skel A x n).mp hx)
  obtain ⟨L,R,_,d,rel,hd⟩ := block cell ht (p.comp (inc B)) b
  obtain ⟨S,T,st⟩ := ofRelative rel
  obtain ⟨l,hl⟩ := readsOf S U (inc A) (fun n x hx => (TubeModels.skel A x n).mp hx)
    (fun x => congrArg p (hk x).symm)
  obtain ⟨r,hr⟩ := readsOf T V (inc B) (fun n x hx => (TubeModels.skel B x n).mp hx)
    (fun _ => rfl)
  refine ⟨L,R,d,S,T,l,r,hl,hr,hd,?_⟩
  have e : (inc B).comp k = f.comp (inc A) := ContinuousMap.ext hk
  have t := st.comp hr
  rw [e] at t
  exact (hl.comp ha).unique t

/-- Ambient simple torsion for the supplied cellular map and for every
absolute model. Components are indexed by their underlying sets. -/
theorem ambient {f : C(X,Y)} (hf : IsCellular f) (hs : SimpleSpec.simple f)
    (p : C(Y,Z)) (b : Z) {C D K : Chains (Pi1 Z b)} (a : Map C D)
    (h : Relative f p b (emptySubcomplex X) (emptySubcomplex Y) a K) : torsion a 0 := by
  classical
  obtain ⟨_,fy,_,parts⟩ := hs
  obtain ⟨U,V,ha⟩ := ofRelative h
  let I := Set.range (connectedComponent : Y → Set Y)
  choose y hy using fun i : I => i.property
  choose A B hB hA k z hk ht using fun i : I => parts (y i)
  have e (i : I) : (B i).carrier = i.val := (hB i).trans (hy i)
  letI : Finite I := finiteComponents B (fun i j eq =>
    Subtype.ext ((e i).symm.trans (eq.trans (e j))))
  have cover (x : Y) : ∃! i : I, x ∈ (B i).carrier := by
    let j : I := ⟨connectedComponent x,Set.mem_range_self x⟩
    refine ⟨j,?_,?_⟩
    · change x ∈ (B j).carrier
      rw [e]; exact mem_connectedComponent
    intro i hi
    change x ∈ (B i).carrier at hi
    rw [hB] at hi
    exact Subtype.ext ((hy i).symm.trans (connectedComponent_eq hi))
  have pre (x : X) : ∃! i : I, x ∈ (A i).carrier := by
    simp only [hA,Set.mem_preimage]
    exact cover (f x)
  choose L R d S T l r hl hr hd comm using fun i : I =>
    restrictBlock hf p b (A i) (B i) (k i) (hk i) (z i) (ht i) U V ha
  obtain ⟨P⟩ := partition A pre U (fun i => (p.comp (inc (B i))).comp (k i)) S l hl
  obtain ⟨Q⟩ := partition B cover V (fun i => p.comp (inc (B i))) T r hr
  exact sumSimple P Q a d hd comm

open IndexGeometry.GEO12 NormalMapSpec CoreSpec TubeAdaptedSpec Subdivision

lemma adapt {N : Manifold} {m k : ℕ} {a : Fin m → Tube N (k+1) (k+1)}
    (A : Adapted a) (P : SimpleSpec.SmoothPair N (bd N)) (B : Subcomplex Y)
    (g : C(N,Y)) (h : letI := P.cw
                      SimpleOn P.sub B g) :
    letI := A.pair.cw
    SimpleOn A.pair.sub B g := by
  letI := P.cw
  letI := subcomplexCWStructure P.sub
  letI := subcomplexCWStructure B
  obtain ⟨f,hf,sf⟩ := h
  letI := A.pair.cw
  letI := subcomplexCWStructure A.pair.sub
  obtain ⟨j,hj,sj⟩ := (A.compare P).2.2
  let e : P.sub ≃ₜ A.pair.sub := Homeomorph.setCongr (P.carrier.trans A.pair.carrier.symm)
  have ej : j = e.toHomotopyEquiv.toFun :=
    ContinuousMap.ext fun x => Subtype.ext (hj x)
  rw [ej] at sj
  exact ⟨_,fun x => hf (e.symm x),simpleComp (inverseProof e.toHomotopyEquiv sj) sf⟩

theorem boundary : TubeBoundarySpec.boundary := by
  intro N m k a A Y _ _ _ Q B b g T P hs
  letI := A.pair.cw
  letI := subcomplexCWStructure A.pair.sub
  letI := subcomplexCWStructure B
  have moved := simpleOnHomotopy (A := A.pair.sub) (B := B) T.H
    (fun t x hx => T.pair t x (A.pair.carrier ▸ hx)) (adapt A P B g hs)
  obtain ⟨u,hu,su⟩ := moved
  obtain ⟨f,hf,real⟩ := T.data.boundary
  have eq : u = f := ContinuousMap.ext fun x => Subtype.ext ((hu x).trans (hf x).symm)
  rw [eq] at su
  exact ambient real.1 su (inc B) b T.data.l.chain (TubeModels.relative real)

end IndexGeometry.TOP08.TubeBoundary
