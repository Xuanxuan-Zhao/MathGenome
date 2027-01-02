import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.KernelInducedRead
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelModelRead
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CapSection
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.KernelInducedRead
open KernelInducedReadSpec KernelModelReadSpec P202.Cellular P202Specs.Topology DeckSpec
open SimpleMaps DualCells SmoothPDSpec SimpleMaps.Transport SimpleMaps.GeometryRows
open KTheoryFoundations.EquivariantPrismChainsSpec
open JointTopology.Homotopy HCover.Spec SubgroupCover CoveringSpec
open CategoryTheory HomologicalComplex
open scoped Simplicial Classical MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

theorem partition : Partition := by
  intro X _ _ T _ x hx R A hA n r m e d σ hσ
  let z : OpenDisk n := ⟨0,by simp⟩
  let y (j : Fin m) := interiorMap X n (d j).val z
  have mem (t) (i : Fin (r t)) : y (σ t i) ∈ connectedComponent (x t) := by
    unfold y
    rw [hσ]
    by_contra h
    apply (e t i).property
    rw [DeckChains.cell_mem _ _ z,hA]
    exact Or.inr h
  constructor
  · rintro ⟨t,i⟩ ⟨u,j⟩ h
    change σ t i = σ u j at h
    have ht := mem t i
    rw [h] at ht
    obtain rfl := (hx _).unique ht (mem u j)
    have eq := hσ t i
    rw [h,hσ] at eq
    obtain rfl := (e t).injective (Subtype.ext eq)
    rfl
  · intro j
    obtain ⟨t,ht,_⟩ := hx (y j)
    have hn : (d j).val ∉ (A t).cells n := by
      rw [DeckChains.cell_mem _ _ z,hA]
      exact fun h => h.elim (fun a => (d j).property ((DeckChains.cell_mem _ _ z).mpr a))
        (fun a => a ht)
    obtain ⟨i,hi⟩ := (e t).surjective ⟨_,hn⟩
    exact ⟨⟨t,i⟩,d.injective (Subtype.ext ((hσ t i).trans (congrArg Subtype.val hi)))⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X]
open P202.Topology.SubgroupCoverConstruction
open Path.Homotopic.Quotient (trans_assoc trans_symm symm_trans trans_refl refl_trans)

theorem liftOver [CWStructure Y] [ConnectedSpace Y] (f : C(X,Y)) (b : Y) (x : X) :
    ∃ φ : Pi1 X x →* Pi1 Y b, Nonempty (Over (ContinuousMap.id X) f x b φ) := by
  let := JointTopology.CWTopology.localPaths X
  have hs := JointTopology.CWTopology.semilocal X
  let := (Covering.cw Y).2.1
  let a : PathClass b (f x) := .mk (PathConnectedSpace.somePath _ _)
  let c : Pi1 Y (f x) →* Pi1 Y b :=
    { toFun := fun g => ofClass (a.trans ((pathClass g).trans a.symm))
      map_one' := by
        apply P202.Topology.pathClass_injective
        simp only [P202.Topology.pathClass_ofClass,P202.Topology.pathClass_one,refl_trans,trans_symm]
      map_mul' := by
        intro g h
        apply P202.Topology.pathClass_injective
        simp only [P202.Topology.pathClass_mul,P202.Topology.pathClass_ofClass,trans_assoc]
        rw [← trans_assoc a.symm,symm_trans,refl_trans] }
  let M (q : Total x) : Total b := mkClass ⊥ (a.trans (q.2.out.map f))
  have hm {w : X} (p : PathClass x w) : M (mkClass ⊥ p) = mkClass ⊥ (a.trans (p.map f)) := by
    have h : (Quotient.mk (classSetoid x ⊥ w) p).out = p :=
      HCover.class_injective (congrArg (Sigma.mk w) (Quotient.out_eq _))
    exact congrArg (fun r : PathClass x w => mkClass ⊥ (a.trans (r.map f))) h
  have cont : Continuous M := by
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨v,d,U,hU,_,rfl⟩
    apply isOpen_iff_forall_mem_open.mpr
    intro q hq
    obtain ⟨⟨w,p⟩,rfl⟩ := (HCover.identification x).2 q
    change M (mkClass ⊥ p) ∈ sheet ⊥ d U at hq
    rw [hm] at hq
    obtain ⟨V,hw,hsub,hV⟩ := neighborhoodBasis X hs w (f ⁻¹' U)
      (hU.1.preimage f.continuous) (sheet_endpoint_mem ⊥ d hq)
    refine ⟨sheet ⊥ p V,?_,sheet_isOpen ⊥ p hV hw,center_mem_sheet ⊥ p hw⟩
    intro r hr
    obtain ⟨η,hη,e⟩ := hr
    change M r ∈ sheet ⊥ d U
    rw [← sheet_recenter ⊥ d (a.trans (p.map f)) hq,← e,hm,DeckChains.trans_map_path,
      ← trans_assoc]
    exact ⟨η.map f.continuous,fun t => hsub (hη t),rfl⟩
  let F : C(IdSpace x, DeckSpec.Space f b) :=
    ⟨fun z => ⟨(z.val.1,M z.val.2),congrArg f z.property⟩,
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (cont.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩
  refine ⟨c.comp (inducedAt f x),⟨F,fun _ => rfl,?_⟩⟩
  intro g z
  refine Subtype.ext (Prod.ext rfl ?_)
  change M (prepend g z.val.2) = prepend (c (inducedAt f x g)) (M z.val.2)
  generalize z.val.2 = q
  obtain ⟨⟨w,p⟩,rfl⟩ := (HCover.identification x).2 q
  dsimp only
  rw [HCover.prependClass,hm,hm,HCover.prependClass,DeckChains.trans_map_path]
  change _ = mkClass ⊥ ((a.trans ((pathClass (inducedAt f x g)).trans a.symm)).trans _)
  rw [trans_assoc,trans_assoc,← trans_assoc a.symm,symm_trans,refl_trans,
    P202.Topology.induced_pathClass]
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]

open JointTopology.CellComparison JointTopology.CellChains JointTopology.CellQuotients
open P202Specs.RelativeSingularChains P202Specs.CellularChains

-- Keep the two group actions separate throughout the inverse comparison.
section
variable {G H : Type} [Group G] [Group H] (φ : G →* H)
theorem inverseNatural {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] {A : Subcomplex X} {B : Subcomplex Y}
    {a : Action G A} {b : Action H B} (P : Comparison a) (Q : Comparison b)
    (f : CellularMap X Y) (h : Set.MapsTo f.map A.carrier B.carrier)
    (hf : ∀ g x, f.map ((a.act g).map x) = (b.act (φ g)).map (f.map x)) :
    ∃ F : CCell A ⟶ CCell B, (∀ n, F.f n = layerPush A B f h n) ∧
     (∀ g n, leftC a g n ≫ F.f n = F.f n ≫ leftC b (φ g) n) ∧
    ∃ L : Homotopy (push A B f h ≫ Q.e.inv) (P.e.inv ≫ F),
      ∀ g i j, (leftS a g).f i ≫ L.hom i j = L.hom i j ≫ leftC b (φ g) j := by
  obtain ⟨F,hF,K,hK⟩ := naturality a b P Q φ f h hf
  let S := push A B f h
  have hc (g : G) (n : ℕ) : leftC a g n ≫ F.f n = F.f n ≫ leftC b (φ g) n := by
    rw [hF]
    unfold leftC layerPush
    rw [← Functor.map_comp,← Functor.map_comp]
    exact congrArg _ (PairMap.ext _ _ (by ext x; exact Subtype.ext (hf g x.val)))
  have hs (g : G) (i : ℕ) : (leftS a g).f i ≫ S.f i = S.f i ≫ (leftS b (φ g)).f i := by
    suffices (leftS a g ≫ S) = (S ≫ leftS b (φ g)) by rw [← comp_f,← comp_f,this]
    rw [← Functor.map_comp,← Functor.map_comp]
    exact congrArg _ (PairMap.ext _ _ (by ext x; exact hf g x))
  let L₁ := (P.e.homotopyInvHomId.compRightId (S ≫ Q.e.inv)).symm
  let L₂ := (K.compLeft P.e.inv).compRight Q.e.inv
  let L₃ := Q.e.homotopyHomInvId.compLeftId (P.e.inv ≫ F)
  refine ⟨F,hF,hc,L₁.trans ((Homotopy.ofEq (by simp [S])).trans
    (L₂.trans ((Homotopy.ofEq (by simp)).trans L₃))),?_⟩
  intro g i j
  simp only [Homotopy.trans_hom,Homotopy.ofEq_hom,Pi.zero_apply,zero_add,L₁,L₂,L₃,
    Homotopy.symm_hom, Homotopy.compLeftId, Homotopy.compRightId,
    Homotopy.compLeft_hom, Homotopy.compRight_hom, comp_f, add_zero,
    Preadditive.comp_add, Preadditive.add_comp,Preadditive.comp_neg,Preadditive.neg_comp]
  have hk : leftC a g i ≫ K.hom i j = K.hom i j ≫ (leftS b (φ g)).f j := hK g i j
  simp only [← Category.assoc,P.singular,P.backward]
  simp only [Category.assoc,hs,hk,hc]
  simp only [← Category.assoc,Q.backward,Q.cells]
end
variable {x : X} {f : C(X,Y)} {b : Y} {A R : Subcomplex X}
  {C : Chains (Pi1 X x)} {M : Chains (Pi1 Y b)}
  {φ : Pi1 X x →* Pi1 Y b} (F : Over (ContinuousMap.id X) f x b φ)
  (P : Model A x C) [CWStructure (DeckSpec.Space f b)] {η : ∀ n, DiskOrientation.{0} n}
  {k : Choices f b R} (Q : Frame f b R η k) (d : Enumeration Q M)
  (hA : A.carrier = R.carrier ∪ (connectedComponent x)ᶜ)

-- Cellular on the total spaces even though the two relative sets differ.
include F Q in
open Set in
def cellular : letI := P.cw; CellularMap (IdSpace x) (DeckSpec.Space f b) := by
  let := P.cw
  exact ⟨F.map,by
    intro d z₀ hx
    obtain ⟨n,hn,h⟩ := mem_iUnion₂.mp hx
    obtain ⟨i,z,hz⟩ := mem_iUnion.mp h
    obtain ⟨u,rfl⟩ := (P.frame.allCells n).surjective i
    obtain ⟨a,ha⟩ := u.property
    have hq : F.map z₀ ∈ ⋃ (m : ℕ) (j : Cell (DeckSpec.Space f b) m),
        openCell (DeckSpec.Space f b) m j := by rw [CWStructure.cover]; trivial
    obtain ⟨m,j,y,hy⟩ := mem_iUnion₂.mp hq
    obtain ⟨v,rfl⟩ := (Q.allCells m).surjective j
    obtain ⟨a',ha'⟩ := v.property
    have eq : (⟨m,a'⟩ : Σ k, Cell X k) = ⟨n,a⟩ := by
      unfold interiorMap at hz hy
      rw [P.frame.charts] at hz
      rw [Q.charts] at hy
      apply CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) z₀.val.1
      · exact ⟨y,(ha' _).symm.trans ((congrArg (DeckSpec.projection f b) hy).trans (F.base z₀))⟩
      · exact ⟨z,(ha _).symm.trans (congrArg (DeckSpec.projection (ContinuousMap.id X) x) hz)⟩
    exact mem_iUnion₂.mpr ⟨m,(show n = m from congrArg Sigma.fst eq.symm) ▸ hn,
      mem_iUnion.mpr ⟨_,y,hy⟩⟩⟩

include hA in
lemma stable : letI := P.cw
    Set.MapsTo (cellular F P Q).map P.frame.B.carrier Q.B.carrier := by
  let := P.cw
  rw [P.frame.carrier,Q.carrier,hA]
  intro z hz
  change (F.map z).val.1 ∈ R.carrier
  rw [F.base]
  apply Or.resolve_right hz
  intro h
  apply h
  let := JointTopology.CWTopology.localPaths X
  rw [← pathComponent_eq_connectedComponent,mem_pathComponent_iff]
  have he : z.val.1 = z.val.2.1 := z.property
  change Joined x z.val.1
  rw [he]
  exact ⟨z.val.2.2.out.out⟩

def inc (h : A.carrier = R.carrier ∪ (connectedComponent x)ᶜ) (n : ℕ)
    (i : RelCell A n) : RelCell R n :=
  ⟨i.val,fun hi => i.property (by
    let z : OpenDisk n := ⟨0,by simp⟩
    rw [DeckChains.cell_mem _ _ z,h]
    exact Or.inl ((DeckChains.cell_mem _ _ z).mp hi))⟩

open private orient from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftRealization
include hA in
lemma disk [CWStructure Y] [ConnectedSpace Y] (n : ℕ) (i : RelCell A n) :
    letI := P.cw
    ∃ w : Weight (Pi1 Y b),
      Q.coord n (layerPush P.frame.B Q.B (cellular F P Q) (stable F P Q hA) n
        ((P.frame.coord n).symm (Finsupp.single i 1))) =
          Finsupp.single (inc hA n i) (unit w) := by
  let := P.cw
  have hp := ((Covering.cw Y).2.2.2 b).2.1.1
  let r := inc hA n i
  let l := Over.lift (l := P.lifts) F n i
  obtain ⟨g,hg⟩ := (DeckChains.translate_bijective hp (k n r)).surjective l
  obtain ⟨s,hs⟩ := orient (P.ω n) (η n)
  refine ⟨(s,g),?_⟩
  let j := Q.idx n ⟨r,l⟩
  let a := P.frame.idx n ⟨i,P.lifts n i⟩
  let u := Q.idx n ⟨r,k n r⟩
  have eq : layerPush P.frame.B Q.B (cellular F P Q) (stable F P Q hA) n
      (diskClass P.frame.B n a (P.ω n)) = diskClass Q.B n j (P.ω n) := by
    apply DeckChains.push_disk
    intro z
    unfold a j
    rw [P.frame.chart,Q.chart]
    rfl
  have eg : leftC Q.action g n (diskClass Q.B n u (η n)) = diskClass Q.B n j (η n) := by
    apply DeckChains.push_disk
    intro z
    unfold u j
    rw [Q.chart,Q.chart,Q.acts]
    exact congrArg (fun t : Lift f b r.val => t.val z) hg
  have sign : diskClass Q.B n j (P.ω n) = (s : ℤ) • diskClass Q.B n j (η n) := by
    unfold diskClass
    rw [hs]
    exact map_zsmul _ _ _
  have ga : P.frame.coord n (diskClass P.frame.B n a (P.ω n)) = Finsupp.single i 1 :=
    P.frame.gen n i
  have gd : Q.coord n (diskClass Q.B n u (η n)) = Finsupp.single r 1 := Q.gen n r
  rw [← ga,AddEquiv.symm_apply_apply,eq,sign,← eg,map_zsmul,Q.equivariant,gd,
      Finsupp.smul_single,smul_eq_mul,mul_one,Finsupp.smul_single]
  simp [unit,r]

section Algebra
variable {G H : Type} [Group G] [Group H] (ψ : G →* H) {m n : ℕ}
local notation "ρ" => MonoidAlgebra.mapDomainRingHom ℤ

lemma singleVec (j : Fin m) : vec ψ (Pi.single j 1) = Pi.single j 1 := by
  funext i
  simp [vec,Pi.single_apply,apply_ite (ρ ψ)]

lemma matrix (a : (Fin m → ℤ[G]) →+ (Fin n → ℤ[H]))
    (h : ∀ g z, a (MonoidAlgebra.single g (1 : ℤ) • z) =
      MonoidAlgebra.single (ψ g) (1 : ℤ) • a z) :
    ∃ L : (Fin m → ℤ[H]) →ₗ[ℤ[H]] (Fin n → ℤ[H]), ∀ z, L (vec ψ z) = a z := by
  let L := (Pi.basisFun ℤ[H] (Fin m)).constr ℤ fun j => a (Pi.single j 1)
  have hs (r : ℤ[G]) z : a (r • z) = ρ ψ r • a z := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r s hr ht => rw [add_smul,map_add,hr,ht,map_add,add_smul]
    | single g k =>
      rw [show MonoidAlgebra.single g k = k • MonoidAlgebra.single g (1 : ℤ) by
        rw [MonoidAlgebra.smul_single',mul_one],smul_assoc,map_zsmul,h,map_zsmul,smul_assoc]
      rw [show ρ ψ (MonoidAlgebra.single g 1) = MonoidAlgebra.single (ψ g) 1 from MonoidAlgebra.mapDomain_single]
  have sum {K : Type} [Group K] (z : Fin m → ℤ[K]) :
      z = ∑ i, z i • (Pi.single i 1 : Fin m → ℤ[K]) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  refine ⟨L,fun z => ?_⟩
  conv_lhs => rw [sum (vec ψ z)]
  conv_rhs => rw [sum z]
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold L
  rw [map_smul,hs,← Pi.basisFun_apply,Module.Basis.constr_basis]
  rfl
end Algebra

abbrev Source (P : Model A x C) := letI := P.cw; CCell P.frame.B
abbrev Target (Q : Frame f b R η k) := CCell Q.B

variable {Q}
def rows (U : Source P ⟶ Target Q) (n : ℕ) : C.V n →+ M.V n := by
  let := P.cw
  exact (coord d n).toAddMonoidHom.comp
    ((U.f n).hom.toAddMonoidHom.comp (coord P.enum n).symm.toAddMonoidHom)

lemma rows_coord (U : Source P ⟶ Target Q) (n : ℕ) :
    letI := P.cw
    ∀ z, rows P d U n (coord P.enum n z) = coord d n (U.f n z) := by
  let := P.cw
  intro z
  change coord d n (U.f n ((coord P.enum n).symm (coord P.enum n z))) = _
  rw [AddEquiv.symm_apply_apply]

lemma rows_comm (U : Source P ⟶ Target Q) (n : ℕ) (z : C.V (↑(n+1 : ℕ))) :
    M.d n (rows P d U (n+1) z) = rows P d U n (C.d n z) := by
  let := P.cw
  obtain ⟨v,rfl⟩ := (coord P.enum (n+1)).surjective z
  rw [rows_coord,coordBoundary,coordBoundary,rows_coord]
  exact congrArg (coord d n) (DeckChains.Sweep.top_boundary U n v)

lemma act_coord (n : ℕ) (g : Pi1 Y b) (z) :
    coord d n (leftC Q.action g n z) =
      MonoidAlgebra.single g (1 : ℤ) • coord d n z := by
  change readRows _ (Q.coord n _) = _
  rw [Q.equivariant,map_smul]
  rfl

lemma rows_equiv (U : Source P ⟶ Target Q)
    (hu : letI := P.cw; ∀ g n, leftC P.frame.action g n ≫ U.f n =
      U.f n ≫ leftC Q.action (φ g) n)
    (n : ℕ) (g : Pi1 X x) (z : C.V n) :
    rows P d U n (MonoidAlgebra.single g (1 : ℤ) • z) =
      MonoidAlgebra.single (φ g) (1 : ℤ) • rows P d U n z := by
  let := P.cw
  obtain ⟨v,rfl⟩ := (coord P.enum n).surjective z
  rw [← act_coord,rows_coord,rows_coord,← act_coord]
  exact congrArg (coord d n) (congrArg (fun a => a v) (hu g n))

include hA in
lemma rows_unit [CWStructure Y] [ConnectedSpace Y] (U : Source P ⟶ Target Q)
    (hu : letI := P.cw; ∀ n, U.f n =
      layerPush P.frame.B Q.B (cellular F P Q) (stable F P Q hA) n)
    (n : ℕ) (j : Fin (C.r n)) :
    letI := P.cw
    ∃ w : Weight (Pi1 Y b), rows P d U n (Pi.single j 1) = unit w •
      (Pi.single ((d.index n).symm (inc hA n (P.enum.index n j))) 1 : M.V n) := by
  let := P.cw
  let i := P.enum.index n j
  let z := (P.frame.coord n).symm (Finsupp.single i 1)
  have hz : coord P.enum n z = Pi.single j 1 := by
    change readRows _ (P.frame.coord n ((P.frame.coord n).symm _)) = _
    rw [AddEquiv.apply_symm_apply]
    exact readRows_single _ _
  obtain ⟨w,hw⟩ := disk F P Q hA n i
  refine ⟨w,?_⟩
  rw [← hz,rows_coord,hu]
  change readRows (d.index n) (Q.coord n _) = _
  erw [hw,← readRows_single (d.index n),Equiv.apply_symm_apply,← map_smul,
    Finsupp.smul_single,smul_eq_mul,mul_one]

abbrev Mat (C : Chains (Pi1 X x)) (M : Chains (Pi1 Y b)) :=
  ∀ i, (Fin (C.r i) → ℤ[Pi1 Y b]) →ₗ[ℤ[Pi1 Y b]] M.V i

lemma matrices (U : Source P ⟶ Target Q)
    (hu : letI := P.cw; ∀ g n, leftC P.frame.action g n ≫ U.f n =
      U.f n ≫ leftC Q.action (φ g) n) (a : Map C C) :
    ∃ I : Mat C M,
      (∀ (n : ℕ) z, I n (vec φ z) = rows P d U n (a.app n z)) ∧
      ∀ i z, M.d i (I (i+1) z) = I i (extend φ (C.d i) z) := by
  choose L hL using fun n : ℕ => matrix φ
    ((rows P d U n).comp (a.app n).toAddMonoidHom) (by
      intro g z
      simp only [AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,map_smul]
      exact rows_equiv P d U hu n g _)
  let I : Mat C M := by
    rintro (n|n)
    · exact L n
    · exact 0
  have hi (n : ℕ) z : I n (vec φ z) = rows P d U n (a.app n z) := hL n z
  refine ⟨I,hi,?_⟩
  rintro (n|n) z
  · suffices (M.d n).comp (I (n+1)) = (I n).comp (extend φ (C.d n)) from
      LinearMap.congr_fun this z
    apply (Pi.basisFun _ _).ext
    intro j
    rw [LinearMap.comp_apply,LinearMap.comp_apply,KernelInducedReadSpec.extend,Module.Basis.constr_basis,
      Pi.basisFun_apply,hi]
    erw [← singleVec φ j,hi (n+1),rows_comm,a.comm]
  · funext j
    have := d.negative (Int.negSucc n) (by omega)
    have := j.isLt
    omega

lemma weighted [CWStructure Y] [ConnectedSpace Y]
    (hA : A.carrier = R.carrier ∪ (connectedComponent x)ᶜ)
    (U : Source P ⟶ Target Q)
    (hu : letI := P.cw; ∀ n, U.f n =
      layerPush P.frame.B Q.B (cellular F P Q) (stable F P Q hA) n)
    (a : Map C C) (ha : ∀ i j, ∃ ε : ℤˣ, a.app i (Pi.single j 1) = (ε : ℤ) • Pi.single j 1)
    (I : Mat C M) (hi : ∀ (n : ℕ) z, I n (vec φ z) = rows P d U n (a.app n z)) :
    letI := P.cw
    ∃ σ : ∀ i, Fin (C.r i) → Fin (M.r i),
      (∀ (n : ℕ) j, (d.index n (σ n j)).val = (P.enum.index n j).val) ∧
      (∀ i j, ∃ w : Weight (Pi1 Y b), I i (Pi.single j 1) = unit w • (Pi.single (σ i j) 1 : M.V i)) := by
  let := P.cw
  let σ : ∀ i, Fin (C.r i) → Fin (M.r i) := by
    rintro (n|n) j
    · exact (d.index n).symm (inc hA n (P.enum.index n j))
    ·
        have := P.enum.negative (Int.negSucc n) (by omega)
        have := j.isLt
        omega
  refine ⟨σ,?_,?_⟩
  · intro n j
    exact congrArg Subtype.val ((d.index n).apply_symm_apply _)
  rintro (n|n) j
  · obtain ⟨ε,hε⟩ := ha n j
    obtain ⟨w,hw⟩ := rows_unit F P d hA U hu n j
    refine ⟨(ε*w.1,w.2),?_⟩
    change I n (Pi.single j 1) = _
    rw [← singleVec φ j,hi,hε,map_zsmul,hw,← smul_assoc]
    simp [unit,σ]
    rfl
  · have := P.enum.negative (Int.negSucc n) (by omega)
    have := j.isLt
    omega

section
variable {B D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {u v : B ⟶ D}

lemma zeroEq (h : Homotopy u v) (z : B.X 0) :
    v.f 0 z - u.f 0 z = D.d 1 0 (-h.hom 0 1 z) := by
  have e := h.comm 0
  rw [dNext_eq_zero _ _ (by simp),zero_add,
    prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl)] at e
  rw [e,map_neg]
  change v.f 0 z - (D.d 1 0 (h.hom 0 1 z) + v.f 0 z) = _
  abel

lemma succEq (h : Homotopy u v) (p : ℕ) (z : B.X (p+1)) :
    v.f (p+1) z - u.f (p+1) z = D.d (p+1+1) (p+1) (-h.hom (p+1) (p+1+1) z) +
      -h.hom p (p+1) (B.d (p+1) p z) := by
  have e := h.comm (p+1)
  rw [dNext_nat,prevD_eq _ (show (ComplexShape.down ℕ).Rel (p+1+1) (p+1) from rfl)] at e
  rw [e,map_neg]
  change v.f (p+1) z - (h.hom p (p+1) (B.d (p+1) p z) +
    D.d (p+1+1) (p+1) (h.hom (p+1) (p+1+1) z) + v.f (p+1) z) = _
  abel
end

open CapSection.Reversed (gen gen_zero gen_move gen_diff)
abbrev simplex (n : ℕ) (s : S (IdSpace x) n) :=
  (TopCat.toSSet.map (TopCat.ofHom F.map)).app (Opposite.op ⦋n⦌) s

lemma coord_d (p : ℕ) (z : (Target Q).X (p+1)) :
    coord d p ((Target Q).d (p+1) p z) = M.d p (coord d (p+1) z) := by
  simp only [JointTopology.CellChains.complex,ChainComplex.of_d]
  exact (coordBoundary d p z).symm

include hA in
lemma naturalRead (U : Source P ⟶ Target Q) :
    letI := P.cw
    ∀ (H : Homotopy (JointTopology.CellComparison.push P.frame.B Q.B
        (cellular F P Q) (stable F P Q hA) ≫ Q.cmp.e.inv) (P.frame.cmp.e.inv ≫ U)),
      (∀ g i j, (leftS P.frame.action g).f i ≫ H.hom i j =
        H.hom i j ≫ leftC Q.action (φ g) j) →
    ReadHomotopy (C := M) A x φ
      (fun p s => rows P d U p (inverseRead P.enum p s))
      (fun p s => inverseRead d p (simplex F p s)) := by
  let := P.cw
  intro H hH
  let V := P.frame.cmp.e.inv ≫ U
  let W := JointTopology.CellComparison.push P.frame.B Q.B
        (cellular F P Q) (stable F P Q hA) ≫ Q.cmp.e.inv
  let t (p : ℕ) (s : S (IdSpace x) p) :=
    gen (X := TopCat.of X) (Y := TopCat.of X) P.frame s
  have eq (p : ℕ) (s : S (IdSpace x) p) :
      rows P d U p (inverseRead P.enum p s) - inverseRead d p (simplex F p s) =
      coord d p (V.f p (t p s) - W.f p (t p s)) := by
    rw [map_sub]
    congr 1
    · exact rows_coord P d U p (P.frame.cmp.e.inv.f p (t p s))
    · have he := congrArg (fun j => j.f p (Finsupp.single s (1 : ℤ)))
        (projection_map (P202Specs.SingularChains.chainFunctor ℤ ℤ)
          (onTotal P.frame.B Q.B (cellular F P Q) (stable F P Q hA)))
      change (JointTopology.CellComparison.push P.frame.B Q.B
        (cellular F P Q) (stable F P Q hA)).f p (t p s) =
        LocalSpec.Singular.π (TopCat.of (DeckSpec.Space f b)) Q.B.carrier p
          (Finsupp.mapDomain (simplex F p) (Finsupp.single s 1)) at he
      rw [Finsupp.mapDomain_single] at he
      exact congrArg (fun z => coord d p (Q.cmp.e.inv.f p z)) he.symm
  refine ⟨fun p s => coord d (p+1) (-H.hom p (p+1) (t p s)),?_,?_,?_,?_⟩
  all_goals dsimp only
  · intro p s h
    have hz : t p s = 0 := gen_zero (X := TopCat.of X) (Y := TopCat.of X) P.frame s h
    rw [hz,map_zero,neg_zero,map_zero]
  · intro p g s r h
    have ht : t p r = (leftS P.frame.action g).f p (t p s) :=
      gen_move (X := TopCat.of X) (Y := TopCat.of X) P.frame h
    have he : H.hom p (p+1) ((leftS P.frame.action g).f p (t p s)) =
        leftC Q.action (φ g) (p+1) (H.hom p (p+1) (t p s)) :=
      congrArg (fun a => a (t p s)) (hH g p (p+1))
    rw [ht,he,← map_neg (leftC Q.action (φ g) (p+1)).hom,act_coord]
  · intro s
    rw [eq]
    erw [zeroEq H,coord_d]
    rfl
  · intro p s
    rw [eq]
    erw [succEq H,map_add,coord_d,gen_diff (X := TopCat.of X) (Y := TopCat.of X) P.frame s]
    simp only [map_sum,map_zsmul,Finset.sum_neg_distrib,smul_neg,map_neg]
    rfl

lemma combine (U : Source P ⟶ Target Q)
    (hu : letI := P.cw; ∀ g n, leftC P.frame.action g n ≫ U.f n =
      U.f n ≫ leftC Q.action (φ g) n)
    {u v : ∀ p : ℕ, S (IdSpace x) p → C.V p}
    {w : ∀ p : ℕ, S (IdSpace x) p → M.V p}
    (h : ReadHomotopy (C := C) A x (MonoidHom.id _) u v)
    (k : ReadHomotopy (C := M) A x φ (fun p s => rows P d U p (v p s)) w) :
    ReadHomotopy (C := M) A x φ (fun p s => rows P d U p (u p s)) w := by
  obtain ⟨H,hz,he,h₀,hs⟩ := h
  obtain ⟨K,kz,ke,k₀,ks⟩ := k
  refine ⟨fun p s => (show M.V (p+1) from rows P d U (p+1) (H p s)) + K p s,?_,?_,?_,?_⟩
  all_goals dsimp only
  · intro p s a
    rw [hz p s a,kz p s a,map_zero,add_zero]
  · intro p g s t a
    rw [he p g s t a,ke p g s t a,MonoidHom.id_apply,rows_equiv P d U hu,smul_add]
  · intro s
    rw [← sub_add_sub_cancel _ (rows P d U 0 (v 0 s)),← map_sub,h₀,k₀,map_add (M.d 0)]
    erw [rows_comm]
    rfl
  · intro p s
    rw [← sub_add_sub_cancel _ (rows P d U (p+1) (v (p+1) s)),← map_sub,hs,ks,
      map_add,map_add (M.d _)]
    erw [rows_comm]
    simp only [map_sum,map_zsmul,smul_add,Finset.sum_add_distrib]
    rw [add_add_add_comm]
    rfl

theorem comparison : KernelInducedReadSpec.Comparison := by
  intro X Y _ _ _ _ _ f b x
  obtain ⟨φ,⟨F⟩⟩ := liftOver f b x
  refine ⟨φ,F,?_⟩
  intro R A hA C P _ η k Q M d
  let := P.cw
  obtain ⟨a,ha,_,h⟩ := KernelModelRead.normalization P
  have he (g : Pi1 X x) z :
      (cellular F P Q).map ((P.frame.action.act g).map z) =
        (Q.action.act (φ g)).map ((cellular F P Q).map z) := by
    rw [P.frame.acts,Q.acts]
    exact F.equiv g z
  obtain ⟨U,hU,hu,H,hH⟩ := inverseNatural φ P.frame.cmp Q.cmp
    (cellular F P Q) (stable F P Q hA) he
  obtain ⟨I,hi,hcomm⟩ := matrices P d U hu a
  obtain ⟨σ,hσ,hw⟩ := weighted F P d hA U hU a ha I hi
  refine ⟨I,σ,hσ,hw,hcomm,?_⟩
  simp only [hi]
  exact combine P d U hu h (naturalRead F P d hA U H hH)

end IndexGeometry.TOP08.KernelInducedRead
