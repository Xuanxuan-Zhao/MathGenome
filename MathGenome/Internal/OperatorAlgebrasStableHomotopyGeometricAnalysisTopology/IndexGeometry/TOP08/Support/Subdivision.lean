import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Subdivision
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result1_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionTools
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionCones
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionPrisms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionCommon
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionProductTri
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.Subdivision
open Set Structures SimpleSpec P202.Cellular P202Specs.Topology
open JointTopology.Homotopy DeckSpec SimpleMaps
open scoped unitInterval ContDiff
open Classical
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CWStructure X] [CWStructure Y]

open GeometryRows CylinderTracks P202.Topology.MappingCylinder
open private liftMap from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks

theorem liftedExists (P : Tri X) (Q : Tri Y) (f : C(X,Y)) (hf : IsCellular f)
    (A : Subcomplex X) (B : Subcomplex Y) (h : MapsTo f A.carrier B.carrier)
    (q : C(Y,Z)) (b : Z)
    (hp : P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b)))) :
    ∃ (U V : Chains (Pi1 Z b)) (a : SimpleMaps.Map U V), Lifted A B f q b a := by
  have := P.finiteCells
  have := Q.finiteCells
  obtain ⟨o,_⟩ := DeckChains.coneCoordinates.{0}
  obtain ⟨W,l,⟨R⟩⟩ := frameExists (q.comp f) b A hp o
  obtain ⟨W',k,⟨S⟩⟩ := frameExists q b B hp o
  obtain ⟨U,⟨e⟩⟩ := enumerate R
  obtain ⟨V,⟨d⟩⟩ := enumerate S
  let F := liftMap R S f (fun _ => rfl) (fun _ _ hx => Cells.cellular_skeletonLT f hf hx)
  have hs : MapsTo F.map R.B.carrier S.B.carrier := by
    rw [R.carrier,S.carrier]
    exact fun _ hx => h hx
  obtain ⟨a,ha⟩ := Transport.realize e d F hs (fun _ _ => rfl)
  exact ⟨U,V,a,o,l,k,W,W',R,S,e,d,F,hs,fun _ => rfl,ha⟩

section Algebra
open scoped MonoidAlgebra
open BasedComplex
variable {G : Type} [Group G] {U V : Chains G}

def emptyChains (G : Type) [Group G] : Chains G :=
  ⟨fun _ => 0,⟨0,0,fun _ _ => rfl⟩,fun _ => 0,fun _ _ => rfl⟩

/-- The cone of the unique map from the zero complex recovers U
with its given bases. This lets us use composition for relative torsion. -/
def initial (U : Chains G) : SimpleMaps.Map (emptyChains G) U :=
  ⟨fun _ => 0,fun _ _ => map_zero _⟩

theorem initialComp (f : SimpleMaps.Map U V) :
    comp f (initial U) = initial V := by
  unfold comp initial
  congr 1
  funext i
  exact LinearMap.comp_zero _

theorem initialIff (f : SimpleMaps.Map U V) (h : SimpleMaps.torsion f 0) (t : Wh G) :
    SimpleMaps.torsion (initial U) t ↔ SimpleMaps.torsion (initial V) t := by
  obtain ⟨g,hg,hh⟩ := (torsionExistsIff f).mp ⟨0,h⟩
  constructor
  · intro ht
    simpa only [initialComp,zero_add] using chainCompositionProof _ _ _ _ ht h
  · intro ht
    simpa only [initialComp,zero_add] using chainCompositionProof _ _ _ _ ht
      (chainInverseProof f g hg hh h)

def forgetExact (K : BasedComplex G) : Chains G :=
  ⟨K.r,K.bounded,K.d,fun i x => by
    apply LinearMap.mem_ker.mp
    rw [K.exactAt i]
    exact ⟨x,rfl⟩⟩

def initialCone (K : BasedComplex G) : Cone (initial (forgetExact K)) K where
  e i := show (K.V (i+1) × (Fin 0 → ℤ[G])) ≃ₗ[ℤ[G]] K.V (i+1) from LinearEquiv.prodUnique
  basis i := ⟨Equiv.sumEmpty (Fin (K.r (i+1))) (Fin 0),fun _ => rfl,fun j => Fin.elim0 j⟩
  boundary _ _ _ := (add_zero _).symm

theorem exactOfInitial {t : Wh G} (h : SimpleMaps.torsion (initial U) t) :
    ∀ i, LinearMap.ker (U.d i) = LinearMap.range (U.d (i+1)) := by
  obtain ⟨g,_,s,hs⟩ := (torsionExistsIff _).mp ⟨_,h⟩
  intro i
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro hx
    have e := hs i x
    change x = 0 + U.d (i+1) (s (i+1) x) + s i (U.d i x) at e
    rw [hx,map_zero,zero_add,add_zero] at e
    exact ⟨_,e.symm⟩
  · rintro ⟨y,rfl⟩
    exact U.dd i y

open Transport
theorem monomialMap (e : ∀ i, Fin (U.r i) ≃ Fin (V.r i))
    (w : ∀ i, Fin (U.r i) → Weight G)
    (bd : ∀ i j k, unit (w (i+1) j) * V.d i (Pi.single (e (i+1) j) 1) (e i k) =
      U.d i (Pi.single j 1) k * unit (w i k)) :
    ∃ f : SimpleMaps.Map U V, SimpleMaps.torsion f 0 := by
  let F (i) : U.V i →ₗ[ℤ[G]] V.V i :=
    LinearMap.pi fun k => (LinearMap.proj ((e i).symm k)).smulRight (unit (w i ((e i).symm k)))
  have gen (i j) : F i (Pi.single j 1) = unit (w i j) • Pi.single (e i j) 1 := by
    funext k
    obtain ⟨k,rfl⟩ := (e i).surjective k
    by_cases h : k = j <;> simp [F,h]
  have comm (i) : (V.d i).comp (F (i+1)) = (F i).comp (U.d i) := by
    apply (Pi.basisFun ℤ[G] _).ext
    intro j
    funext k
    obtain ⟨k,rfl⟩ := (e i).surjective k
    simp only [Pi.basisFun_apply,LinearMap.comp_apply,gen,map_smul,Pi.smul_apply,
      smul_eq_mul,evalMono _ _ _ (gen i),bd]
  let f : SimpleMaps.Map U V := ⟨F,fun i x => DFunLike.congr_fun (comm i) x⟩
  exact ⟨f,monoTorsion f e w gen⟩
end Algebra

section Relative
open Transport BasedComplex
open KTheoryFoundations.EquivariantPrismChainsSpec (DiskOrientation)
open private signedEntry from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
variable {p : C(X,Z)} {b : Z} {A : Subcomplex X}
    {o : ∀ n, DiskOrientation.{0} n} {l : Choices p b A}
    [cw : CWStructure (DeckSpec.Space p b)] {R : Frame p b A o l} {U : Chains (Pi1 Z b)}

set_option maxHeartbeats 1200000 in
theorem compareEnumeration {p₀ : C(X,Z)} (F : Over p₀ p b b (MonoidHom.id _)) (d : Enumeration R U)
    (hp : P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b))))
    {K : BasedComplex (Pi1 Z b)} (hK : SimpleSpec.Presents A p₀ b K) :
    ∃ f : SimpleMaps.Map (forgetExact K) U, SimpleMaps.torsion f 0 := by
  let index := d.index
  have dd := d.diff
  have dn := d.negative
  obtain ⟨neg,ori,k,W,P,e,s,db⟩ := hK
  obtain ⟨w,hw⟩ := @diffWeights X Z Z _ _ _ _ p₀ p b b A ori o k l _ W cw P R F hp
  let idx : ∀ i, Fin (K.r i) ≃ Fin (U.r i)
    | .ofNat n => (e n).trans (index n).symm
    | .negSucc n => finCongr ((neg _ (by omega)).trans (dn _ (by omega)).symm)
  let v : ∀ i, Fin (K.r i) → Weight (Pi1 Z b)
    | .ofNat n => fun j => adjust (s n j) 1 (w n (e n j))
    | .negSucc _ => fun _ => (1,1)
  apply monomialMap idx v
  rintro (n|n) j i
  · change unit (adjust (s (n+1) j) 1 (w (n+1) (e (n+1) j))) *
      U.d n (Pi.single (idx (n+1) j) 1) (idx n i) =
      K.d n (Pi.single j 1) i * unit (adjust (s n i) 1 (w n (e n i)))
    have h (a : ℕ) (x) : index a (idx a x) = e a x := (index a).apply_symm_apply _
    erw [db,dd,h,h]
    erw [signedEntry (P.diff n) _ _ (s (n+1) j)]
    simpa only [inv_one,Units.val_one,one_smul,MonoidAlgebra.mapDomainRingHom_id,
      RingHom.id_apply] using adjust_eq (MonoidHom.id _) (s (n+1) j) 1 (s n i) 1 _ _ _ _
        (hw n (e (n+1) j) (e n i))
  · have he := neg (Int.negSucc n) (by omega)
    have hi : i.val < K.r (Int.negSucc n) := i.isLt
    omega

/-- Compute relative torsion using any enumeration. In the reverse
direction the contraction of the cone gives exactness of the enumerated
chains, so no acyclicity hypothesis on the pair is needed. -/
theorem relativeIffInitial (d : Enumeration R U)
    (hp : P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b))))
    (t : Wh (Pi1 Z b)) : relative A p b t ↔ SimpleMaps.torsion (initial U) t := by
  constructor
  · rintro ⟨K,hK,L,T,rfl⟩
    obtain ⟨f,hf⟩ := compareEnumeration ⟨ContinuousMap.id _,fun _ => rfl,fun _ _ => rfl⟩ d hp hK
    exact (initialIff f hf _).mp ⟨K,initialCone K,L,T,rfl⟩
  · intro h
    let K := ofBounded U.r U.bounded U.d (exactOfInitial h)
    obtain ⟨L⟩ := hasSplit K
    obtain ⟨T⟩ := hasPresentation L
    have eq : value L T = t := torsionUnique (f := initial U) ⟨K,initialCone K,L,T,rfl⟩ h
    refine ⟨K,⟨d.negative,o,l,‹CWStructure (DeckSpec.Space p b)›,R,d.index,fun _ _ => 1,?_⟩,L,T,eq⟩
    intro n i j
    simp only [inv_one,Units.val_one,one_smul]
    exact d.diff n i j

end Relative

theorem sameOfLifted {A : Subcomplex X} {B : Subcomplex Y} {f : C(X,Y)}
    {q : C(Y,Z)} {b : Z} {U V : Chains (Pi1 Z b)} {a : SimpleMaps.Map U V}
    (hp : P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b))))
    (ha : Lifted A B f q b a) (hs : SimpleMaps.torsion a 0) (t : Wh (Pi1 Z b)) :
    relative A (q.comp f) b t ↔ relative B q b t := by
  obtain ⟨o,l,k,W,W',R,S,e,d,_⟩ := ha
  exact (relativeIffInitial e hp t).trans ((initialIff a hs t).trans (relativeIffInitial d hp t).symm)

theorem subdivisionOfFiltration (h : filteredCones) : subdivisionSpec := by
  intro X Y _ _ _ _ P Q f hf A B hab
  have aux {Z : Type} [TopologicalSpace Z] (q : C(Y,Z)) (b : Z)
      (hp : P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b)))) :
      (∃ (U V : Chains (Pi1 Z b)) (a : SimpleMaps.Map U V), Lifted A B ⟨f,f.continuous⟩ q b a) ∧
      ∀ {U V : Chains (Pi1 Z b)} (a : SimpleMaps.Map U V),
        Lifted A B ⟨f,f.continuous⟩ q b a → SimpleMaps.torsion a 0 := by
    refine ⟨liftedExists P Q _ hf.cellular A B (by rw [hab]; exact fun _ hx => hx) q b hp,?_⟩
    intro U V a ha
    obtain ⟨K,⟨c⟩,hk⟩ := h P Q f hf A B hab q b hp a ha
    exact coneZero c hk
  refine ⟨hf.cellular,?_,fun q b hp => aux q b hp⟩
  intro Z _ q b hp t
  obtain ⟨⟨U,V,a,ha⟩,hz⟩ := aux q b hp
  exact sameOfLifted hp ha (hz a ha) t

/-- Every lifted relative subdivision map is simple, even when the
pullback of the cover is disconnected. -/
theorem subdivision : subdivisionSpec :=
  subdivisionOfFiltration subdivisionCones

/-- The relative product calculation before changing the triangulation. -/
theorem prismComparison : prismComparisonSpec := prism

/-- Every presentation gives the same zero for a pullback, even when
the coefficient space is specified only by its covering property. -/
theorem ZeroRelative.iff_zero {A : Subcomplex X} (hz : ZeroRelative A)
    (p : C(X,Z)) (b : Z)
    (hp : P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b))))
    (t : Wh (Pi1 Z b)) : relative A p b t ↔ t = 0 := by
  constructor
  · intro ht
    let F : Transport.Over p p b b (MonoidHom.id _) :=
      ⟨ContinuousMap.id _,fun _ => rfl,fun _ _ => rfl⟩
    simpa [Wh.map_id] using Transport.relativeMap F hp ht (hz p b hp)
  · rintro rfl
    exact hz p b hp

theorem relativeTrack [Finite (Σ n, Cell X n)] {A : Subcomplex X} {p q : C(X,Z)}
    {b : Z} {t : Wh (Pi1 Z b)} (h : p.Homotopic q)
    (hp : P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b))))
    (ht : relative A p b t) : relative A q b t := by
  obtain ⟨F⟩ := Transport.track h hp
  obtain ⟨K,hK,L,T,rfl⟩ := ht
  obtain ⟨o,_⟩ := DeckChains.coneCoordinates.{0}
  obtain ⟨W,l,⟨R⟩⟩ := frameExists q b A hp o
  obtain ⟨U,⟨d⟩⟩ := enumerate R
  obtain ⟨f,hf⟩ := compareEnumeration F d hp hK
  exact (relativeIffInitial d hp _).mpr ((initialIff f hf _).mp ⟨K,initialCone K,L,T,rfl⟩)

theorem sameHomotopic [Finite (Σ n, Cell X n)] {A : Subcomplex X} {B : Subcomplex Y}
    {f g : C(X,Y)} (h : f.Homotopic g) (hf : SameTorsion A B f) : SameTorsion A B g := by
  intro Z _ q b hp t
  have H := ContinuousMap.Homotopic.comp (.refl q) h
  exact Iff.trans ⟨relativeTrack H.symm hp,relativeTrack H hp⟩ (hf q b hp t)

theorem simpleHomotopic {f g : C(X,Y)} (h : f.Homotopic g) (hf : simple f) : simple g := by
  obtain ⟨fx,fy,⟨e,rfl⟩,hs⟩ := hf
  refine ⟨fx,fy,⟨Transport.replace e h,rfl⟩,fun y => ?_⟩
  obtain ⟨A,B,hB,hA,k,b,hk,ht⟩ := hs y
  obtain ⟨H⟩ := h
  have mem (t : I) (x : X) : H (t,x) ∈ B.carrier ↔ e.toFun x ∈ B.carrier := by
    let u : C(I,Y) := ⟨fun s => H (s,x),by fun_prop⟩
    have hu := u.continuous.mapsTo_connectedComponent 0
      (show t ∈ connectedComponent (0:I) by simp [PreconnectedSpace.connectedComponent_eq_univ])
    have h0 : u 0 = e.toFun x := H.apply_zero x
    rw [h0] at hu
    rw [hB,← connectedComponent_eq_iff_mem,← connectedComponent_eq_iff_mem]
    exact (congrArg (· = connectedComponent y) (connectedComponent_eq hu).symm).to_iff
  have hg : A.carrier = g ⁻¹' B.carrier := by
    rw [hA]
    ext x
    simpa using (mem 1 x).symm
  have into (t : I) (a : A) : H (t,a.val) ∈ B.carrier :=
    (mem _ _).mpr (show a.val ∈ e.toFun ⁻¹' B.carrier by rw [← hA]; exact a.property)
  let r : C(A,B) := ⟨fun a => ⟨g a.val,by simpa using into 1 a⟩,by fun_prop⟩
  have hr : k.Homotopic r := by
    refine ⟨⟨⟨fun z => ⟨H (z.1,z.2.val),into _ _⟩,by fun_prop⟩,?_,?_⟩⟩
    · intro a
      exact Subtype.ext ((H.apply_zero a.val).trans (hk a).symm)
    · intro a
      exact Subtype.ext (H.apply_one a.val)
  let := KTheoryFoundations.RelativeObstructionStages.subcomplexCWStructure A
  let := KTheoryFoundations.RelativeObstructionStages.subcomplexCWStructure B
  exact ⟨A,B,hB,hg,r,b,fun _ => rfl,(invarianceProof k r hr b 0).mp ht⟩

open KTheoryFoundations.RelativeObstructionStages

/-- A homotopy through maps of pairs restricts to the two subcomplexes. -/
theorem simpleOnHomotopy {A : Subcomplex X} {B : Subcomplex Y} {f g : C(X,Y)}
    (H : ContinuousMap.Homotopy f g)
    (into : ∀ t x, x ∈ A.carrier → H (t,x) ∈ B.carrier)
    (hf : SimpleOn A B f) : SimpleOn A B g := by
  let := subcomplexCWStructure A
  let := subcomplexCWStructure B
  obtain ⟨k,hk,sk⟩ := hf
  let r : C(A,B) := ⟨fun x => ⟨H (1,x.val),into 1 _ x.property⟩,by fun_prop⟩
  have hom : k.Homotopic r := by
    refine ⟨⟨⟨fun z => ⟨H (z.1,z.2.val),into _ _ z.2.property⟩,by fun_prop⟩,?_,?_⟩⟩
    · exact fun x => Subtype.ext ((H.apply_zero x.val).trans (hk x).symm)
    · exact fun _ => rfl
  exact ⟨r,fun x => H.apply_one x.val,simpleHomotopic hom sk⟩

section Smooth
variable {M N : Geometry.Space} {S : Set M} {T : Set N}

def ofSmooth (P : SmoothPair M S) : @Tri M M.top P.cw :=
  let := P.cw
  ⟨P.V,P.K,P.finite,P.h,P.cells,P.interiors⟩

def plSimple : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    (P : Tri X) (Q : Tri Y) (f : X ≃ₜ Y),
    (∃ e : PLHomeomorphism P.K Q.K, ∀ x : X, Q.h (e.val (P.h.symm x)) = f x) →
    ∀ (A : Subcomplex X) (B : Subcomplex Y), A.carrier = f ⁻¹' B.carrier →
    simple ⟨f,f.continuous⟩ ∧ SameTorsion A B ⟨f,f.continuous⟩ ∧ SimpleOn A B ⟨f,f.continuous⟩

theorem Ends.track (ht : Ends N T) (g : C(I,N))
    (hg : ∀ t, g t ∈ N.model.boundary N) (s t : I) (hs : g s ∈ T) : g t ∈ T := by
  let u : I → ↥(N.model.boundary N) := fun r => ⟨g r,hg r⟩
  have hc : Continuous u := g.continuous.subtype_mk _
  have eq := (ht.2.preimage hc).eq_univ ⟨s,hs⟩
  exact eq.symm.subset (mem_univ t)

set_option maxHeartbeats 1000000 in
theorem comparisonOfTransport (pl : plSimple) (P : SmoothPair M S) (Q : SmoothPair N T)
    (ht : Ends N T) (f : M ≃ₜ N) (he : S = f ⁻¹' T)
    (sm : SmoothTriangulation (patches N.presentation.smoothStructure.val) P.K (P.h.trans f)) :
    PLComparison P Q ⟨f,f.continuous⟩ := by
  obtain ⟨e,hb,_,_,H,hc,h0,h1,bd,_⟩ := Triangulations.comparison P.V Q.V P.K Q.K
    P.finite Q.finite N Q.compact (P.h.trans f) Q.h sm Q.smooth ∅ ∅ isClosed_empty
    (empty_subset _) (Comparison.empty_agreement _ _) univ isOpen_univ (fun _ => trivial)
  let g := (P.h.symm.trans e.val).trans Q.h
  let L (x : M) : C(I,N) := ⟨fun t => H (t,P.h.symm x),hc.comp (continuous_id.prodMk continuous_const)⟩
  have z (x : M) : L x 0 = g x := h0 _
  have o (x : M) : L x 1 = f x := (h1 _).trans (congrArg f (P.h.apply_symm_apply x))
  let hom : ContinuousMap.Homotopy (⟨g,g.continuous⟩ : C(M,N)) ⟨f,f.continuous⟩ :=
    ⟨⟨fun y => L y.2 y.1,hc.comp (continuous_fst.prodMk
      (P.h.symm.continuous.comp continuous_snd))⟩,z,o⟩
  have mem (x : M) (hx : f x ∈ N.model.boundary N) (t : I) :
      L x t ∈ N.model.boundary N := bd t _ (by simpa using hx)
  have eq : S = g ⁻¹' T := by
    rw [he]
    ext x
    change f x ∈ T ↔ g x ∈ T
    constructor
    · intro hx
      rw [← z]
      exact ht.track (L x) (mem x (ht.1 hx)) 1 0 (by rwa [o])
    · intro hx
      have hxb : f x ∈ N.model.boundary N := by
        simpa using (hb (P.h.symm x)).mp (ht.1 hx)
      rw [← o]
      exact ht.track (L x) (mem x hxb) 0 1 (by rwa [z])
  let := P.cw
  let := Q.cw
  have ab : P.sub.carrier = g ⁻¹' Q.sub.carrier := by rw [P.carrier,Q.carrier,eq]
  refine ⟨e,eq,pl (ofSmooth P) (ofSmooth Q) g ⟨e,fun _ => rfl⟩ P.sub Q.sub ab,hom,?_⟩
  intro t x hx
  rw [he] at hx
  exact ht.track (L x) (mem x (ht.1 hx)) 1 t (by rwa [o])

/-- The homotopy compares the ambient equivalences, the pulled-back
coefficients and the restrictions to the chosen subcomplexes. -/
theorem PLComparison.preserves {P : SmoothPair M S} {Q : SmoothPair N T} {f : C(M,N)}
    (h : PLComparison P Q f) : Preserves P Q f := by
  let := P.cw
  let := Q.cw
  have := (ofSmooth P).finiteCells
  obtain ⟨_,_,⟨s,r,u⟩,hom,into⟩ := h
  refine ⟨simpleHomotopic ⟨hom⟩ s,sameHomotopic ⟨hom⟩ r,simpleOnHomotopy hom ?_ u⟩
  rw [P.carrier,Q.carrier]
  exact fun t _ hx => into t hx

theorem preservesOfTransport (pl : plSimple) (P : SmoothPair M S) (Q : SmoothPair N T)
    (ht : Ends N T) (f : M ≃ₜ N) (he : S = f ⁻¹' T)
    (sm : SmoothTriangulation (patches N.presentation.smoothStructure.val) P.K (P.h.trans f)) :
    Preserves P Q ⟨f,f.continuous⟩ :=
  (comparisonOfTransport pl P Q ht f he sm).preserves

theorem independenceOfPL (pl : plSimple) : independenceSpec := by
  intro M S hs P Q
  exact preservesOfTransport pl P Q hs (Homeomorph.refl M) rfl P.smooth

end Smooth

theorem existence : existenceSpec := by
  intro M cm S hs
  obtain ⟨V,K,h,⟨fin,sm⟩,L,_,hl,_⟩ := Triangulations.compact M cm
  obtain ⟨cw,idx,hi⟩ := realizeTri K fin h
  let P : Tri M := ⟨V,K,fin,h,idx,hi⟩
  obtain ⟨A,ha⟩ := P.subcomplex _ (M.model.isClosed_boundary (n := ∞) (by simp))
    L hl S hs.1 hs.2
  exact ⟨⟨cm,V,K,fin,h,sm,cw,idx,hi,A,ha⟩⟩

/-- In the compact case the clopen condition defining Ends is exactly
closure under taking the connected components of the boundary. -/
theorem ends_iff_components (M : Geometry.Space) [CompactSpace M] (S : Set M) :
    Ends M S ↔ S ⊆ M.model.boundary M ∧
      ∀ x : ↥(M.model.boundary M), x.val ∈ S → connectedComponent x ⊆ Subtype.val ⁻¹' S := by
  constructor
  · exact fun h => ⟨h.1,fun _ hx => h.2.connectedComponent_subset hx⟩
  rintro ⟨hs,h⟩
  have full : Ends M (M.model.boundary M) :=
    ⟨Subset.rfl,by simp [isClopen_univ]⟩
  obtain ⟨P⟩ := existence M _ full
  let := P.cw
  let : CWStructure ↥(M.model.boundary M) := by
    rw [← P.carrier]
    exact subcomplexCWStructure P.sub
  let := JointTopology.CWTopology.localPaths ↥(M.model.boundary M)
  refine ⟨hs, isOpen_compl_iff.mp ?_, ?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    refine Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds
      (mem_connectedComponent (x := x))) ?_
    intro y hy hyS
    exact hx (h y hyS (by rw [← connectedComponent_eq hy]; exact mem_connectedComponent))
  · apply isOpen_iff_mem_nhds.mpr
    exact fun x hx => Filter.mem_of_superset
      (isOpen_connectedComponent.mem_nhds mem_connectedComponent) (h x hx)

section Common
variable [CWStructure Z]

theorem connectedSubdivision [ConnectedSpace X] [ConnectedSpace Y] (sub : subdivisionSpec)
    (P : Tri X) (Q : Tri Y) (f : X ≃ₜ Y) (hf : Refines P Q f) (b : Y) :
    SimpleSpec.torsion ⟨f,f.continuous⟩ b 0 := by
  have := P.finiteCells
  have := Q.finiteCells
  obtain ⟨⟨U,V,a,ha⟩,all⟩ := cylinderProof f.toHomotopyEquiv hf.cellular b
  apply ((all a ha).2 0).2.mp
  obtain ⟨A,B,ea,eb,o,l,k,W,W',R,S,e,d,m,⟨⟨F,h,hF,he⟩,_⟩,hm⟩ := ha
  have hp := ((Covering.cw Y).2.2.2 b).2.1.1
  exact (sub P Q f hf A B (by rw [ea,eb,preimage_empty])).2.2 (ContinuousMap.id Y) b hp |>.2 a
    ⟨o,l,k,W,W',R,S,e,d,F,h,hF,Transport.realizeEntries e d a m F h he hm⟩

theorem commonConnected [ConnectedSpace X] [ConnectedSpace Y] [ConnectedSpace Z]
    (sub : subdivisionSpec) (P : Tri X) (Q : Tri Y) (R : Tri Z)
    (f : X ≃ₜ Y) (g : Y ≃ₜ Z) (hf : Refines P R (f.trans g)) (hg : Refines Q R g)
    (b : Y) : SimpleSpec.torsion ⟨f,f.continuous⟩ b 0 := by
  have s := connectedSubdivision sub P R (f.trans g) hf (g b)
  have t := inverseOnComponent existenceProof compositionProof g.toHomotopyEquiv (g b)
    (connectedSubdivision sub Q R g hg (g b))
  have v := compositionProof _ _ _ _ _ s t
  have eq : g.toHomotopyEquiv.invFun.comp (f.trans g).toHomotopyEquiv.toFun =
      (⟨f,f.continuous⟩ : C(X,Y)) := by
    ext x
    exact g.symm_apply_apply _
  change SimpleSpec.torsion (g.toHomotopyEquiv.invFun.comp (f.trans g).toHomotopyEquiv.toFun)
    (g.symm (g b)) _ at v
  rw [eq] at v
  have w : SimpleSpec.torsion (⟨f,f.continuous⟩ : C(X,Y)) (g.symm (g b)) 0 := by
    simp only [map_zero,add_zero] at v
    exact v
  exact (congrArg (fun y => SimpleSpec.torsion (⟨f,f.continuous⟩ : C(X,Y)) y 0) (g.symm_apply_apply b)).mp w

/-- Pull the coefficients back along the inverse of the second
refinement. The two subdivision comparisons then have the same target. -/
theorem commonRelative (sub : subdivisionSpec) (P : Tri X) (Q : Tri Y) (R : Tri Z)
    (f : X ≃ₜ Y) (g : Y ≃ₜ Z) (hf : Refines P R (f.trans g)) (hg : Refines Q R g)
    (A : Subcomplex X) (B : Subcomplex Y) (D : Subcomplex Z)
    (ha : A.carrier = f ⁻¹' B.carrier) (hb : B.carrier = g ⁻¹' D.carrier) :
    SameTorsion A B ⟨f,f.continuous⟩ := by
  intro W _ q b hp t
  let r : C(Z,W) := q.comp ⟨g.symm,g.symm.continuous⟩
  have h := (sub P R _ hf A D (by rw [ha,hb]; rfl)).2.1 r b hp t
  have k := (sub Q R _ hg B D hb).2.1 r b hp t
  have eq : r.comp ⟨g,g.continuous⟩ = q := by ext x; exact congrArg q (g.symm_apply_apply x)
  rw [← eq]
  exact h.trans k.symm

private lemma linearOfRefines {P : Tri X} {Q : Tri Y} {f : X ≃ₜ Y}
    (h : Refines P Q f) : Common.linearOn P Q f := by
  intro s hs
  obtain ⟨_,_,a,ha⟩ := h s hs
  exact ⟨a,fun y hy => (ha y hy).2⟩

/-- Restrict both legs of a common refinement. Using the same subdivision
of the target subcomplex on both legs preserves the comparison map. -/
theorem restrictCommon {P : Tri X} {Q : Tri Y} {R : Tri Z} {f : X ≃ₜ Y} {g : Y ≃ₜ Z}
    (hf : Refines P R (f.trans g)) (hg : Refines Q R g)
    {A : Subcomplex X} {B : Subcomplex Y} {D : Subcomplex Z}
    (ha : A.carrier = f ⁻¹' B.carrier) (hb : B.carrier = g ⁻¹' D.carrier) :
    let := subcomplexCWStructure A
    let := subcomplexCWStructure B
    let := subcomplexCWStructure D
    ∃ (u : A ≃ₜ B) (v : B ≃ₜ D), (∀ x, (u x).val = f x.val) ∧
      Refines (Common.restrictTri P A) (Common.restrictTri R D) (u.trans v) ∧
      Refines (Common.restrictTri Q B) (Common.restrictTri R D) v := by
  let u : A ≃ₜ B := f.subtype (by intro x; rw [ha]; rfl)
  let v : B ≃ₜ D := g.subtype (by intro x; rw [hb]; rfl)
  exact ⟨u,v,fun _ => rfl,Common.restrict_refines (linearOfRefines hf) A D (u.trans v)
    (fun _ => rfl),Common.restrict_refines (linearOfRefines hg) B D v (fun _ => rfl)⟩

theorem simpleOfRefinements (sub : subdivisionSpec) (P : Tri X) (Q : Tri Y) (R : Tri Z)
    (f : X ≃ₜ Y) (g : Y ≃ₜ Z) (hf : Refines P R (f.trans g)) (hg : Refines Q R g) :
    simple ⟨f,f.continuous⟩ := by
  refine ⟨P.finiteCells,Q.finiteCells,⟨f.toHomotopyEquiv,rfl⟩,fun y => ?_⟩
  obtain ⟨B,hB⟩ := Common.component (id : Y → Y) continuous_id y
  change B.carrier = connectedComponent y at hB
  obtain ⟨A,hA⟩ := Common.component f f.continuous y
  rw [← hB] at hA
  obtain ⟨D,hD⟩ := Common.refine_pair (linearOfRefines hg) B
  obtain ⟨u,v,hu,h₁,h₂⟩ := restrictCommon hf hg hA hD
  let := subcomplexCWStructure A
  let := subcomplexCWStructure B
  let := subcomplexCWStructure D
  have : ConnectedSpace B := isConnected_iff_connectedSpace.mp (by rw [hB]; exact isConnected_connectedComponent)
  have : ConnectedSpace A := u.symm.surjective.connectedSpace u.symm.continuous
  have : ConnectedSpace D := v.surjective.connectedSpace v.continuous
  let b : B := ⟨y,by rw [hB]; exact mem_connectedComponent⟩
  exact ⟨A,B,hB,hA,⟨u,u.continuous⟩,b,hu,commonConnected sub _ _ _ u v h₁ h₂ b⟩

end Common

theorem plOfCommon (sub : subdivisionSpec) (refinePL : commonRefinement) : plSimple := by
  intro X Y _ _ _ _ P Q f hp A B hab
  obtain ⟨⟨Z,_,_,R,g,D,h1,h2,h3⟩,_⟩ := refinePL P Q f hp A B hab
  refine ⟨simpleOfRefinements sub P Q R f g h1 h2,
    commonRelative sub P Q R f g h1 h2 A B D hab h3,?_⟩
  obtain ⟨u,v,hu,h₁,h₂⟩ := restrictCommon h1 h2 hab h3
  let := subcomplexCWStructure A
  let := subcomplexCWStructure B
  let := subcomplexCWStructure D
  exact ⟨⟨u,u.continuous⟩,hu,simpleOfRefinements sub _ _ _ u v h₁ h₂⟩

/-- Common refinements give the comparison on each connected component
and on the relative complexes over the chosen coefficient space. -/
theorem plComparison : plSimple :=
  plOfCommon subdivision commonRefinement_exists

theorem pairComparisonOfPL (pl : plSimple) (transport : smoothTransport) : pairComparisonSpec := by
  intro M N S T _ ht P Q f he
  exact comparisonOfTransport pl P Q ht f.toHomeomorph he (transport P f)

theorem pairComparison : pairComparisonSpec :=
  pairComparisonOfPL plComparison smoothTransportProof

theorem independence : independenceSpec := independenceOfPL plComparison

theorem diffeomorphismOfPL (pl : plSimple) (transport : smoothTransport) : diffeomorphismSpec := by
  intro M N S T hs ht P Q f he
  exact (pairComparisonOfPL pl transport hs ht P Q f he).preserves

theorem diffeomorphism : diffeomorphismSpec :=
  diffeomorphismOfPL plComparison smoothTransportProof

theorem productOfPrism (build : productTriangulation) (pr : prismSpec)
    (ind : independenceSpec) : productSpec := by
  intro B M hb e Q he hg
  obtain ⟨ends,P,R,aff⟩ := build B M hb e Q.compact he hg
  let := P.cw
  let := R.cw
  have z : ZeroRelative R.sub := pr (ofSmooth P) (ofSmooth R) e R.sub R.carrier aff
  intro Z _ p b hp
  exact ((ind ends R Q).2.1 p b hp 0).mp (z p b hp)

/-- Pass from a compatible prism triangulation to any smooth triangulation
of the product pair by comparing their relative torsions. -/
theorem product : productSpec :=
  productOfPrism productTriangulationProof prismComparison independence

end IndexGeometry.TOP08.Subdivision
