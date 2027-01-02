import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.IncidenceSuspension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SphereDegree
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCubeSphere
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointTopology.Homotopy.HDiskClass.Spec
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202.Cellular
universe u
namespace IndexGeometry.TOP05.IncidenceIntegral
open OrdinarySpec Cohomology IncidenceSpec
open private coneContract collapseFactor sectionOfRetract from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

lemma pushHomotopy {X Y : BasedSpace.{u}} {f g : BasedMap X Y}
    (h : f.hom.HomotopicRel g.hom {X.point}) (i : ℤ) :
    homologyMap (push f) i = homologyMap (push g) i := by
  obtain ⟨H⟩ := h
  have hh : P202Specs.PrismHomotopy.PairHomotopy
      (P := Ordinary.pt X) (Q := Ordinary.pt Y)
      ⟨TopCat.ofHom f.hom, by rintro _ rfl; exact f.point_eq⟩
      ⟨TopCat.ofHom g.hom, by rintro _ rfl; exact g.point_eq⟩ :=
    ⟨H.toHomotopy, by rintro t ⟨x,hx⟩; change x = X.point at hx; subst x
                      exact (H.eq_fst t (Set.mem_singleton _)).trans f.point_eq⟩
  obtain ⟨_,_,k,_⟩ := JointTopology.Singular.relative ℤ ℤ hh
  exact k.symm.homologyMap_eq i

lemma pushId (X : BasedSpace.{u}) : push (BasedMap.id X) = 𝟙 _ :=
  (relativeFunctor sing).map_id (Ordinary.pt X)

abbrev S (X : BasedSpace.{u}) := coneSeq (BasedMap.id X)
abbrev Q (X : BasedSpace.{u}) := Ordinary.coneProjection (BasedMap.id X)

lemma coneZero (X : BasedSpace.{u}) (i : ℤ) : IsZero ((S X).X₂.homology i) := by
  let X' := mappingCone (BasedMap.id X)
  have e := pushHomotopy (f := .id _) (g := .const X' X') (coneContract X) i
  rw [pushId, Ordinary.push_const, homologyMap_id, homologyMap_zero] at e
  rw [IsZero.iff_id_eq_zero]
  exact e

lemma exactCone (X : BasedSpace.{u}) : (S X).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  let f := BasedMap.id X
  obtain ⟨r,hr⟩ := Ordinary.pushRetract (coneInclusion f) (Ordinary.coneInjective f) i
  exact (ShortComplex.Splitting.ofExactOfRetraction _
    ((ShortComplex.cokernelSequence_exact _).map (HomologicalComplex.eval _ _ i)) r hr (by
      change Epi ((HomologicalComplex.eval _ _ i).map (cokernel.π (push (coneInclusion f))))
      infer_instance)).shortExact

open P202Specs.GoodPairQuotient
lemma quotientIso (D : Data.{u}) :
    QuasiIso (relativeMap sing (quotientPairMap D.pair)) := by
  let g := quotientPairMap D.pair
  have hn : QuasiIso (relativeMap (chainFunctor ℤ ℤ) g) := by
    rw [quasiIso_iff]
    intro n
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
      (P202.GoodPairQuotient.relative_quotient_isIso_conditional
        P202.Excision.isomorphism P202.Excision.naturality ℤ D n)
  have hq : QuasiIso ((P202.CohomologyExcisionMV.relativeExtensionIso ℤ D.pair).hom ≫
      relativeMap sing g) := by
    rw [P202.CohomologyExcisionMV.relativeExtensionIso_natural ℤ g]
    infer_instance
  exact (quasiIso_iff_comp_left _ _).mp hq

lemma isoQ (X : BasedSpace.{u}) (C : Spaces.basedCells X) : QuasiIso (Q X) := by
  let f := BasedMap.id X
  letI : CWStructure X := C.val
  obtain ⟨D,hD⟩ := Ordinary.coneGood f C
  obtain ⟨e,he⟩ := Ordinary.coneCokernel f (Ordinary.coneClosed f).isEmbedding
  have h := quotientIso D
  rw [hD] at h
  obtain ⟨a,ha⟩ := collapseFactor f
  change QuasiIso (Ordinary.coneProjection f)
  rw [← he, quasiIso_iff_comp_left]
  let F := relativeFunctor sing
  change QuasiIso (F.map (Ordinary.collapseMap f))
  rw [← ha,F.map_comp]
  exact (quasiIso_iff_comp_right _ _).mpr h


instance deltaIso (X : BasedSpace.{u}) (n : ℕ) : IsIso (delta (exactCone X) n) :=
  (exactCone X).isIso_δ _ _ _ (coneZero X _) (coneZero X _)

def shiftMap (n : ℕ) (X : BasedSpace.{u}) : R n X ⟶ R (n+1) (suspension X) :=
  inv (delta (exactCone X) n) ≫ homologyMap (Q X) _

lemma positive (n : ℕ) (X : BasedSpace.{u}) :
    delta (exactCone X) n ≫ shiftMap n X = homologyMap (Q X) _ := by
  unfold shiftMap
  rw [IsIso.hom_inv_id_assoc]

def shiftEquiv (n : ℕ) (X : BasedSpace.{u}) (C : Spaces.basedCells X) :
    R n X ≃+ R (n+1) (suspension X) := by
  have := isoQ X C
  have h : IsIso (shiftMap n X) := by unfold shiftMap; infer_instance
  exact (LinearEquiv.ofBijective (shiftMap n X).hom
    ((ConcreteCategory.isIso_iff_bijective _).mp h)).toAddEquiv

lemma natural (n : ℕ) {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    Rmap n f ≫ shiftMap n Y = shiftMap n X ≫ Rmap (n+1) (suspMap f) := by
  obtain ⟨_,φ,_,_,hf,_,h⟩ := Ordinary.coneMaps (.id X) (.id Y) f f (fun _ => rfl)
  have e := h _ _ _ _ (Ordinary.coneBoundary _) (Ordinary.coneBoundary _)
    (Ordinary.coneProjection_eq _) (Ordinary.coneProjection_eq _)
  have d := HomologySequence.δ_naturality φ (exactCone X) (exactCone Y)
    (↑(n+1 : ℕ) : ℤ) (n : ℤ) (by simp)
  rw [hf] at d
  change delta (exactCone X) n ≫ Rmap n f = _ ≫ delta (exactCone Y) n at d
  apply (cancel_epi (delta (exactCone X) n)).mp
  rw [← Category.assoc, d, Category.assoc, positive, ← Category.assoc, positive]
  unfold Rmap Q
  rw [← homologyMap_comp, e, homologyMap_comp]

section Chase
variable {A B D K C E : Ch.{u}} {f : A ⟶ B} {g : A ⟶ D}
local notation "seqF" => ShortComplex.cokernelSequence f
local notation "seqG" => ShortComplex.cokernelSequence g

lemma chase (hf : (seqF).ShortExact) (hg : (seqG).ShortExact)
    (j : B ⟶ K) (k : D ⟶ K) (sq : f ≫ j = g ≫ k)
    (b : K ⟶ C) (p : K ⟶ E)
    (q : (seqF).X₃ ⟶ C) (r : (seqG).X₃ ⟶ E)
    (jb : j ≫ b = (seqF).g ≫ q) (kb : k ≫ b = 0)
    (jp : j ≫ p = 0) (kp : k ≫ p = (seqG).g ≫ r)
    (i l : ℤ) (hil : (ComplexShape.down ℤ).Rel i l)
    (z : IsZero (D.homology l))
    (m : C.homology i ⟶ E.homology i) (hm : homologyMap b i ≫ m = homologyMap p i)
    (w : A.homology l ⟶ E.homology i) (hw : hg.δ i l hil ≫ w = homologyMap r i) :
    homologyMap q i ≫ m = -(hf.δ i l hil ≫ w) := by
  let V := (seqF).X₃
  let P := Projective.over (V.cycles i)
  let u : P ⟶ V.cycles i := Projective.π _
  let a := u ≫ V.iCycles i
  have ha : a ≫ V.d i l = 0 := by simp [a]
  have := hf.epi_g
  let y := Projective.factorThru a ((seqF).g.f i)
  have hy : y ≫ (seqF).g.f i = a := Projective.factorThru_comp _ _
  have hdy : (y ≫ B.d i l) ≫ (seqF).g.f l = 0 := by
    rw [Category.assoc, ← Hom.comm, ← Category.assoc, hy, ha]
  have ex := hf.exact.map (HomologicalComplex.eval _ _ l)
  let x := ex.liftFromProjective (y ≫ B.d i l) hdy
  have hx : x ≫ f.f l = y ≫ B.d i l := ex.liftFromProjective_comp _ hdy
  let t := (ComplexShape.down ℤ).next l
  have dx : x ≫ A.d l t = 0 := by
    have : Mono f := hf.mono_f
    apply (cancel_mono (f.f t)).mp
    rw [Category.assoc, ← f.comm, ← Category.assoc, hx, Category.assoc, d_comp_d,
      comp_zero,zero_comp]
  have ed := (D.exactAt_iff' i l t ((ComplexShape.down ℤ).prev_eq' hil) rfl).mp
    ((D.exactAt_iff_isZero_homology l).mpr z)
  have dxg : (x ≫ g.f l) ≫ D.d l t = 0 := by
    rw [Category.assoc,g.comm,← Category.assoc,dx,zero_comp]
  let v := ed.liftFromProjective (x ≫ g.f l) dxg
  have hv : v ≫ D.d i l = x ≫ g.f l := ed.liftFromProjective_comp _ dxg
  have hv' : (v ≫ (seqG).g.f i) ≫ (seqG).X₃.d i l = 0 := by
    rw [Category.assoc,(seqG).g.comm,← Category.assoc,]
    change (v ≫ D.d i l) ≫ (seqG).g.f l = 0
    rw [hv,Category.assoc,← comp_f]
    change x ≫ ((seqG).f ≫ (seqG).g).f l = _
    rw [(seqG).zero,zero_f,comp_zero]
  let c := y ≫ j.f i - v ≫ k.f i
  have hc : c ≫ K.d i l = 0 := by
    unfold c
    rw [Preadditive.sub_comp,Category.assoc,Category.assoc,j.comm,k.comm,
      ← Category.assoc,← Category.assoc,← hx,hv,Category.assoc,Category.assoc,
      ← comp_f,← comp_f,sq,sub_self]
  have cb : c ≫ b.f i = a ≫ q.f i := by
    unfold c
    rw [Preadditive.sub_comp,Category.assoc,Category.assoc,← comp_f,← comp_f,
      jb,kb,zero_f,comp_zero,sub_zero,comp_f,← Category.assoc,hy]
  have cp : c ≫ p.f i = -((v ≫ (seqG).g.f i) ≫ r.f i) := by
    unfold c
    rw [Preadditive.sub_comp,Category.assoc,Category.assoc,← comp_f,← comp_f,
      jp,kp,zero_f,comp_zero,zero_sub,comp_f,Category.assoc]
  have hi := (ComplexShape.down ℤ).next_eq' hil
  let L := K.liftCycles c l hi hc
  let U := V.liftCycles a l hi ha
  let W := (seqG).X₃.liftCycles (v ≫ (seqG).g.f i) l hi hv'
  have lb : L ≫ cyclesMap b i = U ≫ cyclesMap q i := by
    apply (cancel_mono (C.iCycles i)).mp
    simp only [L,U,V,Category.assoc,cyclesMap_i,liftCycles_i_assoc,cb]
  have lp : L ≫ cyclesMap p i = -(W ≫ cyclesMap r i) := by
    apply (cancel_mono (E.iCycles i)).mp
    simp only [L,W,Preadditive.neg_comp,Category.assoc,cyclesMap_i,liftCycles_i_assoc,cp]
  have eu : U = u := by
    apply (cancel_mono (V.iCycles i)).mp
    exact V.liftCycles_i a l hi ha
  have du : U ≫ V.homologyπ i ≫ hf.δ i l hil =
      W ≫ (seqG).X₃.homologyπ i ≫ hg.δ i l hil :=
    (hf.δ_eq i l hil a ha y hy x hx t rfl).trans
      (hg.δ_eq i l hil _ hv' v rfl x hv.symm t rfl).symm
  apply (cancel_epi (V.homologyπ i)).mp
  apply (cancel_epi (Projective.π (V.cycles i))).mp
  change u ≫ V.homologyπ i ≫ _ = u ≫ V.homologyπ i ≫ _
  rw [← eu, Preadditive.comp_neg, Preadditive.comp_neg, ← Category.assoc _ (hf.δ _ _ _),
    ← Category.assoc U _ w,du, Category.assoc,Category.assoc,hw,
    homologyπ_naturality_assoc, homologyπ_naturality,← Category.assoc U,← lb,
    Category.assoc, ← homologyπ_naturality_assoc,hm,homologyπ_naturality,
    ← Category.assoc, lp, Preadditive.neg_comp,Category.assoc]
end Chase

lemma triangleFormula {A B C : CW.{u}} (t : Triangle A B C)
    (h : (rel t.f).ShortExact) (q : (rel t.f).X₃ ⟶ red C.val)
    (hq : (rel t.f).g ≫ q = push t.g) (n : ℕ) :
    homologyMap q (↑(n+1 : ℕ) : ℤ) ≫ Rmap (n+1) ((collapse t.f).comp t.cone.toCone) =
      -(delta h n ≫ shiftMap n A.val) := by
  let a := BasedMap.id A.val
  obtain ⟨c,_,hc,ht,_⟩ := Ordinary.coneMaps a t.f a t.f (fun _ => rfl)
  have sq := Ordinary.push_square (coneInclusion a) (coneInclusion t.f) t.f c hc
  have kill : t.cone.fromCone.comp c = BasedMap.const _ _ := by
    apply BasedMap.ext
    intro z
    refine Cofiber.coneInd a (P := fun w => t.cone.fromCone (c w) = C.val.point) ?_ ?_ z
    · intro x
      rw [← show coneCylinder a (0,x) = coneInclusion a x from coneCylinder_zero a x,ht]
      exact t.kill _
    · intro s x
      rw [ht]
      exact t.kill _
  have proj : (collapse t.f).comp c = Cofiber.boundary a := by
    apply BasedMap.ext
    intro z
    refine Cofiber.coneInd a (P := fun w => collapse t.f (c w) = Cofiber.boundary a w) ?_ ?_ z
    · intro x
      rw [hc]
      rfl
    · intro s x
      rw [ht]
      rfl
  refine chase (f := push t.f) (g := push (coneInclusion a)) h (exactCone A.val)
    (push (coneInclusion t.f)) (push c) sq.symm (push t.cone.fromCone) (push (collapse t.f))
    q (Q A.val) ?_ ?_ ?_ ?_ _ _ (by simp) (coneZero A.val _) _ ?_ _ (positive n A.val)
  · exact (Ordinary.push_comp _ _).trans hq.symm
  · rw [Ordinary.push_comp,kill,Ordinary.push_const]
  · rw [Ordinary.push_comp]
    exact Ordinary.push_const _ _
  · rw [Ordinary.push_comp,proj]
    exact (Ordinary.coneProjection_eq a).symm
  · unfold Rmap
    rw [← Ordinary.push_comp,homologyMap_comp,← Category.assoc,← homologyMap_comp,
      Ordinary.push_comp,pushHomotopy t.cone.right,pushId,homologyMap_id,Category.id_comp]

theorem integralSuspension : existence.{u} := by
  refine ⟨⟨fun n X => shiftEquiv n X.val X.property.2.some,?_,?_,?_⟩⟩
  · intro n X Y f x
    exact ConcreteCategory.congr_hom (natural n f) x
  · intro X
    exact ⟨exactCone X.val,Q X.val,Ordinary.coneProjection_eq _,fun n x =>
      ConcreteCategory.congr_hom (positive n X.val) x⟩
  · intro A B C t h q hq n x
    exact ConcreteCategory.congr_hom (triangleFormula t h q hq n) x

open JointTopology.Homotopy JointGeometry.StableExact Topology Set
open private sphereIdentityLoop_fibers sphereIdentityLoop_eq_point
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
open private sphereT2 cubeOnto from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SphereDegree

-- Universe-polymorphic two-cell construction following JointTopology.Homotopy.C4_7.sparseCW,
-- recording that the specified point is the vertex.
inductive Index (r : ℕ) : ℕ → Type u
| pole : Index r 0
| disk : Index r (r+1)

section Cells
variable {X : Type u} [TopologicalSpace X] [T2Space X] {r : ℕ}
variable (b : X) (q : C(Disk (r+1),X))
@[instance_reducible] def cells : CellStructure X where
  Cell := Index r
  characteristic
    | _, .pole => .const _ b
    | _, .disk => q

lemma cellsOfDisk (hq : IsQuotientMap q)
    (hb : ∀ x, q x = b ↔ x.val ∈ P202.Cellular.Sphere (r+1))
    (hf : ∀ x y, q x = q y → x = y ∨ q x = b) :
    Nonempty (Spaces.basedCells (based X b)) := by
  classical
  let cs := cells b q
  let v : Cell X 0 := Index.pole
  let t : Cell X (r+1) := Index.disk
  have hv : b ∈ openCell X 0 v := ⟨⟨0,by simp⟩,rfl⟩
  have hn (x : OpenDisk (r+1)) : q (interiorInclusion _ x) ≠ b :=
    by
      intro h
      have he : x.val ∈ P202.Cellular.Sphere (r+1) := (hb (interiorInclusion _ x)).mp h
      exact (Metric.mem_ball.mp x.property).ne (Metric.mem_sphere.mp he)
  have cover (x : X) : x ∈ openCell X 0 v ∨ x ∈ openCell X (r+1) t := by
    obtain ⟨z,rfl⟩ := hq.surjective x
    rcases (Metric.mem_closedBall.mp z.property).lt_or_eq with h|h
    · exact .inr ⟨⟨z.val,Metric.mem_ball.mpr h⟩,rfl⟩
    · rw [(hb z).mpr (Metric.mem_sphere.mpr h)]
      exact .inl hv
  have dis : Disjoint (openCell X 0 v) (openCell X (r+1) t) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    exact hn y hy
  have emb : IsEmbedding (interiorMap X (r+1) t) := by
    let U := ({b} : Set X)ᶜ
    let j : OpenDisk (r+1) → q ⁻¹' U := fun x => ⟨interiorInclusion _ x,hn x⟩
    have ej : IsEmbedding j := by
      have h : IsEmbedding (interiorInclusion (r+1)) := IsEmbedding.subtypeVal.codRestrict _ _
      exact h.codRestrict (q ⁻¹' U) hn
    have er : IsHomeomorph (U.restrictPreimage q) := by
      refine isHomeomorph_iff_isQuotientMap_injective.mpr
        ⟨hq.restrictPreimage_isOpen isClosed_singleton.isOpen_compl,?_⟩
      intro x y h
      exact Subtype.ext ((hf _ _ (congrArg Subtype.val h)).resolve_right x.property)
    exact (IsEmbedding.subtypeVal (p := fun x => x ∈ U)).comp (er.isEmbedding.comp ej)
  refine ⟨P202.Topology.cwStructureOfWeak (X := X) ?_ ?_ ?_ ?_ ?_ ?_,v,hv⟩
  · intro n c
    change Index r n at c
    cases c
    · exact IsEmbedding.of_subsingleton _
    · exact emb
  · rintro ⟨i,c⟩ _ ⟨j,d⟩ _ h
    change Index r i at c
    change Index r j at d
    cases c <;> cases d
    · exact (h rfl).elim
    · exact dis
    · exact dis.symm
    · exact (h rfl).elim
  · apply eq_univ_of_forall
    intro x
    rcases cover x with h|h
    · exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨_,h⟩⟩
    · exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨_,h⟩⟩
  · intro n c
    change Index r n at c
    cases c
    · intro x _
      have h := Metric.mem_sphere.mp x.property
      rw [Subsingleton.elim x.val 0,dist_self] at h
      exact (zero_ne_one h).elim
    · intro x _
      change q (boundaryInclusion _ x) ∈ _
      rw [(hb (boundaryInclusion _ x)).mpr x.property]
      exact mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by omega,mem_iUnion.mpr ⟨v,hv⟩⟩⟩
  · intro n c
    refine ⟨{⟨0,v⟩,⟨r+1,t⟩},fun x _ => ?_⟩
    rcases cover x with h|h
    · exact mem_iUnion.mpr ⟨⟨0,v⟩,mem_iUnion.mpr ⟨by simp,h⟩⟩
    · exact mem_iUnion.mpr ⟨⟨r+1,t⟩,mem_iUnion.mpr ⟨by simp,h⟩⟩
  · intro A
    exact ⟨fun h n c => h.preimage (characteristic X n c).continuous,
      fun h => (isQuotientMap_iff_isClosed.mp hq).2 A |>.mpr (h _ t)⟩
end Cells

abbrev sphere (n : ℕ) := sphereSpectrum.{u}.stage n

lemma sphereCells (n : ℕ) : Nonempty (Spaces.basedCells (sphere.{u} n)) := by
  let X := sphere.{u} n
  letI : T2Space X := sphereT2 n
  cases n with
  | zero =>
    letI : DiscreteTopology X := inferInstanceAs (DiscreteTopology (ULift.{u} Bool))
    letI : CellStructure X :=
      { Cell := fun m => X × PLift (m = 0)
        characteristic := fun _ a => ContinuousMap.const _ a.1 }
    let v (x : X) : Cell X 0 := (x,⟨rfl⟩)
    have hv (x : X) : x ∈ openCell X 0 (v x) := ⟨⟨0,by simp⟩,rfl⟩
    refine ⟨P202.Topology.cwStructureOfWeak (X := X) ?_ ?_ ?_ ?_ ?_ ?_,v X.point,hv _⟩
    · rintro m ⟨x,⟨rfl⟩⟩
      exact IsEmbedding.of_subsingleton _
    · rintro ⟨m,x,⟨rfl⟩⟩ _ ⟨k,y,⟨rfl⟩⟩ _ h
      apply Set.disjoint_left.mpr
      rintro _ ⟨z,rfl⟩ ⟨w,hw⟩
      change y = x at hw
      subst y
      exact h rfl
    · exact eq_univ_of_forall fun x => mem_iUnion₂.mpr ⟨_,_,hv x⟩
    · rintro m ⟨x,⟨rfl⟩⟩ y _
      have h := Metric.mem_sphere.mp y.property
      rw [Subsingleton.elim y.val 0,dist_self] at h
      exact (zero_ne_one h).elim
    · rintro m ⟨x,⟨rfl⟩⟩
      refine ⟨{⟨0,v x⟩},?_⟩
      rintro _ ⟨z,rfl⟩
      exact mem_iUnion₂.mpr ⟨⟨0,v x⟩,by simp,hv x⟩
    · exact fun U => ⟨fun h m i => h.preimage (characteristic _ m i).continuous,
        fun _ => isClosed_discrete _⟩
  | succ m =>
    obtain ⟨d,hd⟩ := HCubeSphere.disk (m+1)
    let q : C(Disk (m+1),X) := (sphereIdentityLoop (m+1)).val.comp ⟨d.symm,d.symm.continuous⟩
    have hq : Function.Surjective q := (cubeOnto _ _ rfl (Nat.succ_pos m)).comp d.symm.surjective
    apply cellsOfDisk X.point q (q.continuous.isClosedMap.isQuotientMap q.continuous hq)
    · intro x
      have h := hd (d.symm x)
      rw [Homeomorph.apply_symm_apply] at h
      exact Iff.trans ⟨sphereIdentityLoop_eq_point (m+1) (d.symm x),GenLoop.boundary (sphereIdentityLoop (m+1)) (d.symm x)⟩ h.symm
    · intro x y h
      rcases sphereIdentityLoop_fibers _ (d.symm x) (d.symm y) h with e|⟨l,_⟩
      · exact .inl (d.symm.injective e)
      exact .inr (GenLoop.boundary (sphereIdentityLoop (m+1)) (d.symm x) l)

lemma absoluteScalar {M : ModuleCat.{u} ℤ} (g : M ⟶ M) (e : M ≃+ ℤ) (x : M) :
    g x = e (g (e.symm 1)) • x := by
  have h : (e x) • e.symm 1 = x := by
    rw [← map_zsmul, zsmul_eq_mul,mul_one]
    exact e.symm_apply_apply x
  have a := map_zsmul g.hom (e x) (e.symm 1)
  change g.hom x = _
  rw [h] at a
  apply e.injective
  rw [a,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id,mul_comm]

lemma reducedScalar (n : ℕ) {X : BasedSpace.{u}} (f : BasedMap X X)
    (e : (H n).obj X.space ≃+ ℤ) (x : R n X) :
    Rmap n f x = e ((H n).map (TopCat.ofHom f.hom) (e.symm 1)) • x := by
  let P := Ordinary.pt X
  let s : P.space ⟶ P.sub := TopCat.ofHom (ContinuousMap.const _ ⟨X.point,rfl⟩)
  have hs : P.inclusion ≫ s = 𝟙 _ := by
    ext y
    exact (show y.val = X.point from y.property).symm
  obtain ⟨r,hr,_⟩ := sectionOfRetract P s hs
  let π := projection sing P
  let F := sing.map (TopCat.ofHom f.hom)
  have sq : π ≫ push f = F ≫ π :=
    projection_map sing (P := P) (Q := P) ⟨_,by rintro _ rfl; exact f.point_eq⟩
  have act : homologyMap r (n : ℤ) ≫ homologyMap F _ ≫ homologyMap π _ = Rmap n f := by
    unfold Rmap
    rw [← homologyMap_comp,← sq,homologyMap_comp,← Category.assoc,← homologyMap_comp]
    unfold π
    rw [hr,homologyMap_id,Category.id_comp]
  have sectionEq : homologyMap π (n : ℤ) (homologyMap r _ x) = x := by
    have eq : homologyMap r (n : ℤ) ≫ homologyMap π _ = 𝟙 _ := by
      unfold π
      rw [← homologyMap_comp,hr,homologyMap_id]
    exact ConcreteCategory.congr_hom eq x
  rw [← act]
  change homologyMap π (n : ℤ) (homologyMap F _ (homologyMap r _ x)) = _
  rw [absoluteScalar (homologyMap F _) e, map_zsmul,sectionEq]
  rfl

lemma desuspend (n : ℕ) {X : BasedSpace.{u}} (C : Spaces.basedCells X)
    (f : BasedMap X X) (a : ℤ)
    (h : ∀ x, Rmap (n+1) (suspMap f) x = a • x) (x : R n X) :
    Rmap n f x = a • x := by
  apply (shiftEquiv n X C).injective
  rw [map_zsmul]
  exact (ConcreteCategory.congr_hom (natural n f) x).trans (h _)

theorem sphereDegree : sphereComparison.{u} := by
  intro n f e
  apply desuspend n (sphereCells n).some f
  apply desuspend (n+1) (sphereCells (n+1)).some (suspMap f)
  exact reducedScalar (n+2) (suspMap (suspMap f)) e

end IndexGeometry.TOP05.IncidenceIntegral
