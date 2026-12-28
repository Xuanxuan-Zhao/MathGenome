import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HObCo
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HObClosed
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HObNatural
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HDiffDisk
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_6
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HigherHomotopy

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HObChange
noncomputable section
universe u v w
namespace JointTopology.Homotopy.C3_10
open Spec CategoryTheory HomologicalComplex P202.Cellular P202Specs.Topology
open HObCo.Spec HObChange.Spec HCellularCover HCover.Spec C1_5.Spec HCG.Spec
open JointTopology.CellChains
open JointTopology.CellQuotients (diskMap Index layer)
open JointTopology.Incidence (H)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

theorem point_conditional : Spec.point.{u,w} := by
  intro X _ _ _ A E _ _ r hc
  let : Generated E := C1_6.cwGenerated E
  let p := ContinuousMap.const E ()
  refine ⟨inferInstance,?_,?_,?_⟩
  · intro Y _ _ h f _
    exact ⟨⟨fun z => f (HCG.forgetK z).1,
      f.continuous.comp (continuous_fst.comp HCGMaps.forgetContinuous)⟩,
      fun _ => rfl,fun _ _ => rfl⟩
  · intro y
    let F := HTransport.Spec.Fiber p y
    let j : C(E,F) := ⟨fun z => HCG.forgetK.symm ⟨z,rfl⟩,
      HCGMaps.liftContinuous (continuous_id.subtype_mk _)⟩
    let k : C(F,E) := ⟨HTransport.Spec.val,continuous_subtype_val.comp HCGMaps.forgetContinuous⟩
    have := hc.1
    refine ⟨Function.Surjective.pathConnectedSpace (f := j) (fun z => ⟨k z,rfl⟩) j.continuous,?_⟩
    intro n hn a
    let K : PointedMap F E a (k a) := ⟨k,rfl⟩
    let J : PointedMap E F (k a) a := ⟨j,rfl⟩
    have h : (higherInduced n J).comp (higherInduced n K) = MonoidHom.id _ := by
      rw [← P202.Topology.higherInduced_comp]
      exact P202.Topology.higherInduced_id n a
    have := hc.2 n hn (k a)
    exact Function.Injective.subsingleton (f := higherInduced n K)
      (Function.LeftInverse.injective (g := higherInduced n J) (fun x => DFunLike.congr_fun h x))
  · intro s
    refine ⟨⟨s,fun _ => rfl⟩,rfl,fun m => ⟨?_,?_⟩⟩
    · rintro ⟨z,h⟩
      exact ⟨z.map, fun x => (h x _ rfl).symm⟩
    · rintro ⟨z,h⟩
      refine ⟨⟨z,fun _ => rfl⟩,fun x y e => ?_⟩
      exact (h x).symm.trans (congrArg z (Subtype.ext e))

variable {X : Type w} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
  {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  {f : C(X,B)} {p : C(E,B)} {r : ℕ} {A : Subcomplex X}
  {b : X} [CWStructure (Total b)] {R : Lifted A b} {L : System f p r}
  {a : Points f p} (W : C3_7.Model R (coeff L a))

lemma uniqueClass (m : ℕ) (z : W.dual.X m) (hz : W.dual.d m (m+1) z = 0) :
    ∃! α, ClassOf W m z α := by
  have h : (ComplexShape.up ℕ).next m = m+1 := by simp
  let t := W.dual.cyclesMk (i := m) z (m+1) h hz
  have ht : W.dual.iCycles m t = z := W.dual.i_cyclesMk z _ h hz
  let e := (W.hom.toHomologyIso m).toLinearEquiv
  refine ⟨e.symm (W.dual.homologyπ m t),⟨t,ht,e.apply_symm_apply _⟩,?_⟩
  rintro α ⟨s,hs,ha⟩
  have et : s = t := (ModuleCat.mono_iff_injective _).mp
    (inferInstance : Mono (W.dual.iCycles m)) (hs.trans ht.symm)
  exact e.eq_symm_apply.mpr (ha.trans (congrArg _ et))

lemma classZero (m : ℕ) {z : W.dual.X (m+1)} {α : W.co.homology (m+1)}
    (h : ClassOf W (m+1) z α) :
    α = 0 ↔ ∃ y, W.dual.d m (m+1) y = z := by
  obtain ⟨t,ht,ha⟩ := h
  let e := (W.hom.toHomologyIso (m+1)).toLinearEquiv
  change e α = _ at ha
  rw [← e.map_eq_zero_iff,ha]
  refine (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ
    (W.dual.sc (m+1)) t).trans ?_
  change (∃ y, W.dual.d ((ComplexShape.up ℕ).prev (m+1)) (m+1) y =
    W.dual.iCycles (m+1) t) ↔ _
  rw [ht,ComplexShape.prev_eq' _ (show (ComplexShape.up ℕ).Rel m (m+1) from rfl)]

lemma sameClass (m : ℕ) {z z' : W.dual.X (m+1)} {α : W.co.homology (m+1)}
    (h : ClassOf W (m+1) z α) (y : W.dual.X m)
    (hy : z' - z = W.dual.d m (m+1) y) : ClassOf W (m+1) z' α := by
  obtain ⟨t,ht,ha⟩ := h
  refine ⟨W.dual.toCycles m (m+1) y + t,?_,?_⟩
  · rw [map_add,← ModuleCat.comp_apply,toCycles_i,ht,← hy,sub_add_cancel]
  · rw [map_add,← ModuleCat.comp_apply,toCycles_comp_homologyπ,ha]
    exact (zero_add _).symm

section Coordinates
open JointTopology.CellComparison
variable (cmp : HCellularCover.Expected.comparison.{w}) (orb : HCellCover.Spec.deckOrbit.{w})
  {m : ℕ}

def sheet (R : Lifted A b) (c : RelCell A m) (g : Pi1 X b) : Sheet b c.val :=
  ⟨characteristic (Total b) m (R.label m (c,g)).val,R.projects m c g⟩

lemma translated (R : Lifted A b) (c : RelCell A m) (g h : Pi1 X b) (z) :
    (sheet R c (g*h)).val z = prepend g ((sheet R c h).val z) := by
  rw [← R.deck,show (sheet R c h).val = characteristic (Total b) m (R.label m (c,h)).val from rfl,
    R.act.transport,R.translate]
  rfl

include orb in
lemma allSheets (R : Lifted A b) (c : RelCell A m) :
    Function.Bijective (sheet R c) := by
  have eq (g : Pi1 X b) z : prepend g ((sheet R c 1).val z) = (sheet R c g).val z := by
    rw [← translated,mul_one]
  have h (l : Sheet b c.val) := ((orb b).2 _ c.val).2 _ _ (sheet R c 1).property l.property
  constructor
  · intro g k e
    exact (h (sheet R c k)).unique (fun z => (eq g z).trans (by rw [e])) (eq k)
  · intro l
    obtain ⟨g,hg,_⟩ := h l
    exact ⟨g,Subtype.ext (ContinuousMap.ext fun z => (eq g z).symm.trans (hg z))⟩

def gen (R : Lifted A b) (e : Ori.{w} m) (c : RelCell A m) (g : Pi1 X b) : C3_7.C R m :=
  (H m).map (diskMap R.sub m (R.label m (c,g))) (e 1)

include cmp in
lemma basis (R : Lifted A b) (e : Ori.{w} m) :
    ∃ B : Module.Basis (RelCell A m × Pi1 X b) ℤ (C3_7.C R m),
      (∀ c g, B (c,g) = gen R e c g) ∧
      ∀ c g h, leftC R.act g m (B (c,h)) = B (c,g*h) := by
  obtain ⟨_,_,ex,h⟩ := cmp R
  let o := Function.update (fun n => Classical.choice (ex n)) m e
  obtain ⟨B,hB,act,_⟩ := h o
  refine ⟨(B m).reindex (R.label m).symm,?_,?_⟩
  · intro c g
    rw [Module.Basis.reindex_apply,hB]
    simp only [o,Function.update_self,Equiv.symm_symm,gen]
  · intro c g k
    rw [Module.Basis.reindex_apply,Module.Basis.reindex_apply]
    exact act m c g k

include cmp in
lemma extDual (e : Ori.{w} m) {z t : W.dual.X m}
    (h : ∀ c g, (W.h m z).val (gen R e c g) = (W.h m t).val (gen R e c g)) : z = t := by
  obtain ⟨B,hB,_⟩ := basis cmp R e
  apply (W.h m).injective
  apply Subtype.ext
  apply B.ext
  rintro ⟨c,g⟩
  rw [hB,h]

lemma equivTransport {x y : X} (γ : PathClass x y) (z : M r (a y)) :
    (Top03Specs.LocalSystem.transport (coeff L a) γ).symm z = (L.T γ (a x) (a y)).symm z := by
  apply (Top03Specs.LocalSystem.transport (coeff L a) γ).injective
  exact ((Top03Specs.LocalSystem.transport (coeff L a) γ).apply_symm_apply _).trans
    ((L.T γ (a x) (a y)).apply_symm_apply z).symm

include cmp in
lemma encode (e : Ori.{w} m) (v : Values A b (a b) r m) (hv : Equivariant L v) :
    ∃! z, Reads W m e z v := by
  obtain ⟨B,hB,act⟩ := basis cmp R e
  let F := B.constr ℤ (fun i => v i.1 (sheet R i.1 i.2))
  have hF (c g) : F (B (c,g)) = v c (sheet R c g) := B.constr_basis ℤ _ _
  have h : F ∈ C3_7.equivariant R (coeff L a) m := by
    intro g
    let T := (Top03Specs.LocalSystem.transport (coeff L a) (pathClass g)).symm
    have eq : F.comp (leftC R.act g m).hom = T.toLinearMap.comp F := by
      apply B.ext
      rintro ⟨c,k⟩
      change F (leftC R.act g m (B (c,k))) = (Top03Specs.LocalSystem.transport (coeff L a) (pathClass g)).symm (F (B (c,k)))
      rw [act,hF,hF,equivTransport]
      exact hv c _ _ g (translated R c g k)
    exact fun t => DFunLike.congr_fun eq t
  let z := (W.h m).symm ⟨F,h⟩
  have hz : Reads W m e z v := by
    intro c g
    change (W.h m ((W.h m).symm _)).val (gen R e c g) = _
    rw [LinearEquiv.apply_symm_apply,← hB]
    exact hF c g
  refine ⟨z,hz,fun t ht => extDual W cmp e fun c g => ?_⟩
  exact (ht c g).trans (hz c g).symm

include cmp orb in
lemma decode (e : Ori.{w} m) (z : W.dual.X m) :
    ∃ v, Reads W m e z v ∧ Equivariant L v := by
  obtain ⟨B,hB,act⟩ := basis cmp R e
  let j (c : RelCell A m) := Equiv.ofBijective _ (allSheets orb R c)
  let v : Values A b (a b) r m := fun c l => (W.h m z).val (B (c,(j c).symm l))
  have hv (c g) : v c (sheet R c g) = (W.h m z).val (B (c,g)) := by
    change (W.h m z).val (B (c,(j c).symm (j c g))) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨v,fun c g => ?_,?_⟩
  · change (W.h m z).val (gen R e c g) = v c (sheet R c g)
    rw [hv,hB]
  intro c l l' g h
  obtain ⟨k,rfl⟩ := (allSheets orb R c).2 l
  have eq : l' = sheet R c (g*k) :=
    Subtype.ext (ContinuousMap.ext fun t => (h t).trans (translated R c g k t).symm)
  rw [eq,hv,hv,← act,(W.h m z).property g,equivTransport]

include cmp orb in
lemma coordinates (e : Ori.{w} m) (v : Values A b (a b) r m) :
    Equivariant L v ↔ ∃! z, Reads W m e z v := by
  refine ⟨encode W cmp e v,?_⟩
  rintro ⟨z,hz,_⟩
  obtain ⟨v',h',he⟩ := decode W cmp orb e z
  have eq : v = v' := by
    funext c l
    obtain ⟨g,rfl⟩ := (allSheets orb R c).2 l
    exact (hz c g).symm.trans (h' c g)
  exact eq.symm ▸ he
end Coordinates

-- Evaluate an oriented family inside the relative layer of the cover.
open JointTopology.Incidence P202Specs.RelativeSingularChains
open P202Specs.CellularChains (referenceDiskPair pairConnecting)
open P202Specs.SingularChains (ordinaryFunctor homologyFunctor)
open P202.Homology.CellularDegrees.ConnectingBridge
open P202Specs.SpheresDisks (diskPair)
open scoped unitInterval
section Geometry
variable {m n : ℕ}
lemma inStage (R : Lifted A b) (m : ℕ) (z : Total b) :
    z ∈ stage R.sub m ↔ π b z ∈ stage A m := by
  unfold stage
  rw [R.full,R.sk]
  rfl

lemma evaluate (orb : HCellCover.Spec.deckOrbit.{w}) {P : Pair.{0}}
    (D : Family P m n) (s : Fin n → ℤ) {o} (hs : Oriented.{w} D s o)
    (e : Ori.{w} m) (z : W.dual.X m) (v : Values A b (a b) r m) (hz : Reads W m e z v)
    (F : upPair P ⟶ layer R.sub m) (G : C(P.space × I, Total b))
    (c : Fin n → RelCell A m) (l : ∀ i, Sheet b (c i).val)
    (init : ∀ x, G (x,0) = (F.map (ULift.up x)).val)
    (fixed : ∀ x ∈ P.subspace, ∀ t, G (x,t) = G (x,0))
    (within : ∀ x, π b (G x) ∈ stage A (m+1))
    (rest : ∀ x ∈ D.rest, π b (G (x,1)) ∈ stage A m)
    (piece : ∀ i x, G (D.param i x,1) = (l i).val x)
    (t : (H m).obj (upPair.{w} P)) (k : ℤ) (hk : o t = e k) :
    (W.h m z).val ((H m).map F t) = k • ∑ i, s i • v (c i) (l i) := by
  have land x := (inStage R (m+1) _).mpr (within x)
  let last : upPair.{w} D.relative ⟶ layer R.sub m :=
    ⟨TopCat.ofHom ⟨fun x => ⟨G (x.down,1),land _⟩,
      (G.continuous.comp (continuous_uliftDown.prodMk continuous_const)).subtype_mk _⟩,
      fun x hx => (inStage R m _).mpr (rest x.down hx)⟩
  have hom : P202Specs.PrismHomotopy.PairHomotopy F (Raise.liftMap D.inc ≫ last) := by
    refine ⟨⟨⟨fun x => ⟨G (x.2.down,x.1),land _⟩,
      (G.continuous.comp ((continuous_uliftDown.comp continuous_snd).prodMk
        continuous_fst)).subtype_mk _⟩,fun x => Subtype.ext (init x.down),fun _ => rfl⟩,?_⟩
    intro u x
    change G (x.val.down,u) ∈ stage R.sub m
    rw [fixed _ x.property,init]
    exact F.mapsTo x.property
  have eq := (JointTopology.Singular.relativeHomology ℤ ℤ hom m).1
  obtain ⟨_,_,sum⟩ := hs
  have st := sum t
  change (H m).map (Raise.liftMap D.inc) t =
    ∑ i, s i • (H m).map (Raise.liftMap (D.piece i)) (o t) at st
  change (H m).map F = (H m).map (Raise.liftMap D.inc ≫ last) at eq
  rw [eq,Functor.map_comp,ModuleCat.comp_apply,st,hk,map_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨g,hg⟩ := (allSheets orb R (c i)).2 (l i)
  have fac : Raise.liftMap.{w} (D.piece i) ≫ last =
      diskMap R.sub m (R.label m (c i,g)) := by
    apply PairMap.ext
    ext x
    apply Subtype.ext
    exact (piece i x.down).trans (congrArg (fun j : Sheet b (c i).val => j.val x.down) hg.symm)
  rw [map_zsmul,map_zsmul,← ModuleCat.comp_apply,← Functor.map_comp,fac,
    show e k = k • e 1 by rw [← map_zsmul]; simp, map_zsmul,map_zsmul,
    smul_comm,← hg]
  exact congrArg (fun u => k • s i • u) (hz (c i) g)

abbrev SphereH (m : ℕ) := (H.{w} m).obj (upPair (spherePair m))
abbrev DiskH (m : ℕ) := (H.{w} m).obj (referenceDiskPair m)

def sphereBoundary (m : ℕ) (hm : 0 < m) : DiskH.{w} (m+1) ≃ₗ[ℤ] SphereH.{w} m :=
  let S := upPair.{w} (spherePair m)
  letI : IsEmpty S.sub := ⟨fun x => x.property⟩
  let pr := projection (ordinaryFunctor ℤ ℤ) S
  haveI : IsIso pr := P202.Homology.emptySubspace_projection_isIso ℤ ℤ _
  let j : (referenceDiskPair.{w} (m+1)).sub ≅ S.space :=
    TopCat.isoOfHomeo (referenceBoundarySphereHomeomorph m)
  ((referenceDiskConnectingIso ℤ ℤ m hm) ≪≫
    (P202Specs.SingularChains.homologyFunctor ℤ ℤ (m : ℤ)).mapIso j ≪≫
    asIso (homologyMap pr (m : ℤ))).toLinearEquiv

def rim (R : Lifted A b) (c : RelCell A (m+1)) (g : Pi1 X b) :
    upPair (spherePair m) ⟶ layer R.sub m :=
  let d := diskMap R.sub (m+1) (R.label _ (c,g))
  let j : (referenceDiskPair.{w} (m+1)).sub ≅ (upPair.{w} (spherePair m)).space :=
    TopCat.isoOfHomeo (referenceBoundarySphereHomeomorph m)
  ⟨j.inv ≫ d.restrict ≫ lower R.sub (m+1), fun _ h => False.elim h⟩

lemma boundary_gen (R : Lifted A b) (hm : 0 < m) (e : Ori.{w} (m+1))
    (c : RelCell A (m+1)) (g : Pi1 X b) :
    CellChains.boundary R.sub ℤ ℤ m (gen R e c g) =
      (H m).map (rim R c g) (sphereBoundary m hm (e 1)) := by
  let d := diskMap R.sub (m+1) (R.label _ (c,g))
  let K := ordinaryFunctor ℤ ℤ
  let S := upPair.{w} (spherePair m)
  let j : (referenceDiskPair.{w} (m+1)).sub ≅ S.space :=
    TopCat.isoOfHomeo (referenceBoundarySphereHomeomorph m)
  let F := P202Specs.SingularChains.homologyFunctor.{0,0,w} ℤ ℤ (m : ℤ)
  let t := pairConnecting ℤ ℤ (referenceDiskPair.{w} (m+1)) m (e 1)
  have nat := congrArg (fun a => a (e 1)) (P202.Homology.pairConnecting_natural ℤ ℤ d m).symm
  change homologyMap (projection K (layer R.sub m)) (m : ℤ)
    (F.map (lower R.sub (m+1)) (pairConnecting ℤ ℤ (layer R.sub (m+1)) m ((H (m+1)).map d (e 1)))) =
    homologyMap (relativeMap K (rim R c g)) (m : ℤ)
      (homologyMap (projection K S) (m : ℤ) (F.map j.hom t))
  change pairConnecting ℤ ℤ (layer R.sub (m+1)) m ((H (m+1)).map d (e 1)) = F.map d.restrict t at nat
  rw [nat,← ModuleCat.comp_apply (homologyMap (projection K S) _),
    ← HomologicalComplex.homologyMap_comp,projection_map,HomologicalComplex.homologyMap_comp,
    ModuleCat.comp_apply]
  change _ = homologyMap (projection K (layer R.sub m)) (m : ℤ)
    (F.map (j.inv ≫ d.restrict ≫ lower R.sub (m+1)) (F.map j.hom t))
  rw [← ModuleCat.comp_apply (F.map j.hom),← F.map_comp,j.hom_inv_id_assoc,F.map_comp,ModuleCat.comp_apply]
end Geometry

-- The collapse into the sphere relative to the pole fixes one orientation
-- for all the lower cells, independently of the normalizing homotopy.
section SignsBridge
variable {m n : ℕ}

def pointedSphere (Q : HObChange.Spec.Orientation m) : Pair.{0} :=
  ⟨(spherePair m).space,{Q.pole}⟩

def toPointed (Q : HObChange.Spec.Orientation m) :
    upPair.{0} (spherePair m) ⟶ pointedSphere Q :=
  fromSmall (P := spherePair m) (Q := pointedSphere Q) (ContinuousMap.id _)
    (fun _ hx => False.elim hx)

lemma injectPointed (Q : HObChange.Spec.Orientation m) (hm : 0 < m) :
    Function.Injective ((H m).map (toPointed Q)) := by
  let S := upPair.{0} (spherePair m)
  let T := pointedSphere Q
  have : IsEmpty S.sub := ⟨fun x => x.property⟩
  have : Unique T.sub := ⟨⟨⟨Q.pole,rfl⟩⟩,fun x => Subtype.ext x.property⟩
  let K := ordinaryFunctor ℤ ℤ
  let pr := projection K S
  have : IsIso pr := P202.Homology.emptySubspace_projection_isIso ℤ ℤ _
  let f := toPointed Q
  let j : S.space ≅ T.space := TopCat.isoOfHomeo Homeomorph.ulift
  have hc : IsIso (homologyMap pr (m : ℤ) ≫ (H m).map f) := by
    change IsIso (homologyMap (projection K S) (m : ℤ) ≫ homologyMap (relativeMap K f) (m : ℤ))
    rw [← HomologicalComplex.homologyMap_comp,projection_map,HomologicalComplex.homologyMap_comp]
    change IsIso (homologyMap (K.map j.hom) (m : ℤ) ≫ homologyMap (projection K T) (m : ℤ))
    have := Local.projection_iso T hm
    infer_instance
  have : IsIso ((H m).map f) := IsIso.of_isIso_comp_left (homologyMap pr (m : ℤ)) _
  exact (ModuleCat.mono_iff_injective ((H m).map f)).mp inferInstance

def Matches (Q : HObChange.Spec.Orientation m) (o : SphereH.{0} m ≃ₗ[ℤ] DiskH.{0} m) :=
  ∃ h : ∀ x : Disk m, ‖x.val‖ = 1 → collapse Q x ∈ (pointedSphere Q).subspace,
    ∀ z, (H m).map (fromDisk (Q := pointedSphere Q) (collapse Q) h) (o z) =
      (H m).map (toPointed Q) z

lemma matches_unique (Q : HObChange.Spec.Orientation m) (hm : 0 < m)
    {o o' : SphereH.{0} m ≃ₗ[ℤ] DiskH.{0} m} (ho : Matches Q o) (ho' : Matches Q o') :
    o = o' := by
  obtain ⟨h,eq⟩ := ho
  obtain ⟨h',eq'⟩ := ho'
  apply LinearEquiv.ext
  intro x
  have hx : o'.symm (o x) = x := by
    apply injectPointed Q hm
    rw [← eq',← eq,o'.apply_symm_apply]
  exact (o'.apply_symm_apply (o x)).symm.trans (congrArg o' hx)

lemma raiseOrientation {D : Family (spherePair m) m n} {s : Fin n → ℤ}
    {o : SphereH.{0} m ≃ₗ[ℤ] DiskH.{0} m} (h : Oriented D s o) :
    Oriented.{w} D s (((Raise.equiv.{w} (spherePair m) m).symm.trans
      (Raise.equiv.{0} (spherePair m) m)).trans (o.trans
        ((Raise.equiv.{0} (diskPair m) m).symm.trans (Raise.equiv.{w} (diskPair m) m)))) := by
  let S := spherePair m
  let T := diskPair m
  let a := Raise.equiv.{0} S m
  let b := Raise.equiv.{w} S m
  let d := Raise.equiv.{0} T m
  let e := Raise.equiv.{w} T m
  obtain ⟨_,_,eq⟩ := h
  refine ⟨fun _ h => D.sub h,D.bd,?_⟩
  intro z
  obtain ⟨x,rfl⟩ := b.surjective z
  obtain ⟨y,hy⟩ := d.surjective (o (a x))
  have hx := eq (a x)
  change (H m).map (Raise.liftMap D.inc) (a x) =
    ∑ i, s i • (H m).map (Raise.liftMap (D.piece i)) (o (a x)) at hx
  rw [← hy] at hx
  have h0 : (H m).map D.inc x = ∑ i, s i • (H m).map (D.piece i) y := by
    apply (Raise.equiv.{0} D.relative m).injective
    simpa only [map_sum,map_zsmul,Raise.natural,a,d] using hx
  change (H m).map (Raise.liftMap D.inc) (b x) =
    ∑ i, s i • (H m).map (Raise.liftMap (D.piece i)) (e (d.symm (o (a (b.symm (b x))))))
  rw [b.symm_apply_apply,← hy,d.symm_apply_apply]
  simpa only [map_sum,map_zsmul,Raise.natural,b,e] using congrArg (Raise.equiv.{w} D.relative m) h0

lemma commonOrientation (Q : HObChange.Spec.Orientation m) (hm : 0 < m)
    (e : Ori.{w} (m+1)) (d : Ori.{w} m) :
    ∃ o : SphereH.{w} m ≃ₗ[ℤ] DiskH.{w} m,
      ∀ {n} (D : Family (spherePair m) m n) s, Signs Q D s → Oriented D s o := by
  by_cases ex : ∃ o, Matches Q o
  · obtain ⟨o,ho⟩ := ex
    refine ⟨((Raise.equiv.{w} (spherePair m) m).symm.trans
      (Raise.equiv.{0} (spherePair m) m)).trans (o.trans
        ((Raise.equiv.{0} (diskPair m) m).symm.trans (Raise.equiv.{w} (diskPair m) m))),?_⟩
    rintro n D s ⟨o',h,h'⟩
    have eq := matches_unique Q hm ho (o' := o') h'
    subst o'
    exact raiseOrientation h
  · refine ⟨(e.trans (sphereBoundary m hm)).symm.trans d,?_⟩
    rintro n D s ⟨o,_,ho⟩
    exact (ex ⟨o,ho⟩).elim
end SignsBridge

lemma deltaBridge (cmp : HCellularCover.Expected.comparison.{w}) (orb : HCellCover.Spec.deckOrbit.{w})
    (Q : HObChange.Spec.Orientation (r+2)) (e : Ori.{w} (r+3)) :
    ∃ d : Ori.{w} (r+2), ∀ (v : Values A b (a b) r (r+2)) o y z, Reads W _ d y v →
      Reads W _ e z o → Coboundary Q v o → W.dual.d (r+2) (r+3) y = z := by
  have hm : 0 < r+2 := by omega
  obtain ⟨u,hu⟩ := commonOrientation Q hm e (Classical.choice ((cmp R).2.2.1 _))
  let d := (e.trans (sphereBoundary _ hm)).trans u
  refine ⟨d,?_⟩
  intro v o y z hv ho h
  apply extDual W cmp e
  intro c g
  obtain ⟨G,n,D,s,i,l,init,within,rest,piece,_,sign,eq⟩ := h c (sheet R c g)
  rw [W.dh,boundary_gen R hm]
  have eval := evaluate W orb D s (hu D s sign) d y v hv (rim R c g) G i l
    init (fun _ h => False.elim h) within rest piece (sphereBoundary _ hm (e 1)) 1 rfl
  rw [one_smul] at eval
  exact eval.trans (eq.symm.trans (ho c g).symm)

section Lifting
variable [Generated E] [Generated B]
  (hp : IsHurewiczFibration.{u,v,u} p)
  (hc : ∀ y, ConnectedThrough (HTransport.Spec.Fiber p y) (r+2))
  (Q : HObChange.Spec.Orientation (r+2)) (e : Ori.{w} (r+3))

include hp hc in
lemma closedBridge (cmp : HCellularCover.Expected.comparison.{w}) (orb : HCellCover.Spec.deckOrbit.{w})
    (norm : HObClosed.Spec.normalization.{u,w}) (cl : HObClosed.Spec.closed.{u,v,w})
    (s z) (h : Realizes W Q e s z) : W.dual.d (r+3) (r+4) z = 0 := by
  obtain ⟨v,⟨_,computes⟩,hz⟩ := h
  obtain ⟨q⟩ := (cmp R).2.2.1 (r+4)
  apply extDual W cmp q
  intro c g
  have hm : 0 < r+3 := by omega
  obtain ⟨N⟩ := norm A b (r+3) hm c (sheet R c g)
  have zero := cl f p hp r hc L A b (a b) Q.q Q.pole Q.quotient Q.boundary Q.injective
    s v computes c (sheet R c g) N
  obtain ⟨o,ho⟩ := N.coverOrientation
  let t := sphereBoundary _ hm (q 1)
  have ev := evaluate W orb N.D N.sign ho e z v hz (rim R c g) N.G N.c N.sheet
    N.start (fun _ h => False.elim h) N.within N.rest N.piece t (e.symm (o t))
    (e.apply_symm_apply _).symm
  rw [zero,smul_zero] at ev
  rw [W.dh,boundary_gen R hm,map_zero]
  exact ev

-- Compare arbitrary lifts by changing one vertically, then apply the
-- difference formula. A negative primitive removes a zero-class obstruction.
include hp hc in
lemma assemble (cmp : HCellularCover.Expected.comparison.{w}) (orb : HCellCover.Spec.deckOrbit.{w})
    (chg : HObChange.Spec.change.{u,v,w})
    (start : ∀ s : LiftOn f p A.carrier, ∃ t : LiftOn f p (stage A (r+3)), Extends s t)
    (ob : ∀ s : LiftOn f p (stage A (r+3)), Obstruction L b (a b) Q.q s)
    (cl : ∀ s z, Realizes W Q e s z → W.dual.d (r+3) (r+4) z = 0)
    (d : Ori.{w} (r+2))
    (delta : ∀ (v : Values A b (a b) r (r+2)) o y z, Reads W _ d y v →
      Reads W _ e z o → Coboundary Q v o → W.dual.d (r+2) (r+3) y = z) :
    Result W Q e := by
  have changeAt := chg f p hp r hc L A b (a b) Q
  have formula (s t) (v : Values A b (a b) r (r+2)) (hv : Difference L Q t s v)
      (y) (hy : Reads W _ d y v) (z' z) (ht : Realizes W Q e t z') (hs : Realizes W Q e s z) :
      z' - z = W.dual.d (r+2) (r+3) y := by
    obtain ⟨o',ho',hr'⟩ := ht
    obtain ⟨o,ho,hr⟩ := hs
    refine (delta v (o'-o) y (z'-z) hy ?_ ((changeAt s).2.1 t v hv o' o ho' ho)).symm
    intro c g
    change (W.h _ (z'-z)).val (gen R e c g) = o' c (sheet R c g) - o c (sheet R c g)
    rw [map_sub]
    exact congrArg₂ (· - ·) (hr' c g) (hr c g)
  have get (s : LiftOn f p (stage A (r+3))) :
      ∃ z, Realizes W Q e s z ∧ ((∃ t : LiftOn f p (stage A (r+4)), Extends s t) ↔ z = 0) := by
    obtain ⟨o,he,ho,crit⟩ := ob s
    obtain ⟨z,hz,_⟩ := encode W cmp e o he
    refine ⟨z,⟨o,⟨he,ho⟩,hz⟩,crit.trans ⟨?_,?_⟩⟩
    · intro h
      apply extDual W cmp e
      intro c g
      rw [map_zero]
      exact (hz c g).trans (h _ _)
    · rintro rfl c l
      obtain ⟨g,rfl⟩ := (allSheets orb R c).2 l
      unfold Reads at hz
      rw [map_zero] at hz
      exact (hz c g).symm
  have ex (s) : ∃ z, Realizes W Q e s z := (get s).imp fun _ h => h.1
  have fixed (s z) (hs : Realizes W Q e s z) :
      (∃ t : LiftOn f p (stage A (r+4)), Extends s t) ↔ z = 0 := by
    obtain ⟨w,hw,crit⟩ := get s
    obtain ⟨v,hv⟩ := (changeAt s).1 s (fun _ _ => rfl)
    obtain ⟨y,hy,_⟩ := encode W cmp d v hv.2.1
    have h := (formula s s v hv y hy z w hs hw).trans (formula s s v hv y hy w w hw hw).symm
    rw [sub_self,sub_eq_zero] at h
    exact h.symm ▸ crit
  have realize (s : LiftOn f p (stage A (r+3))) (y : W.dual.X (r+2)) :
      ∃ t v, Difference L Q t s v ∧ Reads W _ d y v := by
    obtain ⟨v,hv,he⟩ := decode W cmp orb d y
    obtain ⟨t,ht⟩ := (changeAt s).2.2.1 v he
    exact ⟨t,v,ht,hv⟩
  refine ⟨start,ex,fun s z hs => ⟨cl s z hs,fixed s z hs,uniqueClass W _ z (cl s z hs)⟩,
    ⟨d,coordinates W cmp orb d,fun s => (changeAt s).1,formula,realize⟩,?_⟩
  intro s₀
  obtain ⟨s,hs⟩ := start s₀
  obtain ⟨z,hz⟩ := ex s
  obtain ⟨α,hα,_⟩ := uniqueClass W _ z (cl s z hz)
  have ind (t w) (ht : Extends s₀ t) (hw : Realizes W Q e t w) : ClassOf W _ w α := by
    obtain ⟨s',_,h,inv⟩ := (changeAt s).2.2.2 t (fun x hx =>
      (hs ⟨x.val,hx⟩ x rfl).symm.trans (ht ⟨x.val,hx⟩ x rfl))
    obtain ⟨v,hv⟩ := (changeAt t).1 s' h
    obtain ⟨y,hy,_⟩ := encode W cmp d v hv.2.1
    obtain ⟨o,ho,hr⟩ := hz
    have eq := formula t s' v hv y hy z w ⟨o,(inv o).mp ho,hr⟩ hw
    apply sameClass W (r+2) hα (-y)
    rw [map_neg,← eq,neg_sub]
  refine ⟨α,ind,?_⟩
  rw [classZero W (r+2) hα]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨t,v,ht,hv⟩ := realize s (-y)
    obtain ⟨w,hw⟩ := ex t
    have eq := formula s t v ht _ hv _ _ hw hz
    rw [map_neg,hy] at eq
    have zero : w = 0 := by simpa using (sub_eq_iff_eq_add.mp eq)
    obtain ⟨u,hu⟩ := (fixed t w hw).mpr zero
    refine ⟨u,fun x z' hx => ?_⟩
    let q : stage A (r+3) := ⟨x.val,Or.inl x.property⟩
    exact (hs x q rfl).trans ((ht.1 q (Or.inl x.property)).symm.trans (hu q z' hx))
  · rintro ⟨t,ht⟩
    have sub : stage A (r+3) ⊆ stage A (r+4) :=
      fun _ h => h.imp_right (fun hx => P202.Topology.HomotopyExtension.skeletonLT_mono (Nat.le_succ _) hx)
    let j : C(↥(stage A (r+3)),↥(stage A (r+4))) :=
      ⟨fun x => ⟨x.val,sub x.property⟩,continuous_subtype_val.subtype_mk _⟩
    let u : LiftOn f p (stage A (r+3)) := ⟨t.map.comp j,fun x => t.over (j x)⟩
    obtain ⟨w,hw⟩ := ex u
    have h := ind u w (fun x y e => ht x (j y) e) hw
    have zero := (fixed u w hw).mp ⟨t,fun x y e => congrArg t.map (Subtype.ext e)⟩
    exact (classZero W (r+2) hα).mp ((classZero W (r+2) h).mpr ⟨0,(map_zero _).trans zero.symm⟩)

end Lifting

section Pullback
open P202.Topology.SubgroupCoverConstruction SubgroupCover HObNatural.Spec
open JointTopology.CellComparison
variable {Y : Type w} [TopologicalSpace Y] [CWStructure Y] [ConnectedSpace Y]
  {D : Subcomplex Y} {c : Y} [CWStructure (Total c)] {S : Lifted D c}

lemma track {x y : X} (q : PathClass b x) (γ : Path x y)
    (V : C(I,Total b)) (h0 : V 0 = mkClass ⊥ q) (h : ∀ t, π b (V t) = γ t) :
    V 1 = mkClass ⊥ (q.trans (Path.Homotopic.Quotient.mk γ)) := by
  obtain ⟨hl,_,hs⟩ := HCellCover.localConditions X
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
    let j : Path (basepoint (⊥ : Subgroup (Pi1 X b))) (SubgroupCover.mk ⊥ q) :=
      ⟨⟨_,prefixClasses_continuous ⊥ hs q⟩,prefixClasses_zero _ _,prefixClasses_one _ _⟩
    let k : Path (SubgroupCover.mk ⊥ q) (V 1) := ⟨V,h0,rfl⟩
    have hp := P202.Topology.covering_to_library (HCellCover.deckOrbit b).1
    have eq : (π b) ∘ (j.trans k) = (π b) ∘ (prefixClasses ⊥ (q.trans γ)) := by
      funext t
      change π b ((j.trans k) t) = (q.trans γ) t
      rw [Path.trans_apply,Path.trans_apply]
      split
      · rfl
      · exact h _
    have E := hp.eq_of_comp_eq (j.trans k).continuous
      (prefixClasses_continuous ⊥ hs (q.trans γ)) eq 0
      ((j.trans k).source.trans (prefixClasses_zero _ _).symm)
    exact (j.trans k).target.symm.trans ((congrFun E 1).trans (prefixClasses_one _ _))

lemma mapTrack (g : CellularMap Y X) (l : CellularMap (Total c) (Total b))
    (p₀ : PathClass b (g.map c)) (hl : ∀ z, π b (l.map z) = g.map (π c z))
    (h₀ : l.map (mkClass ⊥ (Path.Homotopic.Quotient.refl c)) = mkClass ⊥ p₀)
    {y : Y} (q : PathClass c y) :
    l.map (mkClass ⊥ q) = mkClass ⊥ (p₀.trans (q.map g.map)) := by
  obtain ⟨hc,_,hs⟩ := HCellCover.localConditions Y
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
    let V : C(I,Total b) := ⟨_,l.map.continuous.comp (prefixClasses_continuous ⊥ hs q)⟩
    have h : V 0 = mkClass ⊥ p₀ :=
      (congrArg l.map (prefixClasses_zero _ q)).trans h₀
    exact (congrArg l.map (prefixClasses_one _ q).symm).trans
      (track p₀ (q.map g.map.continuous) V h (fun t => hl _))

lemma combine (L : System f p r) {x y : X} {a : HTransport.Spec.Fiber p (f b)}
    {d : HTransport.Spec.Fiber p (f x)} (t : HTransport.Spec.Fiber p (f y))
    (q : PathClass b x) (γ : PathClass x y) (ρ : PathClass b y)
    (h : mkClass ⊥ ρ = mkClass ⊥ (q.trans γ)) (v : M r a) :
    L.T ρ a t v = L.T γ d t (L.T q a d v) := by
  rw [HCover.class_injective h,L.comp _ _ a d t]
  rfl

lemma classNatural {K : LocalSystems.integral.{u,w} Y} (U : C3_7.Model S K)
    (j : W.dual ⟶ U.dual) (k : W.co ⟶ U.co)
    (h : _root_.Homotopy (W.hom.hom ≫ j) (k ≫ U.hom.hom))
    (m : ℕ) (z : W.dual.X m) (α : W.co.homology m) (ha : ClassOf W m z α)
    {z' : U.dual.X m} (hz' : j.f m z = z') :
    ∃ t : U.dual.cycles m, U.dual.iCycles m t = z' ∧
      homologyMap U.hom.hom m (homologyMap k m α) = U.dual.homologyπ m t := by
  obtain ⟨t,ht,hα⟩ := ha
  refine ⟨cyclesMap j m t,?_,?_⟩
  · rw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply,ht,hz']
  rw [← ModuleCat.comp_apply,← HomologicalComplex.homologyMap_comp,← h.homologyMap_eq,
    HomologicalComplex.homologyMap_comp,ModuleCat.comp_apply,hα,← ModuleCat.comp_apply,
    homologyπ_naturality,ModuleCat.comp_apply]

-- Each inner center path lifts through the whole disk prism. Thus the
-- transport in the column formula agrees with the one on the cover.
set_option maxHeartbeats 3000000 in
lemma naturalProof (cmp : HCellularCover.Expected.comparison.{w}) (nat : C3_7.naturality.{w,u}) :
    Spec.natural.{u,v,w} := by
  intro X Y _ _ _ _ _ _ E B _ _ _ _ f p hp r hc L a A D g h b c _ _ R S W U
  obtain ⟨l,hl,q,hπ,h₀,_,dual⟩ := nat U W g h
  obtain ⟨j,k,hj,hk,⟨hom⟩⟩ := dual (𝟙 _)
  refine ⟨k,hk,?_⟩
  intro Q e s z z' α hz hz' hα
  refine classNatural W U j k hom (r+3) z α hα ?_
  obtain ⟨o,⟨_,ho⟩,hr⟩ := hz
  obtain ⟨v,⟨_,hv⟩,hr'⟩ := hz'
  apply extDual U cmp e
  intro d u
  let m := r+3
  let t := sheet S d u
  let F := g.map.comp (characteristic Y m d.val)
  obtain ⟨C₀⟩ := HObNatural.columns.{u,w} A g r d.val
  obtain ⟨γ,hγ⟩ := HObNatural.centerPaths C₀
  obtain ⟨K,proj,init,_⟩ := HObNatural.liftedColumn C₀ (π b) (HCellCover.deckOrbit b).1
    (l.map.comp t.val) (fun x => (hπ _).trans (congrArg g.map (t.property x)))
  let inner (i : Fin C₀.n) : Sheet b (C₀.cell i).val :=
    ⟨⟨fun x => K (C₀.disks.param i x,1),K.continuous.comp
      ((C₀.disks.param i).continuous.prodMk continuous_const)⟩,
      fun x => (proj _).trans (C₀.onDisk i x)⟩
  let φ : upPair (diskPair m) ⟶ layer R.sub m :=
    diskMap S.sub m (S.label m (d,u)) ≫ onLayer S.sub R.sub l hl m
  have ev : (W.h m z).val (layerPush S.sub R.sub l hl m (gen S e d u)) =
      ∑ i, C₀.sign i • o (C₀.cell i) (inner i) := by
    change (W.h m z).val (((H m).map (diskMap S.sub m (S.label m (d,u))) ≫
      (H m).map (onLayer S.sub R.sub l hl m)) (e 1)) = _
    rw [← Functor.map_comp]
    have fixed (x : Disk m) (hx : ‖x.val‖ = 1) (j : I) : K (x,j) = K (x,0) :=
      P202.Topology.constantLift (Total b) X (π b) (HCellCover.deckOrbit b).1 (F x)
        ⟨fun t => K (x,t),by fun_prop⟩ (fun t => (proj _).trans (C₀.fixed x hx t)) j
    have ev := evaluate W HCellCover.deckOrbit C₀.disks C₀.sign (HObNatural.changeUniverse C₀)
      e z o hr φ K C₀.cell inner init fixed
      (fun x => (proj x).symm ▸ C₀.layer x)
      (fun x hx => (proj (x,1)).symm ▸ C₀.rest x hx) (fun _ _ => rfl) (e 1) 1 rfl
    rw [one_smul] at ev
    exact ev
  obtain ⟨w,hw⟩ := HObCo.pathOfPoint (t.val (center _)) (t.property _)
  let ρ := q.trans (w.map g.map)
  have outer : K (center m,0) = mkClass ⊥ ρ :=
    (init _).trans ((congrArg l.map hw).trans (mapTrack g l q hπ h₀ w))
  choose path hpath using fun i => HObCo.pathOfPoint ((inner i).val (center _)) ((inner i).property _)
  have pathEq (i) : mkClass ⊥ ρ = mkClass ⊥
      ((path i).trans (Path.Homotopic.Quotient.mk (γ i))) := by
    obtain ⟨δ,hδ⟩ := hγ i
    let V : C(I,Total b) := ⟨fun t => K (δ t),K.continuous.comp δ.continuous⟩
    have hV : V 0 = mkClass ⊥ (path i) := (congrArg K δ.source).trans (hpath i)
    exact outer.symm.trans ((congrArg K δ.target.symm).trans
      (track (path i) (γ i) V hV (fun t => (proj _).trans (hδ t).symm)))
  obtain ⟨k₀,y₀,i₀,tr₀,eq₀,rep₀⟩ := hv d
  choose k₁ y i tr eq rep using fun i => ho (C₀.cell i)
  have law := HObNatural.natural f p hp r hc L D A g h s Q.q Q.pole Q.quotient Q.boundary
    Q.injective d C₀ y₀ (Additive.ofMul (cubeClass i₀)) ⟨k₀,tr₀,i₀,eq₀,rfl⟩ y
      (fun j => Additive.ofMul (cubeClass (i j)))
      (fun j => ⟨k₁ j,tr j,i j,eq j,rfl⟩) γ hγ
  rw [hj]
  refine Eq.trans ?_ (hr' d u).symm
  change L.T q (a b) (a (g.map c))
    ((W.h m z).val (layerPush S.sub R.sub l hl m (gen S e d u))) = v d t
  rw [ev]
  apply (L.T (w.map g.map) (a (g.map c)) y₀).injective
  have outerRep : L.T (w.map g.map) (a (g.map c)) y₀ (v d t) =
      Additive.ofMul (cubeClass i₀) := rep₀ t w hw
  rw [outerRep]
  refine Eq.trans ?_ law.symm
  rw [← AddEquiv.trans_apply,← L.comp,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul,combine L (d := y j) y₀ (path j) _ ρ (pathEq j),
    rep j (inner j) (path j) (hpath j)]
  rfl

end Pullback

open P202.Topology.DiskBoundaryFilling

theorem primary_conditional (chg : HObChange.Spec.change.{u,v,w}) : Spec.primary.{u,v,w} := by
  intro X _ _ _ E B _ _ _ _ f p hp r hc
  obtain ⟨P,_,q,hq,hb,hi,_⟩ := HCubeSphere.oriented (r+1)
  obtain ⟨frame⟩ := HDiffDisk.frames (r+2)
  have cmp : HCellularCover.Expected.comparison.{w} := HCellularCover.comparison
  refine ⟨HObCo.system f hp hc,⟨fun x => Classical.choice (hc (f x)).1.nonempty⟩,
    ⟨⟨frame,q,P OnePoint.infty,hq,hb,hi⟩⟩,?_,?_⟩
  · obtain ⟨iso⟩ := (P202.Homology.DiskBridge.referenceDiskHomology.{0,0,w} ℤ ℤ (r+3) (r+3)).1 rfl
    exact ⟨iso.symm⟩
  intro L a A b
  obtain ⟨ex,models⟩ := C3_7.prove_comparison A b (coeff L a)
  refine ⟨ex,?_⟩
  intro _ R
  obtain ⟨W,_⟩ := models R
  refine ⟨W,?_⟩
  intro Q e
  obtain ⟨d,delta⟩ := deltaBridge W cmp HCellCover.deckOrbit Q e
  let pres : CubeSpherePresentation (r+1) :=
    { map := Q.q
      pole := Q.pole
      surjective := Q.quotient.surjective
      boundary := fun z => (Q.boundary z).mpr
      fibers := fun z t h => (Q.injective z t h).imp_right fun hz =>
        ⟨(Q.boundary z).mp hz,(Q.boundary t).mp (h.symm.trans hz)⟩ }
  exact assemble W hp hc Q e cmp HCellCover.deckOrbit chg
    (fun s => HObCo.through hp hc s _ le_rfl) (HObCo.obstruction hp L b (a b) pres)
    (closedBridge W hp hc Q e cmp HCellCover.deckOrbit HObClosed.normalization HObClosed.closed)
    d delta

theorem natural_conditional : Spec.natural.{u,v,w} :=
  naturalProof HCellularCover.comparison C3_7.prove_naturality

end JointTopology.Homotopy.C3_10

universe v8_closure_5f2c063ef8303c1f_u0 v8_closure_5f2c063ef8303c1f_u1 v8_closure_5f2c063ef8303c1f_u2
theorem _root_.«JointTopology».«Homotopy».«C3_10».«natural» : _root_.«JointTopology».«Homotopy».«C3_10».«Spec».«natural».{v8_closure_5f2c063ef8303c1f_u0, v8_closure_5f2c063ef8303c1f_u1, v8_closure_5f2c063ef8303c1f_u2} :=
  @_root_.«JointTopology».«Homotopy».«C3_10».«natural_conditional».{v8_closure_5f2c063ef8303c1f_u0, v8_closure_5f2c063ef8303c1f_u1, v8_closure_5f2c063ef8303c1f_u2}
theorem _root_.«JointTopology».«Homotopy».«C3_10».«point» : _root_.«JointTopology».«Homotopy».«C3_10».«Spec».«point».{v8_closure_5f2c063ef8303c1f_u0, v8_closure_5f2c063ef8303c1f_u1} :=
  @_root_.«JointTopology».«Homotopy».«C3_10».«point_conditional».{v8_closure_5f2c063ef8303c1f_u0, v8_closure_5f2c063ef8303c1f_u1}
theorem _root_.«JointTopology».«Homotopy».«C3_10».«primary» : _root_.«JointTopology».«Homotopy».«C3_10».«Spec».«primary».{v8_closure_5f2c063ef8303c1f_u0, v8_closure_5f2c063ef8303c1f_u1, v8_closure_5f2c063ef8303c1f_u2} :=
  @_root_.«JointTopology».«Homotopy».«C3_10».«primary_conditional».{v8_closure_5f2c063ef8303c1f_u0, v8_closure_5f2c063ef8303c1f_u1, v8_closure_5f2c063ef8303c1f_u2} (@_root_.«JointTopology».«Homotopy».«HObChange».«change».{v8_closure_5f2c063ef8303c1f_u0, v8_closure_5f2c063ef8303c1f_u1, v8_closure_5f2c063ef8303c1f_u2})
