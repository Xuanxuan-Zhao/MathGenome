import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameTwistedChart
noncomputable section
namespace JointTopology.Bundles.FrameNatural.Twisted
open P202.Cellular P202Specs.Topology CategoryTheory Topology
open P202Specs.SingularChains P202Specs.SpheresDisks P202Specs.RelativeSingularChains
open JointTopology.Homotopy
open HObChange.Spec (Orientation)
open ConeGeometry HomologicalComplex JointTopology.Incidence
open P202.Homology.CellLocalization
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable {n : ℕ} (Q R : Orientation n)

lemma factors : Function.FactorsThrough R.q Q.q := by
  intro a b h
  obtain rfl | ha := Q.injective a b h
  · rfl
  exact ((R.boundary a).mpr ((Q.boundary a).mp ha)).trans
    ((R.boundary b).mpr ((Q.boundary b).mp (h.symm.trans ha))).symm

def rot : C(↥(Sphere (n+1)),↥(Sphere (n+1))) := Q.quotient.lift R.q (factors Q R)
lemma rot_apply (t) : rot Q R (Q.q t) = R.q t :=
  ContinuousMap.congr_fun (Q.quotient.lift_comp R.q (factors Q R)) t

lemma cone_norm (a : UnitCube (n+1)) : ‖(cone Q.q a).val‖ = (a 0).val := by
  change ‖(a 0).val • (Q.q (fun k => a k.succ)).val‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (a 0).property.1,
    mem_sphere_zero_iff_norm.mp (Q.q _).property,mul_one]

lemma cone_at (r : I) (a : UnitCube n) :
    (cone Q.q (Fin.cons r a : UnitCube (n+1))).val = r.val • (Q.q a).val := by
  change ((Fin.cons r a : UnitCube (n+1)) 0 : I).val • (Q.q (fun i => (Fin.cons r a : UnitCube (n+1)) i.succ)).val = _
  simp

lemma onto_cone : Function.Surjective (cone Q.q) := by
  intro y
  by_cases h : y.val = 0
  · exact ⟨0,Subtype.ext (by simpa only [cone,ContinuousMap.coe_mk,Pi.zero_apply,
      Set.Icc.coe_zero,zero_smul] using h.symm)⟩
  let z : Sphere (n+1) := ⟨‖y.val‖⁻¹ • y.val,mem_sphere_zero_iff_norm.mpr
    (by rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)])⟩
  obtain ⟨a,ha⟩ := Q.quotient.surjective z
  let r : I := ⟨‖y.val‖,norm_nonneg _,mem_closedBall_zero_iff.mp y.property⟩
  refine ⟨Fin.cons r a,Subtype.ext ?_⟩
  rw [cone_at,ha]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _

lemma cone_quot : IsQuotientMap (cone Q.q) :=
  (cone Q.q).continuous.isClosedMap.isQuotientMap (cone Q.q).continuous (onto_cone Q)

lemma cone_factors : Function.FactorsThrough (cone R.q) (cone Q.q) := by
  intro a b e
  have he := congrArg (fun x => ‖x.val‖) e
  rw [cone_norm,cone_norm] at he
  have h := congrArg Subtype.val e
  change (a 0).val • (Q.q (fun i => a i.succ)).val =
    (b 0).val • (Q.q (fun i => b i.succ)).val at h
  apply Subtype.ext
  change (a 0).val • (R.q (fun i => a i.succ)).val =
    (b 0).val • (R.q (fun i => b i.succ)).val
  rw [he] at h ⊢
  by_cases hb : (b 0).val = 0
  · rw [hb,zero_smul,zero_smul]
  have h' := congrArg (fun z => (b 0).val⁻¹ • z) h
  simp only [inv_smul_smul₀ hb] at h'
  have hz := factors Q R (Subtype.ext h')
  rw [hz]

def radialMap : C(↥(Disk (n+1)),↥(Disk (n+1))) :=
  (cone_quot Q).lift (cone R.q) (cone_factors Q R)

lemma radial_on (z) : radialMap Q R (cone Q.q z) = cone R.q z :=
  ContinuousMap.congr_fun ((cone_quot Q).lift_comp (cone R.q) (cone_factors Q R)) z

lemma radial_edge (z : Sphere (n+1)) :
    radialMap Q R (boundaryInclusion _ z) = boundaryInclusion _ (rot Q R z) := by
  obtain ⟨a,rfl⟩ := Q.quotient.surjective z
  have top (q : Orientation n) : boundaryInclusion _ (q.q a) =
      cone q.q (Fin.cons 1 a : UnitCube (n+1)) := by
    apply Subtype.ext
    rw [cone_at,Set.Icc.coe_one,one_smul]
    rfl
  rw [top,radial_on,rot_apply,top]

open P202Specs.CellularChains P202Specs.CellularDegrees P202.Homology.CellularDegrees
open P202.Homology.CellularDegrees.ConnectingBridge 

def rotatedDisk : Dsk.{u} (n+1) ⟶ Dsk.{u} (n+1) where
  map := TopCat.ofHom ⟨fun z => ⟨radialMap Q R z.down⟩,
    continuous_uliftUp.comp ((radialMap Q R).continuous.comp continuous_uliftDown)⟩
  mapsTo := by
    intro x hx
    let z : Sphere (n+1) := ⟨x.down.val,mem_sphere_zero_iff_norm.mpr hx⟩
    change ‖(radialMap Q R (boundaryInclusion _ z)).val‖ = 1
    rw [radial_edge]
    exact mem_sphere_zero_iff_norm.mp (rot Q R z).property

lemma cone_rot :
    (relativeMap O (rotatedDisk.{u} Q R)).f (↑(n+1 : ℕ)) (coneChain Q) = coneChain R := by
  simp only [coneChain,Finsupp.sum,map_sum,map_zsmul]
  apply Finset.sum_congr rfl
  intro s _
  unfold diskTerm
  rw [relativeSimplexChain_map]
  congr 2
  apply (simplexEquiv _ _).injective
  ext z
  exact congrArg ULift.up (radial_on Q R ((simplexEquiv _ _ s) z))

abbrev DiskComplex (n : ℕ) := ordinary ℤ ℤ (Dsk.{u} n)
abbrev HS (n : ℕ) := P202Specs.SingularChains.homologyFunctor.{0,0,u} ℤ ℤ (n : ℤ)
abbrev liftedSphere (n : ℕ) := (upPair.{u} (spherePair n)).space

def upMap {Z : Type u} [TopologicalSpace Z] (k : C(↥(Sphere (n+1)),Z)) :
    liftedSphere.{u} n ⟶ TopCat.of Z := TopCat.ofHom
  ⟨fun z => k z.down,k.continuous.comp continuous_uliftDown⟩

def upRot : liftedSphere.{u} n ⟶ liftedSphere.{u} n :=
  TopCat.ofHom ⟨fun z => ⟨rot Q R z.down⟩,continuous_uliftUp.comp
    ((rot Q R).continuous.comp continuous_uliftDown)⟩

lemma effect (s t : (DiskComplex.{u} (n+1)).cycles (↑(n+1 : ℕ)))
    (hs : (DiskComplex (n+1)).iCycles _ s = coneChain Q)
    (ht : (DiskComplex (n+1)).iCycles _ t = coneChain R) :
    (Incidence.H (n+1)).map (rotatedDisk Q R) ((DiskComplex (n+1)).homologyπ _ s) =
      (DiskComplex (n+1)).homologyπ _ t := by
  let M := DiskComplex.{u} (n+1)
  let F := relativeMap O (rotatedDisk.{u} Q R)
  let i : ℤ := ↑(n+1 : ℕ)
  change homologyMap F i (M.homologyπ i s) = M.homologyπ i t
  rw [← ModuleCat.comp_apply,homologyπ_naturality, ModuleCat.comp_apply]
  apply congrArg (M.homologyπ i)
  apply (ModuleCat.mono_iff_injective (M.iCycles i)).mp inferInstance
  rw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply]
  exact (congrArg (F.f i) hs).trans ((cone_rot Q R).trans ht.symm)

def boundaryIso (n : ℕ) (hn : 0 < n) :
    C3_10.DiskH.{u} (n+1) ≃ₗ[ℤ] (HS.{u} n).obj (liftedSphere n) :=
  let j : (referenceDiskPair.{u} (n+1)).sub ≅ liftedSphere n :=
    TopCat.isoOfHomeo (referenceBoundarySphereHomeomorph n)
  ((referenceDiskConnectingIso ℤ ℤ n hn) ≪≫ (HS n).mapIso j).toLinearEquiv

lemma boundary_natural (hn : 0 < n) (a : C3_10.DiskH.{u} (n+1)) :
    boundaryIso n hn ((Incidence.H (n+1)).map (rotatedDisk Q R) a) =
    (HS n).map (upRot Q R) (boundaryIso n hn a) := by
  let P := Dsk.{u} (n+1)
  let j : P.sub ≅ liftedSphere n := TopCat.isoOfHomeo (referenceBoundarySphereHomeomorph n)
  let d := rotatedDisk.{u} Q R
  let p := pairConnecting ℤ ℤ P n
  have nat := congrArg (fun b => b a) (P202.Homology.pairConnecting_natural ℤ ℤ d n).symm
  change p ((Incidence.H (n+1)).map d a) = (HS n).map d.restrict (p a) at nat
  change (HS n).map j.hom (p ((Incidence.H (n+1)).map d a)) =
    (HS n).map (upRot Q R) ((HS n).map j.hom (p a))
  rw [nat,← ModuleCat.comp_apply,← ModuleCat.comp_apply ( (HS n).map j.hom),
    ← Functor.map_comp,← Functor.map_comp]
  have comm : d.restrict ≫ j.hom = j.hom ≫ upRot Q R := by
    ext z
    apply ULift.ext
    apply Subtype.ext
    exact congrArg (fun x : Disk (n+1) => x.val) (radial_edge Q R (j.hom z).down)
  rw [comm]

lemma rotate_both {r : ℕ} (A B : Orientation (r+2)) :
    ∃ z : ℤ, (z = 1 ∨ z = -1) ∧
    (∀ h : C3_10.DiskH.{u} (r+3), (Incidence.H (r+3)).map (rotatedDisk A B) h = z • h) ∧
    (∀ h : (HS.{u} (r+2)).obj (liftedSphere (r+2)), (HS (r+2)).map (upRot A B) h = z • h) := by
  obtain ⟨e,s,hs,he⟩ := ConeGeometry.fundamental.{u} r A
  obtain ⟨o,t,ht,ho⟩ := ConeGeometry.fundamental.{u} r B
  let z : ℤ := e.symm (o 1)
  have ez : o 1 = z • e 1 := by rw [←map_zsmul]; simp [z]; exact (e.apply_symm_apply _).symm
  have unit : z = 1 ∨ z = -1 := by
    let w : ℤ := o.symm (e 1)
    have ow : e 1 = w • o 1 := by rw [←map_zsmul]; simp [w]; exact (o.apply_symm_apply _).symm
    have zw : z*w = 1 := by
      apply o.injective
      have h : o 1 = z • w • o 1 := ez.trans (congrArg (fun t => z • t) ow)
      rw [← map_zsmul,← map_zsmul,smul_eq_mul,smul_eq_mul,mul_one] at h
      exact h.symm
    exact Int.isUnit_iff.mp (show IsUnit z from ⟨⟨z,w,zw,by rw [mul_comm];exact zw⟩,rfl⟩)
  have point := effect A B s t hs ht
  rw [he,ho,ez] at point
  have whole (h : C3_10.DiskH.{u} (r+3)) :
      (Incidence.H (r+3)).map (rotatedDisk A B) h = z • h := by
    obtain ⟨k,rfl⟩ := e.surjective h
    rw [show e k = k • e 1 by rw [←map_zsmul];simp,map_zsmul,point,smul_comm]
  refine ⟨z,unit,whole,?_⟩
  intro h
  obtain ⟨v,rfl⟩ := (boundaryIso (r+2) (by omega)).surjective h
  rw [← boundary_natural,whole,map_zsmul]

open HObCo.Spec HSphereConn.Spec

lemma sphere_sign {r : ℕ} (A B : Orientation (r+2)) (z : ℤ)
    (hz : ∀ h : (HS.{u} (r+2)).obj (liftedSphere (r+2)),
      (HS (r+2)).map (upRot A B) h = z • h)
    {F : HDiskClass.Spec.Absolute.{u}} (hf : HDiskClass.Spec.sphereFormula F)
    {Z : Type u} [TopologicalSpace Z] (k : C(↥(Sphere (r+3)),Z)) :
    F r Z (k B.pole) (cubeClass (cubeAt B k)) =
    z • F r Z (k A.pole) (cubeClass (cubeAt A k)) := by
  let q : CubeMap (r+2) A.pole := ⟨A.q,fun t ht => (A.boundary t).mpr ht⟩
  obtain ⟨e,he⟩ := hf r A.pole q A.quotient A.boundary A.injective
  have pt : rot A B A.pole = B.pole := by
    have h : (0 : UnitCube (r+2)) ∈ CubeBoundary (r+2) := ⟨0,Or.inl rfl⟩
    rw [← (A.boundary _).mpr h,rot_apply]
    exact (B.boundary _).mpr h
  let g : PointedMap _ _ A.pole (k B.pole) := ⟨k.comp (rot A B),congrArg k pt⟩
  have c : (cubeAt B k).val = g.map.comp q.val := by
    apply ContinuousMap.ext
    intro t
    exact congrArg k (rot_apply A B t).symm
  rw [he Z _ g _ c,he Z _ ⟨k,rfl⟩ _ rfl]
  change (HS (r+2)).map (upRot A B ≫ upMap k) (e.symm 1) =
    z • (HS (r+2)).map (upMap k) (e.symm 1)
  rw [Functor.map_comp,ModuleCat.comp_apply,hz,map_zsmul]

section
variable {Y : Type u} [TopologicalSpace Y] [CWStructure Y] [ConnectedSpace Y]
    {y : Y} [CWStructure (HCover.Spec.Total y)] {r : ℕ}
    {D' : HCellularCover.Lifted (skeletalSubcomplex Y (r+3)) y}
    {L : LocalSystems.integral.{u,u} Y}
open HCover.Spec Top03.UniversalCoverDeckAction HSingLocalCover
lemma read_sign (A B : Orientation (r+2)) (z : ℤ)
    (hz : ∀ h : C3_10.DiskH.{u} (r+3), (Incidence.H (r+3)).map (rotatedDisk A B) h = z • h)
    (U : C3_7.Model D' L) (v : U.co.X (r+3)) (hv : U.co.d (r+3) (r+4) v = 0)
    (c : Cell Y (r+3)) :
    valueOn (U.z _ v).val (characteristic Y _ c) B.q =
      z • valueOn (U.z _ v).val (characteristic Y _ c) A.q := by
  obtain ⟨e,s,hs,he⟩ := ConeGeometry.fundamental.{u} r A
  obtain ⟨o,t,ht,ho⟩ := ConeGeometry.fundamental.{u} r B
  have eq := effect A B s t hs ht
  rw [he,ho,hz] at eq
  let i : CellQuotients.Index (skeletalSubcomplex Y (r+3)) (r+3) := ⟨c,by simp [skeletalSubcomplex]⟩
  obtain ⟨γ,hγ⟩ := (pathClassBijective y (characteristic Y _ c (Loop.center _))).surjective
    ⟨_,D'.projects _ i 1 (Loop.center _)⟩
  have hγ' := congrArg Subtype.val hγ
  apply (LocalSystems.transport (X:=TopCat.of Y) L γ).symm.injective
  rw [map_zsmul]
  change back L γ _ = z • back L γ _
  rw [← wide_integral A e s hs he U v hv i γ hγ', ← wide_integral B o t ht ho U v hv i γ hγ',
    ← eq,map_zsmul,map_zsmul]
end

section All
open private connectivity from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameGeometry
open Stages.FirstGroup Loop.Obstruction.Naturality
variable {X Y : Type u} [TopologicalSpace X] [CWStructure X] [TopologicalSpace Y] [CWStructure Y]
    [ConnectedSpace Y] (V : VBundle ℝ X) (m : V.Metric) {j r : ℕ} (f : C(Y,X))
    {L : System f (projection V m j) r} {a : C3_10.Spec.Points f (projection V m j)}
    {y : Y} [CWStructure (HCover.Spec.Total y)]
    {D' : HCellularCover.Lifted (skeletalSubcomplex Y (r+3)) y}

theorem independently (hr : V.rank = j + (r+3))
    (U : C3_7.Model D' (C3_10.Spec.coeff L a))
    (s : Loop.Section (pullInc (inc V m j) f) (r+2))
    (v : U.co.X (r+3)) (hv : U.co.d (r+3) (r+4) v = 0)
    (A : Orientation (r+2)) (ha : Evaluates V m f L a s A (U.z _ v).val)
    (B : Orientation (r+2)) : Evaluates V m f L a s B (U.z _ v).val := by
  let := C1_6.cwGenerated X
  let := CWParacompact.base X
  obtain ⟨z,_,hd,hs⟩ := rotate_both.{u} A B
  intro c T
  let d := characteristic Y (r+3) c
  let x := d (Loop.center _)
  let k := rimPoint V m f s c T
  obtain ⟨_,F,_,hf,H⟩ := HObFiberClass.comparison f (projection V m j) (fibration V m j)
    r (connectivity V m stiefel hr) L x (a x)
  obtain ⟨J,inj,eq⟩ := H x (.refl x)
  let E := L.T (.refl x) (a x) (k B.pole)
  have left := ha c T
  dsimp only at left ⊢
  rw [read_sign A B z hd U v hv c]
  apply E.symm.injective
  rw [E.symm_apply_apply]
  apply inj
  rw [map_zsmul,eq (k A.pole),left,eq (k B.pole),E.apply_symm_apply]
  exact (sphere_sign A B z hs hf k).symm
end All

end JointTopology.Bundles.FrameNatural.Twisted
end
