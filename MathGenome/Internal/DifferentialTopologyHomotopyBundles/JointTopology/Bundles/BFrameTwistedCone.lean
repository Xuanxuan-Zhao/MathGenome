import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameGeometry
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameTwisted
noncomputable section
namespace JointTopology.Bundles.FrameNatural.Twisted
open ConeGeometry
open P202.Cellular P202Specs.Topology Loop Loop.Obstruction Loop.Difference
open JointTopology.Homotopy HCellularCover P202.Homology.CellLocalization
open JointTopology.CellQuotients JointTopology.CellChains HCover.Spec
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains
open P202Specs.CellularChains P202Specs.CellularDegrees P202.Homology.CellularDegrees
open P202Specs.SingularChains Top03Specs.LocalSingular
open Top03.UniversalCoverDeckAction HSingLocalCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u v

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [CWStructure X]
  {x : X} [CWStructure (HCover.Spec.Total x)] {L : LocalSystems.integral.{v,u} X}
  (B : Lifted (skeletalSubcomplex X n) x)

def back (L : LocalSystems.integral.{v,u} X) {b x : X}
    (p : Path.Homotopic.Quotient b x) (v : L.obj ⟨x⟩) : L.obj ⟨b⟩ :=
  (LocalSystems.transport (X := TopCat.of X) L p).symm v

def valueOn {i : ℕ} {L : LocalSystems.integral.{v,u} X} (z : LocalSystems.Cochain (X:=TopCat.of X) L (i+1))
    (d : C(Disk (i+1),X)) (q : C(UnitCube i,Sphere (i+1))) : L.obj ⟨d (center _)⟩ :=
  (DiskSpec.boxChain ℤ (i+1)).sum fun a k =>
    let b := (cone q).comp (simplexEquiv _ _ a)
    k • back L ⟦(Difference.radius (b (.single 0))).map d.continuous⟧
      (z ((simplexEquiv (TopCat.of X) _).symm (d.comp b)))

variable {B} (W : C3_7.Model B L)
lemma wide_cycle (j : Index B.sub n) (t : (ordinary ℤ ℤ (Dsk.{u} n)).cycles n) :
    ∃ y : CoverChains x (n+1),
    W.p.e.hom.f n ((Incidence.H n).map (CellQuotients.diskMap B.sub n j)
      ((ordinary ℤ ℤ (Dsk n)).homologyπ n t)) =
    (ordinaryDegreeIso ℤ ℤ (total B.sub) n).hom
      ((relativeMap O (CellQuotients.diskMap B.sub n j ≫ includeLayer B)).f n
        ((ordinary ℤ ℤ (Dsk n)).iCycles n t)) +
    C3_7.proj B n (P202Specs.SingularChains.boundary ℤ ℤ (CoverCat x) n y) := by
  obtain ⟨a,ha,z,hz,hs⟩ := W.p.filtered n
  let P := P202Specs.RelativeFundamentalClass.Triple.tripleProjection
    (show (stagePair B.sub (n+1)).subspace ⊆ (layer B.sub n).subspace from
      fun _ hx => Or.inl hx)
  let M := ordinary ℤ ℤ (layer B.sub n)
  let N := ordinary ℤ ℤ (Dsk.{u} n)
  let A := total B.sub
  let k := relativeMap O (includeLayer B)
  let m := relativeMap O (CellQuotients.diskMap B.sub n j)
  let v : M.homology n := (Incidence.H n).map (CellQuotients.diskMap B.sub n j)
    (N.homologyπ n t)
  have zero : M.homologyπ n (z v - cyclesMap m n t) = 0 := by
    rw [map_sub,← ModuleCat.comp_apply z,hs,← ModuleCat.comp_apply,← homologyπ_naturality]
    exact sub_self v
  obtain ⟨b,hb⟩ := DiskGenerator.fill (M := M) (j := ↑(n+1 : ℕ)) (by simp) _ zero
  rw [map_sub,← ModuleCat.comp_apply (cyclesMap m n),cyclesMap_i,ModuleCat.comp_apply] at hb
  have rep : M.iCycles n (z v) = m.f n (N.iCycles n t) + M.d (↑(n+1 : ℕ)) n b := by
    rw [hb]; abel
  let c := k.f (↑(n+1 : ℕ)) b
  obtain ⟨y,hy⟩ := C3_7.proj_surj B (n+1) ((ordinaryDegreeIso ℤ ℤ A (n+1)).hom c)
  refine ⟨y,?_⟩
  have bd : (ordinaryDegreeIso ℤ ℤ A n).hom ((ordinary ℤ ℤ A).d (↑(n+1 : ℕ)) n c) =
      C3_7.proj B n (P202Specs.SingularChains.boundary ℤ ℤ (CoverCat x) n y) := by
    have e := congrArg (fun f => f ((ordinaryDegreeIso ℤ ℤ A (n+1)).hom c))
      (P202.RelativeSingularChains.ordinary_boundary ℤ ℤ A n)
    simp only [ModuleCat.comp_apply,Iso.hom_inv_id_apply] at e
    refine e.trans ?_
    change (nonnegative ℤ ℤ A).d (n+1) n ((ordinaryDegreeIso ℤ ℤ A (n+1)).hom c) = _
    rw [← hy]
    exact congrArg (fun f => f y) ((P202Specs.RelativeSingularChains.projection (chainFunctor ℤ ℤ) A).comm (n+1) n)
  have stage : toUnion B.sub (n+1) = P ≫ includeLayer B := rfl
  rw [ha,stage,Functor.map_comp,HomologicalComplex.comp_f,← Category.assoc,← Category.assoc,hz]
  have comp : relativeMap O (CellQuotients.diskMap B.sub n j ≫ includeLayer B) = m ≫ k :=
    (relativeFunctor O).map_comp _ _
  rw [comp,← bd]
  change (ordinaryDegreeIso ℤ ℤ A n).hom (k.f n (M.iCycles n (z v))) = _
  rw [rep,map_add,← ModuleCat.comp_apply (k.f (↑(n+1 : ℕ))),k.comm,ModuleCat.comp_apply,map_add]
  rfl

omit [CWStructure X] in
lemma back_comp {i j k : X} (p : PathClass i j) (q : PathClass j k) (v : L.obj ⟨k⟩) :
    back L (p.trans q) v = back L p (back L q v) := by
  apply (LocalSystems.transport (X := TopCat.of X) L (p.trans q)).injective
  rw [back,LinearEquiv.apply_symm_apply]
  have h (w : L.obj ⟨i⟩) :
      LocalSystems.transport (X := TopCat.of X) L (p.trans q) w =
      LocalSystems.transport (X := TopCat.of X) L q
        (LocalSystems.transport (X := TopCat.of X) L p w) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (L.map_comp (FundamentalGroupoid.fromPath p) (FundamentalGroupoid.fromPath q))) w
  rw [h,back,back,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

variable [ConnectedSpace X]
lemma wide_term (i : Index (skeletalSubcomplex X n) n)
    (p : PathClass x (characteristic X n i.val (center n)))
    (hp : SubgroupCover.mkClass ⊥ p = characteristic (HCover.Spec.Total x) n (B.label n (i,1)).val (center n))
    (v : W.co.X n) (a : Sim (Disk n) n) :
    (W.R.cochains n (W.z n v)).val (sheetTerm (X := X) (x := x) (B := B) (B.label n (i,1)) a) =
      back L p (back L (radial (characteristic X n i.val) (vertex a 0))
        ((W.z n v).val (image (characteristic X n i.val) a))) := by
  let g := characteristic (HCover.Spec.Total x) n (B.label n (i,1)).val
  let f := characteristic X n i.val
  let t : Lift (P := total (skeletalSubcomplex X n)) x (image f a) :=
    ⟨image g a,fun z => B.projects n i 1 (simplexEquiv (TopCat.of (Disk n)) n a z)⟩
  exact (W.R.eval n _ t (p.trans (radial f (vertex a 0)))
    (radialEnd g f (B.projects n i 1) p hp _) _).trans (back_comp (L:=L) p _ _)

lemma wide_integral {r : ℕ} (Q : HObChange.Spec.Orientation (r+2))
    (e : Orientation.{u} (r+3)) (t : (ordinary ℤ ℤ (Dsk (r+3))).cycles (↑(r+3 : ℕ)))
    (ht : (ordinary ℤ ℤ (Dsk (r+3))).iCycles _ t = coneChain Q)
    (he : (ordinary ℤ ℤ (Dsk (r+3))).homologyπ _ t = e 1)
    {B : Lifted (skeletalSubcomplex X (r+3)) x} (U : C3_7.Model B L)
    (v : U.co.X (r+3)) (hv : U.co.d (r+3) (r+4) v = 0)
    (i : Index (skeletalSubcomplex X (r+3)) (r+3))
    (p : PathClass x (characteristic X (r+3) i.val (center _)))
    (hp : SubgroupCover.mkClass ⊥ p =
      characteristic (HCover.Spec.Total x) (r+3) (B.label _ (i,1)).val (center _)) :
    (U.h _ (U.hom.hom.f _ v)).val
      ((Incidence.H (r+3)).map (CellQuotients.diskMap B.sub _ (B.label _ (i,1))) (e 1)) =
    back L p (valueOn (U.z _ v).val (characteristic X (r+3) i.val) Q.q) := by
  let j := B.label _ (i,1)
  obtain ⟨y,hy⟩ := wide_cycle U j t
  let c : CoverChains x (r+3) :=
    (DiskSpec.boxChain ℤ (r+3)).sum fun a k => k • sheetTerm (X := X) (x := x) (B := B) j (coneSimplex Q a)
  have eq : U.p.e.hom.f (r+3)
      ((Incidence.H (r+3)).map (CellQuotients.diskMap B.sub _ j) (e 1)) =
      C3_7.proj B (r+3) (c + (show CoverChains x (r+3) from
        P202Specs.SingularChains.boundary ℤ ℤ (CoverCat x) (r+3) y)) := by
    rw [← he,hy,ht,map_add]
    simp only [coneChain,c,Finsupp.sum,map_sum,map_zsmul,projectTerm]
  have bd := U.R.codifferential (r+3) (U.z _ v) y
  let := U.M.actions.leftModule (r+4)
  rw [← U.dz,hv,map_zero,(U.R.cochains (r+4)).map_zero] at bd
  let := U.M.actions.leftModule (r+3)
  rw [U.eval _ _ _ _ eq,map_add,← bd]
  have hzero : (0 : ↥(annihilator (P := total (skeletalSubcomplex X (r+3)))
      U.M L (r+4))).val y = 0 := rfl
  rw [hzero,add_zero]
  unfold c valueOn back
  simp only [Finsupp.sum,map_sum,map_zsmul]
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (fun w : L.obj ⟨x⟩ => (DiskSpec.boxChain ℤ (r+3)) a • w)
    (wide_term U i p hp v (coneSimplex Q a))



section Real
open HObCo.Spec HSphereConn.Spec HTransport.Spec
variable {E B₀ : Type v} [TopologicalSpace E] [TopologicalSpace B₀]
    {f : C(X,B₀)} {p : C(E,B₀)} {r : ℕ} {L₀ : System f p r}
    {a : C3_10.Spec.Points f p}

omit [CWStructure X] [ConnectedSpace X] in
lemma cancel_path {b y : X} (γ : PathClass b y) (u : HTransport.Spec.Fiber p (f y))
    (v : M r (a y)) :
    L₀.T γ (a b) u (back (C3_10.Spec.coeff L₀ a) γ v) =
    L₀.T (.refl y) (a y) u v := by
  let z : M r (a b) := back (C3_10.Spec.coeff L₀ a) γ v
  have hz : L₀.T γ (a b) (a y) z = v :=
    (LocalSystems.transport (X:=TopCat.of X) (C3_10.Spec.coeff L₀ a) γ).apply_symm_apply v
  have h := DFunLike.congr_fun (L₀.comp γ (.refl y) (a b) (a y) u) z
  rw [Path.Homotopic.Quotient.trans_refl,AddEquiv.trans_apply,hz] at h
  exact h

theorem oriented_value (Q : HObChange.Spec.Orientation (r+2))
    (e : HCellularCover.Orientation.{u} (r+3))
    (t : (ordinary ℤ ℤ (Dsk (r+3))).cycles (↑(r+3 : ℕ)))
    (ht : (ordinary ℤ ℤ (Dsk (r+3))).iCycles _ t = coneChain Q)
    (he : (ordinary ℤ ℤ (Dsk (r+3))).homologyπ _ t = e 1)
    {R : Lifted (skeletalSubcomplex X (r+3)) x}
    (U : C3_7.Model R (C3_10.Spec.coeff L₀ a))
    (s : LiftOn f p (HObCo.Spec.stage (skeletalSubcomplex X (r+3)) (r+3)))
    (v : U.co.X (r+3)) (hv : U.co.d (r+3) (r+4) v = 0)
    (ho : C3_10.Spec.Realizes U Q e s (U.hom.hom.f _ v))
    (i : Index (skeletalSubcomplex X (r+3)) (r+3)) :
    let d := characteristic X (r+3) i.val
    ∃ (k : C(↥(Sphere (r+3)),HTransport.Spec.Fiber p (f (d (Loop.center _)))))
      (y : HTransport.Spec.Fiber p (f (d (Loop.center _)))) (j : CubeMap (r+2) y),
      Transported (f.comp d) (attaching s i.val) k ∧ j.val = k.comp Q.q ∧
      L₀.T (.refl _) (a _) y (valueOn (U.z _ v).val d Q.q) = Additive.ofMul (cubeClass j) := by
  obtain ⟨o,h,hr⟩ := ho
  obtain ⟨k,y,j,hk,hj,hg⟩ := h.2 i
  obtain ⟨γ,hγ⟩ := (pathClassBijective x (characteristic X (r+3) i.val (Loop.center _))).surjective
    ⟨_,R.projects _ i 1 (Loop.center _)⟩
  have hγ' := congrArg Subtype.val hγ
  refine ⟨k,y,j,hk,hj,?_⟩
  have hs := hg ⟨_,R.projects _ i 1⟩ γ hγ'.symm
  have hr' := hr i 1
  dsimp only at hr'
  rw [←hr', wide_integral Q e t ht he U v hv i γ hγ',cancel_path] at hs
  exact hs
end Real
end JointTopology.Bundles.FrameNatural.Twisted
end
