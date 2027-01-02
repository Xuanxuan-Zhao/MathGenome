import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseDoubleExcision
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseCapProductCells
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.ExcisionMayerVietoris

noncomputable section
namespace IndexGeometry.TOP08.CollapseCap.Double
open CategoryTheory HomologicalComplex P202Specs.CellularChains
open TOP05.OrdinarySpec (sing)
open P202Specs.RelativeSingularChains Topology Set
open scoped unitInterval
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Excision
private abbrev D (n : ℕ) := referenceDiskPair.{u} n
variable (n : ℕ)

private lemma backPreimage (P : Pair.{u}) :
    Quotient.mk (seam P) ⁻¹' (backPair P).subspace =
      Prod.fst ⁻¹' {false} ∪ Prod.snd ⁻¹' P.subspace := by
  ext ⟨i,x⟩
  change (∃ y, side P false y = side P i x) ↔ i = false ∨ x ∈ P.subspace
  constructor
  · rintro ⟨y,h⟩
    have e : y = x ∧ (false = i ∨ y ∈ P.subspace) := Quotient.exact h
    exact e.2.imp Eq.symm (fun h => e.1 ▸ h)
  · intro h
    exact ⟨x,Quotient.sound (s := seam P) (a := (false,x)) (b := (i,x))
      ⟨rfl,h.imp Eq.symm id⟩⟩

private def wide : Pair.{u} :=
  ⟨base (D n), (backPair (D n)).subspace ∪ fold (D n) ⁻¹' (collar n).val.subspace⟩

private lemma closedBack : IsClosed (backPair (D.{u} n)).subspace := by
  apply isQuotientMap_quotient_mk'.isClosed_preimage.mp
  change IsClosed (Quotient.mk (seam (D.{u} n)) ⁻¹' (backPair (D n)).subspace)
  rw [backPreimage]
  exact (isClosed_singleton.preimage continuous_fst).union
    ((isClosed_eq continuous_uliftDown.subtype_val.norm continuous_const).preimage continuous_snd)

private lemma openWide : IsOpen (wide.{u} n).subspace := by
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  change IsOpen (Quotient.mk (seam (D.{u} n)) ⁻¹' ((backPair (D n)).subspace ∪
    fold (D n) ⁻¹' (collar n).val.subspace))
  rw [preimage_union,backPreimage,union_assoc]
  change IsOpen (Prod.fst ⁻¹' {false} ∪ (Prod.snd ⁻¹' (D.{u} n).subspace ∪
    Prod.snd ⁻¹' (collar n).val.subspace) : Set (Bool × (D n).space))
  rw [union_eq_self_of_subset_left (show Prod.snd ⁻¹' (D.{u} n).subspace ⊆
    (Prod.snd ⁻¹' (collar n).val.subspace : Set (Bool × (D n).space)) from
    fun _ h => (widen n).mapsTo h)]
  exact ((isOpen_discrete _).preimage continuous_fst).union
    ((collar n).property.preimage continuous_snd)

private def data : P202Specs.Excision.Data.{u} where
  pair := wide n
  removed := (backPair (D n)).subspace
  subset := subset_union_left
  closure_subset := by
    rw [(closedBack n).closure_eq, (openWide n).interior_eq]
    exact subset_union_left

private def intoWide : backPair (D.{u} n) ⟶ wide n :=
  ⟨𝟙 _,fun _ h => Or.inl h⟩

private def readFront : (data.{u} n).excised ⟶ D n :=
  (⟨TopCat.ofHom ⟨fun x => fold (D n) x.val,
    (fold (D n)).continuous.comp continuous_subtype_val⟩,
    fun x h => Or.resolve_left h x.property⟩ :
    (data n).excised ⟶ (collar n).val) ≫ retractCollar n

private lemma rim (t : I) (x : (D.{u} n).space) (hx : x ∈ (D n).subspace) :
    expandFamily n (t,x) ∈ (D n).subspace := by
  change ‖x.down.val‖ = 1 at hx
  have he : den t x.down = 1 := by
    unfold den
    rw [hx,max_eq_left (by linarith [t.property.1])]
  change ‖(den t x.down)⁻¹ • x.down.val‖ = 1
  simp [he,hx]

private def radial (t : I) : base (D.{u} n) → base (D n) :=
  Quotient.lift (fun z : Bool × (D n).space => side (D n) z.1 (expandFamily n (t,z.2))) (by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨e,h⟩
    change x = y at e
    subst y
    exact Quotient.sound (s := seam (D n))
      (a := (i,expandFamily n (t,x))) (b := (j,expandFamily n (t,x)))
      ⟨rfl,h.imp id (rim n t x)⟩)

private def motion : C(I × base (D.{u} n),base (D n)) :=
  ⟨fun z => radial n z.1 z.2,by
    apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
    exact continuous_quotient_mk'.comp
      ((continuous_snd.fst).prodMk ((expandFamily n).continuous.comp
        (continuous_fst.prodMk continuous_snd.snd)))⟩

private lemma front (x : base (D.{u} n)) (hx : x ∉ (backPair (D n)).subspace) :
    side (D n) true (fold (D n) x) = x := by
  obtain ⟨⟨i,y⟩,rfl⟩ := Quotient.exists_rep x
  cases i
  · exact (hx ⟨y,rfl⟩).elim
  · rfl

private def shrink : wide.{u} n ⟶ backPair (D n) :=
  ⟨TopCat.ofHom ⟨fun x => motion n (1,x),
    (motion n).continuous.comp (continuous_const.prodMk continuous_id)⟩,by
    intro x hx
    by_cases h : x ∈ (backPair (D n)).subspace
    · obtain ⟨y,rfl⟩ := h
      exact ⟨expandFamily n (1,y),rfl⟩
    · have k : fold (D n) x ∈ (collar n).val.subspace := Or.resolve_left hx h
      have e := front n x h
      change radial n 1 x ∈ (backPair (D n)).subspace
      rw [← e]
      exact (upper (D n)).mapsTo ((retractCollar n).mapsTo k)⟩

private def deformation :
    P202Specs.PrismHomotopy.PairHomotopy (𝟙 (backPair (D.{u} n)))
      (intoWide n ≫ shrink n) := by
  refine ⟨⟨motion n,?_,fun _ => rfl⟩,?_⟩
  · intro z
    obtain ⟨⟨i,x⟩,rfl⟩ := Quotient.exists_rep z
    have hx : ‖x.down.val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using x.down.property
    have he : den 0 x.down = 1 := by simp [den,max_eq_right hx]
    change side (D n) i (ULift.up (expandDisk 0 x.down)) = side (D n) i x
    apply congrArg (side (D n) i)
    exact congrArg ULift.up (Subtype.ext (by
      change (den 0 x.down)⁻¹ • x.down.val = x.down.val
      simp [he]))
  · rintro t ⟨_,⟨x,rfl⟩⟩
    exact ⟨expandFamily n (t,x),rfl⟩

private lemma factor :
    (data.{u} n).inclusion ≫ shrink n = readFront n ≫ upper (D n) := by
  apply PairMap.ext
  ext x
  change radial n 1 x.val = side (D n) true (expandFamily n (1,fold (D n) x.val))
  exact congrArg (radial n 1) (front n x.val x.property).symm

private lemma upperEpi (i : ℤ) :
    Epi ((relativeHomologyFunctor ℤ ℤ i).map (upper (D.{u} n))) := by
  let F := relativeHomologyFunctor.{0,0,u} ℤ ℤ i
  have h : F.map (𝟙 (backPair (D n))) = F.map (intoWide n ≫ shrink n) :=
    (P202.PrismHomotopy.relativeHomology ℤ ℤ (deformation n) i).1
  rw [F.map_id,F.map_comp] at h
  have hs : Epi (F.map (shrink n)) := epi_of_epi_fac h.symm
  have he : IsIso (F.map (data n).inclusion) := by
    have hq := P202.CohomologyExcisionMV.excision_chain_quasiIso ℤ (data.{u} n)
    change IsIso (homologyMap (relativeMap sing (data.{u} n).inclusion) i)
    infer_instance
  have eq := congrArg F.map (factor.{u} n).symm
  rw [F.map_comp,F.map_comp] at eq
  exact epi_of_epi_fac eq

end Excision

/-- Every relative class of the double modulo its back disk comes from the
front disk relative to its rim, including for the two-point double in degree zero. -/
theorem upper_surjective (n : ℕ) : Function.Surjective
    (homologyMap (relativeMap sing (upper (referenceDiskPair.{u} n))) (n : ℤ)).hom :=
  (ModuleCat.epi_iff_surjective _).mp (Excision.upperEpi.{u} n n)

end IndexGeometry.TOP08.CollapseCap.Double
