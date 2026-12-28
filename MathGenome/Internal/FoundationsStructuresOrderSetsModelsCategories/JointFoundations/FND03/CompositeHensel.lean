import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CompositeHensel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Composition
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LiftResidue
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField Polynomial
open private closed_of_hens closure_hens from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Henselization
open private henselian_of_closed from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.HenselData
open private reduction from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LiftResidue
open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy
universe u v w t s
set_option maxHeartbeats 800000
local notation "ρ" => IsLocalRing.residue
namespace CompositeHensel
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  {T B : ValuationSubring L} {V : ValuationSubring (Residue T)}
  {W : ValuationSubring K}

abbrev resV (T : ValuationSubring L) (M : IntermediateField K L) :=
  T.comap (algebraMap M L)

theorem inc (T : ValuationSubring L) (M : IntermediateField K L) :
    IsValuedEmbedding (resV T M) T (algebraMap M L) := extends_iff_comap.mpr rfl

theorem image_eq (T : ValuationSubring L) (M : IntermediateField K L) :
    residue T '' (M : Set L) = Set.range (residueMap (inc T M)) := by
  ext a
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,residueMap_residue (inc T M) ⟨x,hx⟩⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective (R := resV T M) z
    rw [← residue_integral, residueMap_residue]
    exact ⟨_,x.val.property,rfl⟩

theorem restrictComp (c : Composite B T V) (M : IntermediateField K L) :
    Composite (resV B M) (resV T M) (V.comap (residueMap (inc T M))) := by
  intro x
  simp only [resV, ValuationSubring.mem_comap, residueMap_residue]
  exact c _

theorem transport {E : Type*} [Field E] {D : ValuationSubring E}
    {f : K →+* E} (h : IsValuedEmbedding W D f) (hf : Function.Surjective f) :
    Henselian W ↔ Henselian D := by
  refine ⟨?_,fun hd => henselian_of_closed h hd (fun _ _ y _ => hf y)⟩
  intro hw
  let e := RingEquiv.ofBijective f ⟨f.injective,hf⟩
  have he : IsValuedEmbedding D W e.symm.toRingHom := by
    intro x y
    rw [h]
    change _ ↔ Divides D (e (e.symm x)) (e (e.symm y))
    rw [e.apply_symm_apply,e.apply_symm_apply]
  exact henselian_of_closed he hw (fun _ _ y _ => e.symm.surjective y)

theorem res_comp (i : IsValuedEmbedding W T (algebraMap K L)) (M : IntermediateField K L)
    (a : Residue W) :
    residueMap (inc T M) (residueMap (restrict_extension i M) a) = residueMap i a := by
  obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective (R := W) a
  rw [← residue_integral, residueMap_residue, residueMap_residue, residueMap_residue]
  rfl

def resField (i : IsValuedEmbedding W T (algebraMap K L)) (M : IntermediateField K L) :
    letI := (residueMap i).toAlgebra
    IntermediateField (Residue W) (Residue T) :=
  letI := (residueMap i).toAlgebra
  letI := (residueMap (restrict_extension i M)).toAlgebra
  (show Residue (resV T M) →ₐ[Residue W] Residue T from
    { residueMap (inc T M) with commutes' := res_comp i M }).fieldRange

theorem hens_res (i : IsValuedEmbedding W T (algebraMap K L)) (M : IntermediateField K L)
    (V : ValuationSubring (Residue T)) :
    letI := (residueMap i).toAlgebra
    Henselian (V.comap (residueMap (inc T M))) ↔ Henselian (resV V (resField i M)) := by
  let := (residueMap i).toAlgebra
  let f := (residueMap (inc T M)).codRestrict (resField i M) (fun x => ⟨x,rfl⟩)
  apply transport (f := f)
  · intro x y
    have h : IsValuedEmbedding (V.comap (residueMap (inc T M))) V (residueMap (inc T M)) := extends_iff_comap.mpr rfl
    exact (h x y).trans ((inc V (resField i M)) (f x) (f y)).symm
  · rintro ⟨a,b,rfl⟩
    exact ⟨b,rfl⟩

theorem pair [Algebra.IsAlgebraic K L] (R : IntermediateField K L) [Algebra.IsSeparable K R] (a b : R) :
    ∃ c : R, a.val ∈ K⟮c.val⟯ ∧ b.val ∈ K⟮c.val⟯ := by
  let P := K⟮a.val,b.val⟯
  have le : P ≤ R := by
    apply adjoin_le_iff.mpr
    rintro y (rfl|h)
    · exact a.property
    · rw [Set.mem_singleton_iff] at h; exact h.symm ▸ b.property
  have sep := (le_separableClosure_iff K L P).mp
    (le.trans ((le_separableClosure_iff K L R).mpr inferInstance))
  have : FiniteDimensional K P := finiteDimensional_adjoin_pair
    (Algebra.IsIntegral.isIntegral _) (Algebra.IsIntegral.isIntegral _)
  obtain ⟨z,hz⟩ := Field.exists_primitive_element K P
  have eq : K⟮P.val z⟯ = P.val.fieldRange := by
    rw [← Set.image_singleton, ← adjoin_map,hz]
    ext y
    change (∃ x, x ∈ (⊤ : IntermediateField K P) ∧ P.val x = y) ↔ ∃ x, P.val x = y
    simp
  refine ⟨⟨_,le z.property⟩,?_⟩
  change a.val ∈ K⟮P.val z⟯ ∧ b.val ∈ K⟮P.val z⟯
  rw [eq]
  exact ⟨⟨⟨_,mem_adjoin_pair_left _ _ _⟩,rfl⟩,⟨⟨_,mem_adjoin_pair_right _ _ _⟩,rfl⟩⟩

theorem lift_mem (G M : IntermediateField K L) (le : G ≤ M)
    (hm : Henselian (resV T M)) (x : T)
    (hx : ρ T x ∈ Set.range (residueMap (inc T M)))
    (p : (resV T G)[X])
    (he : (p.map (integralMap (inc T G))).eval x = 0)
    (hd : (derivative ((p.map (integralMap (inc T G))).map (ρ T))).eval (ρ T x) ≠ 0) :
    (x : L) ∈ M := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨y,rfl⟩ := IsLocalRing.residue_surjective (R := resV T M) a
  apply closed_of_hens hm
  refine ⟨p.map (integralMap (inc T G)),integralMap (inc T M) y,x,?_,
    y.val.property,rfl,he,ha.symm,?_⟩
  · intro n
    rw [coeff_map]
    exact le (p.coeff n).val.property
  · rw [derivative_map,eval_map_apply] at hd
    exact hd

theorem immediate_sep [IsAlgClosure K L] (i : IsValuedEmbedding W T (algebraMap K L))
    (G : IntermediateField K L) (hg : IsHenselization.{u,v,t} W (resV T G)) :
    Function.Surjective (residueMap (restrict_extension i G)) ∧ Algebra.IsSeparable K G := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  obtain ⟨D,hd,⟨_,hi⟩,hs,_⟩ := henselization_exists.{u,v,0} i
  have e : D = G := le_antisymm (henselization_le (closure_hens T) hd.2 hg.2.2.1)
    (henselization_le (closure_hens T) hg hd.2.2.2.1)
  subst D
  exact ⟨hi.2,hs⟩

theorem overG [IsAlgClosure K L] (G : IntermediateField K L)
    (hg : Henselian (resV T G)) (M : IntermediateField G L) :
    Henselian (resV T (M.restrictScalars K)) := by
  have : Algebra.IsAlgebraic G L := Algebra.IsAlgebraic.tower_top (K := K) G
  exact henselian_algebraic (L := M) hg (restrict_extension (inc T G) M)

theorem same_simple {E : Type*} [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] (surj : Function.Surjective (algebraMap K E)) (a : L) :
    (E⟮a⟯ : Set L) = (K⟮a⟯ : Set L) := by
  have h (x : E) : algebraMap E L x ∈ K⟮a⟯.toSubfield := by
    obtain ⟨y,rfl⟩ := surj x
    rw [← IsScalarTower.algebraMap_apply]
    exact (K⟮a⟯).algebraMap_mem y
  let N : IntermediateField E L := K⟮a⟯.toSubfield.toIntermediateField h
  exact Set.Subset.antisymm
    (show E⟮a⟯ ≤ N from adjoin_simple_le_iff.mpr (mem_adjoin_simple_self K a))
    (show K⟮a⟯ ≤ E⟮a⟯.restrictScalars K from
      adjoin_simple_le_iff.mpr (mem_adjoin_simple_self E a))

theorem liftStage (G : IntermediateField K L) (ht : Henselian T)
    (a : Residue T) :
    letI := (residueMap (inc T G)).toAlgebra
    IsSeparable (Residue (resV T G)) a →
    ∃ x : T, (ρ T x = a ∧ IsSeparable (Residue (resV T G)) a ∧
      UnramifiedGenerator (inc T G) x ∧
      ∃ p : (resV T G)[X], p.Monic ∧ p.map (ρ _) = minpoly (Residue (resV T G)) a ∧
        (p.map (integralMap (inc T G))).eval x = 0) ∧
      (∀ M : IntermediateField K L, G ≤ M → Henselian (resV T M) →
        a ∈ Set.range (residueMap (inc T M)) → (x : L) ∈ M) ∧
      residue T '' (G⟮(x : L)⟯ : Set L) = ((Residue (resV T G))⟮a⟯ : Set (Residue T)) := by
  let := (residueMap (inc T G)).toAlgebra
  intro hs
  obtain ⟨p,hp,ep,x,hx,he,hu⟩ := lift_minimal_residue (inc T G) a ht hs
  refine ⟨x,⟨hx,hs,hu,p,hp,ep,he⟩,?_,?_⟩
  · intro M le hm ha
    apply lift_mem G M le hm x (hx.symm ▸ ha) p he
    rw [reduction,ep,hx,derivative_map,eval_map]
    exact Polynomial.Separable.aeval_derivative_ne_zero hs (minpoly.aeval _ _)
  · obtain ⟨_,_,_,_,_,_,eq⟩ := hu
    rw [image_eq,← hx]
    exact eq
end CompositeHensel

open CompositeHensel

set_option maxHeartbeats 2400000 in
theorem composite_henselization : Laws.composite_henselization.{u,v,w,t,s} := by
  classical
  intro K L _ _ _ _ A W U B T V i
  let := (residueMap i).toAlgebra
  intro _ d k H G R hh hg hr
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  let : IsAlgClosure (Residue W) (Residue T) :=
    ⟨residue_algClosed T,residue_algebraic i⟩
  have : IsAlgClosed (Residue T) := residue_algClosed T
  have ht := closure_hens T
  have hb := closure_hens B
  have hv := closure_hens V
  obtain ⟨hw,hu⟩ := (henselian_composite (restrictComp d H)).mp hh.2.2.2.1
  have gh : G ≤ H := henselization_le ht hg.2 hw
  have rh : R ≤ resField i H := henselization_le hv hr ((hens_res i H V).mp hu)
  obtain ⟨surj,_⟩ := immediate_sep i G hg.2
  have special : Henselian U → H = G := by
    intro uH
    have e : IsValuedEmbedding U (V.comap (residueMap (inc T G)))
        (residueMap (restrict_extension i G)) := by
      have j : IsValuedEmbedding (V.comap (residueMap (inc T G))) V
          (residueMap (inc T G)) := extends_iff_comap.mpr rfl
      intro a b
      rw [j,res_comp,res_comp]
      exact k a b
    exact le_antisymm (henselization_le hb hh.2
      ((henselian_composite (restrictComp d G)).mpr
        ⟨hg.2.2.2.1,(transport e surj).mp uH⟩)) gh
  have sep := (immediate_sep k R hr).2
  let := (residueMap (restrict_extension i G)).toAlgebra
  let := (residueMap (inc T G)).toAlgebra
  let : IsScalarTower (Residue W) (Residue (resV T G)) (Residue T) :=
    IsScalarTower.of_algebraMap_eq fun a => (res_comp i G a).symm
  have hs (a : R) : IsSeparable (Residue (resV T G)) a.val := by
    apply IsSeparable.tower_top (F := Residue W)
    change IsSeparable (Residue W) (R.val a)
    unfold IsSeparable
    rw [minpoly.algHom_eq R.val R.val.injective]
    exact Algebra.IsSeparable.isSeparable _ _
  choose x hx using fun a : R => liftStage G ht a.val (hs a)
  let D (a : R) := G⟮(x a : L)⟯
  have base (M : IntermediateField G L) : G ≤ M.restrictScalars K :=
    fun y hy => M.algebraMap_mem (⟨y,hy⟩ : G)
  have img (a : R) : residue T '' (D a : Set L) = ((Residue W)⟮a.val⟯ : Set (Residue T)) :=
    (hx a).2.2.trans (same_simple (K := Residue W) (E := Residue (resV T G)) surj a.val)
  have mono (a c : R) (ha : a.val ∈ (Residue W)⟮c.val⟯) : D a ≤ D c := by
    apply adjoin_simple_le_iff.mpr
    apply (hx a).2.1 _ (base (D c)) (overG G hg.2.2.2.1 (D c))
    rw [← image_eq,coe_restrictScalars,img]
    exact ha
  have dir : Directed (· ≤ ·) D := by
    intro a b
    obtain ⟨c,ac,bc⟩ := CompositeHensel.pair R a b
    exact ⟨c,mono a c ac,mono b c bc⟩
  let N := (iSup D).restrictScalars K
  have union (y : L) : y ∈ N ↔ ∃ a : R, y ∈ D a := by
    change y ∈ (↑(iSup D) : Set L) ↔ _
    rw [coe_iSup_of_directed dir,Set.mem_iUnion]
    rfl
  have ne : residue T '' (N : Set L) = (R : Set (Residue T)) := by
    ext a
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨b,hb'⟩ := (union y).mp hy
      have m : residue T y ∈ residue T '' (D b : Set L) := ⟨y,hb',rfl⟩
      rw [img] at m
      exact (show (Residue W)⟮b.val⟯ ≤ R from adjoin_simple_le_iff.mpr b.property) m
    · intro ha
      let b : R := ⟨a,ha⟩
      refine ⟨x b,(union _).mpr ⟨b,mem_adjoin_simple_self _ _⟩,?_⟩
      rw [residue_integral]
      exact (hx b).1.1
  have eq : N = H := by
    apply le_antisymm
    · intro y hy
      obtain ⟨a,ha⟩ := (union y).mp hy
      have da : D a ≤ IntermediateField.extendScalars gh :=
        adjoin_simple_le_iff.mpr ((hx a).2.1 H gh hw (rh a.property))
      exact da ha
    · apply henselization_le hb hh.2
      apply (henselian_composite (restrictComp d N)).mpr
      refine ⟨overG G hg.2.2.2.1 (iSup D),(hens_res i N V).mpr ?_⟩
      have er : resField i N = R := SetLike.coe_injective ((image_eq T N).symm.trans ne)
      rw [er]
      exact hr.2.2.1
  refine ⟨eq ▸ ne,special,gh,inc T G,x,fun a => (hx a).1,dir,?_⟩
  intro y
  rw [← eq]
  exact union y

end JointFoundations.FND03.Valued
