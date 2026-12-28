import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Composition
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Coarsening
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SumFormula
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace JointFoundations.FND03.Valued
open Module
universe u v w t
variable {K L : Type u} [Field K] [Field L]
variable {A W : ValuationSubring K} {U : ValuationSubring (Residue W)}

section
variable [Algebra K L]

private theorem stageEquiv [Algebra.IsAlgebraic K L] (c : Composite A W U) :
    ∃ e : Stages W U (algebraMap K L) ≃ Prolongations A L,
      ∀ s, Composite (e s).val s.coarse s.induced := by
  classical
  obtain ⟨p,q,_⟩ := prolongations (L := L) c
  choose B hb using fun s => (q s).exists
  let f : Stages W U (algebraMap K L) → Prolongations A L := fun s => ⟨B s,(hb s).1⟩
  have d (s) : Composite (f s).val s.coarse s.induced := (hb s).2
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,d⟩
  · intro s r h
    apply (p _ (f r).property).unique _ (d r)
    rw [← h]
    exact d s
  · intro b
    obtain ⟨s,hs⟩ := (p _ b.property).exists
    exact ⟨s,Subtype.ext ((q s).unique (hb s) ⟨b.property,hs⟩)⟩

private theorem henselianSub [IsAlgClosure K L] :
    Henselian A ↔ Subsingleton (Prolongations A L) := by
  rw [henselian_iff_unique (L := L)]
  constructor
  · exact fun h => ⟨fun x y => Subtype.ext (h.unique x.property y.property)⟩
  · intro h
    obtain ⟨B,b⟩ := exists_extension A (algebraMap K L)
    exact ⟨B,b,fun D d => congrArg Subtype.val
      (h.elim (⟨D,d⟩ : Prolongations A L) ⟨B,b⟩)⟩

include L in
private theorem henselianStages [IsAlgClosure K L] (c : Composite A W U) :
    Henselian A ↔ Henselian W ∧ Henselian U := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed (R := K)
  obtain ⟨e,_⟩ := stageEquiv (L := L) c
  rw [henselianSub (L := L), henselianSub (A := W) (L := L)]
  constructor
  · intro h
    have uniq (s r) : s = r := e.injective (h.elim (e s) (e r))
    constructor
    · constructor
      intro x y
      obtain ⟨V,a⟩ := exists_extension U (residueMap x.property)
      obtain ⟨Z,b⟩ := exists_extension U (residueMap y.property)
      exact Subtype.ext (congrArg Stages.coarse (uniq ⟨_,x.property,V,a⟩ ⟨_,y.property,Z,b⟩))
    · obtain ⟨T,a⟩ := exists_extension W (algebraMap K L)
      let := (residueMap a).toAlgebra
      let : IsAlgClosure (Residue W) (Residue T) :=
        ⟨residue_isAlgClosed T,residue_algebraic a⟩
      apply (henselianSub (L := Residue T)).mpr
      constructor
      rintro ⟨V,b⟩ ⟨Z,d⟩
      have eq := uniq ⟨T,a,V,b⟩ ⟨T,a,Z,d⟩
      cases eq
      rfl
  · rintro ⟨hw,hu⟩
    constructor
    intro x y
    obtain ⟨⟨T,a,V,b⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨S,d,Z,g⟩,rfl⟩ := e.surjective y
    have eq : T = S := congrArg Subtype.val (hw.elim ⟨T,a⟩ ⟨S,d⟩)
    subst S
    let := (residueMap a).toAlgebra
    let : IsAlgClosure (Residue W) (Residue T) :=
      ⟨residue_isAlgClosed T,residue_algebraic a⟩
    have eq' : V = Z := ((henselian_iff_unique (L := Residue T) U).mp hu).unique b g
    subst Z
    rfl
end

theorem henselian_composite : Laws.henselian_composite.{u} := by
  intro K _ A W U c
  exact henselianStages (L := AlgebraicClosure K) c

theorem Composite.residueEquiv (c : Composite A W U) :
    ∃ e : Residue A ≃+* Residue U,
      ∀ x : K, x ∈ A → e (residue A x) = residue U (residue W x) := by
  let f : A →+* W := A.subtype.codRestrict W (fun x => c.le x.property)
  have mem (x : A) : IsLocalRing.residue W (f x) ∈ U := by
    rw [← residue_integral]
    exact ((c x).mp x.property).2
  let g : A →+* U := ((IsLocalRing.residue W).comp f).codRestrict U mem
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := IsLocalRing.residue_surjective (R := W) y.val
    have m : (x : K) ∈ A := (c x).mpr ⟨x.property, by rw [residue_integral,hx]; exact y.property⟩
    exact ⟨⟨x,m⟩,Subtype.ext hx⟩
  let := IsLocalHom.of_surjective g hg
  let r := IsLocalRing.ResidueField.map g
  have hr : Function.Surjective r := by
    intro z
    obtain ⟨y,rfl⟩ := IsLocalRing.residue_surjective (R := U) z
    obtain ⟨x,rfl⟩ := hg y
    exact ⟨_,IsLocalRing.ResidueField.map_residue g x⟩
  refine ⟨RingEquiv.ofBijective r ⟨r.injective,hr⟩,fun x hx => ?_⟩
  let a : A := ⟨x,hx⟩
  change r (residue A a) = residue U (residue W (f a))
  rw [residue_integral,residue_integral]
  exact (IsLocalRing.ResidueField.map_residue g a).trans (residue_integral U (g a)).symm

theorem compositionResidueDegree [Algebra K L] {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)) (s : Stages W U (algebraMap K L))
    (c : Composite A W U) (d : Composite B s.coarse s.induced) :
    let := (residueMap s.first).toAlgebra
    residueDegree h = residueDegree s.second := by
  let := (residueMap s.first).toAlgebra
  let := (residueMap h).toAlgebra
  let := (residueMap s.second).toAlgebra
  obtain ⟨i,hi⟩ := c.residueEquiv
  obtain ⟨j,hj⟩ := d.residueEquiv
  apply Algebra.finrank_eq_of_equiv_equiv i j
  ext z
  obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective (R := A) z
  rw [← residue_integral]
  change residueMap s.second (i (residue A x)) = j (residueMap h (residue A x))
  rw [hi _ x.property, residueMap_residue, residueMap_residue, residueMap_residue,
    hj _ ((h.mem_iff _).mp x.property)]

theorem sumFormula_composite : Laws.sumFormula_composite.{u} := by
  classical
  intro K _ A W U c hw hu L _ _ hfin
  obtain ⟨iw,ew⟩ := hw L
  let R (x : Prolongations W L) :=
    let := (residueMap x.property).toAlgebra
    Prolongations U (Residue x.val)
  have inner (x : Prolongations W L) :
      let := (residueMap x.property).toAlgebra
      ∃ _ : Fintype (R x), residueDegree x.property =
        ∑ y : R x, ramificationIndex y.property * residueDegree y.property := by
    let := (residueMap x.property).toAlgebra
    have : FiniteDimensional (Residue W) (Residue x.val) :=
      (fundamental_inequality x.property hfin).2.1
    exact hu (Residue x.val)
  let ir : ∀ x, Fintype (R x) := fun x => (inner x).choose
  let p : Sigma R ≃ Stages W U (algebraMap K L) :=
    { toFun := fun z => ⟨z.1.val,z.1.property,z.2.val,z.2.property⟩
      invFun := fun s => ⟨⟨s.coarse,s.first⟩,⟨s.induced,s.second⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨e,d⟩ := stageEquiv (L := L) c
  let f := p.trans e
  let ia := Fintype.ofEquiv (Sigma R) f
  let term (b : Prolongations A L) := ramificationIndex b.property * residueDegree b.property
  refine ⟨ia,ew.trans ?_⟩
  rw [← Equiv.sum_comp f term, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  let := (residueMap x.property).toAlgebra
  have hi : residueDegree x.property =
      ∑ y : R x, ramificationIndex y.property * residueDegree y.property := (inner x).choose_spec
  rw [hi,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  let s := p ⟨x,y⟩
  change _ = ramificationIndex (e s).property * residueDegree (e s).property
  rw [compositionIndex (e s).property s c (d s),
    compositionResidueDegree (e s).property s c (d s), mul_assoc]

theorem defectless_composite_henselization :
    Laws.defectless_composite_henselization.{u,v,w,t} := by
  intro K H G F _ _ _ _ _ _ A W U _ B T V c a b d ht hv
  exact (sum_formula_iff a).mp (sumFormula_composite c
    ((sum_formula_iff b).mpr ht) ((sum_formula_iff d).mpr hv))

end JointFoundations.FND03.Valued
