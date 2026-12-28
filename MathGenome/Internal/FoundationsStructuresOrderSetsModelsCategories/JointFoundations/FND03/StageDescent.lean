import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LiftResidue
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.StageDescent

noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField Polynomial
open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy
open private reduction from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LiftResidue
local notation "ρ" => IsLocalRing.residue
set_option linter.style.haveILetI false
set_option maxHeartbeats 900000
universe u v w
variable {K : Type u} [Field K] {E : Type v} [Field E] {M : Type w} [Field M]
  {A : ValuationSubring K} {B : ValuationSubring E} {C : ValuationSubring M}

private theorem sep_transfer {f : K →+* E} {g : E →+* M}
    (i : IsValuedEmbedding A B f) (j : IsValuedEmbedding B C g)
    (k : IsValuedEmbedding A C (g.comp f)) (a : Residue B) :
    letI := (residueMap i).toAlgebra
    letI := (residueMap k).toAlgebra
    IsSeparable (Residue A) (residueMap j a) ↔ IsSeparable (Residue A) a := by
  letI := (residueMap i).toAlgebra
  letI := (residueMap k).toAlgebra
  let F : Residue B →ₐ[Residue A] Residue C :=
    { residueMap j with
      commutes' := fun x => DFunLike.congr_fun (side_comp i j k).2.symm x }
  change (minpoly (Residue A) (F a)).Separable ↔ _
  rw [minpoly.algHom_eq F F.injective]
  rfl

private theorem index_iff [Algebra K E] (i : IsValuedEmbedding A B (algebraMap K E)) :
    ramificationIndex i = 1 ↔ Function.Surjective (valueMap i) := by
  rw [ramificationIndex, AddSubgroup.index_eq_one, AddMonoidHom.range_eq_top]
  rfl

private theorem descend_root [Algebra E M] (j : IsValuedEmbedding B C (algebraMap E M))
    (hb : Henselian B) (sur : Function.Surjective (residueMap j)) (q : B[X]) (x : C)
    (hx : (q.map (integralMap j)).eval x = 0)
    (hd : (derivative ((q.map (integralMap j)).map (ρ C))).eval (ρ C x) ≠ 0) :
    ∃ y : E, algebraMap E M y = x.val := by
  obtain ⟨a,ha⟩ := sur (ρ C x)
  have hr : ((q.map (integralMap j)).map (ρ C)).eval (ρ C x) = 0 := by
    rw [eval_map, eval₂_at_apply, hx, map_zero]
  have hd' := hd
  rw [reduction, ← ha, eval_map, eval₂_at_apply, map_eq_zero] at hr
  rw [reduction, derivative_map, ← ha, eval_map, eval₂_at_apply, ne_eq, map_eq_zero] at hd'
  obtain ⟨y,hy,ey⟩ := hb _ _ hr hd'
  have e : x = integralMap j y := simple_lift_unique _ hx
    (by rw [eval_map, eval₂_at_apply, ey, map_zero])
    (by rw [← IsLocalRing.ResidueField.map_residue, hy]; exact ha.symm) hd
  exact ⟨y.val, congrArg Subtype.val e.symm⟩

private theorem finite_generator [Algebra K E] [FiniteDimensional K E]
    (i : IsValuedEmbedding A B (algebraMap K E)) (hb : Henselian B)
    (he : DegreeEquality i) (hv : Function.Surjective (valueMap i))
    (hs : letI := (residueMap i).toAlgebra
          Algebra.IsSeparable (Residue A) (Residue B)) :
    ∃ (p : A[X]) (x : B), K⟮(x : E)⟯ = ⊤ ∧
      (p.map (integralMap i)).eval x = 0 ∧
      (derivative ((p.map (integralMap i)).map (ρ B))).eval (ρ B x) ≠ 0 := by
  letI := (residueMap i).toAlgebra
  haveI : Algebra.IsSeparable (Residue A) (Residue B) := hs
  haveI : FiniteDimensional (Residue A) (Residue B) :=
    (fundamental_inequality i inferInstance).2.1
  obtain ⟨a,ha⟩ := Field.exists_primitive_element (Residue A) (Residue B)
  have sa := Algebra.IsSeparable.isSeparable (Residue A) a
  obtain ⟨p,_,ep,x,ex,hx,hu⟩ := lift_minimal_residue i a hb sa
  refine ⟨p,x,?_,hx,?_⟩
  · apply eq_of_le_of_finrank_eq le_top
    unfold DegreeEquality at he
    rw [(index_iff i).mpr hv, one_mul] at he
    rw [IntermediateField.finrank_top', hu.2.1, ex, he]
    exact (Field.primitive_element_iff_minpoly_natDegree_eq _ a).mp ha
  · rw [reduction, ep, derivative_map, ex, eval_map]
    exact Polynomial.Separable.aeval_derivative_ne_zero sa (minpoly.aeval _ _)

theorem stage_descent : Laws.stage_descent.{u,v} := by
  intro K _ E _ M _ _ _ _ _ A B C i j ha hd stages hfin imm
  haveI alg : Algebra.IsAlgebraic K E := by
    constructor
    intro z
    obtain ⟨S,hz,hS,_⟩ := stages z
    exact ((IsIntegral.of_finite K (⟨z,hz⟩ : S)).map S.val).isAlgebraic
  have vs : Function.Surjective (valueMap i) := by
    intro b
    obtain ⟨z,rfl⟩ := finiteValue_surjective B b
    obtain ⟨S,hz,_,s,hs,_⟩ := stages z.val
    let D := B.comap S.val.toRingHom
    have t : IsValuedEmbedding D B S.val.toRingHom := extends_iff_comap.mpr rfl
    let y : Sˣ := Units.mk0 ⟨z.val,hz⟩ (fun e => z.ne_zero (congrArg Subtype.val e))
    obtain ⟨a,ea⟩ := (index_iff s).mp hs (finiteValue D y)
    refine ⟨a,?_⟩
    refine (congrFun (side_comp s t i).1 a).trans ?_
    rw [Function.comp_apply, ea, valueMap_finiteValue]
    exact congrArg (finiteValue B) (Units.ext rfl)
  have rs : letI := (residueMap i).toAlgebra
            ∀ a : Residue B, IsSeparable (Residue A) a := by
    letI := (residueMap i).toAlgebra
    intro a
    obtain ⟨z,rfl⟩ := IsLocalRing.residue_surjective a
    obtain ⟨S,hz,_,s,_,hs⟩ := stages z.val
    let D := B.comap S.val.toRingHom
    have t : IsValuedEmbedding D B S.val.toRingHom := extends_iff_comap.mpr rfl
    let y : D := ⟨⟨z.val,hz⟩,z.property⟩
    letI := (residueMap s).toAlgebra
    haveI : Algebra.IsSeparable (Residue A) (Residue D) := hs
    exact (sep_transfer s t i (ρ D y)).mpr (Algebra.IsSeparable.isSeparable _ _)
  letI : Algebra K M := ((algebraMap E M).comp (algebraMap K E)).toAlgebra
  letI : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.IsAlgebraic K M := Algebra.IsAlgebraic.trans K E M
  have k : IsValuedEmbedding A C (algebraMap K M) := embedding_comp i j
  have vc : Function.Surjective (valueMap k) := by
    exact (side_comp i j k).1.symm ▸ imm.1.comp vs
  letI := (residueMap k).toAlgebra
  have rc : ∀ c : Residue C, IsSeparable (Residue A) c := by
    intro c
    obtain ⟨b,rfl⟩ := imm.2 c
    exact (sep_transfer i j k b).mpr (rs b)
  intro m
  let S := K⟮m⟯
  haveI : FiniteDimensional K S := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral m)
  let D := C.comap S.val.toRingHom
  have s : IsValuedEmbedding A D (algebraMap K S) := restrict_extension k S
  have t : IsValuedEmbedding D C S.val.toRingHom := extends_iff_comap.mpr rfl
  have vd : Function.Surjective (valueMap s) := by
    intro d
    obtain ⟨a,ea⟩ := vc (valueMap t d)
    exact ⟨a,(side_embeddings t).1 ((congrFun (side_comp s t k).1 a).symm.trans ea)⟩
  letI := (residueMap s).toAlgebra
  have rd : Algebra.IsSeparable (Residue A) (Residue D) :=
    ⟨fun d => (sep_transfer s t k d).mp (rc _)⟩
  obtain ⟨p,x,gen,hx,dx⟩ := finite_generator s (henselian_algebraic ha s)
    (hd S D s inferInstance) vd rd
  let q := p.map (integralMap i)
  have eq : q.map (integralMap j) = (p.map (integralMap s)).map (integralMap t) := by
    unfold q
    rw [Polynomial.map_map, Polynomial.map_map]
    rfl
  obtain ⟨y,hy⟩ := descend_root j (henselian_algebraic ha i) imm.2 q (integralMap t x)
    (by rw [eq, eval_map, eval₂_at_apply, hx, map_zero])
    (by
      rw [eq, derivative_map, eval_map, eval₂_at_apply, derivative_map, eval_map, eval₂_at_apply]
      rw [derivative_map, eval_map, eval₂_at_apply] at dx
      exact (_root_.map_ne_zero (residueMap t)).mpr dx)
  let F := IsScalarTower.toAlgHom K E M
  have le : K⟮(x : S)⟯ ≤ F.fieldRange.comap S.val :=
    adjoin_simple_le_iff.mpr ⟨y,hy⟩
  rw [gen] at le
  exact le (show AdjoinSimple.gen K m ∈ (⊤ : IntermediateField K S) from trivial)

end JointFoundations.FND03.Valued
