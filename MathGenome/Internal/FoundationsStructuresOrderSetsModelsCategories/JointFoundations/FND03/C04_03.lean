import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C04_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.QE
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RingTranslation

open FirstOrder FirstOrder.Language FirstOrder.Ring Polynomial
universe w
namespace JointFoundations.FND03

theorem acfComplete : ∀ p : ℕ, p.Prime ∨ p = 0 → Complete (Theory.ACF p) :=
  fun _ hp => FirstOrder.Field.ACF_isComplete hp

variable {M N K : Type} [Field M] [Field N] [Field K] {n : ℕ}

private theorem matchZeros [Algebra K M] [Algebra K N] [IsAlgClosed N]
    (b : M) (s : Set K[X]) (hs : s.Finite) :
    ∃ c : N, ∀ p ∈ s, aeval b p = 0 ↔ aeval c p = 0 := by
  by_cases hb : IsAlgebraic K b
  · have hi := hb.isIntegral
    have hir := minpoly.irreducible hi
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_aeval_eq_zero N (minpoly K b)
      (ne_of_gt (degree_pos_of_irreducible hir))
    refine ⟨c, fun p _ => ?_⟩
    rw [← minpoly.dvd_iff, ← minpoly.dvd_iff,
      minpoly.eq_of_irreducible_of_monic hir hc (minpoly.monic hi)]
  · have hf := hs.biUnion (fun p _ => p.rootSet_finite N)
    obtain ⟨c,hc⟩ := hf.exists_notMem
    refine ⟨c, fun p hp => ?_⟩
    by_cases h : p = 0
    · simp [h]
    exact iff_of_false (fun e => hb ⟨p,h,e⟩) (fun e =>
      hc (Set.mem_biUnion hp (mem_rootSet.mpr ⟨h,e⟩)))

variable [CompatibleRing M] [CompatibleRing N]

private theorem commonField (x : Fin n → M) (y : Fin n → N)
    (h : SameQF (L := Language.ring) x y) :
    ∃ (K : Type) (_ : Field K) (f : K →+* M) (g : K →+* N) (a : Fin n → K),
      f ∘ a = x ∧ g ∘ a = y := by
  let u := FreeCommRing.lift x
  let v := FreeCommRing.lift y
  have he : RingHom.ker u = RingHom.ker v := by
    ext p
    simp only [RingHom.mem_ker]
    simpa only [Formula.realize_equal, realize_termOfFreeCommRing, realize_zero] using
      h ((termOfFreeCommRing p).equal 0) (BoundedFormula.IsAtomic.equal _ _).isQF
  let R := FreeCommRing (Fin n) ⧸ RingHom.ker u
  have : (RingHom.ker u).IsPrime := RingHom.ker_isPrime u
  have H : ∀ p ∈ RingHom.ker u, v p = 0 := fun p hp =>
    RingHom.mem_ker.mp (he ▸ hp)
  have hg := RingHom.lift_injective_of_ker_le_ideal _ H he.ge
  refine ⟨FractionRing R, inferInstance, IsFractionRing.lift u.kerLift_injective,
    IsFractionRing.lift hg, fun i => algebraMap R (FractionRing R)
      (Ideal.Quotient.mk _ (FreeCommRing.of i)), ?_, ?_⟩
  · funext i
    rw [Function.comp_apply, IsFractionRing.lift_algebraMap, RingHom.kerLift_mk]
    exact FreeCommRing.lift_of x i
  · funext i
    rw [Function.comp_apply, IsFractionRing.lift_algebraMap, Ideal.Quotient.lift_mk]
    exact FreeCommRing.lift_of y i

section
variable [Algebra K M] [Algebra K N]

noncomputable local instance polyStructure : CompatibleRing K[X] := compatibleRingOfRing _

private theorem termEval (a : Fin n → K) (b : M)
    (t : Language.ring.Term (Fin (n+1) ⊕ Fin 0)) :
    t.realize (Sum.elim (Fin.snoc (algebraMap K M ∘ a) b) default) =
      aeval b (t.realize (Sum.elim (Fin.snoc (C ∘ a) X) default)) := by
  let f : Language.ring.Hom K[X] M :=
    { toFun := aeval b
      map_fun' := fun {_} r => by cases r <;> simp
      map_rel' := fun {_} r => by cases r }
  have hf : f ∘ Sum.elim (Fin.snoc (C ∘ a) X) (default : Fin 0 → K[X]) =
      Sum.elim (Fin.snoc (algebraMap K M ∘ a) b) (default : Fin 0 → M) := by
    rw [Sum.comp_elim, Fin.comp_snoc]
    have e : f ∘ (C ∘ a) = algebraMap K M ∘ a := by
      funext i
      exact aeval_C _ _
    rw [e, show f X = b from aeval_X _, Subsingleton.elim (f ∘ (default : Fin 0 → K[X])) default]
  rw [← hf, HomClass.realize_term]
  rfl

private theorem atomPoly (a : Fin n → K) (q : TupleFormula Language.ring (n+1))
    (hq : q.IsAtomic) :
    ∃ p : K[X], ∀ (b : M) (c : N), (aeval b p = 0 ↔ aeval c p = 0) →
      (q.Realize (Fin.snoc (algebraMap K M ∘ a) b) ↔
       q.Realize (Fin.snoc (algebraMap K N ∘ a) c)) := by
  cases hq with
  | rel r => cases r
  | equal t u =>
    let v := Sum.elim (Fin.snoc (C ∘ a) X) (default : Fin 0 → K[X])
    refine ⟨t.realize v - u.realize v, fun b c h => ?_⟩
    simp only [Formula.Realize, BoundedFormula.realize_bdEqual, termEval]
    simpa only [map_sub, sub_eq_zero] using h

private theorem literalPoly (a : Fin n → K) (q : TupleFormula Language.ring (n+1))
    (hq : IsLiteral q) :
    ∃ p : K[X], ∀ (b : M) (c : N), (aeval b p = 0 ↔ aeval c p = 0) →
      (q.Realize (Fin.snoc (algebraMap K M ∘ a) b) ↔
       q.Realize (Fin.snoc (algebraMap K N ∘ a) c)) := by
  rcases hq with h | ⟨r,hr,rfl⟩
  · exact atomPoly a q h
  obtain ⟨p,hp⟩ := atomPoly (M := M) (N := N) a r hr
  exact ⟨p, fun b c h => not_congr (hp b c h)⟩
end

private theorem sendWitness [IsAlgClosed N] (x : Fin n → M) (y : Fin n → N)
    (h : SameQF (L := Language.ring) x y)
    (s : List (TupleFormula Language.ring (n+1))) (hs : ∀ p ∈ s, IsLiteral p)
    (hb : ∃ b : M, ∀ p ∈ s, p.Realize (Fin.snoc x b)) :
    ∃ c : N, ∀ p ∈ s, p.Realize (Fin.snoc y c) := by
  classical
  obtain ⟨K, k, f, g, a, rfl, rfl⟩ := commonField x y h
  let := f.toAlgebra
  let := g.toAlgebra
  obtain ⟨b,hb⟩ := hb
  let S := {p // p ∈ s}
  have : Finite S := (List.finite_toSet s).to_subtype
  choose P hP using fun q : S => literalPoly (M := M) (N := N) a q.val (hs _ q.property)
  obtain ⟨c,hc⟩ := matchZeros (N := N) b (Set.range P) (Set.finite_range P)
  refine ⟨c, fun q hq => ?_⟩
  exact (hP ⟨q,hq⟩ b c (hc _ (Set.mem_range_self _))).mp (hb q hq)

open FirstOrder.Field

private theorem closedOfModel [M ⊨ acf] : IsAlgClosed M := by
  have : M ⊨ Theory.ACF (ringChar M) :=
    Theory.model_union_iff.mpr ⟨inferInstance,
      Theory.Model.mono (inferInstance : M ⊨ acf) Set.subset_union_right⟩
  exact isAlgClosed_of_model_ACF (ringChar M) M

theorem acfQE : EliminatesQuantifiers acf := by
  apply qeOfLiterals
  intro M N n x y h s hs
  have : M ⊨ Theory.field := Theory.Model.mono (inferInstance : M ⊨ acf) Set.subset_union_left
  have : N ⊨ Theory.field := Theory.Model.mono (inferInstance : N ⊨ acf) Set.subset_union_left
  let := fieldOfModelField M
  let := fieldOfModelField N
  let := compatibleRingOfModelField M
  let := compatibleRingOfModelField N
  have : IsAlgClosed M := closedOfModel
  have : IsAlgClosed N := closedOfModel
  exact ⟨sendWitness x y h s hs, sendWitness y x (fun p hp => (h p hp).symm) s hs⟩

theorem acfModelComplete : ModelComplete.{0,0,w} acf := modelCompleteOfQE acfQE

end JointFoundations.FND03
