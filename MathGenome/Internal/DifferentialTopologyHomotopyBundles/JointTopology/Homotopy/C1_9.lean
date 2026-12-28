import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_4

noncomputable section
universe u
open scoped unitInterval
open P202Specs.Topology
namespace JointTopology.Homotopy.C1_9
open HRel.Spec C1_2.Spec C1_4.Spec Spec
open C1_2 (inc incFormula)
variable {X : Type u} [TopologicalSpace X] {A W : Set X} (h : A ⊆ W) (x : A) (n : ℕ)

def liftA : PointedMap A (inside A W) x (point h x) :=
  ⟨⟨fun a => point h a, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩, rfl⟩

theorem liftBoundary (a : relativePi (n+1) (inside A W) (point h x)) :
    higherInduced n (liftA h x) (boundary n (extend h x (n+1) a)) = boundary n a := by
  obtain ⟨f,rfl⟩ := Quotient.exists_rep a
  rfl

theorem liftIncl (a : HigherPi (n+2) A x) :
    higherInduced (n+1) (incl (inW h x)) (higherInduced (n+1) (incl (point h x)) (higherInduced (n+1) (liftA h x) a))
      = higherInduced (n+1) (incl x) a := by
  obtain ⟨f,rfl⟩ := P202.Topology.cubeClass_surjective a
  rfl

theorem extendInc (a : HigherPi (n+2) W (inW h x)) :
    extend h x (n+1) (inc (n+1) _ (point h x) a) =
      inc (n+1) A x (higherInduced (n+1) (incl (inW h x)) a) := by
  obtain ⟨f,rfl⟩ := P202.Topology.cubeClass_surjective a
  rfl

theorem incMul (G : Group (relativePi (n+1) A x)) (hg : laws G) :
    letI := G
    ∀ a b, inc (n+1) A x (a*b) = inc (n+1) A x a * inc (n+1) A x b := by
  obtain ⟨j,hj⟩ := (C1_2.inclusion X A x).2 n G hg
  rw [← C1_2.incUnique hj]
  exact map_mul j

theorem firstExact (a : relativePi (n+1) (inside A W) (point h x)) :
    a ∈ Set.range (inc (n+1) _ (point h x) ∘ boundary (x := inW h x) (n+1)) ↔
      extend h x (n+1) a = constantClass (n+1) A x := by
  have ex := C1_4.exactGroups X A x (n+1)
  have ew := C1_4.exactGroups W _ (point h x) (n+1)
  constructor
  · rintro ⟨b,rfl⟩
    rw [Function.comp_apply, extendInc, (C1_4.atSubspace _).mp ⟨b,rfl⟩]
    rfl
  intro ha
  have ba : boundary n a = 1 := by
    rw [← liftBoundary h x n a, ha]
    exact map_one (higherInduced n (liftA h x))
  obtain ⟨b,rfl⟩ := ((C1_4.exactGroups W _ (point h x) n).2.2 _ incFormula a).mpr ba
  rw [extendInc] at ha
  obtain ⟨c,hc⟩ := (ex.2.1 _ incFormula _).mpr ha
  -- Subtract the class coming from A before lifting along the boundary.
  let d := higherInduced (n+1) (incl (point h x)) (higherInduced (n+1) (liftA h x) c)
  have hd : higherInduced (n+1) (incl (inW h x)) d =
      higherInduced (n+1) (incl (inW h x)) b := (liftIncl h x n c).trans hc
  have ker : higherInduced (n+1) (incl (inW h x)) (b*d⁻¹) = 1 := by
    rw [map_mul,map_inv,hd,mul_inv_cancel]
  obtain ⟨z,hz⟩ := (C1_4.atSubspace _).mpr ker
  obtain ⟨G,hg,h1,_⟩ := C1_2.groups W _ (point h x) n
  have kd : inc (n+1) _ (point h x) d⁻¹ = constantClass _ _ _ :=
    (ew.2.1 _ incFormula _).mp ⟨(higherInduced (n+1) (liftA h x) c)⁻¹, map_inv _ _⟩
  refine ⟨z, ?_⟩
  rw [Function.comp_apply,hz,incMul _ n G hg,kd,h1,mul_one]

theorem composite (a : relativePi (n+1) (inside A W) (point h x)) :
    enlarge h x (n+1) (extend h x (n+1) a) = constantClass _ _ _ := by
  obtain ⟨f,rfl⟩ := Quotient.exists_rep a
  symm
  apply Quotient.sound
  refine ⟨{
    toFun := fun p => (f.val (p.2.1,p.1*p.2.2)).val
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro p
    rw [zero_mul]
    exact congrArg Subtype.val (f.property.1 _ (Or.inr rfl))
  · intro p
    rw [one_mul]
    rfl
  · intro t
    refine ⟨?_, fun p _ => (f.val (p.1,t*p.2)).property⟩
    rintro ⟨z,s⟩ (hz|hs)
    · exact congrArg Subtype.val (f.property.1 (z,t*s) (Or.inl hz))
    · change s = 0 at hs
      subst s
      exact congrArg Subtype.val (f.property.1 (z,t*0) (Or.inr (mul_zero t)))

theorem matchBoundary (b : relativePi (n+1) A x)
    (hb : enlarge h x (n+1) b = constantClass _ _ _) :
    ∃ a, boundary n (extend h x (n+1) a) = boundary n b := by
  have ker : higherInduced n (incl (point h x)) (higherInduced n (liftA h x)
      (boundary n b)) = 1 := by
    have eq : higherInduced n (incl (point h x)) (higherInduced n (liftA h x)
        (boundary n b)) = boundary n (enlarge h x (n+1) b) := by
      obtain ⟨f,rfl⟩ := Quotient.exists_rep b
      rfl
    rw [eq,hb]
    rfl
  obtain ⟨a,ha⟩ := (C1_4.atSubspace _).mpr ker
  let k : PointedMap (inside A W) A (point h x) x :=
    ⟨⟨fun z => ⟨z.val.val,z.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩,rfl⟩
  have inv (c : HigherPi (n+1) A x) :
      higherInduced n k (higherInduced n (liftA h x) c) = c := by
    obtain ⟨f,rfl⟩ := P202.Topology.cubeClass_surjective c
    rfl
  refine ⟨a, ?_⟩
  rw [← inv (boundary n b), ← ha, ← liftBoundary h x n a, inv]

theorem extendMul (G : Group (relativePi (n+1) (inside A W) (point h x)))
    (D : Group (relativePi (n+1) A x)) (hg : laws G) (hd : laws D) :
    letI := G
    letI := D
    ∀ a b, extend h x (n+1) (a*b) = extend h x (n+1) a * extend h x (n+1) b := by
  obtain ⟨_,_,_,_,_,_,hm⟩ := C1_2.naturality W X _ A (point h x) x
    ⟨Subtype.val,continuous_subtype_val⟩ (fun _ ha => ha) rfl
  exact hm n G D hg hd

theorem enlargeMul (G : Group (relativePi (n+1) A x))
    (D : Group (relativePi (n+1) W (inW h x))) (hg : laws G) (hd : laws D) :
    letI := G
    letI := D
    ∀ a b, enlarge h x (n+1) (a*b) = enlarge h x (n+1) a * enlarge h x (n+1) b := by
  obtain ⟨_,_,_,_,_,_,hm⟩ := C1_2.naturality X X A W x (inW h x)
    (ContinuousMap.id X) (fun _ ha => h ha) rfl
  exact hm n G D hg hd

theorem secondExact (b : relativePi (n+1) A x) :
    b ∈ Set.range (extend h x (n+1)) ↔
      enlarge h x (n+1) b = constantClass _ _ _ := by
  constructor
  · rintro ⟨a,rfl⟩
    exact composite h x n a
  intro hb
  obtain ⟨a,ha⟩ := matchBoundary h x n b hb
  obtain ⟨G,hg,_,_⟩ := C1_2.groups W _ (point h x) n
  obtain ⟨D,hd,_,_,_,_,_,_,_,hm⟩ := C1_2.groups X A x n
  obtain ⟨F,hf,h1,_⟩ := C1_2.groups X W (inW h x) n
  let c := (extend h x (n+1) a)⁻¹ * b
  have eq : extend h x (n+1) a * c = b := mul_inv_cancel_left _ _
  have bc : boundary n c = 1 := by
    apply mul_left_cancel (a := boundary n (extend h x (n+1) a))
    rw [← hm,eq,mul_one,ha]
  obtain ⟨d,hdc⟩ := ((C1_4.exactGroups X A x n).2.2 _ incFormula c).mpr bc
  have ec : enlarge h x (n+1) c = constantClass _ _ _ := by
    have e := congrArg (enlarge h x (n+1)) eq
    rw [enlargeMul h x n D F hd hf, composite, h1, one_mul, hb] at e
    exact e
  have ed : inc (n+1) W (inW h x) d = constantClass _ _ _ := by
    rw [← hdc] at ec
    obtain ⟨f,rfl⟩ := P202.Topology.cubeClass_surjective d
    exact ec
  obtain ⟨z,hz⟩ := ((C1_4.exactGroups X W (inW h x) (n+1)).2.1 _ incFormula d).mpr ed
  refine ⟨a * inc (n+1) _ (point h x) z, ?_⟩
  rw [extendMul h x n G D hg hd,extendInc,hz,hdc,eq]

theorem tripleExact : Spec.tripleExact.{u} := by
  intro X _ A W h x n
  exact ⟨inc (n+1) _ (point h x), incFormula, firstExact h x n, secondExact h x n⟩

end JointTopology.Homotopy.C1_9
