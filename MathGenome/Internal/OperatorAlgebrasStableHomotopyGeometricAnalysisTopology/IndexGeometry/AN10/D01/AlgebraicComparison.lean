import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.AlgebraicComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Basics
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.DeterminantAndSKOne

noncomputable section
namespace IndexGeometry.AN10.D01.AlgebraicComparison
open KTheoryFoundations StableData.Spec StableOperations Groups InvertiblePicture Basics
universe u
set_option maxHeartbeats 1200000
variable {A D : Type u} [CStarAlgebra A] [CStarAlgebra D] {n m : ℕ}

abbrev mat (x : FiniteGL A n) : M A n := CStarMatrix.ofMatrix x.val

lemma unitMat (x : FiniteGL A n) : IsUnit (mat x) :=
  ⟨⟨mat x, mat x⁻¹, x.val_inv, x.inv_val⟩, rfl⟩

lemma matBlock (h : n ≤ m) (x : FiniteGL A n) :
    mat (blockGL h x) = identityPad A h (mat x) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [padB]
  ext i j : 1
  change (blockGL h x).val i j = _
  rw [blockGL_apply]
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;>
    simp [mat, Matrix.one_apply, CStarMatrix.one_apply, (Fin.natAdd_injective _ _).eq_iff]

abbrev laws (A : Type u) [CStarAlgebra A] := Classical.choice (unitaryGroup A)

abbrev picture (A : Type u) [CStarAlgebra A] :=
  transfer (P := fun x => IsUnit x) (fun h => h.2) (ipic (laws A)) upI downI

def finiteClass (A : Type u) [CStarAlgebra A] (n : ℕ) :
    FiniteGL A n →* Multiplicative (K1 A) where
  toFun x := Multiplicative.ofAdd ((picture A).cls (mat x) (unitMat x))
  map_mul' x y := by
    obtain ⟨_,e⟩ := (picture A).prod (unitMat x) (unitMat y)
    exact congrArg Multiplicative.ofAdd e
  map_one' := by
    obtain ⟨_,e⟩ := (picture A).prod (unitMat (1 : FiniteGL A n)) (unitMat 1)
    have a : (picture A).cls (mat (1 : FiniteGL A n)) (unitMat 1) = 0 := by
      apply add_left_cancel (a := (picture A).cls (mat (1 : FiniteGL A n)) (unitMat 1))
      rw [add_zero, ← e]
      simp [show mat (1 : FiniteGL A n) = 1 from rfl]
    exact congrArg Multiplicative.ofAdd a

lemma compatible (h : n ≤ m) (x : FiniteGL A n) :
    finiteClass A m (blockGL h x) = finiteClass A n x := by
  apply congrArg Multiplicative.ofAdd
  apply ((picture A).eq_iff (unitMat (blockGL h x)) (unitMat x)).mpr
  refine ⟨m,le_rfl,h,?_⟩
  have e : identityPad A (le_refl m) (mat (blockGL h x)) = mat (blockGL h x) := by
    rw [← matBlock]
    exact congrArg mat (StableGL.ofFinite_injective m (StableGL.ofFinite_blockGL _ _))
  rw [e, ← matBlock h]
  exact ⟨fun _ => _,continuous_const,rfl,rfl,fun _ => unitMat _⟩

def compareK (A : Type u) [CStarAlgebra A] : KOne A →* Multiplicative (K1 A) :=
  Abelianization.lift (StableGL.lift (finiteClass A) compatible)

lemma onto (A : Type u) [CStarAlgebra A] : Function.Surjective (compareK A) := by
  intro z
  obtain ⟨n,x,h,e⟩ := (picture A).onto z.toAdd
  obtain ⟨x,rfl⟩ := h
  let y : FiniteGL A n := ⟨CStarMatrix.ofMatrix.symm x.val,
    CStarMatrix.ofMatrix.symm x.inv,x.val_inv,x.inv_val⟩
  exact ⟨KOne.of (StableGL.ofFinite n y),congrArg Multiplicative.ofAdd e⟩

lemma ampI (f : A →⋆ₙₐ[ℂ] D) {x : AugMat A n} (h : I x) :
    I (amp (unitMap f) x) := by
  refine ⟨?_,(epsAmp f x).trans h.2⟩
  obtain ⟨u,rfl⟩ := h.1
  refine ⟨⟨_,amp (unitMap f) u.inv,?_,?_⟩,rfl⟩
  · rw [← map_mul,u.val_inv,ampOne]
  · rw [← map_mul,u.inv_val,ampOne]

lemma ampDown (f : A →⋆ₐ[ℂ] D) (x : AugMat A n) :
    down (amp (unitMap f.toNonUnitalStarAlgHom) x) =
      amp f.toNonUnitalStarAlgHom (down x) := by
  ext i j : 1
  change (coord D (Unitization.starMap f.toNonUnitalStarAlgHom (x i j))).1 =
    f (coord A (x i j)).1
  rw [coord_apply,coord_apply]
  simp [Unitization.starMap_apply, map_smul]
  change (0 : D) + f (x i j).snd + (x i j).fst • (1 : D) = _
  rw [zero_add]

lemma naturalFinite (f : A →⋆ₐ[ℂ] D) (x : FiniteGL A n) :
    (finiteClass D n (FiniteGL.map f.toRingHom n x)).toAdd =
      kOne f.toNonUnitalStarAlgHom (finiteClass A n x).toAdd := by
  let g := f.toNonUnitalStarAlgHom
  have a := upI (unitMat x)
  have b := upI (unitMat (FiniteGL.map f.toRingHom n x))
  have e : amp (unitMap g) (up (mat x)) = up (mat (FiniteGL.map f.toRingHom n x)) := by
    apply split_ext
    · rw [ampDown f,du,du]
      rfl
    · rw [epsAmp,eu,eu]
  apply via (laws D) b (ampU g (pr a))
  obtain ⟨p,c,r,s,h⟩ := deform a
  exact ⟨fun t => amp (unitMap g) (p t), (map_continuous _).comp c,
    (congrArg (amp (unitMap g)) r).trans e,congrArg (amp (unitMap g)) s,fun t => ampI g (h t)⟩

theorem comparison : Spec.comparison.{u} := by
  refine ⟨unitaryGroup,compareK,fun f => kOne f.toNonUnitalStarAlgHom,onto,?_,?_⟩
  · intro A D _ _ f n x hx
    exact ⟨ampU f.toNonUnitalStarAlgHom hx,rfl⟩
  · intro A D _ _ f x
    obtain ⟨y,rfl⟩ := Quotient.exists_rep x
    change (compareK D (KOne.map f.toRingHom (KOne.of y))).toAdd =
      kOne f.toNonUnitalStarAlgHom (compareK A (KOne.of y)).toAdd
    obtain ⟨n,z,rfl⟩ := StableGL.exists_ofFinite y
    rw [KOne.map_ofFinite]
    exact naturalFinite f z

open scoped ComplexOrder
lemma scalarZero (z : K1 ℂ) : z = 0 := by
  obtain ⟨⟨n,x,h⟩,rfl⟩ := Quot.exists_rep z
  obtain ⟨p,c,r,s,b⟩ := ProjectionNormal.stabilizer (C:=M ℂ n) (w:=down x) (p:=0)
    (Matrix.finite_spectrum (CStarMatrix.ofMatrix.symm (down x))) (downR h)
    (star_zero _) (by simp)
  refine Eq.trans (Eq.symm (ucPath (x:=(1 : AugMat ℂ n)) rel_one h ?_)) ucZero
  exact ⟨_,cup.comp c,(congrArg up r).trans u1,(congrArg up s).trans (ud h.2),
    fun t => upR (b t).1⟩

theorem scalarKernel : Spec.scalarKernel := by
  refine ⟨unitaryGroup,?_⟩
  intro q
  obtain ⟨x,h⟩ := KOne.det_surjective ℂ (-1)
  refine ⟨x,?_,congrArg Multiplicative.ofAdd (scalarZero (q x).toAdd)⟩
  intro e
  rw [e,map_one] at h
  have a : (1 : ℂ) = -1 := congrArg Units.val h
  norm_num at a

end IndexGeometry.AN10.D01.AlgebraicComparison
