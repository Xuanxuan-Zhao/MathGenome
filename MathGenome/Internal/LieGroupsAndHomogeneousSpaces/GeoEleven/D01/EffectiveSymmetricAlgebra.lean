import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GenomeCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.EffectiveSymmetricAlgebra

open scoped ContDiff Manifold
open Specs.GeoEleven.EffectiveSymmetricAlgebra
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs
open P202.Geometry.CurvatureAlgebra (fieldLift fieldLift_value)

namespace GeoEleven.EffectiveSymmetricAlgebra

noncomputable section

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (R : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V)

private theorem curvature_mem (x y : V) : R x y ∈ curvatureSpan R :=
  Submodule.subset_span ⟨(x, y), rfl⟩

private theorem derives_of_mem
    (hR : ∀ a b x y, ⁅R a b, R x y⁆ = R (R a b x) y + R x (R a b y))
    {A : Module.End ℝ V} (hA : A ∈ curvatureSpan R) (x y : V) :
    ⁅A, R x y⁆ = R (A x) y + R x (A y) := by
  induction hA using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨⟨a,b⟩, rfl⟩ := hm
    exact hR a b x y
  | zero => simp
  | add A B _ _ hA hB =>
    simp only [add_lie, hA, hB, LinearMap.add_apply, map_add]
    abel
  | smul s A _ hA =>
    simp only [smul_lie, hA, LinearMap.smul_apply, map_smul, smul_add]

private def isotropy
    (hR : ∀ a b x y, ⁅R a b, R x y⁆ = R (R a b x) y + R x (R a b y)) :
    LieSubalgebra ℝ (Module.End ℝ V) where
  toSubmodule := curvatureSpan R
  lie_mem' {A B} hA hB := by
    change ⁅A, B⁆ ∈ curvatureSpan R
    induction hB using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨⟨x,y⟩, rfl⟩ := hm
      rw [derives_of_mem R hR hA]
      exact (curvatureSpan R).add_mem (curvature_mem R _ _) (curvature_mem R _ _)
    | zero => simp
    | add B D _ _ hB hD => rw [lie_add]; exact (curvatureSpan R).add_mem hB hD
    | smul s B _ hB => rw [lie_smul]; exact (curvatureSpan R).smul_mem s hB

private def bracket
    {K : LieSubalgebra ℝ (Module.End ℝ V)} (hK : K.toSubmodule = curvatureSpan R)
    (u v : K × V) : K × V :=
  (⟨⁅u.1.val, v.1.val⁆ - R u.2 v.2, K.toSubmodule.sub_mem
      (K.lie_mem' u.1.property v.1.property) (by rw [hK]; exact curvature_mem R _ _)⟩,
    u.1.val v.2 - v.1.val u.2)

private def bilinearBracket
    {K : LieSubalgebra ℝ (Module.End ℝ V)} (hK : K.toSubmodule = curvatureSpan R) :
    (K × V) →ₗ[ℝ] (K × V) →ₗ[ℝ] (K × V) where
  toFun u :=
    { toFun := bracket R hK u
      map_add' v w := by
        apply Prod.ext
        · apply Subtype.ext
          change ⁅u.1.val, v.1.val + w.1.val⁆ - R u.2 (v.2 + w.2) =
            (⁅u.1.val, v.1.val⁆ - R u.2 v.2) + (⁅u.1.val, w.1.val⁆ - R u.2 w.2)
          rw [lie_add, map_add]
          abel
        · change u.1.val (v.2 + w.2) - (v.1.val + w.1.val) u.2 =
            (u.1.val v.2 - v.1.val u.2) + (u.1.val w.2 - w.1.val u.2)
          simp only [map_add, LinearMap.add_apply]
          abel
      map_smul' s v := by
        apply Prod.ext
        · apply Subtype.ext
          change ⁅u.1.val, s • v.1.val⁆ - R u.2 (s • v.2) =
            s • (⁅u.1.val, v.1.val⁆ - R u.2 v.2)
          rw [lie_smul, map_smul, smul_sub]
        · change u.1.val (s • v.2) - (s • v.1.val) u.2 = s • (u.1.val v.2 - v.1.val u.2)
          simp only [map_smul, LinearMap.smul_apply, smul_sub] }
  map_add' u v := by
    apply LinearMap.ext
    intro w
    apply Prod.ext
    · apply Subtype.ext
      change ⁅u.1.val + v.1.val, w.1.val⁆ - R (u.2 + v.2) w.2 =
        (⁅u.1.val, w.1.val⁆ - R u.2 w.2) + (⁅v.1.val, w.1.val⁆ - R v.2 w.2)
      simp only [add_lie, map_add, LinearMap.add_apply]
      abel
    · change (u.1.val + v.1.val) w.2 - w.1.val (u.2 + v.2) =
        (u.1.val w.2 - w.1.val u.2) + (v.1.val w.2 - w.1.val v.2)
      simp only [LinearMap.add_apply, map_add]
      abel
  map_smul' s u := by
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · apply Subtype.ext
      change ⁅s • u.1.val, v.1.val⁆ - R (s • u.2) v.2 =
        s • (⁅u.1.val, v.1.val⁆ - R u.2 v.2)
      simp only [smul_lie, map_smul, LinearMap.smul_apply, smul_sub]
    · change (s • u.1.val) v.2 - v.1.val (s • u.2) = s • (u.1.val v.2 - v.1.val u.2)
      simp only [LinearMap.smul_apply, map_smul, smul_sub]

private theorem cyclic_jacobi
    {K : LieSubalgebra ℝ (Module.End ℝ V)} (hK : K.toSubmodule = curvatureSpan R)
    (hd : ∀ (A : K) (x y : V), ⁅A.val, R x y⁆ = R (A.val x) y + R x (A.val y))
    (ha : ∀ x y, R x y = -R y x)
    (hb : ∀ x y z, R x y z + R y z x + R z x y = 0)
    (u v w : K × V) :
    bracket R hK u (bracket R hK v w) + bracket R hK v (bracket R hK w u) +
      bracket R hK w (bracket R hK u v) = 0 := by
  rcases u with ⟨A,x⟩
  rcases v with ⟨B,y⟩
  rcases w with ⟨D,z⟩
  apply Prod.ext
  · apply Subtype.ext
    change (⁅A.val, ⁅B.val, D.val⁆ - R y z⁆ - R x (B.val z - D.val y)) +
      (⁅B.val, ⁅D.val, A.val⁆ - R z x⁆ - R y (D.val x - A.val z)) +
      (⁅D.val, ⁅A.val, B.val⁆ - R x y⁆ - R z (A.val y - B.val x)) = 0
    calc
      _ = ⁅A.val, ⁅B.val, D.val⁆⁆ + ⁅B.val, ⁅D.val, A.val⁆⁆ + ⁅D.val, ⁅A.val, B.val⁆⁆ := by
        simp only [lie_sub, hd, map_sub]
        rw [ha (A.val y) z, ha (B.val z) x, ha (D.val x) y]
        abel
      _ = 0 := lie_jacobi _ _ _
  · change (A.val (B.val z - D.val y) - (⁅B.val, D.val⁆ - R y z) x) +
      (B.val (D.val x - A.val z) - (⁅D.val, A.val⁆ - R z x) y) +
      (D.val (A.val y - B.val x) - (⁅A.val, B.val⁆ - R x y) z) = 0
    calc
      _ = R x y z + R y z x + R z x y := by
        simp only [map_sub, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply]
        abel
      _ = 0 := hb _ _ _

private def algebraModel (g : V → V → ℝ)
    (hg : ∀ A ∈ curvatureSpan R, ∀ x y, g (A x) y = -g x (A y))
    (hd : ∀ a b x y, ⁅R a b, R x y⁆ = R (R a b x) y + R x (R a b y))
    (ha : ∀ x, R x x = 0)
    (hb : ∀ x y z, R x y z + R y z x + R z x y = 0) : Model R g := by
  let K := isotropy R hd
  let B := bilinearBracket R (K := K) rfl
  have halt (u : K × V) : B u u = 0 := by
    apply Prod.ext
    · apply Subtype.ext
      change ⁅u.1.val, u.1.val⁆ - R u.2 u.2 = 0
      rw [lie_self, ha, sub_zero]
    · exact sub_self _
  have hs (u v : K × V) : B u v = -B v u := by
    have h := halt (u + v)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hr (x y : V) : R x y = -R y x := by
    have h := ha (x + y)
    simp only [map_add, LinearMap.add_apply, ha, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hder (A : K) := fun x y ↦ derives_of_mem R hd A.property x y
  refine ⟨K, rfl, fun A ↦ hg A.val A.property, hder, B, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    halt, ?_, ?_, ?_⟩
  · intro u v w
    have h : B u (B v w) + B v (B w u) + B w (B u v) = 0 :=
      cyclic_jacobi R rfl hder hr hb u v w
    rw [hs w u, map_neg, hs w (B u v)] at h
    calc
      B u (B v w) = (B u (B v w) + -B v (B u w) + -B (B u v) w) +
          (B (B u v) w + B v (B u w)) := by abel
      _ = _ := by rw [h, zero_add]
  · intro u v
    apply Prod.ext
    · apply Subtype.ext
      change ⁅u.1.val, v.1.val⁆ - R (-u.2) (-v.2) = ⁅u.1.val, v.1.val⁆ - R u.2 v.2
      simp only [map_neg, LinearMap.neg_apply, neg_neg]
    · change u.1.val (-v.2) - v.1.val (-u.2) = -(u.1.val v.2 - v.1.val u.2)
      simp only [map_neg]
      abel
  · intro A hA
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    specialize hA x
    change A.val x - (0 : Module.End ℝ V) 0 = 0 at hA
    simpa using hA

end Algebra

section Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "Fields" => SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)

set_option backward.isDefEq.respectTransparency false in
private def fieldTensor (R : CurvatureTensorData (M := M) 𝓘(ℝ, E)) :
    Fields →ₗ[ℝ] Fields →ₗ[ℝ] Module.End ℝ Fields := by
  refine
    { toFun := fun x ↦
        { toFun := fun y ↦
            { toFun := curvatureFieldValue R x y
              map_add' := ?_
              map_smul' := ?_ }
          map_add' := ?_
          map_smul' := ?_ }
      map_add' := ?_
      map_smul' := ?_ }
  all_goals
    intros
    repeat' (apply LinearMap.ext; intro)
    apply ContMDiffSection.ext
    intro p
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.smul_apply,
      curvatureFieldValue, ContMDiffSection.coeFn_mk, ContMDiffSection.coe_add,
      ContMDiffSection.coe_smul, Pi.add_apply, Pi.smul_apply, map_add, map_smul, RingHom.id_apply]

/-- Taking the curvature commutator of three covariant derivative operators
that preserve a tensor again gives an operator preserving that tensor. -/
private theorem curvature_on_parallel_fields
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    (R : CurvatureTensorData (M := M) 𝓘(ℝ, E))
    (h : HasParallelCurvatureValue C R) (U V X Y Z : Fields) :
    affineCurvatureValue C U V (curvatureFieldValue R X Y Z) =
      curvatureFieldValue R (affineCurvatureValue C U V X) Y Z +
      curvatureFieldValue R X (affineCurvatureValue C U V Y) Z +
      curvatureFieldValue R X Y (affineCurvatureValue C U V Z) := by
  let T := fieldTensor R
  have rule (W x y z : Fields) :
      C.cov W (T x y z) =
        T (C.cov W x) y z + T x (C.cov W y) z + T x y (C.cov W z) :=
    by
      have he := sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp (sub_eq_zero.mp (h W x y z)))
      change C.cov W (T x y z) = _ at he
      calc
        _ = T x y (C.cov W z) + T x (C.cov W y) z + T (C.cov W x) y z := he
        _ = _ := by abel
  change affineCurvatureValue C U V (T X Y Z) =
    T (affineCurvatureValue C U V X) Y Z +
    T X (affineCurvatureValue C U V Y) Z + T X Y (affineCurvatureValue C U V Z)
  simp only [affineCurvatureValue, rule, map_add, map_sub, LinearMap.sub_apply]
  abel

end Geometry

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Parallel Levi-Civita curvature yields the effective symmetric Lie algebra at each point. -/
theorem construction : constructionType := by
  intro E M _ _ _ _ _ _ _ _ g C R hC hR hpar p
  obtain ⟨a⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) a
  obtain ⟨L, F, D, e, _, hF, _, _, _, H⟩ := GenomeCurvature.comparison a S hS
  obtain ⟨R', laws⟩ := H g C hC
  have heq := laws.unique R hR
  subst R'
  have lift (x : TangentSpace 𝓘(ℝ, E) p) : ∃ X : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E), X p = x := by
    refine ⟨F.symm (fieldLift p (L p x)), (L p).injective ?_⟩
    rw [← hF, F.apply_symm_apply, fieldLift_value]
  have skewSpan (A) (hA : A ∈ curvatureSpan (R.val p)) (x y : TangentSpace 𝓘(ℝ, E) p) :
      g.inner p (A x) y = -g.inner p x (A y) := by
    induction hA using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨⟨u,v⟩, rfl⟩ := hm
      exact laws.skewAdjoint p u v x y
    | zero => simp
    | add A B _ _ hA hB =>
      simp only [LinearMap.add_apply, map_add, add_apply, hA, hB, neg_add]
    | smul s A _ hA =>
      simp only [LinearMap.smul_apply, map_smul, smul_apply, hA, smul_neg]
  have alternating (x : TangentSpace 𝓘(ℝ, E) p) : R.val p x x = 0 := by
    apply LinearMap.ext
    intro z
    obtain ⟨X, hx⟩ := lift x
    obtain ⟨Z, hz⟩ := lift z
    have hXX : smoothFieldBracketValue X X = 0 := by
      apply ContMDiffSection.ext
      intro q
      exact congrFun (VectorField.mlieBracket_self (I := 𝓘(ℝ, E)) (V := ⇑X)) q
    rw [← hx, ← hz, hR]
    simp [affineCurvatureValue, hXX]
  have derives (a b x y : TangentSpace 𝓘(ℝ, E) p) :
      ⁅R.val p a b, R.val p x y⁆ = R.val p (R.val p a b x) y + R.val p x (R.val p a b y) := by
    apply LinearMap.ext
    intro z
    obtain ⟨A, hA⟩ := lift a
    obtain ⟨B, hB⟩ := lift b
    obtain ⟨X, hX⟩ := lift x
    obtain ⟨Y, hY⟩ := lift y
    obtain ⟨Z, hZ⟩ := lift z
    have h := congrArg (fun W : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E) ↦ W p)
      (curvature_on_parallel_fields C R hpar A B X Y Z)
    change affineCurvatureValue C A B (curvatureFieldValue R X Y Z) p =
      (curvatureFieldValue R (affineCurvatureValue C A B X) Y Z +
       curvatureFieldValue R X (affineCurvatureValue C A B Y) Z +
       curvatureFieldValue R X Y (affineCurvatureValue C A B Z)) p at h
    have hrep (U V W : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)) :
        R.val p (U p) (V p) (W p) = affineCurvatureValue C U V W p := hR U V W p
    simp only [ContMDiffSection.coe_add, Pi.add_apply, ← hrep, curvatureFieldValue,
      ContMDiffSection.coeFn_mk, hA, hB, hX, hY, hZ] at h
    change R.val p a b (R.val p x y z) - R.val p x y (R.val p a b z) = _
    rw [LinearMap.add_apply, sub_eq_iff_eq_add]
    exact h
  exact ⟨algebraModel (R.val p) (fun x y ↦ g.inner p x y)
    skewSpan derives alternating (laws.firstBianchi p)⟩

end
end GeoEleven.EffectiveSymmetricAlgebra
