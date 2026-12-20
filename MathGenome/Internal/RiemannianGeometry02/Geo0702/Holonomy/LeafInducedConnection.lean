import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LeafInducedConnection
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LeafAction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalHorizontalLift
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace Geo0702.Holonomy.LeafInducedConnection

open Bundle Set
open SmoothManifolds (ModelKind differential differential_spec differential_comp
  differential_exists tangent_dimension)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.LieBracketData
open Specs.Geo0702.Core.Principal
open Specs.Geo0702.Euler.ExteriorCalculus (smoothFormValue pullbackValue)
open SmoothManifolds.ExteriorData (evaluate)
open private castTangent smooth_orbit smooth_conjugation smooth_rightAction
  from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal

universe u v

/-- Compare the differentials of the two paths around a commutative square. -/
private theorem differential_square
    {A B C D : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D] {a b c d : ℕ} {i j k l : ModelKind}
    {S : SmoothManifold a i A} {T : SmoothManifold b j B}
    {U : SmoothManifold c k C} {V : SmoothManifold d l D}
    {f : A → B} {g : B → D} {h : A → C} {e : C → D}
    (hf : IsSmoothMap S T f) (hg : IsSmoothMap T V g)
    (hh : IsSmoothMap S U h) (he : IsSmoothMap U V e)
    (eq : g ∘ f = e ∘ h) (x : A) (w : TangentSpace S x) :
    castTangent (T := V) (congrFun eq x)
      (differential T V g hg (f x) (differential S T f hf x w)) =
      differential U V e he (h x) (differential S U h hh x w) := by
  have first := differential_comp S T V f g hf hg x _ _
    (differential_spec S T f hf x) (differential_spec T V g hg (f x))
  have second := differential_comp S U V h e hh he x _ _
    (differential_spec S U h hh x) (differential_spec U V e he (h x))
  have smooth : IsSmoothMap S V (e ∘ h) :=
    SmoothManifolds.manifoldContDiff_comp _ _ _ _ U.smoothStructure.property.1.1 h e hh he
  have compare {q r : A → D} (hqr : q = r)
      (J : TangentSpace S x →ₗ[ℝ] TangentSpace V (q x))
      (K : TangentSpace S x →ₗ[ℝ] TangentSpace V (r x))
      (hJ : IsDifferential S V q x J) (hK : IsDifferential S V r x K)
      (hs : IsSmoothMap S V r) :
      castTangent (T := V) (congrFun hqr x) (J w) = K w := by
    subst r
    exact LinearMap.congr_fun ((differential_exists S V q hs x).unique hJ hK) w
  exact compare eq _ _ first second smooth

private theorem differential_cast
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {a b : ℕ} {i j : ModelKind} {S : SmoothManifold a i A} {T : SmoothManifold b j B}
    {f : A → B} (hf : IsSmoothMap S T f) {x y : A} (eq : x = y)
    (w : TangentSpace S x) :
    differential S T f hf y (castTangent (T := S) eq w) =
      castTangent (T := T) (congrArg f eq) (differential S T f hf x w) := by
  subst y
  rfl

private theorem castTangent_trans
    {A : Type u} [TopologicalSpace A] {a : ℕ} {i : ModelKind}
    {S : SmoothManifold a i A} {x y z : A}
    (h : x = y) (h' : y = z) (w : TangentSpace S x) :
    castTangent (T := S) h' (castTangent (T := S) h w) =
      castTangent (T := S) (h.trans h') w := by
  subst y
  subst z
  rfl

private theorem castTangent_eq_zero
    {A : Type u} [TopologicalSpace A] {a : ℕ} {i : ModelKind}
    {S : SmoothManifold a i A} {x y : A} (h : x = y) (w : TangentSpace S x) :
    castTangent (T := S) h w = 0 ↔ w = 0 := by
  subst y
  rfl

private theorem pullback_eval
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {a b : ℕ} {i j : ModelKind} {S : SmoothManifold a i A} {T : SmoothManifold b j B}
    {f : A → B} (hf : IsSmoothMap S T f) (α : smoothFormValue T 1)
    (x : A) (w : Fin 1 → TangentSpace S x) :
    evaluate (TangentSpace S x) 1 ((pullbackValue f hf 1 α).val x) w =
      evaluate (TangentSpace T (f x)) 1 (α.val (f x))
        (fun i => differential S T f hf x (w i)) :=
  SmoothManifolds.FormPullbackResults.pullback_apply S T f
    (differential S T f hf) 1 α.val x w

private def scalarFormEval
    {A : Type u} [TopologicalSpace A] {a : ℕ} {i : ModelKind}
    (S : SmoothManifold a i A) (x : A) (w : Fin 1 → TangentSpace S x) :
    smoothFormValue S 1 →ₗ[ℝ] ℝ where
  toFun α := evaluate (TangentSpace S x) 1 (α.val x) w
  map_add' α β := by
    change evaluate _ _ (α.val x + β.val x) w = _
    rw [map_add]
    rfl
  map_smul' c α := by
    change evaluate _ _ (c • α.val x) w = _
    rw [map_smul]
    rfl

section Bundle

variable {M G J P Q : Type u}
  [TopologicalSpace M] [TopologicalSpace G] [TopologicalSpace J]
  [TopologicalSpace P] [TopologicalSpace Q] [Group G] [Group J]
  {n d e : ℕ} {S : SmoothManifold n .euclidean M}
  {L : SmoothManifold d .euclidean G} {K : SmoothManifold e .euclidean J}
  {H : LieGroupStructure L} {I : LieGroupStructure K}
  (A : SmoothPrincipalBundle S L H P) (B : SmoothPrincipalBundle S K I Q)

private def inducedForm (f : Q → P) (hf : IsSmoothMap B.totalManifold A.totalManifold f)
    (R : PrincipalLieAlgebra L →ₗ[ℝ] PrincipalLieAlgebra K)
    (α : PrincipalForm A 1) : PrincipalForm B 1 :=
  fun j => ∑ i : Fin d,
    principalLieCoordinates K (R ((principalLieCoordinates L).symm (Pi.single i 1))) j •
      pullbackValue f hf 1 (α i)

private theorem inducedForm_eval (f : Q → P)
    (hf : IsSmoothMap B.totalManifold A.totalManifold f)
    (R : PrincipalLieAlgebra L →ₗ[ℝ] PrincipalLieAlgebra K)
    (α : PrincipalForm A 1) (q : Q) (w : Fin 1 → TangentSpace B.totalManifold q) :
    principalFormEval B (inducedForm A B f hf R α) q w =
      R (principalFormEval A α (f q) (fun i => differential _ _ f hf q (w i))) := by
  let c (i : Fin d) := scalarFormEval A.totalManifold (f q)
    (fun i => differential _ _ f hf q (w i)) (α i)
  let E := principalLieCoordinates L
  let E' := principalLieCoordinates K
  let b := (Pi.basisFun ℝ (Fin d)).map E.symm
  have hb (i : Fin d) : b i = E.symm (Pi.single i 1) := by
    simp [b, Pi.basisFun_apply]
  have hrepr : ∑ i : Fin d, c i • b i = E.symm c := by
    have he : ∑ i : Fin d, c i • Pi.single i (1 : ℝ) = c :=
      by simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using
        (Pi.basisFun ℝ (Fin d)).sum_repr c
    simpa only [hb, map_sum, map_smul] using congrArg E.symm he
  apply E'.injective
  ext j
  unfold principalFormEval
  change E' (E'.symm (fun i => scalarFormEval B.totalManifold q w
    (inducedForm A B f hf R α i))) j = E' (R (E.symm c)) j
  rw [LinearEquiv.apply_symm_apply, ← hrepr, map_sum, map_sum, Finset.sum_apply]
  unfold inducedForm
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, map_smul, Pi.smul_apply, hb, smul_eq_mul, smul_eq_mul, mul_comm]
  exact congrArg (fun t : ℝ => t * _) (pullback_eval hf (α i) q w)

end Bundle

private theorem vertical_range_of_dimension
    {V W Z : Type u} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ V]
    (project : V →ₗ[ℝ] W) (fundamental : Z →ₗ[ℝ] V)
    (hsurj : Function.Surjective project) (hinj : Function.Injective fundamental)
    (hzero : ∀ ξ, project (fundamental ξ) = 0)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W + Module.finrank ℝ Z) :
    LinearMap.ker project = LinearMap.range fundamental := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨ξ, rfl⟩
    exact hzero ξ
  · rw [LinearMap.finrank_range_of_inj hinj]
    have h := project.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hdim] at h
    omega

private theorem linear_retraction
    {V W : Type u} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (j : V →ₗ[ℝ] W) (hj : Function.Injective j) :
    ∃ R : W →ₗ[ℝ] V, ∀ ξ, R (j ξ) = ξ := by
  obtain ⟨R, hR⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  exact ⟨R, LinearMap.congr_fun hR⟩

private theorem linear_sub
    {V W : Type u} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (j : V →ₗ[ℝ] W) (v w : V) : j (v - w) = j v - j w :=
  j.map_sub v w

section Subgroup

variable {M G P Q : Type u}
  [TopologicalSpace M] [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace Q]
  [Group G] {J : Subgroup G} [TopologicalSpace J]
  {n d e : ℕ} {S : SmoothManifold n .euclidean M}
  {L : SmoothManifold d .euclidean G} {K : SmoothManifold e .euclidean J}
  {H : LieGroupStructure L} {I : LieGroupStructure K}
  (A : SmoothPrincipalBundle S L H P) (B : SmoothPrincipalBundle S K I Q)
  {f : Q → P} (hf : IsSmoothMap B.totalManifold A.totalManifold f)
  (hi : IsSmoothMap K L Subtype.val)
  (hact : ∀ q a, f (B.action.act q a) = A.action.act (f q) a.val)

include hact in
private theorem fundamental_naturality (q : Q) (ξ : PrincipalLieAlgebra K) :
    differential _ _ f hf q (principalFundamental B q ξ) =
      principalFundamental A (f q) (differential K L Subtype.val hi 1 ξ) := by
  have he : f ∘ (fun a => B.action.act q a) =
      (fun a : G => A.action.act (f q) a) ∘ (Subtype.val : J → G) :=
    funext (hact q)
  have hn := differential_square (smooth_orbit B q) hf hi (smooth_orbit A (f q)) he 1 ξ
  change differential _ _ f hf q
      (castTangent (T := B.totalManifold) (B.action.act_one q)
        (differential K B.totalManifold (fun a => B.action.act q a) (smooth_orbit B q) 1 ξ)) =
    castTangent (T := A.totalManifold) (A.action.act_one (f q))
      (differential L A.totalManifold (fun a => A.action.act (f q) a) (smooth_orbit A (f q)) 1
        (differential K L Subtype.val hi 1 ξ))
  rw [differential_cast hf]
  have hh := congrArg (castTangent (T := A.totalManifold) (A.action.act_one (f q))) hn
  rw [castTangent_trans] at hh
  exact hh

private theorem adjoint_naturality (a : J) (ξ : PrincipalLieAlgebra K) :
    differential K L Subtype.val hi 1 (principalAdjoint I a ξ) =
      principalAdjoint H a.val (differential K L Subtype.val hi 1 ξ) := by
  have he : (Subtype.val : J → G) ∘ (fun x => a * x * a⁻¹) =
      (fun x => a.val * x * a.val⁻¹) ∘ (Subtype.val : J → G) := rfl
  have hn := differential_square (smooth_conjugation I a) hi hi
    (smooth_conjugation H a.val) he 1 ξ
  change differential K L Subtype.val hi 1
      (castTangent (T := K) (show a * 1 * a⁻¹ = 1 by simp)
        (differential K K (fun x => a * x * a⁻¹) (smooth_conjugation I a) 1 ξ)) =
    castTangent (T := L) (show a.val * 1 * a.val⁻¹ = 1 by simp)
      (differential L L (fun x => a.val * x * a.val⁻¹) (smooth_conjugation H a.val)
        1 (differential K L Subtype.val hi 1 ξ))
  rw [differential_cast hi]
  have hh := congrArg (castTangent (T := L) (show a.val * 1 * a.val⁻¹ = 1 by simp)) hn
  rw [castTangent_trans] at hh
  exact hh

private theorem right_naturality (q : Q) (a : J) (w : TangentSpace B.totalManifold q) :
    castTangent (T := A.totalManifold) (hact q a)
      (differential _ _ f hf (B.action.act q a) (principalRightDifferential B a q w)) =
    principalRightDifferential A a.val (f q) (differential _ _ f hf q w) :=
  differential_square (smooth_rightAction B a) hf hf (smooth_rightAction A a.val)
    (funext fun p => hact p a) q w

private theorem projection_naturality (hproj : ∀ q, B.proj q = A.proj (f q))
    (q : Q) (v : TangentSpace B.totalManifold q) :
    castTangent (T := S) (hproj q)
      (differential _ _ B.proj B.smooth_proj q v) =
      differential _ _ A.proj A.smooth_proj (f q) (differential _ _ f hf q v) := by
  let hid : IsSmoothMap B.totalManifold B.totalManifold id :=
    SmoothManifolds.manifoldContDiff_id _ _ B.totalManifold.smoothStructure.property.1
  have hd := differential_square hid B.smooth_proj hf A.smooth_proj (funext hproj) q v
  have he := (differential_exists B.totalManifold B.totalManifold id hid q).unique
    (differential_spec B.totalManifold B.totalManifold id hid q)
    (SmoothManifolds.differential_id B.totalManifold q)
  dsimp only [id, Function.comp_apply] at hd
  simpa only [he, LinearMap.id_apply] using hd

open Geo0702.Holonomy.PrincipalHorizontalLift
  (principalProjection_differential_surjective principalFundamental_differential_zero)

omit [TopologicalSpace G] in
private theorem vertical_eq_range
    (q : Q) (hinj : Function.Injective (principalFundamental B q)) :
    LinearMap.ker (differential _ _ B.proj B.smooth_proj q) =
      LinearMap.range (principalFundamental B q) := by
  let V := TangentSpace B.totalManifold q
  let W := TangentSpace S (B.proj q)
  let Z := PrincipalLieAlgebra K
  let _ : FiniteDimensional ℝ V := (tangent_dimension B.totalManifold q).1
  exact vertical_range_of_dimension (V := V) (W := W) (Z := Z)
    (differential _ _ B.proj B.smooth_proj q) (principalFundamental B q)
    (principalProjection_differential_surjective B q) hinj
    (principalFundamental_differential_zero B q)
    ((tangent_dimension B.totalManifold q).2.trans
      (congrArg₂ Nat.add (tangent_dimension S (B.proj q)).2 (tangent_dimension K (1 : J)).2).symm)

include hact in
private theorem formOnTangent_range (conn : PrincipalConnection A)
    (hproj : ∀ q, B.proj q = A.proj (f q))
    (kinj : Function.Injective (differential K L Subtype.val hi 1))
    (hlift : ∀ q (v : TangentSpace S (A.proj (f q))),
      ∃ w : horizontalSpace A conn (f q),
        differential _ _ A.proj A.smooth_proj (f q) w.val = v)
    (himage : ∀ q, ((horizontalSpace A conn (f q)).comap
      (differential _ _ f hf q)).map (differential _ _ f hf q) =
        horizontalSpace A conn (f q))
    (q : Q) (v : TangentSpace B.totalManifold q) :
    principalOneForm A conn.form (f q) (differential _ _ f hf q v) ∈
      LinearMap.range (differential K L Subtype.val hi 1) := by
  let df := differential _ _ f hf q
  let project := differential _ _ B.proj B.smooth_proj q
  let ambientProject := differential _ _ A.proj A.smooth_proj (f q)
  let ψ := principalOneForm A conn.form (f q)
  obtain ⟨z, hz⟩ := hlift q (ambientProject (df v))
  have hm : z.val ∈ ((horizontalSpace A conn (f q)).comap df).map df :=
    (SetLike.ext_iff.mp (himage q) z.val).mpr z.property
  obtain ⟨w, hw, he⟩ := hm
  have hzero : ψ (df w) = 0 := hw
  have hver : v - w ∈ LinearMap.ker project := by
    change project (v - w) = 0
    apply (castTangent_eq_zero (S := S) (hproj q) _).mp
    rw [projection_naturality A B hf hproj]
    change ambientProject (df (v - w)) = 0
    have hd := linear_sub (V := TangentSpace B.totalManifold q)
      (W := TangentSpace A.totalManifold (f q)) df v w
    rw [hd, linear_sub (V := TangentSpace A.totalManifold (f q))
      (W := TangentSpace S (A.proj (f q))) ambientProject]
    rw [he, hz, sub_self]
  have inj : Function.Injective (principalFundamental B q) := by
    intro ξ η h
    apply kinj
    have h' := congrArg df h
    change differential _ _ f hf q (principalFundamental B q ξ) =
      differential _ _ f hf q (principalFundamental B q η) at h'
    rw [fundamental_naturality A B hf hi hact, fundamental_naturality A B hf hi hact] at h'
    have he := congrArg ψ h'
    change principalFormEval A conn.form (f q) (fun _ => principalFundamental A (f q)
      (differential K L Subtype.val hi 1 ξ)) =
      principalFormEval A conn.form (f q) (fun _ => principalFundamental A (f q)
        (differential K L Subtype.val hi 1 η)) at he
    simpa only [conn.reproduces] using he
  rw [vertical_eq_range B q inj] at hver
  obtain ⟨ξ, hξ⟩ := hver
  refine ⟨ξ, ?_⟩
  have hrepro : ψ (df (principalFundamental B q ξ)) = differential K L Subtype.val hi 1 ξ := by
    change principalFormEval A conn.form (f q) (fun _ => differential _ _ f hf q
      (principalFundamental B q ξ)) = _
    rw [fundamental_naturality A B hf hi hact]
    exact conn.reproduces (f q) _
  rw [← hrepro, hξ]
  change ψ (df (v - w)) = ψ (df v)
  rw [linear_sub (V := TangentSpace B.totalManifold q) (W := TangentSpace A.totalManifold (f q)) df,
    linear_sub (V := TangentSpace A.totalManifold (f q)) (W := PrincipalLieAlgebra L) ψ,
    hzero]
  exact sub_zero (G := PrincipalLieAlgebra L) _

private theorem ambient_eval_transport
    (α : PrincipalForm A 1) {p p' : P} (h : p = p')
    (w : TangentSpace A.totalManifold p) :
    principalFormEval A α p' (fun _ => castTangent (T := A.totalManifold) h w) =
      principalFormEval A α p (fun _ => w) := by
  subst p'
  rfl

include hact in
/-- Pull back the ambient connection using the tangent inclusion of the subgroup. -/
private theorem induced_connection (conn : PrincipalConnection A)
    (kinj : Function.Injective (differential K L Subtype.val hi 1))
    (hrange : ∀ q (v : TangentSpace B.totalManifold q),
      principalOneForm A conn.form (f q) (differential _ _ f hf q v) ∈
        LinearMap.range (differential K L Subtype.val hi 1)) :
    ∃ induced : PrincipalConnection B,
      ∀ q, horizontalSpace B induced q =
        (horizontalSpace A conn (f q)).comap (differential _ _ f hf q) := by
  let j : PrincipalLieAlgebra K →ₗ[ℝ] PrincipalLieAlgebra L :=
    differential K L Subtype.val hi 1
  obtain ⟨R, hR⟩ := linear_retraction (V := PrincipalLieAlgebra K)
    (W := PrincipalLieAlgebra L) j kinj
  let β := inducedForm A B f hf R conn.form
  have hβ (q : Q) (v : TangentSpace B.totalManifold q) :
      j (principalFormEval B β q (fun _ => v)) =
        principalFormEval A conn.form (f q) (fun _ => differential _ _ f hf q v) := by
    obtain ⟨ξ, he⟩ := hrange q v
    change j ξ = principalFormEval A conn.form (f q) (fun _ => differential _ _ f hf q v) at he
    rw [show β = inducedForm A B f hf R conn.form from rfl, inducedForm_eval, ← he, hR]
  let induced : PrincipalConnection B := {
    form := β
    reproduces := by
      intro q ξ
      apply kinj
      rw [hβ, fundamental_naturality A B hf hi hact]
      exact conn.reproduces (f q) _
    equivariant := by
      intro q a v
      apply kinj
      rw [hβ, adjoint_naturality (I := I) (H := H) hi, hβ]
      rw [← ambient_eval_transport A conn.form (hact q a)]
      rw [right_naturality A B hf hact]
      exact conn.equivariant (f q) a.val _ }
  refine ⟨induced, fun q => ?_⟩
  ext v
  change principalFormEval B β q (fun _ => v) = 0 ↔
    principalFormEval A conn.form (f q) (fun _ => differential _ _ f hf q v) = 0
  rw [← hβ]
  exact ⟨fun h => h ▸ j.map_zero, fun h => kinj (h.trans j.map_zero.symm)⟩

end Subgroup
/-- Transfer the horizontal image equality from the plaque atlas to the
equal total-space atlas, allowing for the dimension cast. -/
private theorem transfer_horizontal_image
    {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q] {m n d : ℕ}
    (S : SmoothManifold m .euclidean Q) (T : SmoothManifold n .euclidean Q)
    (U : SmoothManifold d .euclidean P) (f : Q → P)
    (V : ∀ p, Submodule ℝ (TangentSpace U p))
    (hdim : m = n)
    (hT : cast (congrArg (fun k => SmoothManifold k .euclidean Q) hdim) S = T)
    (hf : IsSmoothMap T U f)
    (himage : ∀ q, ((V (f q)).comap (differential T U f hf q)).map
      (differential T U f hf q) = V (f q)) :
    ∃ hg : IsSmoothMap S U f,
      ∀ q, ((V (f q)).comap (differential S U f hg q)).map
        (differential S U f hg q) = V (f q) := by
  subst n
  change S = T at hT
  subst T
  exact ⟨hf, himage⟩

open P202.ConnectionData
open Geo0702.FrameData Specs.Geo0702.Core.Frames
open Specs.Geo0702.Holonomy.Accessible Specs.Geo0702.Holonomy.Horizontal
  Specs.Geo0702.Holonomy.ImmersedGroup
open Specs.Geo0702.Holonomy.LeafInducedConnection (LeafInducedConnectionExists)

set_option linter.style.haveILetI false in
theorem exists_leafInducedConnection.{w,z} : LeafInducedConnectionExists.{w,z} := by
  intro n r M _ _ S ι E _ _ _ B g C _ L H F ω hC X u₀ D K Q
  letI := F.topology
  letI := D.topology
  letI := K.topology
  obtain ⟨hj, hjimage⟩ := transfer_horizontal_image Q.bundle.totalManifold D.manifold
    F.bundle.totalManifold Subtype.val (horizontalSpace F.bundle ω.connection)
    Q.dimension_eq Q.manifold_eq D.inclusion_smooth
    (Geo0702.Holonomy.LeafAction.image_of_horizontal_preimage X u₀ D)
  have kinj : Function.Injective (differential K.manifold L Subtype.val K.immersion.1 1) :=
    (SmoothManifolds.MapClasses.smooth_tangent_invariants K.manifold L Subtype.val
      K.immersion.1 1 _ (differential_spec K.manifold L Subtype.val K.immersion.1 1)).2.1.mp
      (K.immersion.2 1)
  have hlift (q : OrbitPoints X u₀) (v : TangentSpace S (F.bundle.proj q.val)) :
      ∃ w : horizontalSpace F.bundle ω.connection q.val,
        differential _ _ F.bundle.proj F.bundle.smooth_proj q.val w.val = v :=
    ⟨ω.horizontalLift q.val v, ω.horizontalLift_projects q.val v⟩
  have hrange := formOnTangent_range F.bundle Q.bundle hj K.immersion.1 Q.action
    ω.connection Q.projection kinj hlift hjimage
  obtain ⟨conn, hconn⟩ := induced_connection F.bundle Q.bundle hj K.immersion.1 Q.action
    ω.connection kinj hrange
  refine ⟨hj, conn, fun q => ?_⟩
  exact (congrArg
    (fun V : Submodule ℝ (TangentSpace Q.bundle.totalManifold q) =>
      V.map (differential _ _ Subtype.val hj q)) (hconn q)).trans (hjimage q)

end Geo0702.Holonomy.LeafInducedConnection
