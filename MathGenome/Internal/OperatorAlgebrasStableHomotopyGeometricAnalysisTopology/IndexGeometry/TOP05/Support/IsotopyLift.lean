import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Collars
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Normed.Operator.Banach
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.IsotopyLift

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12 IndexGeometry.TOP05.BordismSpec Set Filter Topology
namespace IndexGeometry.TOP05.IsotopyLift
variable {g : StructureGroup} {n d q r : ℕ}
abbrev push (a : Datum g r d q) {P : Submodule ℝ (V d)}
    (L : a.normal ≃ₗ[ℝ] P) : Datum g r d q :=
  ⟨P, a.plane, L.symm.trans a.iso⟩

theorem push_iso (a : Datum g r d q) {P : Submodule ℝ (V d)}
    (L : a.normal ≃ₗ[ℝ] P) (v : a.normal) :
    (push a L).iso (L v) = a.iso v := by
  change a.iso (L.symm (L v)) = _
  rw [L.symm_apply_apply]

theorem push_orient (a : Datum g r d q) {P : Submodule ℝ (V d)}
    (L : a.normal ≃ₗ[ℝ] P) (b : Module.Basis (Fin r) ℝ a.normal) :
    orient (push a L) (b.map L) = orient a b := by
  apply congrArg a.plane.sign
  ext i
  simp only [Module.Basis.map_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

theorem push_family {Y : Type} [TopologicalSpace Y] {F : Y → Datum g r d q}
    (hf : Family F) {P : Y → Submodule ℝ (V d)} (L : ∀ y, (F y).normal ≃ₗ[ℝ] P y)
    (hL : ∀ (U : Set Y) (v : ∀ y : U, (F y.val).normal),
      Continuous (fun y => (v y).val) → Continuous (fun y => (L y.val (v y)).val)) :
    Family (fun y => push (F y) (L y)) := by
  intro x
  obtain ⟨U,ho,hx,b,hb,hc,hs⟩ := hf x
  refine ⟨U,ho,hx,fun y => (b y).map (L y.val), ?_, ?_, ?_⟩
  · intro i
    simp only [Module.Basis.map_apply]
    exact hL U (fun y => b y i) (hb i)
  · intro i
    simp only [Module.Basis.map_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact hc i
  · intro y
    exact (push_orient _ _ _).trans ((hs y).trans (push_orient _ _ _).symm)

theorem family_comp {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {F : Y → Datum g r d q} (h : Family F) {f : Z → Y} (hf : Continuous f) :
    Family (F ∘ f) := by
  intro x
  obtain ⟨U,ho,hx,b,hb,hc,hs⟩ := h (f x)
  let j : (f ⁻¹' U) → U := fun z => ⟨f z.val,z.property⟩
  have hj : Continuous j := (hf.comp continuous_subtype_val).subtype_mk _
  exact ⟨_,ho.preimage hf,hx,fun z => b (j z),fun i => (hb i).comp hj,
    fun i => (hc i).comp hj,fun z => hs (j z)⟩

abbrev Op (d : ℕ) := V d →L[ℝ] V d

structure Projects (P : Op d) (S : Submodule ℝ (V d)) : Prop where
  mem : ∀ x, P x ∈ S
  fix : ∀ x ∈ S, P x = x

variable {P Q : Op d} {S T : Submodule ℝ (V d)}

def Projects.restrict (h : Projects Q T) (S : Submodule ℝ (V d)) : S →ₗ[ℝ] T :=
  (Q.toLinearMap.comp S.subtype).codRestrict T (fun x => h.mem x)

lemma restrict_inj (hp : Projects P S) (hq : Projects Q T) (h : ‖P - Q‖ < 1) :
    Function.Injective (hq.restrict S) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hz : Q x.val = 0 := congrArg Subtype.val hx
  by_contra hn
  have hn' : x.val ≠ 0 := fun e => hn (Subtype.ext e)
  have he := (P - Q).le_opNorm x.val
  rw [sub_apply, hp.fix _ x.property, hz, sub_zero] at he
  exact (not_lt.mpr he) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn') h)

def nearEquiv (hp : Projects P S) (hq : Projects Q T) (h : ‖P - Q‖ < 1) :
    S ≃ₗ[ℝ] T := by
  have hi := restrict_inj hp hq h
  have hj := restrict_inj hq hp (by rwa [norm_sub_rev])
  have he := le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
    (LinearMap.finrank_le_finrank_of_injective hj)
  exact LinearEquiv.ofBijective _ ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩

lemma push_fixed (a : Datum g r d q) (h : a.normal = S) (L : a.normal ≃ₗ[ℝ] S)
    (hl : ∀ v, (L v).val = v.val) : push a L = a := by
  subst S
  have : L = LinearEquiv.refl ℝ _ := by apply LinearEquiv.ext; intro v; exact Subtype.ext (hl v)
  rw [this]
  rfl

variable {Y : Type} [TopologicalSpace Y]

set_option maxHeartbeats 600000 in
theorem transportFamily [CompactSpace Y] (N : Time × Y → Submodule ℝ (V d))
    (p : Time × Y → Op d) (cp : Continuous p) (hp : ∀ z, Projects (p z) (N z))
    (A : Y → Datum g r d q) (ha : Family A) (na : ∀ y, (A y).normal = N (0,y)) :
    ∃ B : Y → Datum g r d q, Family B ∧ (∀ y, (B y).normal = N (1,y)) ∧
      ∀ y, (∀ t, N (t,y) = N (0,y)) → B y = A y := by
  let R : Set Time := {t | ∃ B : Y → Datum g r d q, Family B ∧
    (∀ y, (B y).normal = N (t,y)) ∧ ∀ y, (∀ u, N (u,y) = N (0,y)) → B y = A y}
  have step (s t : Time) (h : ∀ y, ‖p (s,y) - p (t,y)‖ < 1) (hs : s ∈ R) : t ∈ R := by
    obtain ⟨B,hb,nb,eb⟩ := hs
    have hs' (y : Y) : Projects (p (s,y)) (B y).normal := by rw [nb]; exact hp _
    let L := fun y => nearEquiv (hs' y) (hp (t,y)) (h y)
    refine ⟨_,push_family hb L ?_, fun y => rfl, ?_⟩
    · intro U v hv
      exact (cp.comp (continuous_const.prodMk continuous_subtype_val)).clm_apply hv
    · intro y hy
      refine Eq.trans (push_fixed (B y) ((nb y).trans ((hy s).trans (hy t).symm)) (L y) ?_) (eb y hy)
      intro v
      exact (hp (t,y)).fix v.val (by rw [hy, ← hy s, ← nb]; exact v.property)
  have loc (s : Time) : ∀ᶠ t in 𝓝 s, s ∈ R ↔ t ∈ R := by
    have ho : IsOpen {z : Time × Y | ‖p (s,z.2) - p z‖ < 1} :=
      isOpen_lt ((cp.comp (continuous_const.prodMk continuous_snd)).sub cp).norm continuous_const
    obtain ⟨U,W,hu,_,hs,hw,h⟩ := generalized_tube_lemma
      (isCompact_singleton (x := s)) isCompact_univ ho (by
        rintro ⟨t,y⟩ ⟨ht,_⟩
        change t = s at ht
        subst t
        simp)
    filter_upwards [hu.mem_nhds (hs (mem_singleton s))] with t ht
    have H (y : Y) : ‖p (s,y) - p (t,y)‖ < 1 := @h (t,y) ⟨ht,hw (mem_univ y)⟩
    exact ⟨step s t H,step t s fun y => by rw [norm_sub_rev]; exact H y⟩
  have hc : IsClopen R := by
    constructor
    · exact isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun s hs =>
        (loc s).mono fun t ht => mt ht.mpr hs)
    · exact isOpen_iff_mem_nhds.mpr fun s hs => (loc s).mono fun t ht => ht.mp hs
  have hr := hc.eq_univ ⟨0,A,ha,na,fun _ _ => rfl⟩
  exact show (1 : Time) ∈ R by rw [hr]; trivial

open scoped InnerProductSpace
open ContinuousLinearMap
abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev flat (d : ℕ) : Eu d ≃L[ℝ] V d := EuclideanSpace.equiv (Fin d) ℝ

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma gram_unit (a : E →L[ℝ] Eu d) (ha : Function.Injective a) :
    IsUnit (a.adjoint ∘L a) := by
  have h := a.adjoint_comp_self_injective_iff.mpr ha
  exact isUnit_iff_bijective.mpr ⟨h,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (a.adjoint ∘L a).toLinearMap) rfl).mp h⟩

lemma gram_formula (a : E →L[ℝ] Eu d) (ha : Function.Injective a) :
    (LinearMap.range a.toLinearMap).starProjection =
    a ∘L Ring.inverse (a.adjoint ∘L a) ∘L a.adjoint := by
  apply ContinuousLinearMap.ext
  intro x
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact ⟨_,rfl⟩
  rw [a.orthogonal_range, LinearMap.mem_ker]
  change a.adjoint (x - a (Ring.inverse (a.adjoint ∘L a) (a.adjoint x))) = 0
  rw [map_sub, sub_eq_zero]
  exact (congrArg (fun f : E →L[ℝ] E => f (a.adjoint x))
    (Ring.mul_inverse_cancel _ (gram_unit a ha))).symm

lemma continuous_normal_proj {a : Y → E →L[ℝ] Eu d} {y : Y} (ha : ContinuousAt a y)
    (hi : ∀ᶠ z in 𝓝 y, Function.Injective (a z)) :
    ContinuousAt (fun z => (LinearMap.range (a z).toLinearMap)ᗮ.starProjection) y := by
  have ht : ContinuousAt (fun z => (a z).adjoint) y :=
    ContinuousLinearMap.adjoint.continuous.continuousAt.comp ha
  have hi' : ContinuousAt Ring.inverse ((a y).adjoint ∘L a y) := by
    obtain ⟨u,hu⟩ := gram_unit (a y) hi.self_of_nhds
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  have hc := ha.clm_comp ((hi'.comp (f := fun z => (a z).adjoint ∘L a z) (ht.clm_comp ha)).clm_comp ht)
  apply (continuousAt_const (y := ContinuousLinearMap.id ℝ (Eu d)) |>.sub hc).congr
  filter_upwards [hi] with z hz
  simp only [Function.comp_apply,Submodule.starProjection_orthogonal,gram_formula _ hz]
  rfl
end

abbrev derivE (M : Manifold) (f : M → V d) (x : M) :
    SmoothManifolds.ModelData.Euclidean M.dim →L[ℝ] Eu d :=
  (flat d).symm.toContinuousLinearMap ∘L mfderiv M.model 𝓘(ℝ,V d) f x

def normalSpace (M : Manifold) (f : M → V d) (x : M) : Submodule ℝ (V d) :=
  (LinearMap.range (derivE M f x).toLinearMap)ᗮ.comap (flat d).symm.toLinearEquiv.toLinearMap

def proj (M : Manifold) (f : M → V d) (x : M) : Op d :=
  (flat d).toContinuousLinearMap ∘L (LinearMap.range (derivE M f x).toLinearMap)ᗮ.starProjection
    ∘L (flat d).symm.toContinuousLinearMap

lemma projects_proj (M : Manifold) (f : M → V d) (x : M) :
    Projects (proj M f x) (normalSpace M f x) := by
  let S := (LinearMap.range (derivE M f x).toLinearMap)ᗮ
  constructor
  · intro v
    change (flat d).symm ((flat d) (S.starProjection ((flat d).symm v))) ∈ S
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact S.starProjection_apply_mem _
  · intro v hv
    change (flat d) (S.starProjection ((flat d).symm v)) = v
    rw [Submodule.starProjection_eq_self_iff.mpr (show (flat d).symm v ∈ S from hv),
        ContinuousLinearEquiv.apply_symm_apply]

lemma normal_iff (M : Manifold) (f : M → V d) (x : M) (a : Datum g r d q) :
    NormalAt M f x a ↔ a.normal = normalSpace M f x := by
  rw [SetLike.ext_iff]
  unfold NormalAt
  apply forall_congr'
  intro v
  rw [normalSpace, Submodule.mem_comap, Submodule.mem_orthogonal]
  simp only [LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

lemma change_bijective {B F ι : Type} [TopologicalSpace B] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Z : VectorBundleCore ℝ B F ι) (i j : ι) (x : B)
    (hi : x ∈ Z.baseSet i) (hj : x ∈ Z.baseSet j) :
    Function.Bijective (Z.coordChange i j x) := by
  have h : Function.LeftInverse (Z.coordChange j i x) (Z.coordChange i j x) :=
    fun v => (Z.coordChange_comp i j i x ⟨⟨hi,hj⟩,hi⟩ v).trans (Z.coordChange_self i x hi v)
  have k : Function.RightInverse (Z.coordChange j i x) (Z.coordChange i j x) :=
    fun v => (Z.coordChange_comp j i j x ⟨⟨hj,hi⟩,hj⟩ v).trans (Z.coordChange_self j x hj v)
  exact ⟨h.injective,k.surjective⟩

open SmoothManifolds.ModelData
set_option maxHeartbeats 800000 in
lemma continuous_proj {F G B : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace B] [ChartedSpace G B] [IsManifold J 1 B]
    (M : Manifold) (f : B → M → V d) (x : B → M) (s : Set B)
    (hf : ContMDiffOn (J.prod M.model) 𝓘(ℝ,V d) ∞ (Function.uncurry f) (s ×ˢ univ))
    (hx : ContMDiff J M.model ∞ x) (he : ∀ b ∈ s, Embedded M (f b))
    (u : Y → B) (hu : Continuous u) (hs : ∀ y, u y ∈ s) :
    Continuous (fun y => proj M (f (u y)) (x (u y))) := by
  rw [continuous_iff_continuousAt]
  intro y
  let D := fun b => mfderiv M.model 𝓘(ℝ,V d) (f b) (x b)
  let A := inTangentCoordinates M.model 𝓘(ℝ,V d) x (fun b => f b (x b)) D (u y)
  have hc : ContinuousWithinAt A s (u y) := by
    have h := ContMDiffWithinAt.mfderivWithin (f := f) (g := x) (m := 0)
      (hf (u y,x (u y)) ⟨hs y,trivial⟩)
      ((hx.of_le (by simp : (0 : WithTop ℕ∞) ≤ ∞)) _).contMDiffWithinAt
      (hs y) (mapsTo_univ _ _) (by simp) uniqueMDiffOn_univ
    simp only [mfderivWithin_univ] at h
    exact h.continuousWithinAt
  let L := fun z => (flat d).symm.toContinuousLinearMap ∘L A (u z) ∘L
    (flat M.dim).toContinuousLinearMap
  have hcu : ContinuousAt (A ∘ u) y := hc.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hu.continuousAt,Eventually.of_forall hs⟩)
  have hl : ContinuousAt L y := continuousAt_const.clm_comp (hcu.clm_comp continuousAt_const)
  have hg : ∀ᶠ z in 𝓝 y, Function.Injective (L z) ∧
      LinearMap.range (L z).toLinearMap =
        LinearMap.range (derivE M (f (u z)) (x (u z))).toLinearMap := by
    let H := ModelSpace M.dim M.kind
    filter_upwards [((hx.continuous.comp hu).continuousAt (x := y)).preimage_mem_nhds
      (chart_source_mem_nhds H (x (u y)))] with z hz
    let C := (tangentBundleCore M.model M).coordChange (achart H (x (u y)))
      (achart H (x (u z))) (x (u z))
    have hb : Function.Bijective C := change_bijective _ _ _ _ hz (mem_chart_source H _)
    have hA : A (u z) = D (u z) ∘L C := by
      unfold A
      rw [inTangentCoordinates_eq x (fun b => f b (x b)) D (x₀ := u y) (x := u z) hz (mem_univ _),
        tangentBundleCore_coordChange_model_space, ContinuousLinearMap.id_comp]
      rfl
    have ee (v : Eu M.dim) : L z v =
        derivE M (f (u z)) (x (u z)) (C (flat M.dim v)) := by
      unfold L
      rw [hA]
      rfl
    constructor
    · intro v w h
      rw [ee,ee] at h
      exact (flat M.dim).injective (hb.1 ((he _ (hs z)).2.2 _ ((flat d).symm.injective h)))
    · apply SetLike.ext
      intro v
      constructor
      · rintro ⟨w,rfl⟩
        exact ⟨_,(ee w).symm⟩
      · rintro ⟨w,rfl⟩
        obtain ⟨a,rfl⟩ := hb.2 w
        have e := ee ((flat M.dim).symm a)
        rw [ContinuousLinearEquiv.apply_symm_apply] at e
        exact ⟨_,e⟩
  have hp := continuous_normal_proj hl (hg.mono fun _ h => h.1)
  apply (continuousAt_const (y := (flat d).toContinuousLinearMap) |>.clm_comp
    (hp.clm_comp (continuousAt_const (y := (flat d).symm.toContinuousLinearMap)))).congr
  filter_upwards [hg] with z hz
  exact congrArg (fun S : Submodule ℝ (Eu d) => (flat d).toContinuousLinearMap ∘L
    Sᗮ.starProjection ∘L (flat d).symm.toContinuousLinearMap) hz.2

open NormalTransportSpec
set_option maxHeartbeats 600000 in
theorem transport : IsotopyLiftSpec.transport := by
  intro g n X _ A f hf
  have : CompactSpace A.M := A.closed.1
  let Y := Time × A.M
  let t : Time × Y → Time := fun z => z.1 * z.2.1
  let u : Time × Y → ℝ × A.M := fun z => ((t z).val,z.2.2)
  have hu : Continuous u := by unfold u t Y; fun_prop
  let N := fun z => normalSpace A.M (fun x => f ((u z).1,x)) (u z).2
  let P := fun z => proj A.M (fun x => f ((u z).1,x)) (u z).2
  have cp : Continuous P := by
    apply continuous_proj (J := 𝓘(ℝ).prod A.M.model) A.M
      (fun b x => f (b.1,x)) Prod.snd (Icc 0 1 ×ˢ univ) _ contMDiff_snd
      (fun b hb => hf.2.1 ⟨b.1,hb.1⟩) u hu (fun z => ⟨(t z).property,trivial⟩)
    exact hf.1.comp (((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      (fun z hz => ⟨hz.1.1,trivial⟩)
  have h0 (y : Y) : (A.data y.2).normal = N (0,y) := by
    have h : (fun x => f ((u (0,y)).1,x)) = A.emb := by
      funext x
      simp only [u,t,zero_mul]
      exact hf.2.2 x
    unfold N
    rw [h]
    exact (normal_iff _ _ _ _).mp (A.normal _)
  obtain ⟨B,hb,nb,eb⟩ := transportFamily N P cp (fun _ => projects_proj _ _ _)
    (A.data ∘ Prod.snd) (family_comp A.regular continuous_snd) h0
  refine ⟨B,hb,?_,?_⟩
  · intro s x
    rw [normal_iff,nb]
    simp only [N,u,t,one_mul]
  · intro x
    exact eb (0,x) (fun s => by simp only [N,u,t,mul_zero])

lemma family_local (A : Y → Datum g r d q)
    (h : ∀ y, ∃ B : Y → Datum g r d q, Family B ∧ A =ᶠ[𝓝 y] B) :
    Family A := by
  intro y
  obtain ⟨B,hb,he⟩ := h y
  obtain ⟨W,hw,ho,hy⟩ := mem_nhds_iff.mp he
  obtain ⟨U,hu,hy',b,c,e,s⟩ := hb y
  let j : (W ∩ U : Set Y) → U := fun z => ⟨z.val,z.property.2⟩
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  have eq : (fun z : (W ∩ U : Set Y) => A z.val) = fun z => B z.val :=
    funext fun z => hw z.property.1
  refine ⟨W ∩ U,ho.inter hu,⟨hy,hy'⟩,?_⟩
  suffices ∀ F : (W ∩ U : Set Y) → Datum g r d q, F = (fun z => B z.val) →
      ∃ a : ∀ z, Module.Basis (Fin r) ℝ (F z).normal,
      (∀ i, Continuous (fun z => (a z i).val)) ∧
      (∀ i, Continuous (fun z => ((F z).iso (a z i)).val)) ∧
      ∀ z, orient (F z) (a z) = orient (F ⟨y,hy,hy'⟩) (a ⟨y,hy,hy'⟩) from this _ eq
  rintro _ rfl
  exact ⟨fun z => b (j z),fun i => (c i).comp cj,fun i => (e i).comp cj,fun z => s (j z)⟩

def side (s : Time) : Time :=
  ⟨min 1 (max 0 (2*s.val-1/2)),le_min zero_le_one (le_max_left ..),min_le_left ..⟩
def level (s t : Time) : Time :=
  ⟨max 0 (t.val - 4 * min s.val (1-s.val)),le_max_left ..,
    max_le zero_le_one (by
      have h := le_min s.property.1 (sub_nonneg.mpr s.property.2)
      linarith [t.property.2])⟩

lemma level_zero (s t : Time) (h : 1/4 ≤ s.val) (k : s.val ≤ 3/4) : level s t = 0 := by
  apply Subtype.ext
  have he : (1:ℝ)/4 ≤ min s.val (1-s.val) := le_min h (by linarith)
  exact max_eq_left (by linarith [t.property.2])

lemma level_bot (s : Time) : level s 0 = 0 := by
  apply Subtype.ext
  change max 0 ((0:ℝ) - 4 * min s.val (1-s.val)) = 0
  exact max_eq_left (by linarith [le_min s.property.1 (sub_nonneg.mpr s.property.2)])

@[simp] lemma level_left (t : Time) : level 0 t = t := by
  apply Subtype.ext
  simp [level,max_eq_right t.property.1]

@[simp] lemma level_right (t : Time) : level 1 t = t := by
  apply Subtype.ext
  simp [level,max_eq_right t.property.1]

def edge (D E : Time × Y → Datum g r d q) (z : Time × Time × Y) :=
  if z.1.val ≤ 1/2 then D (level z.1 z.2.1,z.2.2) else E (level z.1 z.2.1,z.2.2)

lemma edge_family {D E : Time × Y → Datum g r d q} (hd : Family D) (he : Family E)
    (h : ∀ x, D (0,x) = E (0,x)) : Family (edge D E) := by
  let j : Time × Time × Y → Time × Y := fun z => (level z.1 z.2.1,z.2.2)
  have cj : Continuous j := by unfold j level; fun_prop
  apply family_local
  intro y
  by_cases hy : y.1.val ≤ 1/2
  · refine ⟨_,family_comp hd cj,?_⟩
    filter_upwards [(isOpen_lt (continuous_subtype_val.comp continuous_fst)
      continuous_const).mem_nhds (show y.1.val < 3/4 by linarith)] with z hz
    change z.1.val < 3/4 at hz
    unfold edge
    split
    · rfl
    · simp only [Function.comp_apply,j,level_zero z.1 z.2.1 (by linarith) hz.le,h]
  · refine ⟨_,family_comp he cj,?_⟩
    filter_upwards [(isOpen_lt continuous_const (continuous_subtype_val.comp
      continuous_fst)).mem_nhds (show 1/4 < y.1.val by linarith)] with z hz
    change 1/4 < z.1.val at hz
    unfold edge
    split
    · simp only [Function.comp_apply,j,level_zero z.1 z.2.1 hz.le (by linarith),h]
    · rfl

lemma side_left (s : Time) (h : s.val ≤ 1/4) : side s = 0 := by
  apply Subtype.ext
  change min 1 (max 0 (2*s.val-1/2)) = 0
  rw [max_eq_left (by linarith),min_eq_right zero_le_one]

lemma side_right (s : Time) (h : 3/4 ≤ s.val) : side s = 1 := by
  apply Subtype.ext
  exact min_eq_left (le_max_of_le_right (by linarith))

open Set.Icc
set_option maxHeartbeats 1200000 in
theorem square (M : Manifold) [CompactSpace M] (H : ℝ × ℝ × M → V d)
    (hs : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ).prod M.model)) 𝓘(ℝ,V d) ∞ H
        (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ univ)))
    (he : ∀ s t : Time, Embedded M (fun y => H (s.val,t.val,y)))
    (hb : ∀ (s : Time) x, H (s.val,0,x) = H (0,0,x))
    (D E : Time × M → Datum g r d q) (hd : Family D) (hf : Family E)
    (h : ∀ x, D (0,x) = E (0,x))
    (nd : ∀ (t : Time) x, NormalAt M (fun y => H (0,t.val,y)) x (D (t,x)))
    (ne : ∀ (t : Time) x, NormalAt M (fun y => H (1,t.val,y)) x (E (t,x))) :
    ∃ F : Time × Time × M → Datum g r d q, Family F ∧
      (∀ (s t : Time) x, NormalAt M (fun y => H (s.val,t.val,y)) x (F (s,t,x))) ∧
      ∀ (t : Time) x, F (0,t,x) = D (t,x) ∧ F (1,t,x) = E (t,x) ∧ F (t,0,x) = D (0,x) := by
  let Z := Time × Time × M
  let a : Time × Z → Time := fun z => convexComb (side z.2.1) z.2.1 z.1
  let b : Time × Z → Time := fun z => convexComb (level z.2.1 z.2.2.1) z.2.2.1 z.1
  let u : Time × Z → ℝ × ℝ × M := fun z => ((a z).val,(b z).val,z.2.2.2)
  have hu : Continuous u := by
    unfold u a b
    simp only [coe_convexComb]
    unfold side level
    unfold Z
    fun_prop
  let N := fun z => normalSpace M (fun x => H ((a z).val,(b z).val,x)) z.2.2.2
  let P := fun z => proj M (fun x => H ((a z).val,(b z).val,x)) z.2.2.2
  have cp : Continuous P := by
    apply continuous_proj (J := 𝓘(ℝ).prod (𝓘(ℝ).prod M.model)) M
      (fun w x => H (w.1,w.2.1,x)) (fun w => w.2.2) (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ univ)) _
      (contMDiff_snd.comp contMDiff_snd)
      (fun w hw => he ⟨_,hw.1⟩ ⟨_,hw.2.1⟩) u hu (fun z => ⟨(a z).2,(b z).2,trivial⟩)
    exact hs.comp (((contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_fst.comp (contMDiff_snd.comp contMDiff_fst)).prodMk contMDiff_snd)).contMDiffOn)
      (fun z hz => ⟨hz.1.1,hz.1.2.1,trivial⟩)
  have bot (s : Time) : (fun y => H (s.val,0,y)) = fun y => H (0,0,y) := funext (hb s)
  have hn (z : Z) : (edge D E z).normal = N (0,z) := by
    obtain ⟨s,t,x⟩ := z
    simp only [edge,N,a,b,convexComb_zero]
    split
    · rename_i hs'
      by_cases hl : s.val ≤ 1/4
      · rw [side_left s hl]
        exact (normal_iff _ _ _ _).mp (nd _ _)
      rw [level_zero s t (by linarith) (by linarith)]
      change _ = normalSpace M (fun y => H ((side s).val,0,y)) x
      rw [bot]
      exact (normal_iff _ _ _ _).mp (nd 0 x)
    · rename_i hs'
      by_cases hr : 3/4 ≤ s.val
      · rw [side_right s hr]
        exact (normal_iff _ _ _ _).mp (ne _ _)
      rw [level_zero s t (by linarith) (by linarith), ← h]
      change _ = normalSpace M (fun y => H ((side s).val,0,y)) x
      rw [bot]
      exact (normal_iff _ _ _ _).mp (nd 0 x)
  obtain ⟨F,cF,nF,eF⟩ := transportFamily N P cp (fun _ => projects_proj _ _ _)
    (edge D E) (edge_family hd hf h) hn
  refine ⟨F,cF,?_,?_⟩
  · intro s t x
    rw [normal_iff,nF]
    simp only [N,a,b,convexComb_one]
  intro t x
  have l : side 0 = 0 := side_left _ (by norm_num)
  have k : side 1 = 1 := side_right _ (by norm_num)
  refine ⟨?_,?_,?_⟩
  · rw [eF _ (fun s => by simp only [N,a,b,l,level_left,convexComb_eq])]
    simp [edge]
  · rw [eF _ (fun s => by simp only [N,a,b,k,level_right,convexComb_eq])]
    norm_num [edge]
  · have e (s : Time) : N (s,t,0,x) = normalSpace M (fun y => H (0,0,y)) x := by
      simp only [N,b,level_bot,convexComb_eq]
      exact congrArg (fun f => normalSpace M f x) (bot _)
    rw [eF _ (fun s => (e s).trans (e 0).symm)]
    simp [edge,level_bot,h]

variable {k : ℕ}
def first (d k : ℕ) : V (d+k) →ₗ[ℝ] V d where
  toFun v i := v (Fin.castAdd k i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def block (S : Submodule ℝ (V d)) (k : ℕ) := S.comap (first d k)

def join (S : Submodule ℝ (V d)) (k : ℕ) : (S × V k) ≃ₗ[ℝ] block S k where
  toFun v := ⟨Fin.append v.1.val v.2,by
    change (fun i => Fin.append v.1.val v.2 (Fin.castAdd k i)) ∈ S
    simpa only [Fin.append_left] using v.1.property⟩
  invFun w := (⟨first d k w.val,w.property⟩,fun i => w.val (Fin.natAdd d i))
  left_inv v := by ext <;> simp [first]
  right_inv w := by
    apply Subtype.ext
    funext i
    cases i using Fin.addCases <;> simp [first]
  map_add' v w := by
    apply Subtype.ext
    funext i
    cases i using Fin.addCases <;> simp
  map_smul' c v := by
    apply Subtype.ext
    funext i
    cases i using Fin.addCases <;> simp

open Module
lemma matrix_map {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (b c : Basis (Fin r) ℝ E) (L : E ≃ₗ[ℝ] F) :
    (b.map L).toMatrix (c.map L) = b.toMatrix c := by
  ext i j
  simp [Basis.toMatrix_apply]

def joined (b : Basis (Fin r) ℝ S) (c : Basis (Fin k) ℝ (V k)) :=
  ((b.prod c).reindex finSumFinEquiv).map (join S k)

lemma det_joined (b b' : Basis (Fin r) ℝ S) (c c' : Basis (Fin k) ℝ (V k)) :
    ((joined b c).toMatrix (joined b' c')).det =
      (b.toMatrix b').det * (c.toMatrix c').det := by
  unfold joined
  rw [matrix_map, ← Matrix.det_fromBlocks_zero₂₁ _ (0 : Matrix (Fin r) (Fin k) ℝ),
    ← Matrix.det_reindex_self finSumFinEquiv (Matrix.fromBlocks _ _ _ _)]
  congr 1
  ext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp [Matrix.reindex_apply,Basis.toMatrix_apply]

open Classical in
def sgn (x : ℝ) : ℝ := if 0 < x then 1 else -1

lemma sgn_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : sgn (x*y) = sgn x * sgn y := by
  rcases lt_or_gt_of_ne hx with hx|hx <;> rcases lt_or_gt_of_ne hy with hy|hy
  · simp [sgn,hx.not_gt,hy.not_gt,mul_pos_of_neg_of_neg hx hy]
  · simp [sgn,hx.not_gt,hy,(mul_neg_of_neg_of_pos hx hy).not_gt]
  · simp [sgn,hx,hy.not_gt,(mul_neg_of_pos_of_neg hx hy).not_gt]
  · simp [sgn,hx,hy,mul_pos hx hy]

lemma dn {E : Type} [AddCommGroup E] [Module ℝ E] (a b : Basis (Fin r) ℝ E) :
    (a.toMatrix b).det ≠ 0 := by rw [← Basis.det_apply]; exact (a.isUnit_det b).ne_zero

open Classical in
abbrev grass (g : StructureGroup) (S : Submodule ℝ (V q)) (b : Basis (Fin r) ℝ S)
    (z : ℝ) (hz : g = .SO → |z| = 1)
    (hu : g = .U → Even r ∧ complexPlane S) (hf : g = .framed → q = r ∧ S = ⊤) :
    Grass g r q where
  space := S
  rank := by simpa using finrank_eq_card_basis b
  unitary := hu
  standard := hf
  sign a := if g = .SO then sgn (b.toMatrix a).det * z else 1
  unsigned h _ := ite_eq_right h
  oriented h a c := by
    simp only [ite_eq_left h]
    constructor
    · rw [abs_mul,hz h,mul_one]
      unfold sgn
      split <;> simp
    · rw [← b.toMatrix_mul_toMatrix a c, Matrix.det_mul,sgn_mul (dn b a) (dn a c)]
      change _ = sgn (a.toMatrix c).det * _
      ring

abbrev std (k : ℕ) := Pi.basisFun ℝ (Fin k)
abbrev topL (k : ℕ) : (⊤ : Submodule ℝ (V k)) ≃ₗ[ℝ] V k := Submodule.topEquiv

abbrev trivialBlock (g : StructureGroup) (hk : Even k) : Datum g k k k :=
  ⟨⊤,grass g ⊤ ((std k).map (topL k).symm) 1 (by simp)
    (fun _ => ⟨hk,hk,fun _ _ _ _ => trivial⟩) (fun _ => ⟨rfl,rfl⟩),LinearEquiv.refl _ _⟩

lemma trivial_sign (hg : g = .SO) (hk : Even k)
    (v : Basis (Fin k) ℝ (⊤ : Submodule ℝ (V k))) :
    orient (trivialBlock g hk) v = sgn ((std k).toMatrix (v.map (topL k))).det := by
  unfold orient trivialBlock grass
  simp only [hg,ite_true,mul_one]
  congr 2

lemma standard (g : StructureGroup) (hk : Even k) : Standard (trivialBlock g hk) := by
  refine ⟨rfl,fun _ => rfl,fun hg v => ?_⟩
  erw [trivial_sign hg hk v]
  rfl

abbrev stabilize (a : Datum g r d q) (hk : Even k) : Datum g (r+k) (d+k) (q+k) :=
  let b := finBasisOfFinrankEq ℝ _ a.plane.rank
  ⟨block a.normal k, grass g (block a.plane.space k) (joined b (std k)) (a.plane.sign b)
    (fun h => (a.plane.oriented h b b).1)
    (by
      intro h
      obtain ⟨hr,hq,hc⟩ := a.plane.unitary h
      refine ⟨hr.add hk,hq.add hk,?_⟩
      intro v hv w hw
      exact hc (first q k v) hv (first q k w) (fun i j hi hj =>
        hw (Fin.castAdd k i) (Fin.castAdd k j) hi hj))
    (by
      intro h
      obtain ⟨hr,ht⟩ := a.plane.standard h
      exact ⟨by rw [hr],by simp [block,ht]⟩),
    (join a.normal k).symm.trans
      ((a.iso.prodCongr (LinearEquiv.refl ℝ (V k))).trans (join a.plane.space k))⟩

lemma stab_basis (a : Datum g r d q) (hk : Even k)
    (u : Basis (Fin r) ℝ a.normal) (v : Basis (Fin k) ℝ (V k)) :
    (joined u v).map (stabilize a hk).iso = joined (u.map a.iso) v := by
  ext i : 1
  unfold joined
  simp only [Basis.map_apply,Basis.reindex_apply]
  unfold stabilize
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  apply congrArg (join a.plane.space k)
  cases finSumFinEquiv.symm i <;> ext <;> simp

lemma stab_orient (a : Datum g r d q) (hk : Even k)
    (u : Basis (Fin r) ℝ a.normal) (v : Basis (Fin k) ℝ (⊤ : Submodule ℝ (V k))) :
    orient (stabilize a hk) (joined u (v.map (topL k))) =
      orient a u * orient (trivialBlock g hk) v := by
  by_cases hg : g = .SO
  · rw [trivial_sign hg]
    unfold orient
    erw [stab_basis a hk u (v.map (topL k))]
    let b := finBasisOfFinrankEq ℝ _ a.plane.rank
    unfold stabilize grass
    simp only [ite_eq_left hg,det_joined,sgn_mul (dn _ _) (dn _ _)]
    rw [(a.plane.oriented hg b (u.map a.iso)).2]
    unfold sgn
    ring
  · unfold orient
    rw [Grass.unsigned _ hg,Grass.unsigned _ hg,Grass.unsigned _ hg,mul_one]

lemma joined_left (u : Basis (Fin r) ℝ S) (v : Basis (Fin k) ℝ (V k)) (i : Fin r) :
    (joined u v (Fin.castAdd k i)).val = Fin.append (u i).val (0 : V k) := by
  simp [joined, join]

lemma joined_right (u : Basis (Fin r) ℝ S) (v : Basis (Fin k) ℝ (V k)) (i : Fin k) :
    (joined u v (Fin.natAdd r i)).val = Fin.append (0 : V d) (v i) := by
  simp [joined, join]

lemma ordered (a : Datum g r d q) (hk : Even k) :
    OrderedSum a (trivialBlock g hk) (stabilize a hk) rfl rfl := by
  refine ⟨rfl,?_,?_⟩
  · intro v w
    refine ⟨join a.normal k (v,w.val),rfl,?_⟩
    unfold stabilize
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    rfl
  · intro u v
    refine ⟨joined u (v.map (topL k)),stab_orient a hk u v,rfl,?_⟩
    intro i
    simp only [resize,Fin.cast_refl,Function.comp_id,id_eq]
    cases i using Fin.addCases
    · rw [Fin.append_left]; exact joined_left _ _ _
    · rw [Fin.append_right]; exact joined_right _ _ _

lemma append_cont {v : Y → V d} {w : Y → V k} (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun y => Fin.append (v y) (w y)) := by
  apply continuous_pi
  intro i
  cases i using Fin.addCases with
  | left i => simp only [Fin.append_left]; exact (continuous_apply i).comp hv
  | right i => simp only [Fin.append_right]; exact (continuous_apply i).comp hw

lemma joined_cont {S : Y → Submodule ℝ (V d)} (u : ∀ y, Basis (Fin r) ℝ (S y))
    (hu : ∀ i, Continuous (fun y => (u y i).val)) (v : Basis (Fin k) ℝ (V k))
    (i : Fin (r+k)) : Continuous (fun y => (joined (u y) v i).val) := by
  cases i using Fin.addCases with
  | left i => simp only [joined_left]; exact append_cont (hu i) continuous_const
  | right i => simp only [joined_right]; exact continuous_const

lemma stab_family {A : Y → Datum g r d q} (ha : Family A) (hk : Even k) :
    Family (fun y => stabilize (A y) hk) := by
  intro x
  obtain ⟨U,ho,hx,b,hb,hc,hs⟩ := ha x
  let v := (std k).map (topL k).symm
  let w := v.map (topL k)
  refine ⟨U,ho,hx,fun y => joined (b y) w,joined_cont b hb w,?_,?_⟩
  · intro i
    have he (y : U) :
        (stabilize (A y.val) hk).iso (joined (b y) w i) =
        joined ((b y).map (A y.val).iso) w i := by
      exact congrArg (fun c => c i) (stab_basis (A y.val) hk (b y) w)
    have eq : (fun y : U => ((stabilize (A y.val) hk).iso (joined (b y) w i)).val) =
        fun y => (joined ((b y).map (A y.val).iso) w i).val := funext fun y => congrArg Subtype.val (he y)
    erw [eq]
    exact joined_cont (fun y => (b y).map (A y.val).iso)
      (fun j => by simp only [Basis.map_apply]; exact hc j) w i
  · intro y
    exact (stab_orient (A y.val) hk (b y) v).trans
      ((congrArg (· * orient (trivialBlock g hk) v) (hs y)).trans
        (stab_orient (A x) hk (b ⟨x,hx⟩) v).symm)

def pad (d k : ℕ) : V d →ₗ[ℝ] V (d+k) where
  toFun v := Fin.append v (0 : V k)
  map_add' v w := by ext i; cases i using Fin.addCases <;> simp
  map_smul' c v := by ext i; cases i using Fin.addCases <;> simp

lemma stab_normal {M : Manifold} {f : M → V d} (hf : Embedded M f)
    {x : M} {a : Datum g r d q} (ha : NormalAt M f x a) (hk : Even k) :
    NormalAt M (fun y => Fin.append (f y) (0 : V k)) x (stabilize a hk) := by
  let L := (pad d k).toContinuousLinearMap
  have he (v : Tangent M x) :
      (mfderiv M.model 𝓘(ℝ,V (d+k)) (L ∘ f) x v : V (d+k)) =
        Fin.append (mfderiv M.model 𝓘(ℝ,V d) f x v : V d) (0 : V k) := by
    rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt (hf.1.mdifferentiable (by simp) x),
      mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
    rfl
  intro w
  change first d k w ∈ a.normal ↔ ∀ v : Tangent M x,
    ∑ i, w i * (mfderiv M.model 𝓘(ℝ,V (d+k)) (L ∘ f) x v : V (d+k)) i = 0
  rw [ha]
  apply forall_congr'
  intro v
  rw [he]
  suffices ∀ z : V d, (∑ i, first d k w i * z i) = 0 ↔
      (∑ i, w i * Fin.append z (0 : V k) i) = 0 from this _
  intro z
  rw [Fin.sum_univ_add]
  simp [first]

def pack (d : ℕ) : Eu d × Eu d →ₗ[ℝ] V (d+(d+d)) where
  toFun p := Fin.append (flat d p.1) (Fin.append (flat d p.2) (0 : V d))
  map_add' p q := by
    ext i
    cases i using Fin.addCases with
    | left i => simp
    | right i => cases i using Fin.addCases <;> simp only [Pi.add_apply,Pi.smul_apply,Fin.append_right,Fin.append_left] <;> simp
  map_smul' c p := by
    ext i
    cases i using Fin.addCases with
    | left i => simp
    | right i => cases i using Fin.addCases <;> simp only [Pi.add_apply,Pi.smul_apply,Fin.append_right,Fin.append_left] <;> simp

def unpack (d : ℕ) : V (d+(d+d)) →ₗ[ℝ] Eu d × Eu d where
  toFun v := ((flat d).symm (first d (d+d) v),
    (flat d).symm (fun i => v (Fin.natAdd d (Fin.castAdd d i))))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma recover (p : Eu d × Eu d) : unpack d (pack d p) = p := by
  ext i <;> simp [unpack,pack,first,flat]

lemma pack_zero (v : V d) :
    pack d ((flat d).symm v,0) = Fin.append v (0 : V (d+d)) := by
  ext i
  cases i using Fin.addCases with
  | left i => simp [pack,flat]
  | right i => cases i using Fin.addCases <;> simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_right,Fin.append_left] <;> simp

lemma toPath (M : Manifold) [CompactSpace M] (f : ℝ × M → V d)
    (hf : ContMDiffOn (𝓘(ℝ).prod M.model) 𝓘(ℝ,V d) ∞ f (Icc 0 1 ×ˢ univ))
    (he : ∀ t : Time, Embedded M (fun x => f (t.val,x))) :
    CollarSpec.Path M (fun t x => (flat d).symm (f (t,x))) := by
  let L := (flat d).symm.toContinuousLinearMap
  refine ⟨L.contDiff.contMDiff.comp_contMDiffOn hf,?_⟩
  intro t ht
  have h := he ⟨t,ht⟩
  exact Collars.regular_of_recovery (L.contDiff.comp_contMDiff h.1)
    (show CollarSpec.Regular M (fun x => f (t,x)) from h) (flat d).toContinuousLinearMap
    (fun x => (flat d).apply_symm_apply _)

set_option maxHeartbeats 1600000 in
theorem independent : IsotopyLiftSpec.independent := by
  intro g n X _ A f h D E hf hh hd he h1
  have : CompactSpace A.M := A.closed.1
  obtain ⟨G,cG,eG,g0,g1⟩ := Collars.relative A.M A.d _ _
    (toPath A.M f hf.1 hf.2.1) (toPath A.M h hh.1 hh.2.1)
    (funext fun x => congrArg (flat A.d).symm ((hf.2.2 x).trans (hh.2.2 x).symm))
    (funext fun x => congrArg (flat A.d).symm (h1 x))
  let k := A.d + A.d
  have hk : Even k := ⟨_,rfl⟩
  let H := fun z : ℝ × ℝ × A.M => pack A.d (G z.1 z.2.1 z.2.2)
  let L := (pack A.d).toContinuousLinearMap
  have sm : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ).prod A.M.model)) 𝓘(ℝ,V (A.d+k)) ∞ H
      (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ univ)) := L.contDiff.contMDiff.comp_contMDiffOn cG
  have em (s t : Time) : Embedded A.M (fun y => H (s.val,t.val,y)) := by
    have hr := (eG _ s.property).2 _ t.property
    exact Collars.regular_of_recovery (L.contDiff.comp_contMDiff hr.1) hr
      (unpack A.d).toContinuousLinearMap (fun _ => recover _)
  have left (t : ℝ) (x : A.M) : H (0,t,x) = Fin.append (f (t,x)) (0 : V k) := by
    unfold H
    rw [(g0 t x).1]
    exact pack_zero _
  have right (t : ℝ) (x : A.M) : H (1,t,x) = Fin.append (h (t,x)) (0 : V k) := by
    unfold H
    rw [(g0 t x).2]
    exact pack_zero _
  have bot (s : ℝ) (x : A.M) : H (s,0,x) = Fin.append (A.emb x) (0 : V k) := by
    unfold H
    rw [(g1 s x).1,← hf.2.2 x]
    exact pack_zero _
  have top (s : ℝ) (x : A.M) : H (s,1,x) = Fin.append (f (1,x)) (0 : V k) := by
    unfold H
    rw [(g1 s x).2]
    exact pack_zero _
  have nd (t : Time) (x : A.M) :
      NormalAt A.M (fun y => H (0,t.val,y)) x (stabilize (D (t,x)) hk) := by
    rw [funext (left t.val)]
    exact stab_normal (hf.2.1 t) (hd.2.1 t x) hk
  have ne (t : Time) (x : A.M) :
      NormalAt A.M (fun y => H (1,t.val,y)) x (stabilize (E (t,x)) hk) := by
    rw [funext (right t.val)]
    exact stab_normal (hh.2.1 t) (he.2.1 t x) hk
  obtain ⟨F,cF,nF,eF⟩ := square A.M H sm em
    (fun s x => (bot s.val x).trans (bot 0 x).symm) _ _ (stab_family hd.1 hk)
    (stab_family he.1 hk) (fun x => by rw [hd.2.2,he.2.2]) nd ne
  refine ⟨k,trivialBlock g hk,standard g hk,H,F,sm,cF,
    fun s t => ⟨em s t,nF s t⟩,fun t x => ⟨left _ _,right _ _,bot _ _,top _ _,?_,?_,?_⟩⟩
  · rw [(eF t x).1]
    exact ordered _ hk
  · rw [(eF t x).2.1]
    exact ordered _ hk
  · exact (eF t x).2.2.trans (eF 0 x).1.symm

end IndexGeometry.TOP05.IsotopyLift
