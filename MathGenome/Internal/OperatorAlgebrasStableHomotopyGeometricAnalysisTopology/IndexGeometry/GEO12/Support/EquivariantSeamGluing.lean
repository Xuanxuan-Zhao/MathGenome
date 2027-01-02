import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantSeamGluing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantSeamSmoothing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalTriple
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantQuantization
import Mathlib.Geometry.Manifold.PartitionOfUnity
noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative.Neighborhood
open Filter Topology Set TopologicalSpace
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 2200000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold} [MulAction G U]
  [ContMDiffSMul I U.model ∞ G U] {D : Psi.Summand U}

@[instance_reducible] def action (W : Opens U) (stable : ∀ g : G, ∀ x ∈ W, g • x ∈ W) : MulAction G W where
  smul g x := ⟨g • x.val,stable g x.val x.property⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

lemma smoothAction (W : Opens U) (stable : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    let := action W stable
    ContMDiffSMul I U.model ∞ G W := by
  let := action W stable
  constructor
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  exact (contMDiff_smul (I := I) (I' := U.model) (G := G) (M := U)).comp
    (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd))

abbrev Vec (D : Psi.Summand U) (s : Finset U) := s → Fin D.B.rank → ℂ

structure Projection (a : SummandAction (G := G) I D) (W : Opens U)
    (stable : ∀ g : G, ∀ x ∈ W, g • x ∈ W) (s : Finset U) where
  i : ∀ x : W, D.fiber x.val →ₗ[ℂ] Vec D s
  r : ∀ x : W, Vec D s →ₗ[ℂ] D.fiber x.val
  left : ∀ x v, r x (i x v) = v
  embed : ∀ u w (x : W), x.val ∈ D.B.patch u →
    ContMDiffAt U.model 𝓘(ℝ,Vec D s) ∞
      (fun y : W => i y (D.project y.val ((D.B.coord u y.val).symm w))) x
  retract : ∀ u w (x : W), x.val ∈ D.B.patch u →
    ContMDiffAt U.model 𝓘(ℝ,Fin D.B.rank → ℂ) ∞
      (fun y : W => D.B.coord u y.val (r y w).val) x
  smooth : letI := action W stable
    ∀ v, ContMDiff (I.prod U.model) 𝓘(ℝ,Vec D s) ∞
      (fun p : G × W => i p.2 (a.act p.1 p.2.val (r (p.1⁻¹ • p.2) v)))

variable [LocallyCompactSpace U] [BoundarylessManifold U.model U]
omit [BoundarylessManifold U.model U] in
lemma weights (W : Opens U) (s : Finset U)
    (cover : ∀ x : W, ∃ j : s, x.val ∈ D.B.patch j.val) :
    ∃ (u v : s → W → ℂ),
      (∀ j, ContMDiff U.model 𝓘(ℝ,ℂ) ∞ (u j)) ∧
      (∀ j, ContMDiff U.model 𝓘(ℝ,ℂ) ∞ (v j)) ∧
      (∀ j (x : W), x.val ∉ D.B.patch j.val → ∀ᶠ y in 𝓝 x, u j y = 0) ∧
      (∀ j (x : W), x.val ∉ D.B.patch j.val → ∀ᶠ y in 𝓝 x, v j y = 0) ∧
      ∀ x, ∑ j, u j x * v j x = 1 := by
  classical
  have : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  let V (j : s) : Set W := Subtype.val ⁻¹' D.B.patch j.val
  have ho (j : s) : IsOpen (V j) := (D.B.opened _).preimage continuous_subtype_val
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate U.model isClosed_univ
    V ho (fun x _ => mem_iUnion.mpr (cover x))
  choose χ hz he _ using fun j : s =>
    exists_contMDiffMap_zero_one_nhds_of_isClosed U.model (n := ⊤)
      (ho j).isClosed_compl (isClosed_tsupport (ρ j))
      (subset_compl_iff_disjoint_left.mp (by simpa using hρ j))
  refine ⟨fun j x => ρ j x,fun j x => χ j x,
    fun j => Complex.ofRealCLM.contMDiff.comp (ρ j).contMDiff,
    fun j => Complex.ofRealCLM.contMDiff.comp (χ j).contMDiff,?_,?_,?_⟩
  · intro j x hx
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hρ j h))] with y hy
    simp [hy]
  · intro j x hx
    filter_upwards [(hz j).filter_mono (nhds_le_nhdsSet (show x ∈ (V j)ᶜ from hx))] with y hy
    simp [hy]
  · intro x
    have e := ρ.sum_eq_one (mem_univ x)
    rw [finsum_eq_sum_of_fintype] at e
    rw [← Complex.ofReal_one, ← e, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : ρ j x = 0
    · simp [h]
    · simp [(he j).self_of_nhdsSet x (subset_closure h)]

private lemma scale {N Z : Type} [TopologicalSpace N] [ChartedSpace H N]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] {x : N} {p : Prop}
    {c : N → ℂ} {f : N → Z} (hc : ContMDiffAt I 𝓘(ℝ,ℂ) ∞ c x)
    (hz : ¬p → ∀ᶠ y in 𝓝 x, c y = 0)
    (hf : p → ContMDiffAt I 𝓘(ℝ,Z) ∞ f x) :
    ContMDiffAt I 𝓘(ℝ,Z) ∞ (fun y => c y • f y) x := by
  by_cases h : p
  · let B : ℂ →L[ℝ] Z →L[ℝ] Z := ContinuousLinearMap.lsmul ℝ ℂ
    exact (B.contMDiff.contMDiffAt.comp x hc).clm_apply (hf h)
  apply (contMDiffAt_const (c := (0 : Z))).congr_of_eventuallyEq
  filter_upwards [hz h] with y hy
  simp [hy]

variable [IsTopologicalGroup G] [LieGroup I ∞ G]

omit [IsTopologicalGroup G] [BoundarylessManifold U.model U] in
lemma project (a : SummandAction (G := G) I D) (W : Opens U)
    (stable : ∀ g : G, ∀ x ∈ W, g • x ∈ W) (s : Finset U)
    (cover : ∀ x : W, ∃ j : s, x.val ∈ D.B.patch j.val) :
    Nonempty (Projection a W stable s) := by
  classical
  let := action W stable
  have := smoothAction (I := I) W stable
  obtain ⟨u,v,hu,hv,zu,zv,h⟩ := weights (D := D) W s cover
  let i (x : W) : D.fiber x.val →ₗ[ℂ] Vec D s :=
    LinearMap.pi fun j : s => v j x •
      ((D.B.coord j x.val).toLinearMap.comp (D.fiber x.val).subtype)
  let r (x : W) : Vec D s →ₗ[ℂ] D.fiber x.val :=
    ∑ j : s, u j x • ((D.project x.val).comp
      ((D.B.coord j x.val).symm.toLinearMap.comp (LinearMap.proj j)))
  have ri (x : W) (w : Vec D s) : r x w =
      ∑ j : s, u j x • D.project x.val ((D.B.coord j x.val).symm (w j)) := by
    simp [r,LinearMap.sum_apply]
  have ii (x : W) (w : D.fiber x.val) (j : s) :
      i x w j = v j x • D.B.coord j x.val w.val := rfl
  have coord {j k : U} (w : Fin D.B.rank → ℂ) {x : W}
      (hj : x.val ∈ D.B.patch j) (hk : x.val ∈ D.B.patch k) :
      ContMDiffAt U.model 𝓘(ℝ,Fin D.B.rank → ℂ) ∞
        (fun y : W => D.B.coord j y.val (D.project _ ((D.B.coord k y.val).symm w)).val) x := by
    have f : ContMDiff U.model (I.prod U.model) ∞ (fun y : W => ((1:G),y.val)) :=
      contMDiff_const.prodMk contMDiff_subtype_val
    have H := (a.regular j k w 1 x.val hj (by simpa using hk)).comp x (f x)
    apply H.congr_of_eventuallyEq
    filter_upwards with y
    exact congrArg (fun z : D.fiber y.val => D.B.coord j y.val z.val)
      (a.unit (fun z => D.project _ ((D.B.coord k z).symm w)) y.val).symm
  refine ⟨i,r,?_,?_,?_,?_⟩
  · intro x w
    have eq : D.project _ w.val = w := Subtype.ext (sub_eq_zero.mp w.property)
    simp only [ri,ii,map_smul,LinearEquiv.symm_apply_apply,eq,smul_smul,
      ← Finset.sum_smul,h,one_smul]
  · intro k w x hx
    apply contMDiffAt_pi_module_iff.mpr
    intro j
    exact scale (hv j x) (zv j x) (fun hj => coord w hj hx)
  · intro k w x hx
    let B (y : W) := (D.B.coord k y.val).toLinearMap.comp (D.fiber y.val).subtype
    change ContMDiffAt U.model 𝓘(ℝ,Fin D.B.rank → ℂ) ∞ (fun y => B y (r y w)) x
    simp only [ri,map_sum,map_smul]
    apply contMDiffAt_finsetSum
    intro j _
    exact scale (hu j x) (zu j x) (fun hj => coord (w j) hx hj)
  intro w p
  have base : ContMDiff (I.prod U.model) U.model ∞ (fun q : G × W => q.1⁻¹ • q.2) :=
    (contMDiff_smul (I := I) (I' := U.model) (G := G) (M := W)).comp
      (((contMDiff_inv I ∞).comp contMDiff_fst).prodMk contMDiff_snd)
  have sub : ContMDiff (I.prod U.model) (I.prod U.model) ∞
      (fun q : G × W => (q.1,q.2.val)) :=
    contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
  apply contMDiffAt_pi_module_iff.mpr
  intro j
  let B (q : G × W) : D.fiber (q.1⁻¹ • q.2).val →ₗ[ℂ] (Fin D.B.rank → ℂ) :=
    (D.B.coord j q.2.val).toLinearMap.comp
      ((D.fiber q.2.val).subtype.comp (a.act q.1 q.2.val))
  change ContMDiffAt (I.prod U.model) 𝓘(ℝ,Fin D.B.rank → ℂ) ∞
    (fun q : G × W => v j q.2 • B q (r (q.1⁻¹ • q.2) w)) p
  simp only [ri,map_sum,map_smul,Finset.smul_sum]
  apply contMDiffAt_finsetSum
  intro k _
  apply scale ((hv j).comp contMDiff_snd p)
    (p := p.2.val ∈ D.B.patch j) (fun hn => continuousAt_snd.eventually (zv j _ hn))
  intro hj
  apply scale ((hu k).comp base p)
    (p := (p.1⁻¹ • p.2).val ∈ D.B.patch k)
    (fun hn => base.continuous.continuousAt.eventually (zu k _ hn))
  intro hk
  exact (a.regular _ _ _ p.1 p.2.val hj hk).comp p (sub p)

namespace Projection
omit [ContMDiffSMul I U.model ∞ G U] [LocallyCompactSpace U] [BoundarylessManifold U.model U]
  [IsTopologicalGroup G] [LieGroup I ∞ G]
variable {a : SummandAction (G := G) I D} {W : Opens U}
    {stable : ∀ g : G, ∀ x ∈ W, g • x ∈ W} {s : Finset U}
    (d : Projection a W stable s)
local notation "actW" => action W stable

def field (v : Vec D s) (x : U) : D.fiber x := by
  classical
  exact if hx : x ∈ W then d.r ⟨x,hx⟩ v else 0

lemma field_val (v : Vec D s) (x : W) : d.field v x.val = d.r x v := by
  simp [field,x.property]

def matrix (p : G × W) : Vec D s →ₗ[ℂ] Vec D s :=
  let := actW
  (d.i p.2).comp ((a.act p.1 p.2.val).comp (d.r (p.1⁻¹ • p.2)))

def cocycle (p : G × W) : Vec D s →L[ℂ] Vec D s := (d.matrix p).toContinuousLinearMap

lemma cocycle_apply (g : G) (x : W) (v : Vec D s) :
    d.cocycle (g,x) v = d.i x (a.act g x.val (d.field v _)) := by
  let := actW
  rw [show d.field v (g⁻¹ • x.val) = d.r (g⁻¹ • x) v from d.field_val v (g⁻¹ • x)]
  rfl

lemma unit (x : W) (v : Vec D s) : d.cocycle (1,x) v = d.i x (d.r x v) := by
  rw [d.cocycle_apply,a.unit (d.field v),d.field_val]

lemma law : letI := actW
    ∀ (g h : G) (x : W) (v : Vec D s),
      d.cocycle (g,x) (d.cocycle (h,g⁻¹ • x) v) = d.cocycle (g*h,x) v := by
  let := actW
  intro g h x v
  change d.i x (a.act g x.val (d.r (g⁻¹ • x) (d.cocycle (h,g⁻¹ • x) v))) = _
  rw [d.cocycle_apply,d.left,d.cocycle_apply]
  exact congrArg (d.i x) (a.mul (d.field v) g h x.val)

lemma smoothCocycle : ContMDiff (I.prod U.model) 𝓘(ℝ,Vec D s →L[ℂ] Vec D s) ∞ d.cocycle := by
  let F := Vec D s
  let b := Module.finBasis ℂ F
  let eval : (F →L[ℂ] F) →ₗ[ℂ] (Fin (Module.finrank ℂ F) → F) :=
    { toFun := fun t j => t (b j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : eval.ker = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    intro u v h
    exact ContinuousLinearMap.coe_injective (b.ext fun j => congrFun h j)
  obtain ⟨l,hl⟩ := eval.exists_leftInverse_of_injective he
  have test : ContMDiff (I.prod U.model) 𝓘(ℝ,Fin (Module.finrank ℂ F) → F) ∞
      (fun y => eval (d.cocycle y)) :=
    contMDiff_pi_module_iff.mpr fun j => d.smooth (b j)
  have eq : d.cocycle = l.toContinuousLinearMap.restrictScalars ℝ ∘
      (fun y => eval (d.cocycle y)) := funext fun y => (DFunLike.congr_fun hl (d.cocycle y)).symm
  rw [eq]
  exact (l.toContinuousLinearMap.restrictScalars ℝ).contMDiff.comp test
end Projection

variable [CompactSpace G]

/-- An equivariant splitting on a neighborhood of the support. Smoothness
in the finite representation is recorded by point evaluations. -/
structure Split {a : SummandAction (G := G) I D} {W : Opens U}
    {stable : ∀ g : G, ∀ x ∈ W, g • x ∈ W} {s : Finset U}
    (d : Projection a W stable s) (K : Set U) where
  P : Submodule ℂ (W → Vec D s)
  finite : FiniteDimensional ℂ P
  regular : ∀ w : P, ContMDiff U.model 𝓘(ℝ,Vec D s) ∞ w.val
  R : Representation ℂ G P
  translates : letI := action W stable
    ∀ g (w : P) (x : W), (R g w).val x = d.cocycle (g,x) (w.val (g⁻¹ • x))
  j : W → Vec D s →ₗ[ℂ] P
  smooth : ∀ v y, ContMDiff U.model 𝓘(ℝ,Vec D s) ∞ (fun x => (j x v).val y)
  V : Set W
  opened : IsOpen V
  contains : Subtype.val ⁻¹' K ⊆ V
  invariant : letI := action W stable
    ∀ g : G, ∀ x ∈ V, g • x ∈ V
  left : ∀ x ∈ V, ∀ v, d.r x ((j x (d.i x v)).val x) = v
  embed : letI := action W stable
    ∀ g x v, j x (d.i x (a.act g x.val v)) = R g (j (g⁻¹ • x) (d.i (g⁻¹ • x) v))
  retract : letI := action W stable
    ∀ g x (w : P), d.r x ((R g w).val x) = a.act g x.val (d.r (g⁻¹ • x) (w.val (g⁻¹ • x)))

theorem stabilize (cut : cutoffSpec) (split : splittingSpec)
    {ι : Type} [Fintype ι] (ρ : G → Matrix ι ι ℝ)
    (hc : ∀ i j, Continuous (fun g => ρ g i j)) (hm : ∀ g h, ρ (g*h) = ρ g * ρ h)
    (hi : Function.Injective ρ) (a : SummandAction (G := G) I D)
    {K O : Set U} (hk : IsCompact K) (ho : IsOpen O) (sub : K ⊆ O)
    (inv : ∀ g : G, ∀ x ∈ O, g • x ∈ O) :
    ∃ (W : Opens U) (stable : ∀ g : G, ∀ x ∈ W, g • x ∈ W)
      (s : Finset U) (d : Projection a W stable s),
      K ⊆ W ∧ closure (W : Set U) ⊆ O ∧ IsCompact (closure (W : Set U)) ∧
      Nonempty (Split d K) := by
  classical
  obtain ⟨χ,C,hχ,_,hiv,h1,hC,cs,_,h0⟩ := cut I U.model K O hk ho sub inv
  let W : Opens U := ⟨{x | χ x ≠ 0},isOpen_ne_fun hχ.continuous continuous_const⟩
  have wk : K ⊆ W := by
    intro x hx
    have h : χ x = 1 := show x ∈ {z | χ z = 1} from interior_subset (h1 hx)
    exact show χ x ≠ 0 from h.symm ▸ (one_ne_zero : (1:ℝ) ≠ 0)
  have wc : (W : Set U) ⊆ C := fun x hx => by_contra fun h => hx (h0 x h)
  have stable (g : G) (x : U) (hx : x ∈ W) : g • x ∈ W :=
    show χ (g • x) ≠ 0 from (hiv g x).symm ▸ (show χ x ≠ 0 from hx)
  obtain ⟨s,hs⟩ := hC.elim_finite_subcover D.B.patch D.B.opened
    (fun x _ => mem_iUnion.mpr ⟨x,D.B.covers x⟩)
  obtain ⟨d⟩ := project a W stable s (by
    intro x
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (hs (wc x.property))
    exact ⟨⟨j,hj⟩,hx⟩)
  have cl := closure_minimal wc hC.isClosed
  refine ⟨W,stable,s,d,wk,cl.trans cs,hC.of_isClosed_subset isClosed_closure cl,?_⟩
  let := action W stable
  have := smoothAction (I := I) W stable
  have : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  have hK : IsCompact ((Subtype.val : W → U) ⁻¹' K) := by
    have eq : (Subtype.val : W → U) '' (Subtype.val ⁻¹' K) = K :=
      image_preimage_eq_of_subset (fun x hx => ⟨⟨x,wk hx⟩,rfl⟩)
    exact IsInducing.subtypeVal.isCompact_iff.mpr (by erw [eq]; exact hk)
  obtain ⟨P,j,V,fp,reg,trans,hj,sj,ej,op,kv,iv,ev⟩ :=
    split I ρ hc hm hi U.model d.cocycle d.smoothCocycle d.law _ hK
  let tr (g : G) : P →ₗ[ℂ] P := {
    toFun w := ⟨_,trans g _ w.property⟩
    map_add' w z := Subtype.ext (funext fun x => map_add (d.cocycle (g,x)) (w.val _) (z.val _))
    map_smul' t w := Subtype.ext (funext fun x => map_smul (d.cocycle (g,x)) t (w.val _)) }
  let R : Representation ℂ G P := {
    toFun := tr
    map_one' := by
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      funext x
      change d.cocycle (1,x) (w.val ((1 : G)⁻¹ • x)) = w.val x
      rw [inv_one,one_smul,(reg _ w.property).2]
    map_mul' g h := by
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      funext x
      change d.cocycle (g*h,x) (w.val ((g*h)⁻¹ • x)) =
        d.cocycle (g,x) (d.cocycle (h,g⁻¹ • x) (w.val (h⁻¹ • g⁻¹ • x)))
      rw [d.law,mul_inv_rev,mul_smul] }
  refine ⟨P,fp,fun w => (reg _ w.property).1,R,fun _ _ _ => rfl,
    fun x => (j x).codRestrict P (hj x),sj,V,op,kv,iv,?_,?_,?_⟩
  · intro x hx v
    change d.r x (j x (d.i x v) x) = v
    rw [ev x hx,d.unit,d.left,d.left]
  · intro g x v
    apply Subtype.ext
    funext y
    have he := ej g x (d.i (g⁻¹ • x) v) y
    change j x (d.i x (a.act g x.val (d.r (g⁻¹ • x) (d.i (g⁻¹ • x) v)))) y = _ at he
    erw [d.left] at he
    exact he
  · intro g x w
    exact d.left _ _
end IndexGeometry.GEO12.Equivariant.Relative.Neighborhood
noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative.Neighborhood
open Set TopologicalSpace
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold} [MulAction G U]
  {D : Psi.Summand U}

section Samples
variable {M F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
private lemma samples (P : Submodule ℂ (M → F)) [FiniteDimensional ℂ P] :
    ∃ s : Finset M, ∃ L : (s → F) →ₗ[ℂ] P, ∀ u : P, L (fun i => u.val i) = u := by
  classical
  let E (t : Finset M) : P →ₗ[ℂ] (t → F) := {
    toFun u i := u.val i
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have h : ∃ n : ℕ, ∃ t, Module.finrank ℂ (E t).ker = n := ⟨_,∅,rfl⟩
  obtain ⟨s,hs⟩ := Nat.find_spec h
  have hk : (E s).ker = ⊥ := by
    apply bot_unique
    intro u hu
    apply (Submodule.mem_bot ℂ).mpr
    apply Subtype.ext
    funext x
    have he : (E (insert x s)).ker = (E s).ker := by
      apply Submodule.eq_of_le_of_finrank_le
      · intro v hv
        change E _ v = 0 at hv ⊢
        exact funext fun j => congrFun hv ⟨j,Finset.mem_insert_of_mem j.property⟩
      · rw [hs]
        exact Nat.find_min' h ⟨_,rfl⟩
    have hx : E (insert x s) u = 0 := by
      change u ∈ (E (insert x s)).ker
      rwa [he]
    exact congrFun hx ⟨x,Finset.mem_insert_self _ _⟩
  obtain ⟨L,hL⟩ := (E s).exists_leftInverse_of_injective hk
  exact ⟨s,L,fun u => DFunLike.congr_fun hL u⟩
lemma smoothFamily {N : Type} [TopologicalSpace N] [ChartedSpace H N]
    {F Z : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {a : N → F →ₗ[ℂ] Z} {x : N}
    (h : ∀ v, ContMDiffAt I 𝓘(ℝ,Z) ∞ (fun y => a y v) x) :
    ContMDiffAt I 𝓘(ℝ,F →L[ℂ] Z) ∞ (fun y => (a y).toContinuousLinearMap) x := by
  let b := Module.finBasis ℂ F
  let e : (F →L[ℂ] Z) →ₗ[ℂ] (Fin (Module.finrank ℂ F) → Z) := {
    toFun t j := t (b j)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have he : e.ker = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    intro u v h
    exact ContinuousLinearMap.coe_injective (b.ext fun j => congrFun h j)
  obtain ⟨l,hl⟩ := e.exists_leftInverse_of_injective he
  have h' : ContMDiffAt I 𝓘(ℝ,Fin (Module.finrank ℂ F) → Z) ∞
      (fun y => e (a y).toContinuousLinearMap) x :=
    contMDiffAt_pi_module_iff.mpr fun j => h (b j)
  apply (((l.toContinuousLinearMap.restrictScalars ℝ).contMDiff).contMDiffAt.comp x h').congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun y => (DFunLike.congr_fun hl (a y).toContinuousLinearMap).symm

lemma applyFamily {N : Type} [TopologicalSpace N] [ChartedSpace H N]
    {F Z : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {x : N} (a : N → F →ₗ[ℂ] Z) {v : N → F}
    (ha : ∀ w, ContMDiffAt I 𝓘(ℝ,Z) ∞ (fun y => a y w) x)
    (hv : ContMDiffAt I 𝓘(ℝ,F) ∞ v x) :
    ContMDiffAt I 𝓘(ℝ,Z) ∞ (fun y => a y (v y)) x :=
  ((ContinuousLinearMap.restrictScalarsL ℂ F Z ℝ ℝ).contMDiff.contMDiffAt.comp x
    (smoothFamily (a := a) ha)).clm_apply hv

private lemma smoothSamples {N X F Z : Type} [TopologicalSpace N] [ChartedSpace H N]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {P : Submodule ℂ (X → F)} [FiniteDimensional ℂ P] (u : P ≃ₗ[ℂ] Z)
    (f : N → P) (h : ∀ y, ContMDiff I 𝓘(ℝ,F) ∞ (fun x => (f x).val y)) :
    ContMDiff I 𝓘(ℝ,Z) ∞ (fun x => u (f x)) := by
  obtain ⟨s,l,hl⟩ := samples P
  have c : ContMDiff I 𝓘(ℝ,s → F) ∞ (fun x (y : s) => (f x).val y) :=
    contMDiff_pi_module_iff.mpr fun y => h y
  have d := (((u.toLinearMap.comp l).toContinuousLinearMap.restrictScalars ℝ).contMDiff.comp c)
  have eq : ((u.toLinearMap.comp l).toContinuousLinearMap.restrictScalars ℝ) ∘
      (fun x (y : s) => (f x).val y) = fun x => u (f x) :=
    funext fun x => congrArg u (hl (f x))
  rwa [eq] at d
end Samples

/-- Finite smooth coordinates on an invariant open set. No regularity or
rank constraint is imposed on the arbitrarily extended maps off the set. -/
structure Frame (a : SummandAction (G := G) I D) (W : Set U) where
  n : ℕ
  R : Representation ℂ G (Fin n → ℂ)
  smooth : ∀ v, ContMDiff I 𝓘(ℝ,Fin n → ℂ) ∞ (fun g => R g v)
  i : ∀ x, D.fiber x →ₗ[ℂ] (Fin n → ℂ)
  r : ∀ x, (Fin n → ℂ) →ₗ[ℂ] D.fiber x
  left : ∀ x ∈ W, ∀ v, r x (i x v) = v
  embed : ∀ g x, x ∈ W → ∀ v, i x (a.act g x v) = R g (i (g⁻¹ • x) v)
  retract : ∀ g x, x ∈ W → ∀ v, r x (R g v) = a.act g x (r (g⁻¹ • x) v)
  incl : ∀ u w x, x ∈ W → x ∈ D.B.patch u →
    ContMDiffAt U.model 𝓘(ℝ,Fin n → ℂ) ∞
      (fun y => i y (D.project y ((D.B.coord u y).symm w))) x
  proj : ∀ u w x, x ∈ W → x ∈ D.B.patch u →
    ContMDiffAt U.model 𝓘(ℝ,Fin D.B.rank → ℂ) ∞
      (fun y => D.B.coord u y (r y w).val) x

variable [ContMDiffSMul I U.model ∞ G U] [LieGroup I ∞ G]
    {a : SummandAction (G := G) I D} {W : Opens U}
    {stable : ∀ g : G, ∀ x ∈ W, g • x ∈ W} {s : Finset U}
    {d : Projection a W stable s} {K : Set U}

theorem Split.frame (z : Split d K) : Nonempty (Frame a (Subtype.val '' z.V)) := by
  classical
  let := action W stable
  have := smoothAction (I := I) W stable
  have := z.finite
  let n := Module.finrank ℂ z.P
  let Z := Fin n → ℂ
  let u : z.P ≃ₗ[ℂ] Z := (Module.finBasis ℂ z.P).equivFun
  let R : Representation ℂ G Z := {
    toFun g := u.toLinearMap.comp ((z.R g).comp u.symm.toLinearMap)
    map_one' := by
      apply LinearMap.ext
      intro w
      change u (z.R 1 (u.symm w)) = w
      rw [map_one]
      exact u.apply_symm_apply _
    map_mul' g h := by
      apply LinearMap.ext
      intro w
      change u (z.R (g*h) (u.symm w)) = u (z.R g (u.symm (u (z.R h (u.symm w)))))
      rw [map_mul,u.symm_apply_apply]; rfl }
  let e (x : W) := u.toLinearMap.comp ((z.j x).comp (d.i x))
  let f (x : W) := (d.r x).comp (((LinearMap.proj x).comp z.P.subtype).comp u.symm.toLinearMap)
  let i (x : U) : D.fiber x →ₗ[ℂ] Z := if hx : x ∈ W then e ⟨x,hx⟩ else 0
  let r (x : U) : Z →ₗ[ℂ] D.fiber x := if hx : x ∈ W then f ⟨x,hx⟩ else 0
  have ie (x : W) : i x.val = e x := by simp [i,x.property]
  have rf (x : W) : r x.val = f x := by simp [r,x.property]
  refine ⟨n,R,?_,i,r,?_,?_,?_,?_,?_⟩
  · intro v
    apply smoothSamples u (fun g => z.R g (u.symm v))
    intro y
    have c : ContMDiff I U.model ∞ (fun g : G => g⁻¹ • y) :=
      (contMDiff_smul (I := I) (I' := U.model) (G := G) (M := W)).comp
        ((contMDiff_inv I ∞).prodMk contMDiff_const)
    simp only [z.translates]
    have h : ContMDiff I 𝓘(ℝ,Vec D s →L[ℂ] Vec D s) ∞
        (fun g => d.cocycle (g,y)) := d.smoothCocycle.comp (contMDiff_id.prodMk contMDiff_const)
    exact ((ContinuousLinearMap.restrictScalarsL ℂ (Vec D s) (Vec D s) ℝ ℝ).contMDiff.comp h).clm_apply
      ((z.regular (u.symm v)).comp c)
  · rintro _ ⟨x,hx,rfl⟩ v
    rw [ie,rf]
    change d.r x ((u.symm (u (z.j x (d.i x v)))).val x) = v
    rw [u.symm_apply_apply,z.left x hx]
  · rintro g _ ⟨x,hx,rfl⟩ v
    erw [ie x,ie (g⁻¹ • x)]
    change u (z.j x (d.i x (a.act g x.val v))) =
      u (z.R g (u.symm (u (z.j (g⁻¹ • x) (d.i (g⁻¹ • x) v)))))
    rw [u.symm_apply_apply]
    exact congrArg u (z.embed g x v)
  · rintro g _ ⟨x,hx,rfl⟩ v
    erw [rf x,rf (g⁻¹ • x)]
    change d.r x ((u.symm (u (z.R g (u.symm v)))).val x) = _
    rw [u.symm_apply_apply]
    exact z.retract g x (u.symm v)
  · rintro b v _ ⟨x,hx,rfl⟩ hb
    rw [← contMDiffAt_subtype_iff (x := x)]
    simp only [ie]
    apply applyFamily (fun y => u.toLinearMap.comp (z.j y)) _ (d.embed b v x hb)
    exact fun w => smoothSamples u (fun y => z.j y w) (z.smooth w) x
  · rintro b v _ ⟨x,hx,rfl⟩ hb
    rw [← contMDiffAt_subtype_iff (x := x)]
    simp only [rf]
    apply applyFamily (fun y : W => (D.B.coord b y.val).toLinearMap.comp
      ((D.fiber y.val).subtype.comp (d.r y))) _ (z.regular (u.symm v) x)
    exact fun w => d.retract b w x hb

omit [ContMDiffSMul I U.model ∞ G U] [LieGroup I ∞ G] in
def Frame.restrict {O W : Set U} (f : Frame a W) (h : O ⊆ W) : Frame a O :=
  ⟨f.n,f.R,f.smooth,f.i,f.r,fun x hx => f.left x (h hx),
    fun g x hx => f.embed g x (h hx),fun g x hx => f.retract g x (h hx),
    fun b v x hx => f.incl b v x (h hx),fun b v x hx => f.proj b v x (h hx)⟩

variable [IsTopologicalGroup G] [CompactSpace G]
  [LocallyCompactSpace U] [BoundarylessManifold U.model U]
  (cut : cutoffSpec) (split : splittingSpec)
  {ι : Type} [Fintype ι] (ρ : G → Matrix ι ι ℝ)
  (hc : ∀ i j, Continuous (fun g => ρ g i j)) (hm : ∀ g h, ρ (g*h) = ρ g * ρ h)
  (hi : Function.Injective ρ)
include cut split hc hm hi

lemma frameNear (a : SummandAction (G := G) I D) (hk : IsCompact K) :
    ∃ V : Set U, IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧
      (∀ g : G, ∀ x ∈ V, g • x ∈ V) ∧ Nonempty (Frame a V) := by
  obtain ⟨W,st,s,d,h,_,compact,⟨z⟩⟩ := stabilize cut split ρ hc hm hi a hk isOpen_univ
    (subset_univ _) (fun _ _ _ => mem_univ _)
  refine ⟨Subtype.val '' z.V,W.isOpen.isOpenMap_subtype_val _ z.opened,?_,
    compact.of_isClosed_subset isClosed_closure (closure_mono (by rintro _ ⟨x,_,rfl⟩; exact x.property)),
    ?_,z.frame⟩
  · exact fun x hx => ⟨⟨x,h hx⟩,z.contains hx,rfl⟩
  · let := action W st
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨g • x,z.invariant g x hx,rfl⟩

theorem commonFrames {T : Psi.Summand U} (a : SummandAction (G := G) I D)
    (b : SummandAction (G := G) I T) (hk : IsCompact K) :
    ∃ V : Set U, IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧
      (∀ g : G, ∀ x ∈ V, g • x ∈ V) ∧ Nonempty (Frame a V) ∧ Nonempty (Frame b V) := by
  obtain ⟨W,hw,kw,cw,sw,⟨f⟩⟩ := frameNear cut split ρ hc hm hi a hk
  obtain ⟨V,hv,kv,_,sv,⟨g⟩⟩ := frameNear cut split ρ hc hm hi b hk
  exact ⟨W ∩ V,hw.inter hv,subset_inter kw kv,
    cw.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left),
    fun h x hx => ⟨sw h x hx.1,sv h x hx.2⟩,
    ⟨f.restrict inter_subset_left⟩,⟨g.restrict inter_subset_right⟩⟩

end IndexGeometry.GEO12.Equivariant.Relative.Neighborhood
noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative
open Set
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 80000

/-- Algebra of the stabilized source in the sum of two fixed representation
spaces. The second summand includes the complement of the original target. -/
structure Clutch (D T A B : Type) [AddCommGroup D] [Module ℂ D] [AddCommGroup T] [Module ℂ T]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] where
  i : D →ₗ[ℂ] A
  r : A →ₗ[ℂ] D
  j : T →ₗ[ℂ] B
  s : B →ₗ[ℂ] T
  m : D →ₗ[ℂ] T
  n : T →ₗ[ℂ] D

namespace Clutch
variable {D T A B : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup T] [Module ℂ T]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (d : Clutch D T A B)

def Split : Prop := Function.LeftInverse d.r d.i ∧ Function.LeftInverse d.s d.j

def Collar : Prop := Function.LeftInverse d.n d.m ∧ Function.LeftInverse d.m d.n

def incl : D →ₗ[ℂ] A × B :=
  (d.i.comp (LinearMap.id - d.n.comp d.m)).prod (d.j.comp d.m)

def defect : Module.End ℂ D := LinearMap.id - d.n.comp d.m

def back : A × B →ₗ[ℂ] D :=
  (d.defect.comp d.r).coprod ((LinearMap.id + d.defect).comp (d.n.comp d.s))

lemma back_eq (z : A × B) : d.back z = d.defect (d.r z.1) +
    (d.n (d.s z.2) + d.defect (d.n (d.s z.2))) := rfl

lemma defect_eq (x : D) : d.defect x = x - d.n (d.m x) := rfl

def extra : A × B →ₗ[ℂ] B := (LinearMap.id - d.j.comp d.s).comp (LinearMap.snd ℂ A B)

def pr : Module.End ℂ (A × B) :=
  d.incl.comp d.back + (LinearMap.inr ℂ A B).comp d.extra

def symbol (σ : D →ₗ[ℂ] T) : A × B →ₗ[ℂ] B := d.j.comp (σ.comp d.back) + d.extra

def inverse (τ : T →ₗ[ℂ] D) : B →ₗ[ℂ] A × B :=
  d.incl.comp (τ.comp d.s) + (LinearMap.inr ℂ A B).comp (LinearMap.id - d.j.comp d.s)

lemma back_incl (h : d.Split) (x : D) : d.back (d.incl x) = x := by
  rw [d.back_eq]
  change d.defect (d.r (d.i (x - d.n (d.m x)))) +
    (d.n (d.s (d.j (d.m x))) + d.defect (d.n (d.s (d.j (d.m x))))) = x
  rw [h.1 _,h.2 _,map_sub,d.defect_eq x]
  rw [add_comm (d.n _), ← add_assoc, sub_add_cancel, sub_add_cancel]

lemma extra_incl (h : d.Split) (x : D) : d.extra (d.incl x) = 0 := by
  change d.j (d.m x) - d.j (d.s (d.j (d.m x))) = 0
  rw [h.2 _,sub_self]

lemma s_extra (h : d.Split) (z : A × B) : d.s (d.extra z) = 0 := by
  change d.s (z.2 - d.j (d.s z.2)) = 0
  rw [map_sub,h.2 _,sub_self]

lemma back_pr (h : d.Split) (z : A × B) : d.back (d.pr z) = d.back z := by
  change d.back (d.incl (d.back z) + (0,d.extra z)) = _
  rw [map_add,d.back_incl h]
  rw [d.back_eq (0,d.extra z)]
  simp [d.s_extra h]

lemma extra_pr (h : d.Split) (z : A × B) : d.extra (d.pr z) = d.extra z := by
  change d.extra (d.incl (d.back z) + (0,d.extra z)) = _
  rw [map_add,d.extra_incl h,zero_add]
  change d.extra z - d.j (d.s (d.extra z)) = _
  rw [d.s_extra h,map_zero,sub_zero]

lemma idem (h : d.Split) (z : A × B) : d.pr (d.pr z) = d.pr z := by
  change d.incl (d.back (d.pr z)) + (0,d.extra (d.pr z)) = _
  rw [d.back_pr h,d.extra_pr h]
  rfl

lemma pr_incl (h : d.Split) (x : D) : d.pr (d.incl x) = d.incl x := by
  change d.incl (d.back (d.incl x)) + (0,d.extra (d.incl x)) = _
  rw [d.back_incl h,d.extra_incl h]
  exact add_zero _

lemma symbol_pr (h : d.Split) (σ : D →ₗ[ℂ] T) (z : A × B) :
    d.symbol σ (d.pr z) = d.symbol σ z := by
  change d.j (σ (d.back (d.pr z))) + d.extra (d.pr z) = _
  rw [d.back_pr h,d.extra_pr h]
  rfl

lemma block (h : d.Split) (σ : D →ₗ[ℂ] T) (x : D) (z : A × B) (hz : d.back z = 0) :
    d.symbol σ (d.incl x + z) = d.j (σ x) + d.extra z := by
  change d.j (σ (d.back _)) + d.extra _ = _
  rw [map_add,map_add d.extra,d.back_incl h,d.extra_incl h,hz,add_zero,zero_add]

lemma left (h : d.Split) {σ : D →ₗ[ℂ] T} {τ : T →ₗ[ℂ] D} (hl : Function.LeftInverse τ σ)
    (z : A × B) : d.inverse τ (d.symbol σ z) = d.pr z := by
  have e : d.s (d.symbol σ z) = σ (d.back z) := by
    change d.s (d.j (σ (d.back z)) + d.extra z) = _
    rw [map_add,h.2 _,d.s_extra h,add_zero]
  change d.incl (τ (d.s (d.symbol σ z))) + (0,d.symbol σ z - d.j (d.s (d.symbol σ z))) = _
  rw [e,hl _,show d.symbol σ z = d.j (σ (d.back z)) + d.extra z from rfl,add_sub_cancel_left]
  rfl

lemma right (h : d.Split) {σ : D →ₗ[ℂ] T} {τ : T →ₗ[ℂ] D} (hr : Function.LeftInverse σ τ)
    (v : B) : d.symbol σ (d.inverse τ v) = v := by
  have e : d.back (0,v - d.j (d.s v)) = 0 := by
    rw [d.back_eq]
    simp [map_sub,h.2 _]
  change d.symbol σ (d.incl (τ (d.s v)) + (0,v - d.j (d.s v))) = _
  rw [d.block h _ _ _ e,hr _]
  change d.j (d.s v) + (v - d.j (d.s v) - d.j (d.s (v - d.j (d.s v)))) = _
  rw [map_sub,h.2 _,sub_self,map_zero,sub_zero,add_sub_cancel]

lemma pr_inverse (h : d.Split) (τ : T →ₗ[ℂ] D) (v : B) :
    d.pr (d.inverse τ v) = d.inverse τ v := by
  rw [show d.inverse τ v = d.incl (τ (d.s v)) + (0,v - d.j (d.s v)) from rfl]
  rw [map_add,d.pr_incl h]
  have e : d.pr (0,v - d.j (d.s v)) = (0,v - d.j (d.s v)) := by
    change d.incl (d.back (0,v - d.j (d.s v))) + (0,d.extra (0,v - d.j (d.s v))) = _
    rw [d.back_eq]
    simp [extra,map_sub,h.2 _]
  rw [e]

lemma collar_back (h : d.Collar) (z : A × B) : d.back z = d.n (d.s z.2) := by
  simp [back_eq,defect_eq,h.1 _]

lemma collar_symbol (h : d.Collar) (z : A × B) : d.symbol d.m z = z.2 := by
  change d.j (d.m (d.back z)) + (z.2 - d.j (d.s z.2)) = _
  rw [d.collar_back h,h.2 _,add_sub_cancel]

lemma collar_pr (h : d.Collar) (z : A × B) : d.pr z = (0,z.2) := by
  apply Prod.ext
  · change d.i (d.back z - d.n (d.m (d.back z))) + 0 = 0
    rw [h.1 _,sub_self,map_zero,add_zero]
  · exact d.collar_symbol h z

end Clutch
end IndexGeometry.GEO12.Equivariant.Relative

noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative
open Set D01_02
open scoped _root_.Manifold ContDiff
variable {M U : Manifold} {W K : Set U} {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    (i : Inclusion U M) (W : Set U) (F : U → A →ₗ[ℂ] B) (C : A →ₗ[ℂ] B)

/-- Extension of a matrix which has already become constant before the
edge of the trivializing neighborhood. -/
def moveMatrix : M → A →ₗ[ℂ] B :=
  Function.extend (fun x : W => i.f x.val) (fun x => F x.val) (fun _ => C)

lemma moveMatrix_image (x : U) (hx : x ∈ W) :
    moveMatrix i W F C (i.f x) = F x := by
  have he : Function.Injective (fun y : W => i.f y.val) :=
    fun _ _ h => Subtype.ext (i.embedding.injective h)
  exact he.extend_apply _ _ ⟨x,hx⟩

lemma moveMatrix_off (y : M) (hy : y ∉ i.f '' W) : moveMatrix i W F C y = C :=
  Function.extend_apply' _ _ y (by rintro ⟨x,rfl⟩; exact hy ⟨x.val,x.property,rfl⟩)

lemma moveMatrix_far (far : ∀ x ∈ W, x ∉ K → F x = C)
    (y : M) (hy : y ∉ i.f '' K) : moveMatrix i W F C y = C := by
  by_cases h : y ∈ i.f '' W
  · obtain ⟨x,hx,rfl⟩ := h
    rw [moveMatrix_image _ _ _ _ _ hx,far x hx (fun h => hy ⟨x,h,rfl⟩)]
  exact moveMatrix_off _ _ _ _ y h

lemma moveMatrix_smooth (hi : Excision.InverseSmooth i) (ho : IsOpen W)
    (hk : IsCompact K) (sub : K ⊆ W) (far : ∀ x ∈ W, x ∉ K → F x = C)
    (smooth : ∀ v x, x ∈ W → ContMDiffAt U.model 𝓘(ℝ,B) ∞ (fun z => F z v) x)
    (v : A) : ContMDiff M.model 𝓘(ℝ,B) ∞ (fun z => moveMatrix i W F C z v) := by
  intro y
  by_cases h : y ∈ i.f '' W
  · obtain ⟨x,hx,rfl⟩ := h
    let := Nonempty.intro x
    let g := Function.invFun i.f
    have hg : Function.LeftInverse g i.f := Function.leftInverse_invFun i.embedding.injective
    apply ((smooth v x hx).comp_of_eq (hi hg x) (hg x)).congr_of_eventuallyEq
    filter_upwards [(i.embedding.isOpenMap W ho).mem_nhds (show i.f x ∈ i.f '' W from
      ⟨x,hx,rfl⟩)] with y hy
    obtain ⟨z,hz,rfl⟩ := hy
    simp only [moveMatrix_image i W F C z hz,Function.comp_apply,hg z]
  by_cases hy : y ∈ i.f '' K
  · obtain ⟨x,hx,rfl⟩ := hy
    exact False.elim (h ⟨x,sub hx,rfl⟩)
  apply (contMDiffAt_const (c := C v)).congr_of_eventuallyEq
  filter_upwards [(hk.image i.embedding.continuous).isClosed.isOpen_compl.mem_nhds
    (show y ∈ (i.f '' K)ᶜ from hy)] with z hz
  rw [moveMatrix_far i W F C far z hz]

variable {G : Type} [Group G] [MulAction G U] [MulAction G M]

lemma moveMatrix_commutes (P : Representation ℂ G A) (Q : Representation ℂ G B)
    (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    (hw : ∀ g : G, ∀ x ∈ W, g • x ∈ W)
    (he : ∀ g x, x ∈ W → ∀ v, F x (P g v) = Q g (F (g⁻¹ • x) v))
    (hc : ∀ g v, C (P g v) = Q g (C v))
    (g : G) (y : M) (v : A) :
    moveMatrix i W F C y (P g v) = Q g (moveMatrix i W F C (g⁻¹ • y) v) := by
  by_cases h : y ∈ i.f '' W
  · obtain ⟨x,hx,rfl⟩ := h
    rw [← hi,moveMatrix_image _ _ _ _ x hx,moveMatrix_image _ _ _ _ _ (hw _ x hx),he g x hx]
  have hn : g⁻¹ • y ∉ i.f '' W := by
    rintro ⟨x,hx,e⟩
    exact h ⟨_,hw g _ hx,by rw [hi,e,smul_inv_smul]⟩
  rw [moveMatrix_off _ _ _ _ _ h,moveMatrix_off _ _ _ _ _ hn,hc]

end IndexGeometry.GEO12.Equivariant.Relative

noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative.Neighborhood
open Set Filter Topology
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 300000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold} [MulAction G U]
  {D T : Psi.Summand U} {W K : Set U}
  {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}

abbrev Frame.Space (f : Frame a W) := Fin f.n → ℂ

lemma Frame.smoothProj (f : Frame a W) (v : f.Space) (x : U) (hx : x ∈ W) :
    ContMDiffAt U.model 𝓘(ℝ,f.Space) ∞ (fun y => f.i y (f.r y v)) x := by
  let A (y : U) := (f.i y).comp ((D.project y).comp (D.B.coord x y).symm.toLinearMap)
  apply (applyFamily A (fun w => f.incl x w x hx (D.B.covers x))
    (f.proj x v x hx (D.B.covers x))).congr_of_eventuallyEq
  filter_upwards with y
  simp only [A,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  exact congrArg (f.i y) (show f.r y v = D.project y (f.r y v).val from
    (show D.project y (f.r y v).val = f.r y v from Subtype.ext (sub_eq_zero.mp (f.r y v).property)).symm)

structure Link (f : Frame a W) (t : Frame b W) (K : Set U) where
  opened : IsOpen W
  stable : ∀ g : G, ∀ x ∈ W, g • x ∈ W
  sub : K ⊆ W
  compact : IsCompact K
  m : ∀ x, D.fiber x →ₗ[ℂ] T.fiber x
  n : ∀ x, T.fiber x →ₗ[ℂ] D.fiber x
  left : ∀ x ∈ W, x ∉ K → Function.LeftInverse (n x) (m x)
  right : ∀ x ∈ W, x ∉ K → Function.LeftInverse (m x) (n x)
  equivM : ∀ g x, x ∈ W → ∀ v, m x (a.act g x v) = b.act g x (m _ v)
  equivN : ∀ g x, x ∈ W → ∀ v, n x (b.act g x v) = a.act g x (n _ v)
  smoothM : ∀ v x, x ∈ W → ContMDiffAt U.model 𝓘(ℝ,t.Space) ∞
    (fun y => t.i y (m y (f.r y v))) x
  smoothN : ∀ v x, x ∈ W → ContMDiffAt U.model 𝓘(ℝ,f.Space) ∞
    (fun y => f.i y (n y (t.r y v))) x

namespace Link
variable {f : Frame a W} {t : Frame b W} (l : Link f t K)

def data (x : U) : Clutch (D.fiber x) (T.fiber x) f.Space t.Space :=
  ⟨f.i x,f.r x,t.i x,t.r x,l.m x,l.n x⟩

lemma split {x : U} (hx : x ∈ W) : (l.data x).Split := ⟨f.left x hx,t.left x hx⟩

lemma collar {x : U} (hx : x ∈ W) (h : x ∉ K) : (l.data x).Collar :=
  ⟨l.left x hx h,l.right x hx h⟩

lemma smoothM_apply {x : U} (hx : x ∈ W) {v : ∀ y, D.fiber y}
    (hv : ContMDiffAt U.model 𝓘(ℝ,f.Space) ∞ (fun y => f.i y (v y)) x) :
    ContMDiffAt U.model 𝓘(ℝ,t.Space) ∞ (fun y => t.i y (l.m y (v y))) x := by
  apply (applyFamily (fun y => (t.i y).comp ((l.m y).comp (f.r y)))
    (fun w => l.smoothM w x hx) hv).congr_of_eventuallyEq
  filter_upwards [l.opened.mem_nhds hx] with y hy
  simp only [LinearMap.comp_apply,f.left _ hy]

lemma smoothN_apply {x : U} (hx : x ∈ W) {v : ∀ y, T.fiber y}
    (hv : ContMDiffAt U.model 𝓘(ℝ,t.Space) ∞ (fun y => t.i y (v y)) x) :
    ContMDiffAt U.model 𝓘(ℝ,f.Space) ∞ (fun y => f.i y (l.n y (v y))) x := by
  apply (applyFamily (fun y => (f.i y).comp ((l.n y).comp (t.r y)))
    (fun w => l.smoothN w x hx) hv).congr_of_eventuallyEq
  filter_upwards [l.opened.mem_nhds hx] with y hy
  simp only [LinearMap.comp_apply,t.left _ hy]

lemma smoothDefect {x : U} (hx : x ∈ W) {v : ∀ y, D.fiber y}
    (hv : ContMDiffAt U.model 𝓘(ℝ,f.Space) ∞ (fun y => f.i y (v y)) x) :
    ContMDiffAt U.model 𝓘(ℝ,f.Space) ∞ (fun y => f.i y ((l.data y).defect (v y))) x := by
  apply (hv.sub (l.smoothN_apply hx (l.smoothM_apply hx hv))).congr_of_eventuallyEq
  exact Eventually.of_forall fun y => map_sub (f.i y) (v y) (l.n y (l.m y (v y)))

lemma smoothBack (z : f.Space × t.Space) (x : U) (hx : x ∈ W) :
    ContMDiffAt U.model 𝓘(ℝ,f.Space) ∞ (fun y => f.i y ((l.data y).back z)) x := by
  apply ((l.smoothDefect hx (f.smoothProj z.1 x hx)).add
    ((l.smoothN z.2 x hx).add (l.smoothDefect hx (l.smoothN z.2 x hx)))).congr_of_eventuallyEq
  filter_upwards with y
  rw [Clutch.back_eq,map_add,map_add]
  rfl

lemma smoothIncl {x : U} (hx : x ∈ W) {v : ∀ y, D.fiber y}
    (hv : ContMDiffAt U.model 𝓘(ℝ,f.Space) ∞ (fun y => f.i y (v y)) x) :
    ContMDiffAt U.model 𝓘(ℝ,f.Space × t.Space) ∞ (fun y => (l.data y).incl (v y)) x :=
  (l.smoothDefect hx hv).prodMk_space (l.smoothM_apply hx hv)

lemma smoothExtra (z : f.Space × t.Space) (x : U) (hx : x ∈ W) :
    ContMDiffAt U.model 𝓘(ℝ,t.Space) ∞ (fun y => (l.data y).extra z) x :=
  (contMDiffAt_const (c := z.2)).sub (t.smoothProj z.2 x hx)

lemma smoothPr (z : f.Space × t.Space) (x : U) (hx : x ∈ W) :
    ContMDiffAt U.model 𝓘(ℝ,f.Space × t.Space) ∞ (fun y => (l.data y).pr z) x :=
  (l.smoothIncl hx (l.smoothBack z x hx)).add
    ((contMDiffAt_const (c := (0 : f.Space))).prodMk_space (l.smoothExtra z x hx))

lemma smoothMult (z : f.Space × t.Space) (x : U) (hx : x ∈ W) :
    ContMDiffAt U.model 𝓘(ℝ,t.Space) ∞ (fun y => (l.data y).symbol (l.m y) z) x :=
  (l.smoothM_apply hx (l.smoothBack z x hx)).add (l.smoothExtra z x hx)

lemma smoothInv (v : t.Space) (x : U) (hx : x ∈ W) :
    ContMDiffAt U.model 𝓘(ℝ,f.Space × t.Space) ∞ (fun y => (l.data y).inverse (l.n y) v) x :=
  (l.smoothIncl hx (l.smoothN v x hx)).add
    ((contMDiffAt_const (c := (0 : f.Space))).prodMk_space (l.smoothExtra (0,v) x hx))

def combined (f : Frame a W) (t : Frame b W) : Representation ℂ G (f.Space × t.Space) where
  toFun g := (f.R g).prodMap (t.R g)
  map_one' := by rw [map_one,map_one]; rfl
  map_mul' g h := by rw [map_mul,map_mul]; rfl

lemma smoothCombined (f : Frame a W) (t : Frame b W) (z : f.Space × t.Space) :
    ContMDiff I 𝓘(ℝ,f.Space × t.Space) ∞ (fun g => combined f t g z) :=
  (f.smooth z.1).prodMk_space (t.smooth z.2)

lemma equivDefect (g : G) {x : U} (hx : x ∈ W) (v : D.fiber (g⁻¹ • x)) :
    (l.data x).defect (a.act g x v) = a.act g x ((l.data _).defect v) := by
  change a.act g x v - l.n x (l.m x (a.act g x v)) = a.act g x (v - l.n _ (l.m _ v))
  rw [l.equivM g x hx,l.equivN g x hx,map_sub]

lemma equivBack (g : G) {x : U} (hx : x ∈ W) (z : f.Space × t.Space) :
    (l.data x).back (combined f t g z) = a.act g x ((l.data _).back z) := by
  rw [Clutch.back_eq,Clutch.back_eq]
  change (l.data x).defect (f.r x (f.R g z.1)) +
    (l.n x (t.r x (t.R g z.2)) + (l.data x).defect (l.n x (t.r x (t.R g z.2)))) = _
  rw [f.retract g x hx,t.retract g x hx,l.equivN g x hx,l.equivDefect g hx,l.equivDefect g hx,
    ← map_add,← map_add]
  rfl

lemma equivIncl (g : G) {x : U} (hx : x ∈ W) (v : D.fiber (g⁻¹ • x)) :
    (l.data x).incl (a.act g x v) = combined f t g ((l.data _).incl v) := by
  change (f.i x ((l.data x).defect (a.act g x v)),t.i x (l.m x (a.act g x v))) = _
  rw [l.equivDefect g hx,l.equivM g x hx,f.embed g x hx,t.embed g x hx]
  rfl

lemma equivExtra (g : G) {x : U} (hx : x ∈ W) (z : f.Space × t.Space) :
    (l.data x).extra (combined f t g z) = t.R g ((l.data (g⁻¹ • x)).extra z) := by
  change t.R g z.2 - t.i x (t.r x (t.R g z.2)) = _
  rw [t.retract g x hx,t.embed g x hx,← map_sub]
  rfl

lemma equivTail (f : Frame a W) (t : Frame b W) (g : G) (v : t.Space) :
    combined f t g (0,v) = (0,t.R g v) :=
  Prod.ext (map_zero (f.R g)) rfl

lemma equivPr (g : G) (x : U) (hx : x ∈ W) (z : f.Space × t.Space) :
    (l.data x).pr (combined f t g z) = combined f t g ((l.data (g⁻¹ • x)).pr z) := by
  let w := combined f t g z
  change (l.data x).incl ((l.data x).back w) + (0,(l.data x).extra w) = _
  unfold w
  rw [l.equivBack g hx,l.equivIncl g hx,l.equivExtra g hx,← equivTail f t,← map_add]
  rfl

lemma equivMult (g : G) (x : U) (hx : x ∈ W) (z : f.Space × t.Space) :
    (l.data x).symbol (l.m x) (combined f t g z) =
      t.R g ((l.data (g⁻¹ • x)).symbol (l.m _) z) := by
  change t.i x (l.m x ((l.data x).back (combined f t g z))) +
    (l.data x).extra (combined f t g z) = _
  rw [l.equivBack g hx,l.equivM g x hx,t.embed g x hx,l.equivExtra g hx,← map_add]
  rfl

lemma collarInv {x : U} (hx : x ∈ W) (h : x ∉ K) (v : t.Space) :
    (l.data x).inverse (l.n x) v = (0,v) := by
  have hpr := (l.data x).pr_inverse (l.split hx) (l.n x) v
  rw [Clutch.collar_pr _ (l.collar hx h)] at hpr
  have he := (l.data x).right (l.split hx) (l.right x hx h) v
  change (l.data x).symbol (l.data x).m ((l.data x).inverse (l.n x) v) = v at he
  rw [Clutch.collar_symbol _ (l.collar hx h)] at he
  exact hpr.symm.trans (congrArg (fun v => (0,v)) he)

end Link
end IndexGeometry.GEO12.Equivariant.Relative.Neighborhood

noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative.Neighborhood
open Set Filter Topology
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 300000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold} [MulAction G U]
  {D T : Psi.Summand U} {W K : Set U}
  {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
namespace Link
variable {f : Frame a W} {t : Frame b W} (l : Link f t K)
  {M : Manifold} (i : D01_02.Inclusion U M)

def tailMap (f : Frame a W) (t : Frame b W) :
    f.Space × t.Space →ₗ[ℂ] f.Space × t.Space :=
  (LinearMap.inr ℂ f.Space t.Space).comp (LinearMap.snd ℂ _ _)

def projector := moveMatrix i W (fun x => (l.data x).pr) (tailMap f t)
def forward := moveMatrix i W (fun x => (l.data x).symbol (l.m x)) (LinearMap.snd ℂ _ _)
def reverseMap := moveMatrix i W (fun x => (l.data x).inverse (l.n x)) (LinearMap.inr ℂ _ _)

lemma prFar (x : U) (hx : x ∈ W) (h : x ∉ K) :
    (l.data x).pr = tailMap f t :=
  LinearMap.ext ((l.data x).collar_pr (l.collar hx h))

lemma mapFar (x : U) (hx : x ∈ W) (h : x ∉ K) :
    (l.data x).symbol (l.m x) = LinearMap.snd ℂ _ _ :=
  LinearMap.ext ((l.data x).collar_symbol (l.collar hx h))

lemma revFar (x : U) (hx : x ∈ W) (h : x ∉ K) :
    (l.data x).inverse (l.n x) = LinearMap.inr ℂ _ _ :=
  LinearMap.ext (l.collarInv hx h)

lemma exterior (y : M) (hy : y ∉ i.f '' K) :
    l.projector i y = tailMap f t ∧ l.forward i y = LinearMap.snd ℂ _ _ ∧
      l.reverseMap i y = LinearMap.inr ℂ _ _ :=
  ⟨moveMatrix_far i W _ _ l.prFar y hy,moveMatrix_far i W _ _ l.mapFar y hy,
    moveMatrix_far i W _ _ l.revFar y hy⟩

lemma regular (hi : Excision.InverseSmooth i) :
    (∀ z, ContMDiff M.model 𝓘(ℝ,f.Space × t.Space) ∞ (fun y => l.projector i y z)) ∧
    (∀ z, ContMDiff M.model 𝓘(ℝ,t.Space) ∞ (fun y => l.forward i y z)) ∧
    (∀ v, ContMDiff M.model 𝓘(ℝ,f.Space × t.Space) ∞ (fun y => l.reverseMap i y v)) :=
  ⟨moveMatrix_smooth i W _ _ hi l.opened l.compact l.sub l.prFar l.smoothPr,
    moveMatrix_smooth i W _ _ hi l.opened l.compact l.sub l.mapFar l.smoothMult,
    moveMatrix_smooth i W _ _ hi l.opened l.compact l.sub l.revFar l.smoothInv⟩

lemma identities (y : M) :
    (∀ z, l.projector i y (l.projector i y z) = l.projector i y z) ∧
    (∀ z, l.forward i y (l.projector i y z) = l.forward i y z) ∧
    (∀ v, l.projector i y (l.reverseMap i y v) = l.reverseMap i y v) := by
  by_cases h : y ∈ i.f '' K
  · obtain ⟨x,hx,rfl⟩ := h
    have hw := l.sub hx
    unfold projector forward reverseMap
    rw [moveMatrix_image _ _ _ _ _ hw,moveMatrix_image _ _ _ _ _ hw,
        moveMatrix_image _ _ _ _ _ hw]
    exact ⟨(l.data x).idem (l.split hw),(l.data x).symbol_pr (l.split hw) _,
      (l.data x).pr_inverse (l.split hw) _⟩
  obtain ⟨hp,hm,hn⟩ := l.exterior i y h
  rw [hp,hm,hn]
  exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

lemma equivInv (g : G) (x : U) (hx : x ∈ W) (v : t.Space) :
    (l.data x).inverse (l.n x) (t.R g v) =
      combined f t g ((l.data (g⁻¹ • x)).inverse (l.n _) v) := by
  change (l.data x).incl (l.n x (t.r x (t.R g v))) +
    (0,t.R g v - t.i x (t.r x (t.R g v))) = _
  rw [t.retract g x hx,l.equivN g x hx,l.equivIncl g hx,t.embed g x hx,
    ← map_sub,← equivTail f t,← map_add]
  rfl

variable [MulAction G M]

lemma intertwining (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x) :
    (∀ g y z, l.projector i y (combined f t g z) =
      combined f t g (l.projector i (g⁻¹ • y) z)) ∧
    (∀ g y z, l.forward i y (combined f t g z) = t.R g (l.forward i (g⁻¹ • y) z)) ∧
    (∀ g y v, l.reverseMap i y (t.R g v) = combined f t g (l.reverseMap i (g⁻¹ • y) v)) :=
  ⟨moveMatrix_commutes i W _ _ _ _ hi l.stable l.equivPr
      (fun g z => (equivTail f t g z.2).symm),
    moveMatrix_commutes i W _ _ _ _ hi l.stable l.equivMult (fun _ _ => rfl),
    moveMatrix_commutes i W _ _ _ _ hi l.stable l.equivInv
      (fun g v => (equivTail f t g v).symm)⟩

end Link
end IndexGeometry.GEO12.Equivariant.Relative.Neighborhood

noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative.Neighborhood
open LocalTriple.MatrixModel
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1000000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {I : ModelWithCorners ℝ L H} {M : Manifold} [MulAction G M]
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]

/-- A smooth equivariant idempotent in a fixed representation. -/
structure ImageData (I : ModelWithCorners ℝ L H) (G : Type) [TopologicalSpace G]
    [ChartedSpace H G] [Group G] (M : Manifold) [MulAction G M]
    (A : Type) [NormedAddCommGroup A] [NormedSpace ℂ A] where
  P : M → A →ₗ[ℂ] A
  R : Representation ℂ G A
  idem : ∀ x v, P x (P x v) = P x v
  smooth : ∀ v, ContMDiff M.model 𝓘(ℝ,A) ∞ (fun x => P x v)
  orbit : ∀ v, ContMDiff I 𝓘(ℝ,A) ∞ (fun g => R g v)
  comm : ∀ g x v, P x (R g v) = R g (P (g⁻¹ • x) v)

namespace ImageData
variable (d : ImageData I G M A)

abbrev coord (A : Type) [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A] :
    A ≃ₗ[ℂ] V (Module.finrank ℂ A) := (Module.finBasis ℂ A).equivFun

def mat (x : M) := ((coord A).toLinearMap.comp
  ((d.P x).comp (coord A).symm.toLinearMap)).toContinuousLinearMap

lemma regular : ContMDiff M.model 𝓘(ℝ,V (Module.finrank ℂ A) →L[ℂ] V (Module.finrank ℂ A)) ∞
    d.mat := by
  intro x
  apply smoothFamily (a := fun x => (coord A).toLinearMap.comp
    ((d.P x).comp (coord A).symm.toLinearMap))
  intro v
  exact (((coord A).toLinearMap.toContinuousLinearMap.restrictScalars ℝ).contMDiff.comp
    (d.smooth ((coord A).symm v))) x

abbrev bundle : Psi.Summand M where
  B := flat M (Module.finrank ℂ A)
  e := multiplication d.mat d.regular
  point := by intros; rw [multiplication_symbol]; rfl
  idem := by
    intro x v
    rw [multiplication_symbol]
    change coord A (d.P x ((coord A).symm (coord A (d.P x ((coord A).symm v))))) = _
    rw [LinearEquiv.symm_apply_apply,d.idem]
    rfl

def read (x : M) : d.bundle.fiber x →ₗ[ℂ] A :=
  (coord A).symm.toLinearMap.comp (d.bundle.fiber x).subtype

def write (x : M) : A →ₗ[ℂ] d.bundle.fiber x :=
  (d.bundle.project x).comp (coord A).toLinearMap

lemma project_val (x : M) (v : V (Module.finrank ℂ A)) :
    (d.bundle.project x v).val = coord A (d.P x ((coord A).symm v)) := by
  change (multiplication d.mat d.regular).symbol x 0 v = _
  rw [multiplication_symbol]
  rfl

lemma read_write (x : M) (v : A) : d.read x (d.write x v) = d.P x v := by
  change (coord A).symm (d.bundle.project x (coord A v)).val = _
  rw [d.project_val,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

lemma write_read (x : M) (v : d.bundle.fiber x) : d.write x (d.read x v) = v := by
  change d.bundle.project x (coord A ((coord A).symm v.val)) = v
  rw [LinearEquiv.apply_symm_apply]
  exact Subtype.ext (sub_eq_zero.mp v.property)

lemma fixed (x : M) (v : d.bundle.fiber x) : d.P x (d.read x v) = d.read x v := by
  rw [← d.read_write,d.write_read]

def move (g : G) (x : M) : d.bundle.fiber (g⁻¹ • x) →ₗ[ℂ] d.bundle.fiber x :=
  (d.write x).comp ((d.R g).comp (d.read _))

lemma read_move (g : G) (x : M) (v : d.bundle.fiber (g⁻¹ • x)) :
    d.read x (d.move g x v) = d.R g (d.read _ v) := by
  unfold move
  rw [LinearMap.comp_apply,LinearMap.comp_apply,d.read_write,d.comm,d.fixed]

def action : SummandAction (G := G) I d.bundle where
  act := d.move
  unit s x := by
    apply (show Function.LeftInverse (d.write x) (d.read x) from d.write_read x).injective
    rw [d.read_move,map_one]
    change (fun y => d.read y (s y)) ((1 : G)⁻¹ • x) = _
    rw [inv_one,one_smul]
  mul s g h x := by
    apply (show Function.LeftInverse (d.write x) (d.read x) from d.write_read x).injective
    rw [d.read_move,d.read_move,d.read_move,map_mul]
    let u := fun y => d.read y (s y)
    change d.R g (d.R h (u (h⁻¹ • g⁻¹ • x))) = d.R g (d.R h (u ((g*h)⁻¹ • x)))
    rw [mul_inv_rev,mul_smul]
  regular := by
    intro a b v g x _ _
    let z := (coord A).symm v
    have hu : ContMDiff (I.prod M.model) 𝓘(ℝ,A) ∞
        (fun p : G × M => d.R p.1 z) := (d.orbit z).comp contMDiff_fst
    have hp := applyFamily (x := (g,x)) (I := I.prod M.model)
      (fun p : G × M => d.P p.2) (fun w => ((d.smooth w).comp contMDiff_snd) _) (hu _)
    apply (((coord A).toLinearMap.toContinuousLinearMap.restrictScalars ℝ).contMDiff.contMDiffAt.comp _ hp).congr_of_eventuallyEq
    filter_upwards with p
    change (d.move p.1 p.2 (d.bundle.project _ v)).val = coord A (d.P p.2 (d.R p.1 z))
    rw [d.comm]
    apply (coord A).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    change d.read _ (d.move _ _ _) = _
    rw [d.read_move]
    change d.R p.1 ((coord A).symm (d.bundle.project _ v).val) = _
    rw [d.project_val,LinearEquiv.symm_apply_apply]
end ImageData
end IndexGeometry.GEO12.Equivariant.Relative.Neighborhood

noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative.Neighborhood
open Set Filter Topology
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 300000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold} [MulAction G U]
  {D T : Psi.Summand U} {W K : Set U}
  {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
namespace Link
variable {f : Frame a W} {t : Frame b W} (l : Link f t K)
  {M : Manifold} (i : D01_02.Inclusion U M)
variable [MulAction G M]

structure Realization (l : Link f t K) (i : D01_02.Inclusion U M) where
  S : ImageData I G M (f.Space × t.Space)
  Tgt : ImageData I G M t.Space
  source : S.P = l.projector i
  target : ∀ y v, Tgt.P y v = v
  srcRep : S.R = combined f t
  dstRep : Tgt.R = t.R
  eqv : ∀ (g : G) x, i.f (g • x) = g • i.f x

def realize (hi : Excision.InverseSmooth i)
    (he : ∀ (g : G) x, i.f (g • x) = g • i.f x) : Realization l i where
  S := ⟨l.projector i,combined f t,fun y => (l.identities i y).1,
    (l.regular i hi).1,smoothCombined f t,(l.intertwining i he).1⟩
  Tgt := ⟨fun _ => LinearMap.id,t.R,fun _ _ => rfl,fun _ => contMDiff_const,t.smooth,
    fun _ _ _ => rfl⟩
  source := rfl
  target _ _ := rfl
  srcRep := rfl
  dstRep := rfl
  eqv := he

namespace Realization
variable {l i} (d : Realization l i)

lemma onPatch {x : U} (h : x ∈ W) : d.S.P (i.f x) = (l.data x).pr := by
  rw [d.source]
  exact moveMatrix_image _ _ _ _ x h

def src (x : U) := (d.S.write (i.f x)).comp (l.data x).incl
def dst (x : U) := (d.Tgt.write (i.f x)).comp (t.i x)
def back (x : U) := (l.data x).back.comp (d.S.read (i.f x))
def extra (x : U) := (d.Tgt.write (i.f x)).comp ((l.data x).extra.comp (d.S.read (i.f x)))
def liftMap (x : U) (σ : D.fiber x →ₗ[ℂ] T.fiber x) :=
  (d.Tgt.write (i.f x)).comp (((l.data x).symbol σ).comp (d.S.read (i.f x)))

lemma read_src {x : U} (h : x ∈ W) (v : D.fiber x) :
    d.S.read _ (d.src x v) = (l.data x).incl v := by
  rw [src,LinearMap.comp_apply,d.S.read_write,d.onPatch h,Clutch.pr_incl _ (l.split h)]

lemma retract {x : U} (h : x ∈ W) : Function.LeftInverse (d.back x) (d.src x) := by
  intro v
  rw [back,LinearMap.comp_apply,d.read_src h,Clutch.back_incl _ (l.split h)]

lemma block {x : U} (h : x ∈ W) (σ : D.fiber x →ₗ[ℂ] T.fiber x)
    (v : D.fiber x) (w : LinearMap.ker (d.back x)) :
    d.liftMap x σ (d.src x v + w.val) = d.dst x (σ v) + d.extra x w.val := by
  unfold liftMap
  rw [LinearMap.comp_apply,LinearMap.comp_apply,map_add,d.read_src h,
    Clutch.block _ (l.split h) _ _ _ (show (l.data x).back (d.S.read _ w.val) = 0 from w.property),
    map_add]
  rfl

lemma iso {x : U} (h : x ∈ W) (σ : D.fiber x →ₗ[ℂ] T.fiber x)
    (hs : Function.Bijective σ) : Function.Bijective (d.liftMap x σ) := by
  let e := LinearEquiv.ofBijective σ hs
  let j := (d.S.write (i.f x)).comp
    (((l.data x).inverse e.symm.toLinearMap).comp (d.Tgt.read (i.f x)))
  have hl : Function.LeftInverse e.symm.toLinearMap σ := e.left_inv
  have hr : Function.LeftInverse σ e.symm.toLinearMap := e.right_inv
  constructor
  · apply Function.LeftInverse.injective (g := j)
    intro z
    simp only [j,liftMap,LinearMap.comp_apply,d.Tgt.read_write,d.target]
    rw [Clutch.left _ (l.split h) hl,← d.onPatch h,d.S.fixed,d.S.write_read]
  · apply Function.RightInverse.surjective (g := j)
    intro v
    simp only [j,liftMap,LinearMap.comp_apply,d.S.read_write,d.onPatch h]
    rw [Clutch.pr_inverse _ (l.split h),Clutch.right _ (l.split h) hr,d.Tgt.write_read]

end Realization
end Link
end IndexGeometry.GEO12.Equivariant.Relative.Neighborhood

noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative.Neighborhood
open Set Filter Topology
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 300000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold} [MulAction G U]
  {D T : Psi.Summand U} {W K : Set U}
  {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
namespace Link
variable {f : Frame a W} {t : Frame b W} (l : Link f t K)
  {M : Manifold} (i : D01_02.Inclusion U M)
variable [MulAction G M]
namespace Realization
variable {l i} (d : Realization l i)

lemma ker_read {x : U} (h : x ∈ W) (w : LinearMap.ker (d.back x)) :
    d.S.read _ w.val = (0,(l.data x).extra (d.S.read _ w.val)) := by
  have hz : (l.data x).back (d.S.read _ w.val) = 0 := w.property
  have he := d.S.fixed _ w.val
  rw [d.onPatch h] at he
  refine he.symm.trans ?_
  change (l.data x).incl ((l.data x).back (d.S.read _ w.val)) + _ = _
  rw [hz,map_zero,zero_add]
  rfl

lemma read_sum (x : U) (v : T.fiber x) (w : LinearMap.ker (d.back x)) :
    d.Tgt.read _ (d.dst x v + d.extra x w.val) =
    (l.data x).j v + (l.data x).extra (d.S.read _ w.val) := by
  simp only [dst,extra,map_add,LinearMap.comp_apply,d.Tgt.read_write,d.target]
  rfl

lemma target_bijective {x : U} (h : x ∈ W) :
    Function.Bijective (fun z : T.fiber x × LinearMap.ker (d.back x) =>
      d.dst x z.1 + d.extra x z.2.val) := by
  have hs := l.split h
  constructor
  · rintro ⟨v,w⟩ ⟨v',w'⟩ he
    have e := congrArg (d.Tgt.read (i.f x)) he
    dsimp only at e
    rw [d.read_sum,d.read_sum] at e
    have ev := congrArg (l.data x).s e
    rw [map_add,map_add,hs.2 _,hs.2 _,Clutch.s_extra _ hs,Clutch.s_extra _ hs,
      add_zero,add_zero] at ev
    subst v'
    refine Prod.ext rfl ?_
    apply Subtype.ext
    apply (show Function.LeftInverse (d.S.write (i.f x)) (d.S.read _) from d.S.write_read _).injective
    exact (d.ker_read h w).trans ((congrArg (fun u => (0,u)) (add_left_cancel e)).trans
      (d.ker_read h w').symm)
  · intro u
    let v := d.Tgt.read _ u
    let z : f.Space × t.Space := (0,(l.data x).extra (0,v))
    have hz : (l.data x).back z = 0 := by
      rw [Clutch.back_eq]
      dsimp only [z]
      rw [Clutch.s_extra _ hs,map_zero,map_zero,map_zero,map_zero,zero_add,zero_add]
    have hw : d.S.write (i.f x) z ∈ LinearMap.ker (d.back x) := by
      rw [LinearMap.mem_ker,back,LinearMap.comp_apply,d.S.read_write,d.onPatch h,
        Clutch.back_pr _ hs,hz]
    refine ⟨⟨(l.data x).s v,⟨_,hw⟩⟩,?_⟩
    apply (show Function.LeftInverse (d.Tgt.write (i.f x)) (d.Tgt.read _) from
      d.Tgt.write_read _).injective
    dsimp only
    rw [d.read_sum x _ ⟨_,hw⟩]
    dsimp only
    rw [d.S.read_write,d.onPatch h,Clutch.extra_pr _ hs]
    change (l.data x).j ((l.data x).s v) +
      ((l.data x).extra (0,v) - (l.data x).j ((l.data x).s ((l.data x).extra (0,v)))) = v
    rw [Clutch.s_extra _ hs,map_zero,sub_zero]
    exact add_sub_cancel _ _

end Realization
end Link
end IndexGeometry.GEO12.Equivariant.Relative.Neighborhood

noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative.Neighborhood
open Set Filter Topology
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 300000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold} [MulAction G U]
  {D T : Psi.Summand U} {W K : Set U}
  {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
namespace Link
variable {f : Frame a W} {t : Frame b W} (l : Link f t K)
  {M : Manifold} (i : D01_02.Inclusion U M)
variable [MulAction G M]
namespace Realization
variable {l i} (d : Realization l i)

open ImageData
lemma Image_val {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    (e : ImageData I G M A) {y : M} (v : e.bundle.fiber y) :
    v.val = coord A (e.read y v) :=
  ((coord A).apply_symm_apply v.val).symm

lemma read_dst (x : U) (v : T.fiber x) : d.Tgt.read _ (d.dst x v) = t.i x v := by
  rw [dst,LinearMap.comp_apply,d.Tgt.read_write,d.target]

def srcAlong : Along i W a d.S.action where
  f := d.src
  continuous := by
    intro u v w x hx
    have hh := l.smoothIncl hx.1 (f.incl u w x hx.1 hx.2.1)
    have hc := (((coord (f.Space × t.Space)).toLinearMap.toContinuousLinearMap.restrictScalars ℝ
      ).contMDiff.contMDiffAt.comp x hh).continuousAt
    apply hc.continuousWithinAt.congr
    · intro y hy
      change (d.src y _).val = _
      rw [Image_val d.S,d.read_src hy.1]
      rfl
    · change (d.src x _).val = _
      rw [Image_val d.S,d.read_src hx.1]
      rfl
  equiv := by
    intro g x hx s u hu
    apply (show Function.LeftInverse (d.S.write (i.f x)) (d.S.read _) from d.S.write_read _).injective
    change d.S.read _ (d.src x _) = d.S.read _ (d.S.move g _ (u _))
    rw [d.read_src hx,l.equivIncl g hx,d.S.read_move,d.srcRep]
    let z := fun y => d.S.read y (u y)
    change _ = combined f t g (z (g⁻¹ • i.f x))
    have h := l.stable g⁻¹ x hx
    rw [← d.eqv,show z (i.f (g⁻¹ • x)) = _ from
      (congrArg (d.S.read _) (hu _ h)).trans (d.read_src h _)]

def dstAlong : Along i W b d.Tgt.action where
  f := d.dst
  continuous := by
    intro u v w x hx
    have hh := t.incl u w x hx.1 hx.2.1
    have hc := (((coord t.Space).toLinearMap.toContinuousLinearMap.restrictScalars ℝ
      ).contMDiff.contMDiffAt.comp x hh).continuousAt
    apply hc.continuousWithinAt.congr
    · intro y hy
      change (d.dst y _).val = _
      rw [Image_val d.Tgt,d.read_dst]
      rfl
    · change (d.dst x _).val = _
      rw [Image_val d.Tgt,d.read_dst]
      rfl
  equiv := by
    intro g x hx s u hu
    apply (show Function.LeftInverse (d.Tgt.write (i.f x)) (d.Tgt.read _) from
      d.Tgt.write_read _).injective
    change d.Tgt.read _ (d.dst x _) = d.Tgt.read _ (d.Tgt.move g _ (u _))
    rw [d.read_dst,t.embed g x hx,d.Tgt.read_move,d.dstRep]
    let z := fun y => d.Tgt.read y (u y)
    change _ = t.R g (z (g⁻¹ • i.f x))
    have h := l.stable g⁻¹ x hx
    rw [← d.eqv,show z (i.f (g⁻¹ • x)) = _ from
      (congrArg (d.Tgt.read _) (hu _ h)).trans (d.read_dst _ _)]

end Realization
end Link
end IndexGeometry.GEO12.Equivariant.Relative.Neighborhood

noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative.Neighborhood
open Set Filter Topology
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 300000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold} [MulAction G U]
  {D T : Psi.Summand U} {W K : Set U}
  {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
namespace Link
variable {f : Frame a W} {t : Frame b W} (l : Link f t K)
  {M : Manifold} (i : D01_02.Inclusion U M)
variable [MulAction G M]
namespace Realization
variable {l i} (d : Realization l i)

open ImageData

lemma read_proj (x : U) (h : x ∈ W) (v : f.Space × t.Space) :
    d.S.read (i.f x) (d.S.bundle.project _ (coord _ v)) = (l.data x).pr v := by
  change d.S.read _ (d.S.write _ v) = _
  rw [d.S.read_write,d.onPatch h]

lemma back_proj (x : U) (h : x ∈ W) (w : LocalTriple.MatrixModel.V
    (Module.finrank ℂ (f.Space × t.Space))) :
    d.back x (d.S.bundle.project _ w) = (l.data x).back ((coord _).symm w) := by
  obtain ⟨v,rfl⟩ := (coord (f.Space × t.Space)).surjective w
  rw [back,LinearMap.comp_apply,d.read_proj x h,Clutch.back_pr _ (l.split h),
    LinearEquiv.symm_apply_apply]

lemma read_extra (x : U) (v : d.S.bundle.fiber (i.f x)) :
    d.Tgt.read _ (d.extra x v) = (l.data x).extra (d.S.read _ v) := by
  rw [extra,LinearMap.comp_apply,d.Tgt.read_write,d.target]
  rfl

lemma extra_proj (x : U) (h : x ∈ W) (w : LocalTriple.MatrixModel.V
    (Module.finrank ℂ (f.Space × t.Space))) :
    (d.extra x (d.S.bundle.project _ w)).val =
      coord _ ((l.data x).extra ((coord _).symm w)) := by
  obtain ⟨v,rfl⟩ := (coord (f.Space × t.Space)).surjective w
  rw [Image_val d.Tgt,d.read_extra,d.read_proj x h,Clutch.extra_pr _ (l.split h),
    LinearEquiv.symm_apply_apply]

lemma back_coord (u : U) (z : f.Space × t.Space) (x : U) (h : x ∈ W)
    (hu : x ∈ D.B.patch u) :
    ContMDiffAt U.model 𝓘(ℝ,Fin D.B.rank → ℂ) ∞
      (fun y => D.B.coord u y ((l.data y).back z).val) x := by
  let A := fun y => (D.B.coord u y).toLinearMap.comp ((D.fiber y).subtype.comp (f.r y))
  apply (applyFamily A (fun w => f.proj u w x h hu) (l.smoothBack z x h)).congr_of_eventuallyEq
  filter_upwards [l.opened.mem_nhds h] with y hy
  simp only [A,LinearMap.comp_apply,Submodule.subtype_apply,LinearEquiv.coe_coe,f.left y hy]

def extension [ContMDiffSMul I U.model ∞ G U] [ContMDiffSMul I M.model ∞ G M]
    (p : Seam a b) (q : Seam d.S.action d.Tgt.action)
    (hk : p.K = K) (him : q.K = i.f '' p.K)
    (hs : ∀ x ∈ W, ∀ r ξ, Edge p.K x r ξ →
      q.s r (i.f x) (Excision.push i x ξ) = d.liftMap x (p.s r x ξ)) :
    Extension i p q where
  W := W
  opened := l.opened
  stable := l.stable
  core := hk.symm ▸ l.sub
  image := him
  src := d.srcAlong
  dst := d.dstAlong
  back := d.back
  retract _ hx := d.retract hx
  continuous := by
    intro u v w x hx
    apply (back_coord (l := l) v ((coord (f.Space × t.Space)).symm w) x hx.1 hx.2.2
      ).continuousAt.continuousWithinAt.congr
    · intro y hy
      change D.B.coord v y (d.back y (d.S.bundle.project _ w)).val = _
      rw [d.back_proj y hy.1]
    · change D.B.coord v x (d.back x (d.S.bundle.project _ w)).val = _
      rw [d.back_proj x hx.1]
  equiv := by
    intro g x hx u s hu
    let z := fun y => d.S.read y (u y)
    change (l.data x).back (d.S.read _ (d.S.move g _ (u _))) = _
    rw [d.S.read_move,d.srcRep,l.equivBack g hx,hu _ (l.stable _ x hx)]
    change a.act g x ((l.data _).back (z (g⁻¹ • i.f x))) = _
    rw [← d.eqv]
    rfl
  extra := d.extra
  regular := by
    intro u v w x hx
    have hh := l.smoothExtra ((coord (f.Space × t.Space)).symm w) x hx.1
    have hc := (((coord t.Space).toLinearMap.toContinuousLinearMap.restrictScalars ℝ
      ).contMDiff.contMDiffAt.comp x hh).continuousAt
    exact hc.continuousWithinAt.congr (fun y hy => d.extra_proj y hy.1 w) (d.extra_proj x hx.1 w)
  intertwine := by
    intro g x hx u s hu
    apply (show Function.LeftInverse (d.Tgt.write (i.f x)) (d.Tgt.read _) from
      d.Tgt.write_read _).injective
    let z := fun y => d.S.read y (u y)
    let v := fun y => d.Tgt.read y (s y)
    change d.Tgt.read _ (d.extra x (d.S.move g _ (u _))) =
      d.Tgt.read _ (d.Tgt.move g _ (s _))
    rw [d.read_extra,d.S.read_move,d.srcRep,l.equivExtra g hx,d.Tgt.read_move,d.dstRep]
    change t.R g ((l.data _).extra (z (g⁻¹ • i.f x))) = t.R g (v (g⁻¹ • i.f x))
    rw [← d.eqv]
    unfold v
    rw [hu _ (l.stable _ x hx),d.read_extra]
  target _ hx := d.target_bijective hx
  block := by
    intro x hx r ξ he v w
    rw [hs _ hx _ _ he]
    exact d.block hx _ v w

end Realization
end Link
end IndexGeometry.GEO12.Equivariant.Relative.Neighborhood

noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative.Neighborhood
open Set Filter Topology LocalApprox Excision Psi.Summand
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold} [MulAction G U]
  {D T : Psi.Summand U} {W K : Set U}
  {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
variable {M : Manifold} (i : D01_02.Inclusion U M)

lemma Frame.mapSmooth (f : Frame a W) (t : Frame b W)
    {m : ∀ x, D.fiber x →ₗ[ℂ] T.fiber x} (hm : SmoothMap a b m)
    (v : f.Space) (x : U) (hx : x ∈ W) :
    ContMDiffAt U.model 𝓘(ℝ,t.Space) ∞ (fun y => t.i y (m y (f.r y v))) x := by
    have h : ∀ w, ContMDiffAt U.model 𝓘(ℝ,Exterior.V T.B.rank) ∞
        (fun y => Exterior.incl T x y (m y (Exterior.proj D x y w))) x := by
      intro w
      apply contMDiffAt_pi_module_iff.mpr
      intro j
      exact (hm.2 x x w j).contMDiffAt (((D.B.opened x).inter (T.B.opened x)).mem_nhds
        ⟨D.B.covers x,T.B.covers x⟩)
    have k := applyFamily (fun y => (Exterior.incl T x y).comp ((m y).comp (Exterior.proj D x y))) h
      (f.proj x v x hx (D.B.covers x))
    apply (applyFamily (fun y => (t.i y).comp (Exterior.proj T x y))
      (fun w => t.incl x w x hx (T.B.covers x)) k).congr_of_eventuallyEq
    filter_upwards with y
    change _ = t.i y (Exterior.proj T x y (Exterior.incl T x y (m y (Exterior.proj D x y (Exterior.incl D x y (f.r y v))))))
    rw [Exterior.retract,Exterior.retract]

def pullCoords (u : M) (w : U) (z : U × Ray M) : Ray U :=
  fun j => cov u (i.f z.1) z.2 (mfderiv U.model M.model i.f z.1 (chartBasis w z.1 j))

lemma pullCoords_eq (u : M) (w : U) (z : U × Ray M) :
    cov w z.1 (pullCoords i u w z) = (pushEquiv i z.1).symm (cov u (i.f z.1) z.2) := by
  apply (chartBasis w z.1).ext
  intro j
  simp only [cov,Module.Basis.constr_basis]
  rfl

lemma pullCoords_smooth (u : M) (w : U) (z : U × Ray M)
    (hu : i.f z.1 ∈ chartDomain u) (hw : z.1 ∈ chartDomain w) :
    ContMDiffAt (U.model.prod 𝓘(ℝ,Ray M)) 𝓘(ℝ,Ray U) ∞ (pullCoords i u w) z := by
  let e := trivializationAt (Model M) (TangentSpace M.model) u
  apply contMDiffAt_pi_module_iff.mpr
  intro j
  let B := fun x : U => tangentMap U.model M.model i.f ⟨x,chartBasis w x j⟩
  have mem : B z.1 ∈ e.source := by
    apply e.mem_source.mpr
    unfold e
    rw [TangentBundle.trivializationAt_baseSet]
    rw [chartDomain,extChartAt_source] at hu
    exact hu
  have hb : ContMDiffAt U.model (M.model.prod 𝓘(ℝ,Model M)) ∞ B z.1 :=
    (i.smooth.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp z.1
      ((SymbolRules.chartFrame w j).contMDiffAt ((isOpen_extChartAt_source w).mem_nhds hw))
  have h := ((e.contMDiffAt_iff mem).mp hb).2
  have hh : ContMDiffAt (U.model.prod 𝓘(ℝ,Ray M)) 𝓘(ℝ,ℝ) ∞
      (fun t : U × Ray M => ∑ l, (e (B t.1)).2 l * t.2 l) z := by
    apply ContMDiffAt.sum
    intro l _
    exact ((contMDiffAt_pi_module_iff.mp h l).comp z contMDiffAt_fst).mul
      (contMDiffAt_pi_module_iff.mp contMDiffAt_snd l)
  apply hh.congr_of_eventuallyEq
  filter_upwards [(i.embedding.continuous.comp (continuous_fst (Y := Ray M))).continuousAt
    ((isOpen_extChartAt_source u).mem_nhds hu)] with t ht
  exact cov_eval u _ ht t.2 (B t.1).2

variable [ContMDiffSMul I U.model ∞ G U]
namespace Link
variable {f : Frame a W} {t : Frame b W} {p : Seam a b}
  (l : Link f t p.K)

/-- Use the second projection throughout the exterior, including at zero. -/
def transported (y : M) (η : Orbit.Raw M) : f.Space × t.Space →ₗ[ℂ] t.Space :=
  moveMatrix i p.K (fun x => (l.data x).symbol (p.s 1 x ((pushEquiv i x).symm η)))
    (LinearMap.snd ℂ _ _) y

variable {i}
lemma outside {y : M} (hy : y ∉ i.f '' p.K) (η : Cotangent M y) :
    l.transported i y η = LinearMap.snd ℂ _ _ := moveMatrix_off _ _ _ _ _ hy

def Matches : Prop := ∀ x ∉ p.K, ∀ r ξ, Edge p.K x r ξ → p.s r x ξ = l.m x

lemma transport_eq (hl : l.Matches) {x : U} (hx : x ∈ W)
    (r : ℝ) (ξ : Cotangent U x) (h : Edge p.K x r ξ) :
    l.transported i (i.f x) (push i x ξ) = (l.data x).symbol (p.s r x ξ) := by
  by_cases hk : x ∈ p.K
  · have hr := h.2.1.resolve_right (not_not.mpr hk)
    subst r
    unfold transported
    rw [moveMatrix_image _ _ _ _ _ hk]
    exact congrArg (fun v => (l.data x).symbol (p.s 1 x v)) ((pushEquiv i x).symm_apply_apply ξ)
  have hy : i.f x ∉ i.f '' p.K := by
    rintro ⟨z,hz,he⟩
    exact hk (i.embedding.injective he ▸ hz)
  erw [l.outside hy,hl x hk r ξ h,l.mapFar x hx hk]

lemma localSmooth (hs : SmoothBoundary (p.s 1)) (u : M) (z : U × Ray M)
    (hw : z.1 ∈ W) (hu : i.f z.1 ∈ chartDomain u) (hn : cov u (i.f z.1) z.2 ≠ 0)
    (v : f.Space × t.Space) :
    ContMDiffAt (U.model.prod 𝓘(ℝ,Ray M)) 𝓘(ℝ,t.Space) ∞
      (fun y : U × Ray M => (l.data y.1).symbol
        (p.s 1 y.1 ((pushEquiv i y.1).symm (cov u (i.f y.1) y.2))) v) z := by
  let w := z.1
  have hx : z.1 ∈ operatorPatch D.B T.B w :=
    ⟨⟨mem_extChartAt_source w,D.B.covers _⟩,T.B.covers _⟩
  have hn' : cov w z.1 (pullCoords i u w z) ≠ 0 := by
    rw [pullCoords_eq]
    exact (map_ne_zero_iff _ (pushEquiv i z.1).symm.injective).mpr hn
  have hb := (Orbit.smoothMatrixAt hs w z.1 _ hx hn').comp z
    (contMDiffAt_fst.prodMk (pullCoords_smooth i u w z hu hx.1.1))
  have ha := hb.clm_apply ((Realization.back_coord (l := l) w v z.1 hw hx.1.2).comp z contMDiffAt_fst)
  let A := fun y : U × Ray M => (t.i y.1).comp (Exterior.proj T w y.1)
  have ht := applyFamily A (fun b => (t.incl w b z.1 hw hx.2).comp z contMDiffAt_fst) ha
  apply (ht.add ((l.smoothExtra v z.1 hw).comp z contMDiffAt_fst)).congr_of_eventuallyEq
  filter_upwards with y
  change _ = t.i y.1 (Exterior.proj T w y.1 (Exterior.incl T w y.1
    (p.s 1 y.1 (cov w y.1 (pullCoords i u w y))
      (Exterior.proj D w y.1 (Exterior.incl D w y.1 ((l.data y.1).back v)))))) + _
  rw [Exterior.retract,Exterior.retract,pullCoords_eq]
  rfl

lemma transportedSmooth (hl : l.Matches) (hs : SmoothBoundary (p.s 1))
    (u : M) (z : M × Ray M) (hu : z.1 ∈ chartDomain u)
    (hn : cov u z.1 z.2 ≠ 0) (v : f.Space × t.Space) :
    ContMDiffAt (M.model.prod 𝓘(ℝ,Ray M)) 𝓘(ℝ,t.Space) ∞
      (fun y : M × Ray M => l.transported i y.1 (cov u y.1 y.2) v) z := by
  by_cases hk : z.1 ∈ i.f '' p.K
  · rcases z with ⟨y,η⟩
    obtain ⟨x,hx,rfl⟩ := show y ∈ i.f '' p.K from hk
    let := Nonempty.intro x
    let g := Function.invFun i.f
    have hg : Function.LeftInverse g i.f := Function.leftInverse_invFun i.embedding.injective
    have hg' : ContMDiffAt (M.model.prod 𝓘(ℝ,Ray M)) (U.model.prod 𝓘(ℝ,Ray M)) ∞
        (fun y : M × Ray M => (g y.1,y.2)) (i.f x,η) :=
      ((i.smoothInverse hg x).comp (i.f x,η) (f := Prod.fst) contMDiffAt_fst).prodMk contMDiffAt_snd
    apply ((l.localSmooth (i := i) hs u (x,η) (l.sub hx) hu hn v).comp_of_eq hg'
      (Prod.ext (hg x) rfl)).congr_of_eventuallyEq
    have hη := (cov_nonzero_iff u (i.f x) η).mp hn
    filter_upwards [((i.embedding.isOpenMap W l.opened).preimage continuous_fst).mem_nhds
      (show (i.f x,η) ∈ Prod.fst ⁻¹' (i.f '' W) from ⟨x,l.sub hx,rfl⟩),
      (isOpen_ne_fun (show Continuous (fun z : M × Ray M => z.2) from continuous_snd) continuous_const).mem_nhds (show (i.f x,η).2 ≠ 0 from hη)] with y hy hne
    rcases y with ⟨y,b⟩
    obtain ⟨w,hw,rfl⟩ := show y ∈ i.f '' W from hy
    have he := (cov_nonzero_iff u (i.f w) b).mpr hne
    have hq := (map_ne_zero_iff _ (pushEquiv i w).symm.injective).mpr he
    have e := l.transport_eq (i := i) hl hw 1 _ ⟨⟨zero_le_one,le_rfl⟩,Or.inl rfl,Or.inr hq⟩
    have hpush := (pushEquiv i w).apply_symm_apply (cov u (i.f w) b)
    have et := (congrArg (fun η : Cotangent M (i.f w) => l.transported i (i.f w) η) hpush.symm).trans e
    exact (LinearMap.congr_fun et v).trans (congrArg (fun x : U =>
      (l.data x).symbol (p.s 1 x ((pushEquiv i x).symm (cov u (i.f x) b))) v) (hg w).symm)
  apply (contMDiffAt_const (c := v.2)).congr_of_eventuallyEq
  filter_upwards [((p.compact.image i.embedding.continuous).isClosed.isOpen_compl.preimage
    continuous_fst).mem_nhds hk] with y hy
  erw [l.outside hy]
  rfl

variable [MulAction G M] [ContMDiffSMul I M.model ∞ G M]

def differential {X Y : Manifold} (j : D01_02.Inclusion X Y) (x : X) :
    Model X ≃ₗ[ℝ] Model Y :=
  LinearEquiv.ofBijective (mfderiv X.model Y.model j.f x).toLinearMap (j.regular x)

lemma natural (I : ModelWithCorners ℝ L H) [ContMDiffSMul I U.model ∞ G U]
    [ContMDiffSMul I M.model ∞ G M] (eqv : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    (g : G) (x : U) (ξ : Cotangent U x) :
    (push (backMap I g) (i.f x) (push i x ξ) : Orbit.Raw M) =
      push i (g⁻¹ • x) (push (backMap I g) x ξ) := by
  let j := backMap (M := U) I g
  let k := backMap (M := M) I g
  have chain {X Y Z : Manifold} (a : D01_02.Inclusion X Y) (b : D01_02.Inclusion Y Z)
      (u : X) (v : Model X) :
      (mfderiv X.model Z.model (b.f ∘ a.f) u v : Model Z) =
        differential b (a.f u) (differential a u v) := by
    erw [mfderiv_comp u ((b.smooth _).mdifferentiableAt (by simp))
      ((a.smooth _).mdifferentiableAt (by simp))]
    rfl
  have h (v : Model U) : differential k (i.f x) (differential i x v) =
      differential i (g⁻¹ • x) (differential j x v) :=
    (chain i k x v).symm.trans ((congrArg (fun f : U → M =>
      (mfderiv U.model M.model f x v : Model M))
      (show k.f ∘ i.f = i.f ∘ j.f from funext fun y => (eqv g⁻¹ y).symm)).trans
        (chain j i x v))
  ext v
  change ξ ((differential i x).symm ((differential k (i.f x)).symm v)) =
    ξ ((differential j x).symm ((differential i (g⁻¹ • x)).symm v))
  apply congrArg ξ
  apply (differential i x).injective
  apply (differential k (i.f x)).injective
  erw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,h,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

lemma transportedEquiv (hl : l.Matches) (eqv : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    (g : G) (y : M) (r : ℝ) (η : Cotangent M y) (he : Edge (i.f '' p.K) y r η)
    (v : f.Space × t.Space) :
    l.transported i y η (combined f t g v) =
      t.R g (l.transported i (g⁻¹ • y) (push (backMap I g) y η) v) := by
  by_cases hk : y ∈ i.f '' p.K
  · obtain ⟨x,hx,rfl⟩ := hk
    obtain ⟨ξ,rfl⟩ := (pushEquiv i x).surjective η
    have hw := l.sub hx
    have hr := he.2.1.resolve_right (not_not.mpr ⟨x,hx,rfl⟩)
    subst r
    have hn : ξ ≠ 0 := fun h => (he.2.2.resolve_left one_ne_zero)
      (h ▸ (pushEquiv i x).map_zero)
    have h₁ : Edge p.K x 1 ξ := ⟨⟨zero_le_one,le_rfl⟩,Or.inl rfl,Or.inr hn⟩
    have h₂ : Edge p.K (g⁻¹ • x) 1 (push (backMap I g) x ξ) :=
      ⟨⟨zero_le_one,le_rfl⟩,Or.inl rfl,Or.inr ((map_ne_zero_iff _ (pushEquiv (backMap I g) x).injective).mpr hn)⟩
    have hσ (u : D.fiber (g⁻¹ • x)) :
        p.s 1 x ξ (a.act g x u) = b.act g x (p.s 1 (g⁻¹ • x) (push (backMap I g) x ξ) u) := by
      have h := LinearMap.congr_fun (p.invariant g x 1 ξ h₁) (a.act g x u)
      change b.act g x (p.s 1 (g⁻¹ • x) (push (backMap I g) x ξ)
        (inverseAct a g x (a.act g x u))) = _ at h
      erw [inverseAct_act] at h
      exact h.symm
    erw [natural I eqv g x ξ,← eqv,l.transport_eq hl hw 1 ξ h₁,
      l.transport_eq hl (l.stable g⁻¹ x hw) 1 _ h₂]
    change t.i x (p.s 1 x ξ ((l.data x).back (combined f t g v))) +
      (l.data x).extra (combined f t g v) = _
    erw [l.equivBack g hw,hσ,t.embed g x hw,l.equivExtra g hw,← map_add]
    rfl
  have h' : g⁻¹ • y ∉ i.f '' p.K := by
    rintro ⟨x,hx,he⟩
    exact hk ⟨g • x,p.stable g x hx,by rw [eqv,he,smul_inv_smul]⟩
  erw [l.outside hk,l.outside h']
  rfl

namespace Realization
variable {l} (d : Realization l i)
open ImageData

def globalSymbol : d.S.bundle.Symb d.Tgt.bundle :=
  fun y η => (d.Tgt.write y).comp ((l.transported i y η).comp (d.S.read y))

omit [ContMDiffSMul I M.model ∞ G M] in
lemma agreement (hl : l.Matches) (x : U) (hx : x ∈ W) (r : ℝ)
    (ξ : Cotangent U x) (he : Edge p.K x r ξ) :
    d.globalSymbol (i.f x) (push i x ξ) = d.liftMap x (p.s r x ξ) := by
  unfold globalSymbol
  rw [l.transport_eq hl hx r ξ he]
  rfl

omit [ContMDiffSMul I M.model ∞ G M] in
lemma far (y : M) (hy : y ∉ i.f '' p.K) (η : Cotangent M y) :
    d.globalSymbol y η = d.globalSymbol y 0 := by
  unfold globalSymbol
  erw [l.outside hy,l.outside hy]

omit [ContMDiffSMul I M.model ∞ G M] in
lemma farIso (y : M) (hy : y ∉ i.f '' p.K) (η : Cotangent M y) :
    Function.Bijective (d.globalSymbol y η) := by
  let j := (d.S.write y).comp ((LinearMap.inr ℂ f.Space t.Space).comp (d.Tgt.read y))
  have hP : d.S.P y = tailMap f t := by rw [d.source]; exact (l.exterior i y hy).1
  constructor
  · apply Function.LeftInverse.injective (g := j)
    intro v
    simp only [j,globalSymbol,LinearMap.comp_apply,d.Tgt.read_write,d.target]
    erw [l.outside hy]
    change d.S.write y (tailMap f t (d.S.read y v)) = _
    rw [← hP,d.S.fixed,d.S.write_read]
  · apply Function.RightInverse.surjective (g := j)
    intro v
    simp only [j,globalSymbol,LinearMap.comp_apply,d.S.read_write,hP]
    erw [l.outside hy]
    exact d.Tgt.write_read y v

lemma invariant (hl : l.Matches) (g : G) (y : M) (r : ℝ) (η : Cotangent M y)
    (he : Edge (i.f '' p.K) y r η) :
    symbolOrbit d.S.action d.Tgt.action d.globalSymbol g y η = d.globalSymbol y η := by
  apply LinearMap.ext
  intro v
  let w := inverseAct d.S.action g y v
  have hv : d.S.read y v = combined f t g (d.S.read _ w) := by
    have h := d.S.read_move g y w
    rw [d.srcRep] at h
    exact (congrArg (d.S.read y) (Control.act_inverseAct d.S.action g y v).symm).trans h
  apply (show Function.LeftInverse (d.Tgt.write y) (d.Tgt.read y) from d.Tgt.write_read y).injective
  change d.Tgt.read _ (d.Tgt.move g y (d.globalSymbol (g⁻¹ • y) (push (backMap I g) y η) w)) =
    d.Tgt.read _ (d.globalSymbol y η v)
  erw [d.Tgt.read_move,d.dstRep]
  unfold globalSymbol
  erw [LinearMap.comp_apply,LinearMap.comp_apply,d.Tgt.read_write,d.target,
    LinearMap.comp_apply,LinearMap.comp_apply,d.Tgt.read_write,d.target]
  exact (l.transportedEquiv hl d.eqv g y r η he (d.S.read _ w)).symm.trans
    (congrArg (l.transported i y η) hv.symm)

omit [ContMDiffSMul I M.model ∞ G M] in
lemma symbolCoord (u y : M) (η : Cotangent M y)
    (v : LocalTriple.MatrixModel.V (Module.finrank ℂ (f.Space × t.Space))) :
    d.Tgt.bundle.B.coord u y (extendSym d.globalSymbol y η
      ((d.S.bundle.B.coord u y).symm v)) =
    coord t.Space (l.transported i y η (d.S.P y ((coord _).symm v))) := by
  obtain ⟨w,rfl⟩ := (coord (f.Space × t.Space)).surjective v
  change (d.globalSymbol y η (d.S.write y w)).val = _
  rw [Image_val d.Tgt,globalSymbol,LinearMap.comp_apply,d.Tgt.read_write,d.target,
    LinearMap.comp_apply,d.S.read_write,LinearEquiv.symm_apply_apply]

omit [ContMDiffSMul I M.model ∞ G M] in
lemma smooth (hl : l.Matches) (hs : SmoothBoundary (p.s 1)) :
    SmoothBoundary d.globalSymbol := by
  intro u v j z hz
  let w := (coord (f.Space × t.Space)).symm v
  have h := applyFamily (fun y : M × Ray M => l.transported i y.1 (cov u y.1 y.2))
    (fun b => l.transportedSmooth (i := i) hl hs u z hz.1.1.1 hz.2 b)
    (((d.S.smooth w) z.1).comp z contMDiffAt_fst)
  have h' := ((coord t.Space).toLinearMap.toContinuousLinearMap.restrictScalars ℝ).contMDiff.contMDiffAt.comp z h
  apply (contMDiffAt_pi_module_iff.mp h' j).contMDiffWithinAt.congr
  · intro y _
    rw [d.symbolCoord u]
    rfl
  · rw [d.symbolCoord u]
    rfl

omit [ContMDiffSMul I M.model ∞ G M] in
lemma continuous (hl : l.Matches) (hs : SmoothBoundary (p.s 1)) :
    ContinuousSeam (i.f '' p.K) (fun _ _ => d.globalSymbol) := by
  intro u v z hz
  let Z := ℝ × M × ℝ × Ray M
  by_cases hn : z.2.2.2 ≠ 0
  · exact (((d.smooth hl hs).chartContinuous u v (z.2.1,z.2.2.2) hz.2.1 hn).comp
      (f := fun t : Z => (t.2.1,t.2.2.2))
      (show ContinuousAt (fun t : Z => (t.2.1,t.2.2.2)) z from
        (continuous_snd.fst.prodMk continuous_snd.snd.snd).continuousAt)).continuousWithinAt
  have hr : z.2.2.1 = 0 := hz.2.2.2.2.resolve_right (mt (cov_nonzero_iff _ _ _).mp hn)
  have hx : z.2.1 ∉ i.f '' p.K := hz.2.2.2.1.resolve_left (by rw [hr]; exact zero_ne_one)
  let w := (coord (f.Space × t.Space)).symm v
  apply ContinuousAt.continuousWithinAt
  apply (continuousAt_const (y := coord t.Space w.2)).congr_of_eventuallyEq
  filter_upwards [(show Continuous (fun t : Z => t.2.1) from continuous_snd.fst).continuousAt
    ((p.compact.image i.embedding.continuous).isClosed.isOpen_compl.mem_nhds hx)] with y hy
  erw [d.symbolCoord u,l.outside hy,d.source,(l.exterior i _ hy).1]
  rfl

def ambient (hl : l.Matches) (hs : SmoothBoundary (p.s 1)) :
    Seam d.S.action d.Tgt.action where
  K := i.f '' p.K
  compact := p.compact.image i.embedding.continuous
  stable := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨g • x,p.stable g x hx,d.eqv g x⟩
  s := fun _ => d.globalSymbol
  continuous := d.continuous hl hs
  iso := by
    intro y r η he
    by_cases hk : y ∈ i.f '' p.K
    · obtain ⟨x,hx,rfl⟩ := hk
      obtain ⟨ξ,rfl⟩ := (pushEquiv i x).surjective η
      have hr := he.2.1.resolve_right (not_not.mpr ⟨x,hx,rfl⟩)
      subst r
      have hn : ξ ≠ 0 := fun h => (he.2.2.resolve_left one_ne_zero)
        (h ▸ (pushEquiv i x).map_zero)
      have h₁ : Edge p.K x 1 ξ := ⟨⟨zero_le_one,le_rfl⟩,Or.inl rfl,Or.inr hn⟩
      change Function.Bijective (d.globalSymbol _ (push i x ξ))
      rw [d.agreement hl x (l.sub hx) 1 ξ h₁]
      exact d.iso (l.sub hx) _ (p.iso x 1 ξ h₁)
    exact d.farIso _ hk _
  rays := by
    intro y r η he c hc
    by_cases hk : y ∈ i.f '' p.K
    · obtain ⟨x,hx,rfl⟩ := hk
      obtain ⟨ξ,rfl⟩ := (pushEquiv i x).surjective η
      have hr := he.2.1.resolve_right (not_not.mpr ⟨x,hx,rfl⟩)
      subst r
      have hn : ξ ≠ 0 := fun h => (he.2.2.resolve_left one_ne_zero)
        (h ▸ (pushEquiv i x).map_zero)
      have h₁ : Edge p.K x 1 ξ := ⟨⟨zero_le_one,le_rfl⟩,Or.inl rfl,Or.inr hn⟩
      have h₂ : Edge p.K x 1 (c • ξ) :=
        ⟨h₁.1,Or.inl rfl,Or.inr (smul_ne_zero hc.ne' hn)⟩
      rw [← map_smul]
      change d.globalSymbol _ (push i x (c • ξ)) = d.globalSymbol _ (push i x ξ)
      rw [d.agreement hl x (l.sub hx) 1 _ h₂,d.agreement hl x (l.sub hx) 1 _ h₁,
        p.rays x 1 ξ h₁ c hc]
    exact (d.far _ hk _).trans (d.far _ hk _).symm
  center := d.far
  invariant := d.invariant hl

end Realization
end Link
end IndexGeometry.GEO12.Equivariant.Relative.Neighborhood

namespace IndexGeometry.GEO12.Equivariant
open Relative Relative.Neighborhood
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

theorem seamGluing : Spec.seamGluing := by
  intro cut split L H G ι _ _ _ I _ _ _ _ _ _ _ _ ρ hc hm hi U _ _ D T a b p M _ _ i hM eqv
  let : CompactSpace M := hM.1
  let : LocallyCompactSpace U := i.embedding.locallyCompactSpace
  let : BoundarylessManifold U.model U := openBoundary i hM (fun h => i.smoothInverse h)
  obtain ⟨s,hp,flat,hs,m,n,sm,sn,out⟩ := smoothApprox cut p i hM eqv
  obtain ⟨W,ho,sub,_,st,⟨f⟩,⟨t⟩⟩ := commonFrames cut split ρ hc hm hi a b s.compact
  let l : Link f t s.K := {
    opened := ho
    stable := st
    sub := sub
    compact := s.compact
    m := m
    n := n
    left := fun x _ h => (out x h).2.1
    right := fun x _ h => (out x h).2.2
    equivM := fun g x _ => sm.1 g x
    equivN := fun g x _ => sn.1 g x
    smoothM := f.mapSmooth t sm
    smoothN := t.mapSmooth f sn }
  have hl : Link.Matches (p := s) l :=
    fun x hx r ξ he => (flat x hx r ξ he).trans (out x hx).1
  let d := l.realize i (fun h => i.smoothInverse h) eqv
  let q := d.ambient hl hs
  exact ⟨s,_,_,d.S.action,d.Tgt.action,q,hp,flat,
    ⟨d.extension s q rfl rfl (d.agreement hl)⟩,fun y hy _ η _ => d.far y hy η,
    q.homogeneous hM (d.smooth hl hs)⟩
end IndexGeometry.GEO12.Equivariant
