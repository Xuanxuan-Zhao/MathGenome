import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalTriple
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ExcisionKernel
noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.RelativeKSpec IndexGeometry.TOP05.BundleKSpec
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Excision
open D01_02 SymbolSpec LocalTripleSpec Psi Psi.Summand
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1200000

open Set
variable {U M N : Manifold} {i : Inclusion U M} {j : Inclusion U N}

private lemma project_val {S : Psi.Summand M} (s : S.sections) (x : M) :
    (S.project x (s.val.val x)).val = s.val.val x := by
  change S.p x _ = _
  rw [← S.point]
  exact congrArg (fun t : S.B.sections => t.val x) (sub_eq_zero.mp s.property)

private lemma on_open {S : Psi.Summand M} {T : Psi.Summand N}
    {s : S.sections} {t : T.sections}
    (h : ∀ x, s.val.val (i.f x) = 0 → t.val.val (j.f x) = 0)
    {x : U} (hx : j.f x ∈ sectionSupport t.val) : i.f x ∈ sectionSupport s.val := by
  by_contra hn
  let W := i.f ⁻¹' (sectionSupport s.val)ᶜ
  have ho : IsOpen W := isClosed_closure.isOpen_compl.preimage i.embedding.continuous
  have sub : sectionSupport t.val ⊆ (j.f '' W)ᶜ := by
    apply closure_minimal _ (j.embedding.isOpenMap W ho).isClosed_compl
    rintro _ ht ⟨y,hy,rfl⟩
    exact ht (h y (by_contra fun hh => hy (subset_closure hh)))
  exact sub hx ⟨x,hn,rfl⟩

theorem transferSupport {S T : Psi.Summand M} {V W : Psi.Summand N}
    {L : Set M} (hl : IsCompact L) (hi : L ⊆ range i.f)
    (A : S.Op T) (d : V.sections →ₗ[ℂ] S.sections) (c : T.sections →ₗ[ℂ] W.sections)
    (ha : ∀ s, sectionSupport (A s).val ⊆ L ∧ (Disjoint (sectionSupport s.val) L → A s = 0))
    (hd : ∀ s x, s.val.val (j.f x) = 0 → (d s).val.val (i.f x) = 0)
    (hc : ∀ s x, s.val.val (i.f x) = 0 → (c s).val.val (j.f x) = 0)
    (ho : ∀ s y, y ∉ range j.f → (c s).val.val y = 0) (s : V.sections) :
    sectionSupport (c (A (d s))).val ⊆ j.f '' (i.f ⁻¹' L) ∧
    (Disjoint (sectionSupport s.val) (j.f '' (i.f ⁻¹' L)) → c (A (d s)) = 0) := by
  have hk : IsCompact (i.f ⁻¹' L) := by
    rw [i.embedding.isEmbedding.isCompact_iff,image_preimage_eq_of_subset hi]
    exact hl
  constructor
  · apply closure_minimal _ (hk.image j.embedding.continuous).isClosed
    intro y hy
    by_cases h : y ∈ range j.f
    · obtain ⟨x,rfl⟩ := h
      exact ⟨x,(ha _).1 (subset_closure (mt (hc _ x) hy)),rfl⟩
    exact (hy (ho _ _ h)).elim
  · intro hs
    have hp : Disjoint (sectionSupport (d s).val) L := by
      apply Set.disjoint_left.mpr
      intro y hy h
      obtain ⟨x,rfl⟩ := hi h
      exact Set.disjoint_left.mp hs (on_open (hd s) hy) ⟨x,h,rfl⟩
    rw [(ha _).2 hp,map_zero]

namespace KernelTransfer
variable {S T : Psi.Summand M} {V W : Psi.Summand N}

/-- Chartwise regularity of a rectangular matrix over the common open set. -/
def MatrixOn (i : Inclusion U M) (j : Inclusion U N)
    (E : SmoothBundle M ℂ) (F : SmoothBundle N ℂ)
    (a : ∀ x, E.fiber (i.f x) →ₗ[ℂ] F.fiber (j.f x)) :=
  ∀ b c v k, ScalarOn U (univ ∩ (i.f ⁻¹' E.patch b ∩ j.f ⁻¹' F.patch c))
    (fun x => F.coord c (j.f x) (a x ((E.coord b (i.f x)).symm v)) k)

def ambient (i : Inclusion U M) (j : Inclusion U N)
    (S : Psi.Summand M) (V : Psi.Summand N)
    (a : ∀ x, S.fiber (i.f x) →ₗ[ℂ] V.fiber (j.f x)) (χ : U → ℂ) (x : U) :
    S.B.fiber (i.f x) →ₗ[ℂ] V.B.fiber (j.f x) :=
  (V.fiber _).subtype.comp (((χ x) • a x).comp (S.project _))

lemma regular {a : ∀ x, S.fiber (i.f x) →ₗ[ℂ] V.fiber (j.f x)} {χ : U → ℂ}
    (ha : Regular i j S V a) (hχ : ContMDiff U.model 𝓘(ℝ,ℂ) ∞ χ) :
    MatrixOn i j S.B V.B (ambient i j S V a χ) := by
  intro b c v k
  apply (((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp hχ).contMDiffOn.clm_apply (ha b c v k)).congr
  intro x _
  change V.B.coord c _ (χ x • (a x _).val) k = _
  rw [map_smul]
  rfl

def send (d : S.sections →ₗ[ℂ] V.sections) : S.B.sections →ₗ[ℂ] V.B.sections :=
  V.sections.subtype.comp (d.comp S.proj)

lemma send_val (d : S.sections →ₗ[ℂ] V.sections)
    {a : ∀ x, S.fiber (i.f x) →ₗ[ℂ] V.fiber (j.f x)} {χ : U → ℂ}
    (h : ∀ s x, V.project (j.f x) ((d s).val.val (j.f x)) =
      χ x • a x (S.project _ (s.val.val (i.f x)))) (s : S.B.sections) (x : U) :
    (send (S := S) (V := V) d s).val (j.f x) =
      ambient i j S V a χ x (s.val (i.f x)) := by
  change (d (S.proj s)).val.val _ = _
  rw [← project_val, h]
  have he : S.project (i.f x) ((S.proj s).val.val (i.f x)) =
      S.project _ (s.val (i.f x)) := by
    apply Subtype.ext
    rw [project_val]
    exact S.point s _
  rw [he]
  rfl

lemma send_off (d : S.sections →ₗ[ℂ] V.sections)
    (h : ∀ s y, y ∉ range j.f → V.project y ((d s).val.val y) = 0)
    (s : S.B.sections) (y : N) (hy : y ∉ range j.f) :
    (send (S := S) (V := V) d s).val y = 0 := by
  change (d (S.proj s)).val.val _ = _
  rw [← project_val,h _ y hy]
  rfl

lemma preserves_zero (d : S.sections →ₗ[ℂ] V.sections)
    {a : ∀ x, S.fiber (i.f x) →ₗ[ℂ] V.fiber (j.f x)} {χ : U → ℂ}
    (h : ∀ s x, V.project (j.f x) ((d s).val.val (j.f x)) =
      χ x • a x (S.project _ (s.val.val (i.f x)))) (s : S.sections) (x : U)
    (hs : s.val.val (i.f x) = 0) : (d s).val.val (j.f x) = 0 := by
  rw [← project_val,h,hs,map_zero,map_zero,smul_zero]
  rfl

/-- Change of base for ambient kernels with two compactly supported matrix weights. -/
def ChangeBase : Prop :=
  ∀ {U M N : Manifold} [Nonempty U], Closed M → Closed N →
  ∀ (i : Inclusion U M) (j : Inclusion U N), InverseSmooth i → InverseSmooth j →
  ∀ {E F : SmoothBundle M ℂ} {G H : SmoothBundle N ℂ}
    (P : Action E F) (symb : Psi.Symbol E F), PrincipalSymbol 0 P symb →
  ∀ (a : ∀ x, G.fiber (j.f x) →ₗ[ℂ] E.fiber (i.f x))
    (b : ∀ x, F.fiber (i.f x) →ₗ[ℂ] H.fiber (j.f x)),
  MatrixOn j i G E a → MatrixOn i j F H b →
  (∃ K, IsCompact K ∧ ∀ x ∉ K, a x = 0 ∧ b x = 0) →
  ∀ (d : G.sections →ₗ[ℂ] E.sections) (c : F.sections →ₗ[ℂ] H.sections),
  (∀ s x, (d s).val (i.f x) = a x (s.val (j.f x))) →
  (∀ s y, y ∉ range i.f → (d s).val y = 0) →
  (∀ s x, (c s).val (j.f x) = b x (s.val (i.f x))) →
  (∀ s y, y ∉ range j.f → (c s).val y = 0) →
  ∀ τ : Psi.Symbol G H,
  (∀ x ξ, ξ ≠ 0 → ∀ v, τ (j.f x) (push j x ξ) v =
    b x (symb (i.f x) (push i x ξ) (a x v))) →
  (∀ y ∉ range j.f, ∀ ξ, ξ ≠ 0 → τ y ξ = 0) →
    PrincipalSymbol 0 (c.comp (P.comp d)) τ

lemma extend_comp (A : S.Op T) (d : V.sections →ₗ[ℂ] S.sections)
    (c : T.sections →ₗ[ℂ] W.sections) :
    extendOp (D := V) (T := W) (c.comp (A.comp d)) =
      (send (S := T) (V := W) c).comp ((extendOp A).comp (send (S := V) (V := S) d)) := by
  have fixed {X : Manifold} {D : Psi.Summand X} (s : D.sections) : D.proj s.val = s :=
    Subtype.ext (sub_eq_zero.mp s.property)
  apply LinearMap.ext
  intro s
  change (c (A (d (V.proj s)))).val =
    (c (T.proj (A (S.proj (d (V.proj s)).val)).val)).val
  rw [fixed, fixed]

section Reduction
variable {C : SymbolSpec.Model M} {D : SymbolSpec.Model N}
  [TopologicalSpace (Covectors U)] [T2Space (Covectors U)] [LocallyCompactSpace (Covectors U)]
  {B : Ambient M C} {z : compactSupport 0 (Covectors U)}
  (p : First B i z) (q : Glued p D j)

def diff {S T : Psi.Summand M} (b : ∀ x, S.fiber x →ₗ[ℂ] T.fiber x)
    (a : S.Symb T) : S.Symb T := fun x ξ => b x - a x ξ

lemma weight_eq {χ : U → ℂ} (hχ : i.f ⁻¹' p.L ⊆ interior {x | χ x = 1})
    (x : U) (ξ : Cotangent U x) (hn : ξ ≠ 0) (v : q.S.B.fiber (j.f x)) :
    extendSym (diff q.b q.sym) (j.f x) (push j x ξ) v =
      ambient i j p.T q.T q.target.f χ x
        (extendSym (diff p.b p.sym) (i.f x) (push i x ξ)
          (ambient j i q.S p.S q.domain.g χ x v)) := by
  let w := q.S.project (j.f x) v
  let u := q.domain.g x w
  have fixed {X : Manifold} {S : Psi.Summand X} {y : X} (v : S.fiber y) :
      S.project y v.val = v := Subtype.ext (sub_eq_zero.mp v.property)
  change ((q.b (j.f x) - q.sym (j.f x) (push j x ξ)) w).val =
    (χ x • q.target.f x (p.T.project _ (((p.b (i.f x) - p.sym (i.f x) (push i x ξ))
      (p.S.project _ (χ x • u).val)).val))).val
  rw [fixed, fixed]
  have he : q.domain.f x u = w := q.domain.fg x w
  have matchB : q.b (j.f x) w = q.target.f x (p.b _ u) := by
    exact (congrArg (q.b _) he.symm).trans (q.mult_eq x u)
  have matchS : q.sym (j.f x) (push j x ξ) w =
      q.target.f x (p.sym _ (push i x ξ) u) :=
    (congrArg (q.sym _ _) he.symm).trans (q.sym_eq x ξ hn u)
  rw [LinearMap.sub_apply,matchB,matchS,← map_sub]
  by_cases hx : i.f x ∈ p.a.K
  · have h1 : x ∈ {x | χ x = 1} := interior_subset (hχ (show i.f x ∈ p.L from interior_subset (p.core hx)))
    change χ x = 1 at h1
    rw [h1,one_smul,one_smul,LinearMap.sub_apply]
  · have hi : push i x ξ ≠ 0 := by
      let e := (LinearEquiv.ofBijective (mfderiv U.model M.model i.f x).toLinearMap
        (i.regular x)).symm.dualMap
      exact fun h => hn (e.injective (h.trans (map_zero e).symm))
    simp [p.outside _ hx _ hi]

lemma off_eq (y : N) (hy : y ∉ range j.f) (ξ : Cotangent N y) (hn : ξ ≠ 0) :
    extendSym (diff q.b q.sym) y ξ = 0 := by
  have h : y ∉ core p j := fun ⟨x,_,e⟩ => hy ⟨x,e⟩
  apply LinearMap.ext
  intro v
  change ((q.b y - q.sym y ξ) _).val = 0
  simp [q.outside y h ξ hn]

lemma first_diff (hm : Closed M) :
    Principal 0 p.A (diff p.b p.sym) := by
  have eq : extendOp p.A = extendOp p.P - extendOp p.Q := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext x
    change (p.A (p.S.proj s)).val.val x =
      (p.P (p.S.proj s)).val.val x - (p.Q (p.S.proj s)).val.val x
    rw [p.decomposition,sub_sub_cancel]
  unfold Principal
  rw [eq]
  apply LocalTriple.principalSub hm p.principal p.leading
  intro x ξ _
  rfl

lemma recover (hn : Closed N) (A : q.S.Op q.T)
    (h : Principal 0 A (diff q.b q.sym)) : Principal 0 (opSub q.P A) q.sym := by
  change PrincipalSymbol 0 (extendOp q.P - extendOp A) (extendSym q.sym)
  apply LocalTriple.principalSub hn q.principal h
  intro x ξ _
  apply LinearMap.ext
  intro v
  change (q.sym x ξ (q.S.project x v)).val =
    (q.b x (q.S.project x v)).val - ((q.b x - q.sym x ξ) (q.S.project x v)).val
  rw [LinearMap.sub_apply,Submodule.coe_sub,sub_sub_cancel]

theorem kernel_of_change (changeBase : ChangeBase) : kernelSpec := by
  intro U M N _ _ _ hm hn C D B R i j _ _ e f _ _ hi hj _ _ _ _ z p q
    χ hχ h1 hK d c hd hd0 hc hc0
  constructor
  · apply transferSupport p.compact p.inside p.A d c p.supported
      (preserves_zero d hd) (preserves_zero c hc)
    intro s y hy
    rw [← project_val,hc0 _ _ hy]
    rfl
  apply recover p q hn
  unfold Principal
  by_cases hu : Nonempty U
  case neg =>
    have hzero (s : p.S.sections) : p.A s = 0 := by
      apply (p.supported s).2
      exact Set.disjoint_left.mpr fun _ _ hy => hu ⟨(p.inside hy).choose⟩
    have eq : extendOp (D := q.S) (T := q.T) (c.comp (p.A.comp d)) =
        extendOp q.P - extendOp q.P := by
      apply LinearMap.ext
      intro s
      change (c (p.A (d (q.S.proj s)))).val = (extendOp q.P s - extendOp q.P s)
      rw [hzero,map_zero]
      exact (sub_self (extendOp q.P s)).symm
    rw [eq]
    apply LocalTriple.principalSub hn q.principal q.principal
    intro y η hη
    rw [sub_self]
    exact off_eq p q y (fun ⟨x,_⟩ => hu ⟨x⟩) η hη
  let := hu
  rw [extend_comp (S := p.S) (T := p.T) (V := q.S) (W := q.T)]
  refine changeBase hm hn i j hi hj _ _ (first_diff p hm)
    _ _ (regular q.domain.backward hχ) (regular q.target.forward hχ) ?_ _ _
    (send_val d hd) (send_off d hd0) (send_val c hc) (send_off c hc0)
    _ (weight_eq p q h1) (off_eq p q)
  obtain ⟨K,hk,h0⟩ := hK
  refine ⟨K,hk,fun x hx => ?_⟩
  constructor <;> apply LinearMap.ext <;> intro v <;>
    simp [ambient,h0 x hx]


end Reduction
section Matched
open scoped Topology

lemma dim_eq (i : Inclusion U M) (x : U) : U.dim = M.dim := by
  let L : Model U ≃ₗ[ℝ] Model M := LinearEquiv.ofBijective
    (mfderiv U.model M.model i.f x).toLinearMap (i.regular x)
  simpa [Model, SmoothManifolds.ModelData.Euclidean] using L.finrank_eq

variable [Nonempty U]

def across (i : Inclusion U M) (j : Inclusion U N) := j.f ∘ Function.invFun i.f

lemma across_at (i : Inclusion U M) (j : Inclusion U N) (x : U) :
    across i j (i.f x) = j.f x :=
  congrArg j.f (Function.leftInverse_invFun i.embedding.injective x)

lemma across_smooth (hi : InverseSmooth i) (j : Inclusion U N) (x : U) :
    ContMDiffAt M.model N.model ∞ (across i j) (i.f x) :=
  (j.smooth _).comp _ (hi (Function.leftInverse_invFun i.embedding.injective) x)

def fiberChange (i : Inclusion U M) (j : Inclusion U N) (x : U) :
    Tangent M (i.f x) ≃ₗ[ℝ] Tangent N (j.f x) :=
  (LinearEquiv.ofBijective (mfderiv U.model M.model i.f x).toLinearMap
    (i.regular x)).symm.trans
    (LinearEquiv.ofBijective (mfderiv U.model N.model j.f x).toLinearMap (j.regular x))

omit [Nonempty U] in
lemma dual_change (i : Inclusion U M) (j : Inclusion U N) (x : U) (ξ : Cotangent U x) :
    (push j x ξ).comp (fiberChange i j x).toLinearMap = push i x ξ := by
  let e := LinearEquiv.ofBijective (mfderiv U.model N.model j.f x).toLinearMap (j.regular x)
  let l := LinearEquiv.ofBijective (mfderiv U.model M.model i.f x).toLinearMap (i.regular x)
  apply LinearMap.ext
  intro v
  exact congrArg ξ (e.symm_apply_apply (l.symm v))

lemma across_deriv (hi : InverseSmooth i) (j : Inclusion U N) (x : U) (v : Tangent M (i.f x)) :
    mfderiv M.model N.model (across i j) (i.f x) v = fiberChange i j x v := by
  have h := mfderiv_comp x ((across_smooth hi j x).mdifferentiableAt (by simp))
    ((i.smooth x).mdifferentiableAt (by simp))
  have eq : across i j ∘ i.f = j.f := funext (across_at i j)
  have he : ∀ w : Tangent U x, mfderiv U.model N.model j.f x w =
      mfderiv M.model N.model (across i j) (i.f x) (mfderiv U.model M.model i.f x w) := by
    intro w
    have hh := congrArg (fun f : U → N => (mfderiv U.model N.model f x w : Model N)) eq
    change (mfderiv U.model N.model (across i j ∘ i.f) x w : Model N) = _ at hh
    rw [h] at hh
    exact hh.symm
  let l := LinearEquiv.ofBijective (mfderiv U.model M.model i.f x).toLinearMap (i.regular x)
  have hh := he (l.symm v)
  rw [show mfderiv U.model M.model i.f x (l.symm v) = v from l.apply_symm_apply v] at hh
  exact hh.symm
end Matched

open JointExpansions.AN19
/- Restrict both atlases to matched charts over U and additional exterior charts. -/
section Refine
variable {n r : ℕ} {A : SmoothAtlas n} {ι : Type}
    (e : ι → A.Index) (W : ι → Set A.Base) (ho : ∀ k, IsOpen (W k))
    (hc : ∀ x, ∃ k, x ∈ (A.chart (e k)).source ∩ W k)

def refineAtlas : SmoothAtlas n where
  Base := A.Base
  Index := ι
  chart k := (A.chart (e k)).restrOpen (W k) (ho k)
  cover := hc
  smooth k l := (A.smooth (e k) (e l)).mono fun _ h => ⟨h.1.1,h.2.1⟩

lemma sub_overlap {k l} : overlap (refineAtlas e W ho hc) k l ⊆ overlap A (e k) (e l) :=
  fun _ h => ⟨h.1.1,h.2.1⟩

def refineFrame (B : FrameBundle A r) : FrameBundle (refineAtlas e W ho hc) r where
  S k l := B.S (e k) (e l)
  smooth _ _ a b := (B.smooth _ _ a b).mono (sub_overlap e W ho hc)
  unit _ t ht := B.unit _ t ht.1
  cocycle _ _ _ t h g := B.cocycle _ _ _ t (sub_overlap e W ho hc h) (sub_overlap e W ho hc g)
end Refine

variable {E F : SmoothBundle M ℂ} {G H : SmoothBundle N ℂ}

def refinePresentation (A : Presentation E F) {ι : Type} (e : ι → A.atlas.Index)
    (W : ι → Set M) (ho : ∀ k, IsOpen (W k))
    (hc : ∀ x, ∃ k, A.base x ∈ (A.atlas.chart (e k)).source ∧ x ∈ W k) :
    Presentation E F :=
  let O := fun k => A.base.symm ⁻¹' W k
  let op : ∀ k, IsOpen (O k) := fun k => (ho k).preimage A.base.symm.continuous
  let cov : ∀ x, ∃ k, x ∈ (A.atlas.chart (e k)).source ∩ O k := fun x => by
    obtain ⟨k,h,g⟩ := hc (A.base.symm x)
    rw [A.base.apply_symm_apply] at h
    exact ⟨k,h,g⟩
  { atlas := refineAtlas e O op cov
    base := A.base
    center := A.center ∘ e
    domain := fun k x h => A.domain _ _ h.1
    coordinates := fun k x h => A.coordinates _ _ h.1
    src := refineFrame e O op cov A.src
    dst := refineFrame e O op cov A.dst
    src_change := fun k l x h g => A.src_change _ _ x h.1 g.1
    dst_change := fun k l x h g => A.dst_change _ _ x h.1 g.1 }

def region (A : Presentation E F) (k : A.atlas.Index) :=
  A.base ⁻¹' (A.atlas.chart k).source

lemma region_open (A : Presentation E F) (k : A.atlas.Index) : IsOpen (region A k) :=
  (A.atlas.chart k).open_source.preimage A.base.continuous

lemma region_refine (A : Presentation E F) {ι : Type} (e : ι → A.atlas.Index)
    (W : ι → Set M) (ho hc) (k : ι) :
    region (refinePresentation A e W ho hc) k = region A (e k) ∩ W k := by
  ext x
  change (_ ∧ A.base.symm (A.base x) ∈ W k) ↔ _
  rw [A.base.symm_apply_apply]
  rfl

/-- Both presentations have a copy of each common chart. All other charts
miss the image of the compact support. -/
def Adapted {ι : Type} (i : Inclusion U M) (K : Set U) (W : ι → Set U)
    (A : Presentation E F) (e : ι → A.atlas.Index) :=
  (∀ k, region A (e k) = i.f '' W k) ∧
    ∀ l, l ∉ range e → Disjoint (region A l) (i.f '' K)

lemma adapt (i : Inclusion U M) {K : Set U} (hk : IsCompact K)
    (A : Presentation E F) {ι : Type} (W : ι → Set U)
    (ho : ∀ k, IsOpen (W k)) (cov : ∀ x ∈ K, ∃ k, x ∈ W k)
    (b : ι → A.atlas.Index) (hs : ∀ k, i.f '' W k ⊆ region A (b k)) :
    ∃ (C : Presentation E F) (e : ι → C.atlas.Index), Function.Injective e ∧ Adapted i K W C e := by
  let e : ι ⊕ A.atlas.Index → A.atlas.Index := Sum.elim b id
  let O : ι ⊕ A.atlas.Index → Set M := Sum.elim (fun k => i.f '' W k)
    (fun _ => (i.f '' K)ᶜ)
  have op : ∀ l, IsOpen (O l) := by
    rintro (k|k)
    · exact i.embedding.isOpenMap _ (ho k)
    · exact (hk.image i.embedding.continuous).isClosed.isOpen_compl
  have cover : ∀ x, ∃ k, A.base x ∈ (A.atlas.chart (e k)).source ∧ x ∈ O k := by
    intro x
    by_cases hx : x ∈ i.f '' K
    · obtain ⟨u,hu,rfl⟩ := hx
      obtain ⟨k,hk⟩ := cov u hu
      exact ⟨.inl k,hs k ⟨u,hk,rfl⟩,u,hk,rfl⟩
    · obtain ⟨k,hk⟩ := A.atlas.cover (A.base x)
      exact ⟨.inr k,hk,hx⟩
  refine ⟨refinePresentation A e O op cover,Sum.inl,Sum.inl_injective,?_,?_⟩
  · intro k
    rw [region_refine]
    exact inter_eq_self_of_subset_right (hs k)
  · intro l h
    change ι ⊕ A.atlas.Index at l
    cases l with
    | inl k => exact (h ⟨k,rfl⟩).elim
    | inr k =>
      rw [region_refine]
      exact Set.disjoint_left.mpr fun _ hx hy => hx.2 hy

theorem matched (i : Inclusion U M) (j : Inclusion U N) {K : Set U} (hk : IsCompact K)
    (A : Presentation E F) (B : Presentation G H) :
    ∃ (ι : Type) (W : ι → Set U) (C : Presentation E F) (D : Presentation G H)
      (e : ι → C.atlas.Index) (f : ι → D.atlas.Index),
      Function.Injective f ∧ (∀ k, IsOpen (W k)) ∧ Adapted i K W C e ∧ Adapted j K W D f := by
  let W := fun k : A.atlas.Index × B.atlas.Index =>
    i.f ⁻¹' region A k.1 ∩ j.f ⁻¹' region B k.2
  have ho : ∀ k, IsOpen (W k) := fun k =>
    ((region_open A _).preimage i.embedding.continuous).inter
      ((region_open B _).preimage j.embedding.continuous)
  have cov : ∀ x ∈ K, ∃ k, x ∈ W k := by
    intro x _
    obtain ⟨k,hk⟩ := A.atlas.cover (A.base (i.f x))
    obtain ⟨l,hl⟩ := B.atlas.cover (B.base (j.f x))
    exact ⟨(k,l),hk,hl⟩
  obtain ⟨C,e,_,he⟩ := adapt i hk A W ho cov Prod.fst (fun _ => image_subset_iff.mpr fun _ h => h.1)
  obtain ⟨D,f,hfi,hf⟩ := adapt j hk B W ho cov Prod.snd (fun _ => image_subset_iff.mpr fun _ h => h.2)
  exact ⟨_,W,C,D,e,f,hfi,ho,he,hf⟩

section Exterior
variable {K : Set U}
  {a : ∀ x, G.fiber (j.f x) →ₗ[ℂ] E.fiber (i.f x)}
  {b : ∀ x, F.fiber (i.f x) →ₗ[ℂ] H.fiber (j.f x)}

lemma support_image (hk : IsCompact K) (ha : ∀ x ∉ K, a x = 0)
    (d : G.sections →ₗ[ℂ] E.sections)
    (hd : ∀ s x, (d s).val (i.f x) = a x (s.val (j.f x)))
    (hd0 : ∀ s y, y ∉ range i.f → (d s).val y = 0) (s : G.sections) :
    sectionSupport (d s) ⊆ i.f '' (K ∩ j.f ⁻¹' sectionSupport s) := by
  have cl : IsClosed (sectionSupport s) := isClosed_closure
  apply closure_minimal _
    ((hk.inter_right (cl.preimage j.embedding.continuous)).image i.embedding.continuous).isClosed
  intro y hy
  by_cases h : y ∈ range i.f
  · obtain ⟨x,rfl⟩ := h
    change (d s).val _ ≠ 0 at hy
    rw [hd] at hy
    refine ⟨x,⟨?_,subset_closure (fun hz => hy (by rw [hz,map_zero]))⟩,rfl⟩
    exact by_contra fun hx => hy (by rw [ha x hx]; rfl)
  exact (hy (hd0 s _ h)).elim

lemma output_zero {B : Presentation G H} (l : B.atlas.Index) (s : H.sections)
    (hs : ∀ y ∈ region B l, s.val y = 0) (v : BundleCalculus.Tests B.atlas l H.rank) :
    (∑ k, testPairing (fun t =>
      let x := B.base.symm ((B.atlas.chart l).symm t)
      H.coord (B.center l) x (s.val x) k) (v k)) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  unfold testPairing
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards with t
  by_cases h : t ∈ tsupport (v k)
  · have ht := (B.atlas.chart l).map_target ((v k).tsupport_subset h)
    have hr : B.base.symm ((B.atlas.chart l).symm t) ∈ region B l := by
      unfold region
      rw [mem_preimage,B.base.apply_symm_apply]
      exact ht
    simp [hs _ hr]
  · simp [image_eq_zero_of_notMem_tsupport h]

lemma exterior_symbol (hb : ∀ x ∉ K, b x = 0) (symb : Psi.Symbol E F) (τ : Psi.Symbol G H)
    (h : ∀ x ξ, ξ ≠ 0 → ∀ v, τ (j.f x) (push j x ξ) v =
      b x (symb (i.f x) (push i x ξ) (a x v)))
    (h0 : ∀ y ∉ range j.f, ∀ ξ, ξ ≠ 0 → τ y ξ = 0)
    (y : N) (hy : y ∉ j.f '' K) (η : Cotangent N y) (hn : η ≠ 0) : τ y η = 0 := by
  by_cases hx : y ∈ range j.f
  · obtain ⟨x,rfl⟩ := hx
    let l := (LinearEquiv.ofBijective (mfderiv U.model N.model j.f x).toLinearMap
      (j.regular x)).symm.dualMap
    obtain ⟨ξ,rfl⟩ := l.surjective η
    have he : ξ ≠ 0 := fun e => hn (e ▸ map_zero l)
    apply LinearMap.ext
    intro v
    exact (h x ξ he v).trans (by rw [hb x (fun g => hy ⟨x,g,rfl⟩)]; rfl)
  exact h0 y hx η hn

end Exterior

section Rectangles
open BundleCalculus
variable {K : Set U} {ι : Type} {W : ι → Set U}
    {A : Presentation E F} {B : Presentation G H}
    {e : ι → A.atlas.Index} {f : ι → B.atlas.Index}
    {a : ∀ x, G.fiber (j.f x) →ₗ[ℂ] E.fiber (i.f x)}
    {b : ∀ x, F.fiber (i.f x) →ₗ[ℂ] H.fiber (j.f x)}

/-- Tests restricted to the common charts. The two local sections need
only satisfy the indicated matrix equations on those charts. -/
def LocalActs (i : Inclusion U M) (j : Inclusion U N) (W : ι → Set U)
    (A : Presentation E F) (B : Presentation G H)
    (e : ι → A.atlas.Index) (f : ι → B.atlas.Index)
    (P : Action E F) (a : ∀ x, G.fiber (j.f x) →ₗ[ℂ] E.fiber (i.f x))
    (b : ∀ x, F.fiber (i.f x) →ₗ[ℂ] H.fiber (j.f x))
    (L : BundleKernel B.src B.dst) : Prop :=
  ∀ k l (s : E.sections) (t : H.sections), sectionSupport s ⊆ region A (e l) →
  ∀ u : Tests B.atlas (f l) G.rank,
    (∀ x ∈ W l, s.val (i.f x) = a x ((G.coord (B.center (f l)) (j.f x)).symm
      (fun r => u r (B.atlas.chart (f l) (B.base (j.f x)))))) →
    (∀ x ∈ W k, t.val (j.f x) = b x ((P s).val (i.f x))) →
  ∀ v : Tests B.atlas (f k) H.rank,
    bundleKernelAction L (f k) (f l) u v = ∑ r, testPairing (fun y =>
      let z := B.base.symm ((B.atlas.chart (f k)).symm y)
      H.coord (B.center (f k)) z (t.val z) r) (v r)

def ExteriorZero (B : Presentation G H) (f : ι → B.atlas.Index)
    (L : BundleKernel B.src B.dst) :=
  ∀ k l, (k ∉ range f ∨ l ∉ range f) → ∀ u v, bundleKernelAction L k l u v = 0

lemma globalActs (hi : Adapted i K W A e) (hj : Adapted j K W B f)
    (hk : IsCompact K) (h0 : ∀ x ∉ K, a x = 0 ∧ b x = 0)
    {P : Action E F}
    (d : G.sections →ₗ[ℂ] E.sections) (c : F.sections →ₗ[ℂ] H.sections)
    (hd : ∀ s x, (d s).val (i.f x) = a x (s.val (j.f x)))
    (hd0 : ∀ s y, y ∉ range i.f → (d s).val y = 0)
    (hc : ∀ s x, (c s).val (j.f x) = b x (s.val (i.f x)))
    (hc0 : ∀ s y, y ∉ range j.f → (c s).val y = 0)
    {L : BundleKernel B.src B.dst} (hl : LocalActs i j W A B e f P a b L)
    (hz : ExteriorZero B f L) : Acts B L (c.comp (P.comp d)) := by
  intro k l s hs u hu v
  by_cases h : k ∈ range f ∧ l ∈ range f
  · obtain ⟨⟨k,rfl⟩,⟨l,rfl⟩⟩ := h
    refine hl k l (d s) (c (P (d s))) ?_ u ?_ (fun x _ => hc _ x) v
    · rw [hi.1]
      apply (support_image hk (fun x hx => (h0 x hx).1) d hd hd0 s).trans
      apply image_mono
      intro x hx
      have hmem : j.f x ∈ region B (f l) := hs hx.2
      rw [hj.1] at hmem
      obtain ⟨y,hy,he⟩ := hmem
      exact j.embedding.injective he ▸ hy
    · intro x hx
      have hmem : j.f x ∈ region B (f l) := (hj.1 l).symm ▸ mem_image_of_mem j.f hx
      rw [hd,show (fun r => u r (B.atlas.chart (f l) (B.base (j.f x)))) =
          G.coord (B.center (f l)) _ (s.val (j.f x)) from funext (hu _ hmem),
        LinearEquiv.symm_apply_apply]
  have h' := not_and_or.mp h
  rw [hz k l h']
  symm
  apply output_zero
  intro y hy
  change (c (P (d s))).val y = 0
  rcases h' with h|h
  · by_contra hn
    obtain ⟨x,hx,rfl⟩ := support_image hk (fun x hx => (h0 x hx).2) c hc hc0
      (P (d s)) (subset_closure hn)
    exact Set.disjoint_left.mp (hj.2 k h) hy ⟨x,hx.1,rfl⟩
  · have hd' : d s = 0 := by
      apply Subtype.ext
      funext z
      change (d s).val z = 0
      by_contra hn
      obtain ⟨x,hx,_⟩ := support_image hk (fun x hx => (h0 x hx).1) d hd hd0 s (subset_closure hn)
      exact Set.disjoint_left.mp (hj.2 l h) (hs hx.2) ⟨x,hx.1,rfl⟩
    rw [hd',map_zero,map_zero]
    rfl

def localCov (B : Presentation G H) (l : B.atlas.Index) (y : N) (η : Cotangent N y) :
    JointExpansions.AN19.E N.dim :=
  WithLp.toLp 2 (fun r => η (chartBasis (B.center l) y r))

def FieldChange (i : Inclusion U M) (j : Inclusion U N) (W : ι → Set U)
    (B : Presentation G H) (f : ι → B.atlas.Index) (symb : Psi.Symbol E F)
    (a : ∀ x, G.fiber (j.f x) →ₗ[ℂ] E.fiber (i.f x))
    (b : ∀ x, F.fiber (i.f x) →ₗ[ℂ] H.fiber (j.f x))
    (g : Field B.atlas H.rank G.rank) : Prop :=
  (∀ l x, x ∈ W l → ∀ ξ : Cotangent U x, ξ ≠ 0 → ∀ v,
    H.coord (B.center (f l)) (j.f x) (b x (symb _ (push i x ξ) (a x v))) =
      Matrix.toLin' (g (f l) (B.atlas.chart (f l) (B.base (j.f x)),
        localCov B (f l) _ (push j x ξ))) (G.coord (B.center (f l)) (j.f x) v)) ∧
  (∀ k, k ∉ range f → ∀ y ∈ region B k, ∀ η : Cotangent N y, η ≠ 0 →
    g k (B.atlas.chart k (B.base y),localCov B k y η) = 0)

lemma globalField (hj : Adapted j K W B f) (h0 : ∀ x ∉ K, a x = 0 ∧ b x = 0)
    {symb : Psi.Symbol E F} {τ : Psi.Symbol G H}
    (h : ∀ x ξ, ξ ≠ 0 → ∀ v, τ (j.f x) (push j x ξ) v =
      b x (symb (i.f x) (push i x ξ) (a x v)))
    (hz : ∀ y ∉ range j.f, ∀ ξ, ξ ≠ 0 → τ y ξ = 0)
    {g : Field B.atlas H.rank G.rank} (hg : FieldChange i j W B f symb a b g) :
    Represents B g τ := by
  intro k y hy η hn v
  change y ∈ region B k at hy
  by_cases he : k ∈ range f
  · obtain ⟨l,rfl⟩ := he
    rw [hj.1] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    let u := (LinearEquiv.ofBijective (mfderiv U.model N.model j.f x).toLinearMap
      (j.regular x)).symm.dualMap
    obtain ⟨ξ,rfl⟩ := u.surjective η
    have he : ξ ≠ 0 := fun e => hn (e ▸ map_zero u)
    exact (congrArg (H.coord _ _) (h x ξ he v)).trans (hg.1 l x hx ξ he v)
  · have hn' : y ∉ j.f '' K := fun hh => Set.disjoint_left.mp (hj.2 k he) hy hh
    change _ = Matrix.toLin' (g k (_,localCov B k y η)) _
    rw [exterior_symbol (fun x hx => (h0 x hx).2) symb τ h hz y hn' η hn,
      hg.2 k he y hy η hn]
    simp
end Rectangles

/-- Local distributional construction in matched presentations.
The outside rows and columns are zero. No global operator on N occurs
among the inputs. -/
def RectangularTransfer : Prop :=
  ∀ {U M N : Manifold} [Nonempty U], Closed M → Closed N →
  ∀ (i : Inclusion U M) (j : Inclusion U N), InverseSmooth i → InverseSmooth j →
  ∀ {E F : SmoothBundle M ℂ} {G H : SmoothBundle N ℂ}
    (A : Presentation E F) (B : Presentation G H)
    {ι : Type} {K : Set U} {W : ι → Set U} (e : ι → A.atlas.Index) (f : ι → B.atlas.Index),
    Function.Injective f → IsCompact K → (∀ k, IsOpen (W k)) → Adapted i K W A e → Adapted j K W B f →
  ∀ (P : Action E F) (symb : Psi.Symbol E F)
    (L : BundleKernel A.src A.dst) (g : BundleCalculus.Field A.atlas F.rank E.rank),
    Acts A L P → ClassicalKernel 0 L → Psi.Leading 0 L g → Represents A g symb →
  ∀ (a : ∀ x, G.fiber (j.f x) →ₗ[ℂ] E.fiber (i.f x))
    (b : ∀ x, F.fiber (i.f x) →ₗ[ℂ] H.fiber (j.f x)),
    MatrixOn j i G E a → MatrixOn i j F H b →
    (∀ x ∉ K, a x = 0 ∧ b x = 0) →
  ∃ (R : BundleKernel B.src B.dst) (r : BundleCalculus.Field B.atlas H.rank G.rank),
    ClassicalKernel 0 R ∧ Psi.Leading 0 R r ∧ LocalActs i j W A B e f P a b R ∧
    ExteriorZero B f R ∧ FieldChange i j W B f symb a b r

theorem change_of_rectangles (rect : RectangularTransfer) : ChangeBase := by
  rintro U M N _ hm hn i j hi hj E F G H P symb hp a b ha hb ⟨K,hk,h0⟩ d c hd hd0 hc hc0 τ ht ht0
  obtain ⟨A⟩ := LocalCalculus.frames hm E F
  obtain ⟨B⟩ := LocalCalculus.frames hn G H
  obtain ⟨ι,W,C,D,e,f,hfi,ho,he,hf⟩ := matched i j hk A B
  obtain ⟨L,g,hL,hcl,hg,hs⟩ := LocalCalculus.presentSymbol C LocalCalculus.transport hm hp
  obtain ⟨R,r,hcr,hr,hl,hz,hr'⟩ := rect hm hn i j hi hj C D e f hfi hk ho he hf P symb L g
    hL hcl hg hs a b ha hb h0
  exact ⟨D,R,r,globalActs he hf hk h0 d c hd hd0 hc hc0 hl hz,hcr,hr,
    globalField hf h0 ht ht0 hr'⟩

open LocalCalculus SymbolRules
open scoped Topology

section Charts
variable {A : Presentation E F} {B : Presentation G H}
    {k : A.atlas.Index} {l : B.atlas.Index} {W : Set U}
    (ha : region A k = i.f '' W) (hb : region B l = j.f '' W)

def coordAt (A : Presentation E F) (k : A.atlas.Index) (x : M) := A.atlas.chart k (A.base x)

lemma coord_mem (hx : x ∈ region A k) : coordAt A k x ∈ patch A.atlas k :=
  (A.atlas.chart k).map_source hx

include ha in
lemma chart_surj {t} (ht : t ∈ patch A.atlas k) :
    ∃ x ∈ W, coordAt A k (i.f x) = t := by
  have h : backPoint A k t ∈ region A k := back_mem A k ht
  rw [ha] at h
  obtain ⟨x,hx,e⟩ := h
  exact ⟨x,hx,e.symm ▸ chart_back A k ht⟩

variable [Nonempty U]
def shift (i : Inclusion U M) (j : Inclusion U N)
    (A : Presentation E F) (B : Presentation G H)
    (k : A.atlas.Index) (l : B.atlas.Index) :=
  coordAt B l ∘ across i j ∘ backPoint A k

include ha in
lemma shift_at (j : Inclusion U N) (B : Presentation G H) (l : B.atlas.Index)
    {x} (hx : x ∈ W) :
    shift i j A B k l (coordAt A k (i.f x)) = coordAt B l (j.f x) := by
  have h : i.f x ∈ region A k := ha.symm ▸ mem_image_of_mem _ hx
  unfold shift coordAt
  rw [Function.comp_apply,Function.comp_apply,back_chart A k h,across_at]

include ha hb in
lemma shift_map : MapsTo (shift i j A B k l) (patch A.atlas k) (patch B.atlas l) := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := chart_surj ha ht
  rw [shift_at ha j B l hx]
  exact coord_mem (hb.symm ▸ mem_image_of_mem _ hx)

include ha hb in
lemma shift_inv {t} (ht : t ∈ patch A.atlas k) :
    shift j i B A l k (shift i j A B k l t) = t := by
  obtain ⟨x,hx,rfl⟩ := chart_surj ha ht
  rw [shift_at ha j B l hx,shift_at hb i A k hx]

include ha hb in
lemma shift_smooth (hm : Closed M) (hn : Closed N) (hi : InverseSmooth i) :
    ContDiffOn ℝ ∞ (shift i j A B k l) (patch A.atlas k) := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := chart_surj ha ht
  have h : i.f x ∈ region A k := ha.symm ▸ mem_image_of_mem _ hx
  have g : j.f x ∈ region B l := hb.symm ▸ mem_image_of_mem _ hx
  have eq : backPoint A k (coordAt A k (i.f x)) = i.f x := back_chart A k h
  have f : ContMDiffAt N.model 𝓘(ℝ,JointExpansions.AN19.E N.dim) ∞
      (coordAt B l) (j.f x) := (view B hn l).forward g
  have z : ContMDiffAt M.model 𝓘(ℝ,JointExpansions.AN19.E N.dim) ∞
      (coordAt B l ∘ across i j) (backPoint A k (coordAt A k (i.f x))) := by
    rw [eq]
    exact ContMDiffAt.comp _ (by rw [across_at]; exact f) (across_smooth hi j x)
  exact (z.comp _ (smoothBack A hm k ht)).contDiffAt.contDiffWithinAt
end Charts

/- Differentiate the inverse chart on basis vectors and identify the adjoint
   of the transition derivative with the transport of cotangent coordinates. -/
section Derivatives
open Filter
local notation "Eu" => JointExpansions.AN19.E
variable {A : Presentation E F} {B : Presentation G H}
    {k : A.atlas.Index} {l : B.atlas.Index} {W : Set U}
    (ha : region A k = i.f '' W) (hb : region B l = j.f '' W)

set_option backward.isDefEq.respectTransparency false in
lemma back_basis (hm : Closed M) {x} (hx : x ∈ region A k) (r : Fin M.dim) :
    mfderiv 𝓘(ℝ,Eu M.dim) M.model (backPoint A k) (coordAt A k x)
      (EuclideanSpace.single r 1) = chartBasis (A.center k) x r := by
  let p := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M.dim => ℝ)
  let I := extChartAt M.model (A.center k)
  let J := extChartAt M.model x
  let t := coordAt A k x
  have ht : p t = I x := funext (A.coordinates k x hx)
  have hI := (A.domain k x hx).1.1
  have ht' : backPoint A k t = x := back_chart A k hx
  have hJ : MDifferentiableAt M.model 𝓘(ℝ,Model M) J (backPoint A k t) := by
    rw [ht']
    exact mdifferentiableAt_extChartAt (mem_chart_source _ x)
  have he : J ∘ backPoint A k =ᶠ[𝓝 t] (J ∘ I.symm) ∘ p := by
    filter_upwards [(patch A.atlas k).isOpen.mem_nhds (coord_mem hx)] with y hy
    have hc : p y = I (backPoint A k y) := by
      have h : p (A.atlas.chart k (A.base (backPoint A k y))) = I (backPoint A k y) :=
        funext (A.coordinates k _ (back_mem A k hy))
      rw [chart_back A k hy] at h
      exact h
    simp only [Function.comp_apply,hc,I.left_inv (A.domain k _ (back_mem A k hy)).1.1]
  have hd : DifferentiableAt ℝ (J ∘ I.symm) (p t) := by
    rw [ht]
    exact (inChart hm hI (chartSmooth (mem_extChartAt_source x))).differentiableAt (by simp)
  have eq := mfderiv_comp t hJ ((smoothBack A hm k (coord_mem hx)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, he.fderiv_eq, fderiv_comp t hd p.differentiableAt,
      ContinuousLinearEquiv.fderiv, ht] at eq
  have eq' := DFunLike.congr_fun eq (EuclideanSpace.single r 1)
  change fderiv ℝ (J ∘ I.symm) (I x) (Pi.single r 1) =
    (mfderiv M.model 𝓘(ℝ,Model M) J (backPoint A k t))
      (mfderiv 𝓘(ℝ,Eu M.dim) M.model (backPoint A k) t (EuclideanSpace.single r 1)) at eq'
  rw [basisDerivative hm hI]
  refine Eq.trans ?_ eq'.symm
  have hself : (mfderiv M.model 𝓘(ℝ,Model M) J (backPoint A k t) : Model M →L[ℝ] Model M) =
      ContinuousLinearMap.id ℝ _ := by
    rw [ht']
    exact mfderiv_extChartAt_self
  exact (DFunLike.congr_fun hself _).symm

set_option backward.isDefEq.respectTransparency false in
lemma back_pair (hm : Closed M) {x} (hx : x ∈ region A k) (ξ : Cotangent M x) (v : Eu M.dim) :
    inner ℝ v (localCov A k x ξ) =
      ξ (mfderiv 𝓘(ℝ,Eu M.dim) M.model (backPoint A k) (coordAt A k x) v) := by
  let L : Eu M.dim →ₗ[ℝ] ℝ :=
    ξ.comp (mfderiv 𝓘(ℝ,Eu M.dim) M.model (backPoint A k) (coordAt A k x)).toLinearMap
  have eq : (innerSL ℝ (localCov A k x ξ)).toLinearMap = L := by
    apply (EuclideanSpace.basisFun (Fin M.dim) ℝ).toBasis.ext
    intro r
    simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    change inner ℝ (localCov A k x ξ) (EuclideanSpace.single r 1) =
      ξ (mfderiv 𝓘(ℝ,Eu M.dim) M.model (backPoint A k) (coordAt A k x) (EuclideanSpace.single r 1))
    rw [back_basis hm hx,real_inner_comm,EuclideanSpace.inner_single_left,map_one,one_mul]
    rfl
  rw [real_inner_comm]
  exact DFunLike.congr_fun eq v

variable [Nonempty U]
include ha hb in
set_option backward.isDefEq.respectTransparency false in
lemma derivative_shift (hm : Closed M) (hn : Closed N) (hi : InverseSmooth i)
    {x} (hx : x ∈ W) (v : Eu M.dim) :
    mfderiv 𝓘(ℝ,Eu N.dim) N.model (backPoint B l) (coordAt B l (j.f x))
      (fderiv ℝ (shift i j A B k l) (coordAt A k (i.f x)) v) =
    fiberChange i j x (mfderiv 𝓘(ℝ,Eu M.dim) M.model (backPoint A k)
      (coordAt A k (i.f x)) v) := by
  let t := coordAt A k (i.f x)
  let u := coordAt B l (j.f x)
  let g := shift i j A B k l
  have h : i.f x ∈ region A k := ha.symm ▸ mem_image_of_mem _ hx
  have m : j.f x ∈ region B l := hb.symm ▸ mem_image_of_mem _ hx
  have ht : t ∈ patch A.atlas k := coord_mem h
  have hu : u ∈ patch B.atlas l := coord_mem m
  have ht' : backPoint A k t = i.f x := back_chart A k h
  have he : g t = u := shift_at ha j B l hx
  have h₁ : backPoint B l ∘ g =ᶠ[𝓝 t] across i j ∘ backPoint A k := by
    filter_upwards [(patch A.atlas k).isOpen.mem_nhds ht] with y hy
    obtain ⟨z,hz,rfl⟩ := chart_surj ha hy
    have hz1 : i.f z ∈ region A k := ha.symm ▸ mem_image_of_mem _ hz
    have hz2 : j.f z ∈ region B l := hb.symm ▸ mem_image_of_mem _ hz
    simp only [Function.comp_apply,g,shift_at ha j B l hz]
    rw [coordAt,coordAt,back_chart A k hz1,
      back_chart B l hz2,across_at]
  have dg : DifferentiableAt ℝ g t :=
    ((shift_smooth ha hb hm hn hi).contDiffAt ((patch A.atlas k).isOpen.mem_nhds ht)).differentiableAt (by simp)
  have ml := mfderiv_comp t (show MDifferentiableAt 𝓘(ℝ,Eu N.dim) N.model
      (backPoint B l) (g t) from by rw [he]; exact (smoothBack B hn l hu).mdifferentiableAt (by simp))
    dg.mdifferentiableAt
  have mr := mfderiv_comp t (show MDifferentiableAt M.model N.model (across i j)
      (backPoint A k t) from by rw [ht']; exact (across_smooth hi j x).mdifferentiableAt (by simp))
    ((smoothBack A hm k ht).mdifferentiableAt (by simp))
  have e := h₁.mfderiv_eq (I := 𝓘(ℝ,Eu M.dim)) (I' := N.model)
  rw [ml,mr,mfderiv_eq_fderiv] at e
  have ev := DFunLike.congr_fun e v
  change (mfderiv 𝓘(ℝ,Eu N.dim) N.model (backPoint B l) (g t) (fderiv ℝ g t v) : Model N) =
    mfderiv M.model N.model (across i j) (backPoint A k t)
      (mfderiv 𝓘(ℝ,Eu M.dim) M.model (backPoint A k) t v) at ev
  rw [he,ht',across_deriv hi] at ev
  exact ev

include ha hb in
lemma shift_covector (hm : Closed M) (hn : Closed N) (hi : InverseSmooth i)
    {x} (hx : x ∈ W) (ξ : Cotangent U x) :
    ContinuousLinearMap.adjoint
      (fderiv ℝ (shift i j A B k l) (coordAt A k (i.f x)))
      (localCov B l _ (push j x ξ)) = localCov A k _ (push i x ξ) := by
  have h : i.f x ∈ region A k := ha.symm ▸ mem_image_of_mem _ hx
  have m : j.f x ∈ region B l := hb.symm ▸ mem_image_of_mem _ hx
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right,back_pair hn m,back_pair hm h,
    derivative_shift ha hb hm hn hi hx]
  exact DFunLike.congr_fun (dual_change i j x ξ) _
end Derivatives

/- A distribution is pulled across the pair of charts by pushing its test
   function in the opposite direction. The kernel includes the input density,
   so only the output variable contributes a Jacobian to the weight. -/
section Tests
open BundleCalculus.Extension TopologicalSpace
open private pullMap pull from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus

lemma pullPair {n m : ℕ} (h : n = m) {U : Opens (Pair n)} {V : Opens (Pair m)}
    {F : Pair n → Pair m} {G : Pair m → Pair n}
    (hf : ContDiffOn ℝ ∞ F U) (hg : ContinuousOn G V)
    (hm : MapsTo G V U) (hi : LeftInvOn G F U)
    {w : Pair n → ℂ} (hw : ContDiffOn ℝ ∞ w U) :
    ∃ T : TestFunction V ℂ ⊤ →L[ℂ] TestFunction U ℂ ⊤,
      ∀ φ z, T φ z = (U : Set _).indicator (fun z => w z * φ (F z)) z := by
  subst m
  have hs (S : Compacts (Pair n)) (hS : (S : Set (Pair n)) ⊆ V) :
      ∃ D : Compacts (Pair n), (D : Set (Pair n)) ⊆ U ∧ ∀ φ : Fixed S,
        tsupport (pull U w F φ) ⊆ D := by
    have hc := S.isCompact.image_of_continuousOn (hg.mono hS)
    refine ⟨⟨_,hc⟩,image_subset_iff.mpr (fun _ hx => hm (hS hx)),?_⟩
    intro φ
    apply closure_minimal _ hc.isClosed
    intro z hz
    change pull U w F φ z ≠ 0 at hz
    by_cases hu : z ∈ U
    · rw [pull,indicator_of_mem hu] at hz
      exact ⟨_,φ.support_subset (right_ne_zero_of_mul hz),hi hu⟩
    exact (hz (indicator_of_notMem hu _)).elim
  obtain ⟨T,hT⟩ := pullMap U.isOpen Subset.rfl hw hf hs
  exact ⟨T,fun φ z => congrFun (hT φ) z⟩

variable [Nonempty U] {A : Presentation E F} {B : Presentation G H}
    {k k' : A.atlas.Index} {l l' : B.atlas.Index} {W W' : Set U}
    (ha : region A k = i.f '' W) (hb : region B l = j.f '' W)
    (ha' : region A k' = i.f '' W') (hb' : region B l' = j.f '' W')

include ha hb ha' hb' in
lemma chartPull (hm : Closed M) (hn : Closed N) (hi : InverseSmooth i) (hj : InverseSmooth j)
    {w : Pair M.dim → ℂ}
    (hw : ContDiffOn ℝ ∞ w (rectangle (patch A.atlas k) (patch A.atlas k'))) :
    ∃ T : RectangleTest (patch B.atlas l) (patch B.atlas l') →L[ℂ]
      RectangleTest (patch A.atlas k) (patch A.atlas k'), ∀ φ z,
      T φ z = (rectangle (patch A.atlas k) (patch A.atlas k') : Set _).indicator
        (fun y => w y * φ (shift i j A B k l y.1, shift i j A B k' l' y.2)) z := by
  obtain ⟨x⟩ := ‹Nonempty U›
  let P := Prod.map (shift i j A B k l) (shift i j A B k' l')
  let Q := Prod.map (shift j i B A l k) (shift j i B A l' k')
  apply pullPair ((dim_eq i x).symm.trans (dim_eq j x)) (F := P) (G := Q) _ _ _ _ hw
  · exact ((shift_smooth ha hb hm hn hi).comp contDiffOn_fst fun _ h => h.1).prodMk
      ((shift_smooth ha' hb' hm hn hi).comp contDiffOn_snd fun _ h => h.2)
  · exact ((shift_smooth hb ha hn hm hj).continuousOn.comp continuousOn_fst fun _ h => h.1).prodMk
      ((shift_smooth hb' ha' hn hm hj).continuousOn.comp continuousOn_snd fun _ h => h.2)
  · exact fun _ h => ⟨shift_map hb ha h.1,shift_map hb' ha' h.2⟩
  · exact fun _ h => Prod.ext (shift_inv ha hb h.1) (shift_inv ha' hb' h.2)
end Tests

section Weights
open TopologicalSpace
local notation "Eu" => JointExpansions.AN19.E

def jac {n m : ℕ} (h : n = m) (g : Eu n → Eu m) : Eu n → ℝ := by
  subst m
  exact absJacobian g

lemma jac_smooth {n m : ℕ} (h : n = m) {U : Opens (Eu n)} {V : Opens (Eu m)}
    {g : Eu n → Eu m} {f : Eu m → Eu n}
    (hg : MapsTo g U V) (hf : MapsTo f V U)
    (hl : LeftInvOn f g U) (hr : LeftInvOn g f V)
    (sg : ContDiffOn ℝ ∞ g U) (sf : ContDiffOn ℝ ∞ f V) :
    ContDiffOn ℝ ∞ (jac h g) U := by
  subst m
  let D : P102.U4.SmoothChart U V := ⟨f,g,hf,hg,fun _ h => hr h,fun _ h => hl h,sf,sg⟩
  exact D.inverseJacobian_smooth

variable [Nonempty U] {A : Presentation E F} {B : Presentation G H}
    {k k' : A.atlas.Index} {l l' : B.atlas.Index} {W W' : Set U}
    (ha : region A k = i.f '' W) (hb : region B l = j.f '' W)
    (ha' : region A k' = i.f '' W') (hb' : region B l' = j.f '' W')

def fromChart (i : Inclusion U M) (A : Presentation E F) (k : A.atlas.Index) :=
  Function.invFun i.f ∘ backPoint A k

include ha in
lemma fromChart_at {x} (hx : x ∈ W) : fromChart i A k (coordAt A k (i.f x)) = x := by
  have h : i.f x ∈ region A k := ha.symm ▸ mem_image_of_mem _ hx
  exact (congrArg (Function.invFun i.f) (back_chart A k h)).trans
    (Function.leftInverse_invFun i.embedding.injective x)

include ha in
lemma scalar_chart (hm : Closed M) (hi : InverseSmooth i)
    {f : U → ℂ} {O : Set U} (ho : IsOpen O) (hs : W ⊆ O) (hf : ScalarOn U O f) :
    ContDiffOn ℝ ∞ (f ∘ fromChart i A k) (patch A.atlas k) := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := chart_surj ha ht
  have h : i.f x ∈ region A k := ha.symm ▸ mem_image_of_mem _ hx
  have hd : ContMDiffAt M.model U.model ∞ (Function.invFun i.f)
      (backPoint A k (coordAt A k (i.f x))) := by
    rw [coordAt, back_chart A k h]
    exact hi (Function.leftInverse_invFun i.embedding.injective) x
  have he : ContMDiffAt U.model 𝓘(ℝ,ℂ) ∞ f (fromChart i A k (coordAt A k (i.f x))) := by
    rw [fromChart_at ha hx]
    exact hf.contMDiffAt (ho.mem_nhds (hs hx))
  exact (he.comp _ (hd.comp _ (smoothBack A hm k ht))).contDiffAt.contDiffWithinAt

def matrixAt (i : Inclusion U M) (j : Inclusion U N)
    (E : SmoothBundle M ℂ) (G : SmoothBundle N ℂ)
    (a : ∀ x, E.fiber (i.f x) →ₗ[ℂ] G.fiber (j.f x)) (p : M) (q : N) (x : U) :=
  LinearMap.toMatrix' ((G.coord q (j.f x)).toLinearMap.comp
    ((a x).comp (E.coord p (i.f x)).symm.toLinearMap))

variable {a : ∀ x, G.fiber (j.f x) →ₗ[ℂ] E.fiber (i.f x)}
    {b : ∀ x, F.fiber (i.f x) →ₗ[ℂ] H.fiber (j.f x)}

include ha hb in
lemma output_matrix (hm : Closed M) (hi : InverseSmooth i) (h : MatrixOn i j F H b)
    (r s) :
    ContDiffOn ℝ ∞ (fun t => matrixAt i j F H b (A.center k) (B.center l)
      (fromChart i A k t) r s) (patch A.atlas k) := by
  apply scalar_chart ha hm hi _ _ (h (A.center k) (B.center l) (Pi.single s 1) r)
  · exact isOpen_univ.inter (((F.opened _).preimage i.embedding.continuous).inter
      ((H.opened _).preimage j.embedding.continuous))
  · intro x hx
    have u : i.f x ∈ region A k := ha.symm ▸ mem_image_of_mem _ hx
    have v : j.f x ∈ region B l := hb.symm ▸ mem_image_of_mem _ hx
    exact ⟨trivial,(A.domain _ _ u).2,(B.domain _ _ v).2⟩

include ha hb in
lemma input_matrix (hm : Closed M) (hi : InverseSmooth i) (h : MatrixOn j i G E a)
    (r s) :
    ContDiffOn ℝ ∞ (fun t => matrixAt j i G E a (B.center l) (A.center k)
      (fromChart i A k t) r s) (patch A.atlas k) := by
  apply scalar_chart ha hm hi _ _ (h (B.center l) (A.center k) (Pi.single s 1) r)
  · exact isOpen_univ.inter (((G.opened _).preimage j.embedding.continuous).inter
      ((E.opened _).preimage i.embedding.continuous))
  · intro x hx
    have u : i.f x ∈ region A k := ha.symm ▸ mem_image_of_mem _ hx
    have v : j.f x ∈ region B l := hb.symm ▸ mem_image_of_mem _ hx
    exact ⟨trivial,(B.domain _ _ v).1.2,(A.domain _ _ u).1.2⟩

lemma common_dim (i : Inclusion U M) (j : Inclusion U N) : M.dim = N.dim := by
  obtain ⟨x⟩ := ‹Nonempty U›
  exact (dim_eq i x).symm.trans (dim_eq j x)

def coeff (i : Inclusion U M) (j : Inclusion U N) (A : Presentation E F) (B : Presentation G H)
    (a : ∀ x, G.fiber (j.f x) →ₗ[ℂ] E.fiber (i.f x))
    (b : ∀ x, F.fiber (i.f x) →ₗ[ℂ] H.fiber (j.f x))
    (k k' : A.atlas.Index) (l l' : B.atlas.Index)
    (r : Fin H.rank) (s : Fin G.rank) (u : Fin F.rank) (v : Fin E.rank)
    (z : Eu M.dim × Eu M.dim) : ℂ :=
  matrixAt i j F H b (A.center k) (B.center l) (fromChart i A k z.1) r u *
  matrixAt j i G E a (B.center l') (A.center k') (fromChart i A k' z.2) v s *
  (jac (common_dim i j) (shift i j A B k l) z.1 : ℂ)

include ha hb ha' hb' in
lemma coefficient_smooth (hm : Closed M) (hn : Closed N) (hi : InverseSmooth i) (hj : InverseSmooth j)
    (ha₀ : MatrixOn j i G E a) (hb₀ : MatrixOn i j F H b) (r s u v) :
    ContDiffOn ℝ ∞ (coeff i j A B a b k k' l l' r s u v)
      (rectangle (patch A.atlas k) (patch A.atlas k')) := by
  have h := jac_smooth (common_dim i j) (shift_map ha hb) (shift_map hb ha)
    (fun _ h => shift_inv ha hb h) (fun _ h => shift_inv hb ha h)
    (shift_smooth ha hb hm hn hi) (shift_smooth hb ha hn hm hj)
  exact (((output_matrix ha hb hm hi hb₀ r u).comp contDiffOn_fst fun _ h => h.1).mul
    ((input_matrix ha' hb' hm hi ha₀ v s).comp contDiffOn_snd fun _ h => h.2)).mul
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (h.comp contDiffOn_fst fun _ h => h.1))

variable (hm : Closed M) (hn : Closed N) (hi : InverseSmooth i) (hj : InverseSmooth j)
    (ha₀ : MatrixOn j i G E a) (hb₀ : MatrixOn i j F H b)

def testPull (ha : region A k = i.f '' W) (hb : region B l = j.f '' W)
    (ha' : region A k' = i.f '' W') (hb' : region B l' = j.f '' W')
    (hm : Closed M) (hn : Closed N) (hi : InverseSmooth i) (hj : InverseSmooth j)
    (ha₀ : MatrixOn j i G E a) (hb₀ : MatrixOn i j F H b) (r s u v) :=
  (chartPull ha hb ha' hb' hm hn hi hj
    (coefficient_smooth ha hb ha' hb' hm hn hi hj ha₀ hb₀ r s u v)).choose

lemma testPull_apply (r s u v) (φ : RectangleTest (patch B.atlas l) (patch B.atlas l'))
    (z) (hz : z ∈ rectangle (patch A.atlas k) (patch A.atlas k')) :
    testPull ha hb ha' hb' hm hn hi hj ha₀ hb₀ r s u v φ z =
    coeff i j A B a b k k' l l' r s u v z *
      φ (shift i j A B k l z.1,shift i j A B k' l' z.2) := by
  exact ((chartPull ha hb ha' hb' hm hn hi hj
    (coefficient_smooth ha hb ha' hb' hm hn hi hj ha₀ hb₀ r s u v)).choose_spec φ z).trans
    (indicator_of_mem hz _)

def row (ha : region A k = i.f '' W) (hb : region B l = j.f '' W)
    (ha' : region A k' = i.f '' W') (hb' : region B l' = j.f '' W')
    (hm : Closed M) (hn : Closed N) (hi : InverseSmooth i) (hj : InverseSmooth j)
    (ha₀ : MatrixOn j i G E a) (hb₀ : MatrixOn i j F H b)
    (L : BundleKernel A.src A.dst) (r : Fin H.rank) (s : Fin G.rank) :=
  ∑ u, ∑ v, (L.val k k' u v).comp (testPull ha hb ha' hb' hm hn hi hj ha₀ hb₀ r s u v)

lemma row_apply (L : BundleKernel A.src A.dst) (r s)
    (φ : RectangleTest (patch B.atlas l) (patch B.atlas l')) :
    row ha hb ha' hb' hm hn hi hj ha₀ hb₀ L r s φ =
    ∑ u, ∑ v, L.val k k' u v (testPull ha hb ha' hb' hm hn hi hj ha₀ hb₀ r s u v φ) := by
  simp only [row,sum_apply,ContinuousLinearMap.comp_apply]
end Weights

theorem kernel_of_rectangles (rect : RectangularTransfer) : kernelSpec :=
  kernel_of_change (change_of_rectangles rect)

/- Recover the operator action on product tests by change of variables. -/
section Action
open MeasureTheory TopologicalSpace BundleCalculus
local notation "Eu" => JointExpansions.AN19.E

lemma integrate_change {n m : ℕ} (h : n = m) {U : Opens (Eu n)} {V : Opens (Eu m)}
    {g : Eu n → Eu m} {f : Eu m → Eu n}
    (hg : MapsTo g U V) (hf : MapsTo f V U)
    (hl : LeftInvOn f g U) (hr : LeftInvOn g f V)
    (sg : ContDiffOn ℝ ∞ g U) {w : Eu n → ℂ} {v : Eu m → ℂ}
    (hw : ∀ t ∉ U, w t = 0) (hv : ∀ t ∉ V, v t = 0)
    (he : ∀ t ∈ U, w t = jac h g t • v (g t)) :
    ∫ t, w t ∂euclideanVolume n = ∫ t, v t ∂euclideanVolume m := by
  subst m
  have e : g '' (U : Set _) = V := Set.Subset.antisymm hg.image_subset
    (fun x hx => ⟨f x,hf hx,hr hx⟩)
  have hd : ∀ x ∈ U, HasFDerivWithinAt g (fderiv ℝ g x) U x :=
    fun x hx => ((sg.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hw,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hv, ← e]
  unfold euclideanVolume
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume U.isOpen.measurableSet hd hl.injOn]
  exact setIntegral_congr_fun U.isOpen.measurableSet he

lemma make_test {n m : ℕ} {U : Opens (Eu n)} {V : Opens (Eu m)}
    {g : Eu n → Eu m} {f : Eu m → Eu n}
    (hg : MapsTo g U V) (hf : MapsTo f V U)
    (hl : LeftInvOn f g U) (sg : ContDiffOn ℝ ∞ g U) (sf : ContinuousOn f V)
    {w : Eu n → ℂ} (hw : ContDiffOn ℝ ∞ w U) (v : TestSpace V) :
    ∃ u : TestSpace U, ∀ t ∈ U, u t = w t * v (g t) := by
  let p := (U : Set _).indicator (fun t => w t * v (g t))
  have hc := v.hasCompactSupport.image_of_continuousOn (sf.mono v.tsupport_subset)
  have hs : tsupport p ⊆ f '' tsupport v := by
    apply closure_minimal _ hc.isClosed
    intro t ht
    have h := support_indicator_subset ht
    change p t ≠ 0 at ht
    rw [show p t = _ from indicator_of_mem h _] at ht
    exact ⟨_,subset_tsupport v (right_ne_zero_of_mul ht),hl h⟩
  have sub : tsupport p ⊆ U := hs.trans (image_subset_iff.mpr fun _ h => hf (v.tsupport_subset h))
  refine ⟨⟨p,?_,hc.of_isClosed_subset (isClosed_tsupport _) hs,sub⟩,fun t h => indicator_of_mem h (fun t => w t * v (g t))⟩
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t ∈ U
  · exact ((hw.mul (v.contDiff.contDiffOn.comp sg hg)).congr
      (fun _ h => indicator_of_mem h _)).contDiffAt (U.isOpen.mem_nhds ht)
  exact contDiffAt_const.congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (mt (@sub t) ht))

lemma sum_output (A : Presentation E F) (k : A.atlas.Index) (s : F.sections)
    (v : Tests A.atlas k F.rank) :
    ∑ r, testPairing (output A k s r) (v r) =
      ∫ t, ∑ r, output A k s r t * v r t ∂euclideanVolume M.dim :=
  (integral_finsetSum _ (fun r _ => integrable_output A k s r (v r))).symm

lemma matrix_mul (i : Inclusion U M) (j : Inclusion U N)
    (a : ∀ x, E.fiber (i.f x) →ₗ[ℂ] G.fiber (j.f x)) (p : M) (q : N) (x : U)
    (v : Fin E.rank → ℂ) (r : Fin G.rank) :
    ∑ s, matrixAt i j E G a p q x r s * v s =
      G.coord q _ (a x ((E.coord p _).symm v)) r := by
  let L := (G.coord q (j.f x)).toLinearMap.comp
    ((a x).comp (E.coord p (i.f x)).symm.toLinearMap)
  exact congrFun (LinearMap.toMatrix'_mulVec L v) r

variable [Nonempty U] {A : Presentation E F} {B : Presentation G H}
    {k k' : A.atlas.Index} {l l' : B.atlas.Index} {W W' : Set U}
    (ha : region A k = i.f '' W) (hb : region B l = j.f '' W)
    (ha' : region A k' = i.f '' W') (hb' : region B l' = j.f '' W')
    {a : ∀ x, G.fiber (j.f x) →ₗ[ℂ] E.fiber (i.f x)}
    {b : ∀ x, F.fiber (i.f x) →ₗ[ℂ] H.fiber (j.f x)}

include ha hb in
lemma output_pull (hm : Closed M) (hn : Closed N) (hi : InverseSmooth i) (hj : InverseSmooth j)
    (hb₀ : MatrixOn i j F H b) (v : Tests B.atlas l H.rank) :
    ∃ w : Tests A.atlas k F.rank, ∀ x ∈ W, ∀ u,
      w u (coordAt A k (i.f x)) =
        ∑ r, matrixAt i j F H b (A.center k) (B.center l) x r u *
          (jac (common_dim i j) (shift i j A B k l) (coordAt A k (i.f x)) : ℂ) *
          v r (coordAt B l (j.f x)) := by
  classical
  have s := shift_smooth ha hb hm hn hi
  have t := shift_smooth hb ha hn hm hj
  have h := jac_smooth (common_dim i j) (shift_map ha hb) (shift_map hb ha)
    (fun _ h => shift_inv ha hb h) (fun _ h => shift_inv hb ha h) s t
  choose w hw using fun u r => make_test (shift_map ha hb) (shift_map hb ha)
    (fun _ h => shift_inv ha hb h) s t.continuousOn
    ((output_matrix ha hb hm hi hb₀ r u).mul (Complex.ofRealCLM.contDiff.comp_contDiffOn h)) (v r)
  refine ⟨fun u => ∑ r, w u r,?_⟩
  intro x hx u
  have ht := coord_mem (A := A) (k := k) (show i.f x ∈ region A k from ha.symm ▸ mem_image_of_mem _ hx)
  change (FunLike.coeAddMonoidHom (TestSpace (patch A.atlas k)) (Eu M.dim) ℂ
    (∑ r, w u r)) _ = _
  rw [map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  simp only [FunLike.coeAddMonoidHom_apply,hw u r _ ht,fromChart_at ha hx,shift_at ha j B l hx]
  rfl

include ha hb in
lemma output_integral (hm : Closed M) (hn : Closed N) (hi : InverseSmooth i)
    (s : F.sections) (t : H.sections) (h : ∀ x ∈ W, t.val (j.f x) = b x (s.val (i.f x)))
    (v : Tests B.atlas l H.rank) (w : Tests A.atlas k F.rank)
    (hw : ∀ x ∈ W, ∀ u, w u (coordAt A k (i.f x)) =
        ∑ r, matrixAt i j F H b (A.center k) (B.center l) x r u *
          (jac (common_dim i j) (shift i j A B k l) (coordAt A k (i.f x)) : ℂ) *
          v r (coordAt B l (j.f x))) :
    ∑ u, testPairing (output A k s u) (w u) = ∑ r, testPairing (output B l t r) (v r) := by
  rw [sum_output,sum_output]
  apply integrate_change (common_dim i j) (shift_map ha hb) (shift_map hb ha)
    (fun _ h => shift_inv ha hb h) (fun _ h => shift_inv hb ha h) (shift_smooth ha hb hm hn hi)
  · intro y hy
    exact Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ ((w u).zero_on_compl hy)
  · intro y hy
    exact Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ ((v r).zero_on_compl hy)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := chart_surj ha hy
    have hm' : i.f x ∈ region A k := ha.symm ▸ mem_image_of_mem _ hx
    have hn' : j.f x ∈ region B l := hb.symm ▸ mem_image_of_mem _ hx
    have ev (u) : output A k s u (coordAt A k (i.f x)) =
        F.coord (A.center k) _ (s.val (i.f x)) u := by
      unfold output coordAt
      rw [(A.atlas.chart k).left_inv hm',A.base.symm_apply_apply]
    have ev' (r) : output B l t r (coordAt B l (j.f x)) =
        ∑ u, matrixAt i j F H b (A.center k) (B.center l) x r u *
          F.coord (A.center k) _ (s.val (i.f x)) u := by
      rw [matrix_mul,LinearEquiv.symm_apply_apply,← h x hx]
      unfold output coordAt
      rw [(B.atlas.chart l).left_inv hn',B.base.symm_apply_apply]
    rw [shift_at ha j B l hx,Complex.real_smul]
    simp only [ev,ev',hw x hx,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro u _
    ring

lemma product_eq (hm : Closed M) (hn : Closed N) (hi : InverseSmooth i) (hj : InverseSmooth j)
    (ha₀ : MatrixOn j i G E a) (hb₀ : MatrixOn i j F H b)
    (u : Tests B.atlas l' G.rank) (v : Tests B.atlas l H.rank)
    (w : Tests A.atlas k F.rank) (z : Tests A.atlas k' E.rank)
    (hw : ∀ x ∈ W, ∀ c, w c (coordAt A k (i.f x)) =
        ∑ r, matrixAt i j F H b (A.center k) (B.center l) x r c *
          (jac (common_dim i j) (shift i j A B k l) (coordAt A k (i.f x)) : ℂ) *
          v r (coordAt B l (j.f x)))
    (hz : ∀ x ∈ W', ∀ d, z d (coordAt A k' (i.f x)) =
        ∑ s, matrixAt j i G E a (B.center l') (A.center k') x d s * u s (coordAt B l' (j.f x)))
    (c d) :
    (∑ r, ∑ s, testPull ha hb ha' hb' hm hn hi hj ha₀ hb₀ r s c d (productTest (v r) (u s))) =
      productTest (w c) (z d) := by
  let X := rectangle (patch A.atlas k) (patch A.atlas k')
  apply TestFunction.ext
  intro y
  by_cases h : y ∈ X
  · rcases y with ⟨p,q⟩
    obtain ⟨x,hx,rfl⟩ := chart_surj ha h.1
    obtain ⟨t,ht,rfl⟩ := chart_surj ha' h.2
    change (FunLike.coeAddMonoidHom (TestFunction X ℂ ⊤) (Eu M.dim × Eu M.dim) ℂ
      (∑ r, ∑ s, testPull ha hb ha' hb' hm hn hi hj ha₀ hb₀ r s c d (productTest (v r) (u s))))
      (coordAt A k (i.f x),coordAt A k' (i.f t)) =
      w c (coordAt A k (i.f x)) * z d (coordAt A k' (i.f t))
    simp only [map_sum,Finset.sum_apply,FunLike.coeAddMonoidHom_apply,hw x hx,hz t ht,
      Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    rw [testPull_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h]
    simp only [coeff,fromChart_at ha hx,fromChart_at ha' ht,shift_at ha j B l hx,
      shift_at ha' j B l' ht]
    change _ * (v s (coordAt B l (j.f x)) * u r (coordAt B l' (j.f t))) = _
    ring
  · exact (TestFunction.zero_on_compl _ h).trans (TestFunction.zero_on_compl _ h).symm

lemma action_row (hm : Closed M) (hn : Closed N) (hi : InverseSmooth i) (hj : InverseSmooth j)
    (ha₀ : MatrixOn j i G E a) (hb₀ : MatrixOn i j F H b)
    {L : BundleKernel A.src A.dst} {P : Action E F} (hl : Acts A L P)
    (s : E.sections) (t : H.sections) (hs : sectionSupport s ⊆ region A k')
    (u : Tests B.atlas l' G.rank)
    (hu : ∀ x ∈ W', s.val (i.f x) = a x ((G.coord (B.center l') (j.f x)).symm
      (fun r => u r (coordAt B l' (j.f x)))))
    (ht : ∀ x ∈ W, t.val (j.f x) = b x ((P s).val (i.f x))) (v : Tests B.atlas l H.rank) :
    (∑ r, ∑ d, row ha hb ha' hb' hm hn hi hj ha₀ hb₀ L r d (productTest (v r) (u d))) =
      ∑ r, testPairing (output B l t r) (v r) := by
  obtain ⟨w,hw⟩ := output_pull ha hb hm hn hi hj hb₀ v
  obtain ⟨z,hz⟩ := input_tests A hm k' s hs
  have hzin (x) (hx : x ∈ W') (d) : z d (coordAt A k' (i.f x)) =
      ∑ r, matrixAt j i G E a (B.center l') (A.center k') x d r * u r (coordAt B l' (j.f x)) := by
    have h : i.f x ∈ region A k' := ha'.symm ▸ mem_image_of_mem _ hx
    rw [matrix_mul,← hu x hx]
    exact hz _ h d
  refine Eq.trans ?_ (output_integral ha hb hm hn hi (P s) t ht v w hw)
  refine Eq.trans ?_ (hl k k' s hs z hz w)
  simp only [row_apply,bundleKernelAction]
  rw [← Fintype.sum_prod_type']
  simp_rw [← Fintype.sum_prod_type' (α₁ := Fin F.rank) (α₂ := Fin E.rank)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z' _
  rw [← map_sum,Fintype.sum_prod_type]
  exact congrArg _ (product_eq ha hb ha' hb' hm hn hi hj ha₀ hb₀ u v w z hw hzin _ _)
end Action

section Off
open MeasureTheory TopologicalSpace BundleCalculus.Extension CalculusRectangles
open private off off_open testInt from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus
local notation "Eu" => JointExpansions.AN19.E

lemma subst_rect {n m : ℕ} (h : n = m) {U U' : Opens (Eu n)} {V V' : Opens (Eu m)}
    {g g' : Eu n → Eu m} {f f' : Eu m → Eu n}
    (hg : MapsTo g U V) (hf : MapsTo f V U)
    (hl : LeftInvOn f g U) (hr : LeftInvOn g f V)
    (sg : ContDiffOn ℝ ∞ g U)
    (hg' : MapsTo g' U' V') (hf' : MapsTo f' V' U')
    (hl' : LeftInvOn f' g' U') (hr' : LeftInvOn g' f' V')
    (sg' : ContDiffOn ℝ ∞ g' U') (p : Pair m → ℂ) :
    (∫ z in (rectangle V V' : Set _), p z ∂(euclideanVolume m).prod (euclideanVolume m)) =
      ∫ z in (rectangle U U' : Set _), (jac h g z.1 * jac h g' z.2) • p (g z.1,g' z.2)
        ∂(euclideanVolume n).prod (euclideanVolume n) := by
  subst m
  let L := Prod.map g g'
  have he : L '' (rectangle U U' : Set _) = (rectangle V V' : Set _) := by
    apply Set.Subset.antisymm
    · exact image_subset_iff.mpr fun _ hx => ⟨hg hx.1,hg' hx.2⟩
    · exact fun z hz => ⟨(f z.1,f' z.2),⟨hf hz.1,hf' hz.2⟩,Prod.ext (hr hz.1) (hr' hz.2)⟩
  have hi : LeftInvOn (Prod.map f f') L (rectangle U U') :=
    fun _ hz => Prod.ext (hl hz.1) (hl' hz.2)
  let D := fun z : Pair n => (fderiv ℝ g z.1).prodMap (fderiv ℝ g' z.2)
  have hd : ∀ z ∈ rectangle U U', HasFDerivWithinAt L (D z) (rectangle U U') z :=
    fun z hz => (HasFDerivAt.prodMap z
      ((sg.contDiffAt (U.isOpen.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt
      ((sg'.contDiffAt (U'.isOpen.mem_nhds hz.2)).differentiableAt (by simp)).hasFDerivAt).hasFDerivWithinAt
  unfold euclideanVolume
  rw [← he,integral_image_eq_integral_abs_det_fderiv_smul _ (rectangle U U').isOpen.measurableSet hd hi.injOn p]
  apply setIntegral_congr_fun (rectangle U U').isOpen.measurableSet
  intro z _
  have e : |(D z).det| = jac rfl g z.1 * jac rfl g' z.2 := by
    change |LinearMap.det ((fderiv ℝ g z.1).toLinearMap.prodMap
      (fderiv ℝ g' z.2).toLinearMap)| = _
    rw [LinearMap.det_prodMap,abs_mul]
    rfl
  dsimp only
  rw [e]
  rfl

variable [Nonempty U] {A : Presentation E F} {B : Presentation G H}
    {k k' : A.atlas.Index} {l l' : B.atlas.Index} {W W' : Set U}
    (ha : region A k = i.f '' W) (hb : region B l = j.f '' W)
    (ha' : region A k' = i.f '' W') (hb' : region B l' = j.f '' W')
    {a : ∀ x, G.fiber (j.f x) →ₗ[ℂ] E.fiber (i.f x)}
    {b : ∀ x, F.fiber (i.f x) →ₗ[ℂ] H.fiber (j.f x)}

include ha hb ha' hb' in
lemma shift_off : MapsTo (Prod.map (shift i j A B k l) (shift i j A B k' l'))
    (off A.atlas (k,k')) (off B.atlas (l,l')) := by
  rintro ⟨y,z⟩ ⟨⟨hy,hz⟩,hne⟩
  obtain ⟨x,hx,rfl⟩ := chart_surj ha hy
  obtain ⟨t,ht,rfl⟩ := chart_surj ha' hz
  have h₁ : i.f x ∈ region A k := ha.symm ▸ mem_image_of_mem _ hx
  have h₂ : i.f t ∈ region A k' := ha'.symm ▸ mem_image_of_mem _ ht
  have g₁ : j.f x ∈ region B l := hb.symm ▸ mem_image_of_mem _ hx
  have g₂ : j.f t ∈ region B l' := hb'.symm ▸ mem_image_of_mem _ ht
  refine ⟨⟨shift_map ha hb hy,shift_map ha' hb' hz⟩,?_⟩
  change (B.atlas.chart l).symm (shift i j A B k l (coordAt A k (i.f x))) ≠
    (B.atlas.chart l').symm (shift i j A B k' l' (coordAt A k' (i.f t)))
  rw [shift_at ha j B l hx,shift_at ha' j B l' ht,coordAt,coordAt,
    (B.atlas.chart l).left_inv g₁,(B.atlas.chart l').left_inv g₂]
  intro e
  apply hne
  change (A.atlas.chart k).symm (coordAt A k (i.f x)) =
    (A.atlas.chart k').symm (coordAt A k' (i.f t))
  rw [coordAt,coordAt,(A.atlas.chart k).left_inv h₁,(A.atlas.chart k').left_inv h₂,
    j.embedding.injective (B.base.injective e)]

variable (hm : Closed M) (hn : Closed N) (hi : InverseSmooth i) (hj : InverseSmooth j)
    (ha₀ : MatrixOn j i G E a) (hb₀ : MatrixOn i j F H b)

lemma test_support (r s u v) (φ : RectangleTest (patch B.atlas l) (patch B.atlas l')) :
    tsupport (testPull ha hb ha' hb' hm hn hi hj ha₀ hb₀ r s u v φ) ⊆
    Prod.map (shift j i B A l k) (shift j i B A l' k') '' tsupport φ := by
  have h : ContinuousOn (Prod.map (shift j i B A l k) (shift j i B A l' k'))
      (rectangle (patch B.atlas l) (patch B.atlas l')) :=
    ((shift_smooth hb ha hn hm hj).continuousOn.comp continuousOn_fst fun _ h => h.1).prodMk
      ((shift_smooth hb' ha' hn hm hj).continuousOn.comp continuousOn_snd fun _ h => h.2)
  apply closure_minimal _ (φ.hasCompactSupport.image_of_continuousOn (h.mono φ.tsupport_subset)).isClosed
  intro z hz
  let ψ := testPull ha hb ha' hb' hm hn hi hj ha₀ hb₀ r s u v φ
  have ht := ψ.tsupport_subset (subset_tsupport ψ hz)
  change testPull ha hb ha' hb' hm hn hi hj ha₀ hb₀ r s u v φ z ≠ 0 at hz
  rw [testPull_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht] at hz
  exact ⟨_,subset_tsupport φ (right_ne_zero_of_mul hz),
    Prod.ext (shift_inv ha hb ht.1) (shift_inv ha' hb' ht.2)⟩

lemma row_off {L : BundleKernel A.src A.dst} (hL : ClassicalKernel 0 L) :
    OffSmooth (A := B.atlas) (H := (l,l')) (row ha hb ha' hb' hm hn hi hj ha₀ hb₀ L) := by
  intro r s
  choose p hp he using hL.1 k k'
  let g := shift j i B A l k
  let g' := shift j i B A l' k'
  let J := fun z : Pair N.dim =>
    jac (common_dim j i) g z.1 * jac (common_dim j i) g' z.2
  let Q := Prod.map g g'
  let d := fun u v z => J z • (p u v (Q z) * coeff i j A B a b k k' l l' r s u v (Q z))
  have hq : ContDiffOn ℝ ∞ Q (box B.atlas (l,l')) :=
    ((shift_smooth hb ha hn hm hj).comp contDiffOn_fst fun _ h => h.1).prodMk
      ((shift_smooth hb' ha' hn hm hj).comp contDiffOn_snd fun _ h => h.2)
  have hjac : ContDiffOn ℝ ∞ J (box B.atlas (l,l')) := by
    have h := jac_smooth (common_dim j i) (shift_map hb ha) (shift_map ha hb)
      (fun _ h => shift_inv hb ha h) (fun _ h => shift_inv ha hb h)
      (shift_smooth hb ha hn hm hj) (shift_smooth ha hb hm hn hi)
    have h' := jac_smooth (common_dim j i) (shift_map hb' ha') (shift_map ha' hb')
      (fun _ h => shift_inv hb' ha' h) (fun _ h => shift_inv ha' hb' h)
      (shift_smooth hb' ha' hn hm hj) (shift_smooth ha' hb' hm hn hi)
    exact (h.comp contDiffOn_fst fun _ h => h.1).mul (h'.comp contDiffOn_snd fun _ h => h.2)
  have ho : off B.atlas (l,l') ⊆ box B.atlas (l,l') := fun _ h => h.1
  have hd (u v) : ContDiffOn ℝ ∞ (d u v) (off B.atlas (l,l')) :=
    (hjac.mono ho).smul (((hp u v).mul
      ((coefficient_smooth ha hb ha' hb' hm hn hi hj ha₀ hb₀ r s u v).mono
        (fun _ h => h.1))).comp (hq.mono ho) (shift_off hb ha hb' ha'))
  refine ⟨fun z => ∑ u, ∑ v, d u v z,ContDiffOn.sum fun u _ => ContDiffOn.sum fun v _ => hd u v,?_⟩
  intro φ hs
  rw [row_apply]
  have ht (u v) := testInt (off_open B.atlas (l,l')) (hd u v).continuousOn φ hs
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ (fun v _ => ht u v))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ (fun v _ => ht u v)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [he u v _ ((test_support ha hb ha' hb' hm hn hi hj ha₀ hb₀ r s u v φ).trans
    (image_subset_iff.mpr fun _ h => shift_off hb ha hb' ha' (hs h)))]
  let ψ := testPull ha hb ha' hb' hm hn hi hj ha₀ hb₀ r s u v φ
  have hz (y) (hy : y ∉ box A.atlas (k,k')) : p u v y * ψ y = 0 := mul_eq_zero_of_right _ (ψ.zero_on_compl hy)
  have hz' (y) (hy : y ∉ box B.atlas (l,l')) : d u v y * φ y = 0 := mul_eq_zero_of_right _ (φ.zero_on_compl hy)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hz']
  refine (subst_rect (common_dim j i) (shift_map hb ha) (shift_map ha hb)
    (fun _ h => shift_inv hb ha h) (fun _ h => shift_inv ha hb h) (shift_smooth hb ha hn hm hj)
    (shift_map hb' ha') (shift_map ha' hb') (fun _ h => shift_inv hb' ha' h)
    (fun _ h => shift_inv ha' hb' h) (shift_smooth hb' ha' hn hm hj) _).trans ?_
  apply setIntegral_congr_fun (box B.atlas (l,l')).isOpen.measurableSet
  intro z hz
  have hu : Q z ∈ box A.atlas (k,k') := ⟨shift_map hb ha hz.1,shift_map hb' ha' hz.2⟩
  change J z • (p u v (Q z) * testPull ha hb ha' hb' hm hn hi hj ha₀ hb₀ r s u v φ (Q z)) =
    (J z • (p u v (Q z) * _)) * φ z
  rw [testPull_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu]
  have eq : (shift i j A B k l (Q z).1,shift i j A B k' l' (Q z).2) = z :=
    Prod.ext (shift_inv hb ha hz.1) (shift_inv hb' ha' hz.2)
  rw [eq,← mul_assoc,smul_mul_assoc]
end Off

/- On a diagonal rectangle first conjugate each scalar kernel by the
   coordinate change, then multiply on each side and sum the entries. -/
section Diagonal
open TopologicalSpace
local notation "Eu" => JointExpansions.AN19.E
variable {n m : ℕ} {X : Opens (Eu n)} {Y : Opens (Eu m)}

lemma zero_entry (X : Opens (Eu n)) :
    IsClassicalPsi 0 (0 : Kernel X) ∧ ∀ x ∈ X, ∀ ξ, Change.PrincipalAt (0 : Kernel X) 0 x ξ 0 := by
  have hz : IsSmoothingKernel (0 : Kernel X) := by
    refine ⟨0,contDiffOn_const,fun φ => ?_⟩
    simp [kernelPairing]
  have h := Bolker.smooth_classical hz 0
  exact ⟨h.1,fun x hx ξ => h.2 (x,ξ) hx⟩

lemma sum_entry {ι : Type} [Fintype ι] {L : ι → Kernel X}
    (h : ∀ k, IsClassicalPsi 0 (L k)) :
    IsClassicalPsi 0 (∑ k, L k) ∧ ∀ x ∈ X, ∀ ξ, ξ ≠ 0 → ∀ c : ι → ℂ,
      (∀ k, Change.PrincipalAt (L k) 0 x ξ (c k)) →
      Change.PrincipalAt (∑ k, L k) 0 x ξ (∑ k, c k) := by
  classical
  generalize (Finset.univ : Finset ι) = S
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨(zero_entry X).1,fun x hx ξ _ _ _ => (zero_entry X).2 x hx ξ⟩
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hc := Composition.classical_psi_add (h i) ih.1
    refine ⟨hc,?_⟩
    intro x hx ξ hn c hpc
    obtain ⟨V,hv,a,b,hs,χ,f,g,hfg,he⟩ := LocalTriple.localSub hc ih.1 x hx
    have hh : Change.PrincipalAt (L i) 0 x ξ ((f-g) 0 (x,ξ)) := by
      rw [add_sub_cancel_right] at hs
      exact ⟨V,a-b,(f-g) 0,hv,hs,⟨χ,f-g,hfg,fun _ _ _ _ => rfl⟩,rfl⟩
    have ef := hh.unique (hpc i) hn
    have eg := (he ξ).2.unique (ih.2 x hx ξ hn c hpc) hn
    rw [← ef,← eg,Pi.sub_apply,Pi.sub_apply,sub_add_cancel]
    exact (he ξ).1

lemma diagonal_entry (h : n = m) {g : Eu n → Eu m} {f : Eu m → Eu n}
    (hg : MapsTo g X Y) (hf : MapsTo f Y X)
    (hl : LeftInvOn f g X) (hr : LeftInvOn g f Y)
    (sg : ContDiffOn ℝ ∞ g X) (sf : ContDiffOn ℝ ∞ f Y)
    {a b : Eu n → ℂ} (ha : ContDiffOn ℝ ∞ a X) (hb : ContDiffOn ℝ ∞ b X)
    {K : Kernel X} (hk : IsClassicalPsi 0 K) {L : Kernel Y}
    (he : ∀ φ : KernelTest Y, ∃ ψ : KernelTest X,
      (∀ z ∈ kernelDomain X, ψ z = a z.1 * b z.2 * (jac h g z.1 : ℂ) * φ (g z.1,g z.2)) ∧
      L φ = K ψ) :
    IsClassicalPsi 0 L ∧ ∀ y ∈ Y, ∀ η, η ≠ 0 → ∀ c,
      Change.PrincipalAt K 0 (f y) (ContinuousLinearMap.adjoint (fderiv ℝ g (f y)) η) c →
      Change.PrincipalAt L 0 y η (a (f y) * b (f y) * c) := by
  subst m
  let D : P102.U4.SmoothChart X Y := ⟨f,g,hf,hg,fun _ h => hr h,fun _ h => hl h,sf,sg⟩
  let T := fun _ : Eu n => (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have ht : Change.Frames Y T := ⟨fun _ _ => contDiffOn_const,fun _ _ => by simp [T]⟩
  let K₁ : MatrixKernel X 1 1 := fun _ _ => K
  obtain ⟨⟨R,hR⟩,law⟩ := Change.conjugation D ht ht false 0 K₁ (fun _ _ => hk.1)
  have hc := (law R hR).2.2.1 (fun _ _ => hk) 0 0
  have hw := weightedEntry (ha.comp sf hf) (hb.comp sf hf) hc (L := L) (by
    intro φ ψ hψ
    obtain ⟨θ,hθ,eq⟩ := he φ
    obtain ⟨u,hu,eu⟩ := hR 0 0 ψ
    rw [eq,eu,Fin.sum_univ_one,Fin.sum_univ_one]
    apply congrArg K
    apply TestFunction.ext
    intro z
    by_cases hz : z ∈ kernelDomain X
    · rw [hθ z hz,congrFun (hu 0 0) z,indicator_of_mem hz]
      simp only [T,inv_one,Matrix.one_apply_eq,one_mul,D,hψ,Function.comp_apply,
        hl hz.1,hl hz.2,Bool.false_eq_true,↓reduceIte]
      change _ = _ * (jac rfl g z.1 : ℂ)
      ring
    exact (θ.zero_on_compl hz).trans ((u 0 0).zero_on_compl hz).symm)
  refine ⟨hw.1,?_⟩
  intro y hy η hn c hpc
  obtain ⟨M,hM⟩ := Change.framePrincipal D ht ht false 0 K₁ R (fun _ _ => hk) hR y hy η hn
  have eh : M 0 0 = c := by
    symm
    apply ((hM 0 0).1 c).mp
    rw [Change.dual_chart D hy]
    exact hpc
  apply (hw.2 y hy η hn c _ _).mpr rfl
  apply ((hM 0 0).2 c).mpr
  simp [T,eh]
end Diagonal

section RowSymbol
variable [Nonempty U] {A : Presentation E F} {B : Presentation G H}
    {k : A.atlas.Index} {l : B.atlas.Index} {W : Set U}
    (ha : region A k = i.f '' W) (hb : region B l = j.f '' W)
    {a : ∀ x, G.fiber (j.f x) →ₗ[ℂ] E.fiber (i.f x)}
    {b : ∀ x, F.fiber (i.f x) →ₗ[ℂ] H.fiber (j.f x)}
    (hm : Closed M) (hn : Closed N) (hi : InverseSmooth i) (hj : InverseSmooth j)
    (ha₀ : MatrixOn j i G E a) (hb₀ : MatrixOn i j F H b)
    {L : BundleKernel A.src A.dst} (hL : ClassicalKernel 0 L)

include hL in
lemma one_entry (r s u v) :
    let R := (L.val k k u v).comp (testPull ha hb ha hb hm hn hi hj ha₀ hb₀ r s u v)
    IsClassicalPsi 0 R ∧ ∀ x ∈ W, ∀ ξ : Cotangent U x, ξ ≠ 0 → ∀ c,
      Change.PrincipalAt (L.val k k u v) 0 (coordAt A k (i.f x)) (localCov A k _ (push i x ξ)) c →
      Change.PrincipalAt R 0 (coordAt B l (j.f x)) (localCov B l _ (push j x ξ))
        (matrixAt i j F H b (A.center k) (B.center l) x r u *
          matrixAt j i G E a (B.center l) (A.center k) x v s * c) := by
  intro R
  have hh := diagonal_entry (common_dim i j) (shift_map ha hb) (shift_map hb ha)
    (fun _ h => shift_inv ha hb h) (fun _ h => shift_inv hb ha h)
    (shift_smooth ha hb hm hn hi) (shift_smooth hb ha hn hm hj)
    (output_matrix ha hb hm hi hb₀ r u) (input_matrix ha hb hm hi ha₀ v s)
    (hL.2 k u v) (L := R) (fun φ =>
      ⟨_,fun z hz => testPull_apply ha hb ha hb hm hn hi hj ha₀ hb₀ r s u v φ z hz,rfl⟩)
  refine ⟨hh.1,?_⟩
  intro x hx ξ hξ c hc
  have h : j.f x ∈ region B l := hb.symm ▸ mem_image_of_mem _ hx
  have hn' : push j x ξ ≠ 0 := by
    let e := (LinearEquiv.ofBijective (mfderiv U.model N.model j.f x).toLinearMap
      (j.regular x)).symm.dualMap
    exact fun h => hξ (e.injective (h.trans (map_zero e).symm))
  have he := hh.2 _ (coord_mem h) _ (covector_ne B l hn') c
  rw [shift_at hb i A k hx,fromChart_at ha hx] at he
  exact he (by rw [show covector B l _ _ = localCov B l _ (push j x ξ) from rfl,
    shift_covector ha hb hm hn hi hx]; exact hc)

include hL in
lemma row_class (r s) :
    IsClassicalPsi 0 (row ha hb ha hb hm hn hi hj ha₀ hb₀ L r s) := by
  unfold row
  exact (sum_entry fun u => (sum_entry fun v =>
    (one_entry ha hb hm hn hi hj ha₀ hb₀ hL r s u v).1).1).1

include hL in
lemma row_principal {g} (hg : Psi.Leading 0 L g) (x) (hx : x ∈ W)
    (ξ : Cotangent U x) (hn' : ξ ≠ 0) (r s) :
    Change.PrincipalAt (row ha hb ha hb hm hn hi hj ha₀ hb₀ L r s) 0
      (coordAt B l (j.f x)) (localCov B l _ (push j x ξ))
      ((matrixAt i j F H b (A.center k) (B.center l) x *
        g k (coordAt A k (i.f x),localCov A k _ (push i x ξ)) *
        matrixAt j i G E a (B.center l) (A.center k) x) r s) := by
  have ne {X : Manifold} (e : Inclusion U X) : push e x ξ ≠ 0 := by
    let u := (LinearEquiv.ofBijective (mfderiv U.model X.model e.f x).toLinearMap
      (e.regular x)).symm.dualMap
    exact fun h => hn' (u.injective (h.trans (map_zero u).symm))
  have h : j.f x ∈ region B l := hb.symm ▸ mem_image_of_mem _ hx
  have h' : i.f x ∈ region A k := ha.symm ▸ mem_image_of_mem _ hx
  have hh := one_entry ha hb hm hn hi hj ha₀ hb₀ hL r s
  have hn'' : localCov B l _ (push j x ξ) ≠ 0 := covector_ne B l (ne j)
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold row
  apply (sum_entry fun u => (sum_entry fun v => (hh u v).1).1).2 _ (coord_mem h) _ hn''
  intro u
  apply (sum_entry fun v => (hh u v).1).2 _ (coord_mem h) _ hn''
  intro v
  rw [mul_right_comm]
  exact (hh u v).2 x hx ξ hn' _ ((hg.2 k _ (coord_mem h') _ (covector_ne A k (ne i)) u v _).mpr rfl)
end RowSymbol

section Change
variable {A : Presentation E F} {B : Presentation G H}

lemma matrixAt_apply (i : Inclusion U M) (j : Inclusion U N)
    (a : ∀ x, E.fiber (i.f x) →ₗ[ℂ] G.fiber (j.f x)) (p : M) (q : N) (x : U)
    (v : E.fiber (i.f x)) :
    Matrix.toLin' (matrixAt i j E G a p q x) (E.coord p _ v) = G.coord q _ (a x v) := by
  unfold matrixAt
  simp

lemma matrix_change (i : Inclusion U M) (j : Inclusion U N)
    (a : ∀ x, E.fiber (i.f x) →ₗ[ℂ] G.fiber (j.f x)) (p p' : M) (q q' : N) (x : U)
    (R : Matrix (Fin E.rank) (Fin E.rank) ℂ) (S : Matrix (Fin G.rank) (Fin G.rank) ℂ)
    (hr : ∀ v, Matrix.toLin' R (E.coord p _ v) = E.coord p' (i.f x) v)
    (hs : ∀ v, Matrix.toLin' S (G.coord q _ v) = G.coord q' (j.f x) v) :
    matrixAt i j E G a p' q' x * R = S * matrixAt i j E G a p q x := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul]
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := (E.coord p (i.f x)).surjective v
  rw [LinearMap.comp_apply,LinearMap.comp_apply,hr,matrixAt_apply,matrixAt_apply,hs]

lemma transition_at {k : A.atlas.Index} (k' : A.atlas.Index) {x} (hx : x ∈ region A k) :
    transition A.atlas k' k (coordAt A k x) = coordAt A k' x := by
  rw [transition,coordAt,(A.atlas.chart k).left_inv hx]
  rfl

lemma overlap_at {k : A.atlas.Index} (k' : A.atlas.Index) {x} (hx : x ∈ region A k) :
    coordAt A k x ∈ overlap A.atlas k' k ↔ x ∈ region A k' := by
  change (_ ∧ (A.atlas.chart k).symm (coordAt A k x) ∈ (A.atlas.chart k').source) ↔ _
  rw [coordAt,(A.atlas.chart k).left_inv hx]
  exact and_iff_right ((A.atlas.chart k).map_source hx)

lemma i_mem {W : Set U} {k : A.atlas.Index} (ha : region A k = i.f '' W) {x : U} :
    i.f x ∈ region A k ↔ x ∈ W := by
  rw [ha]
  exact ⟨by rintro ⟨y,hy,e⟩; exact i.embedding.injective e ▸ hy,mem_image_of_mem _⟩

open TopologicalSpace Filter
local notation "Eu" => JointExpansions.AN19.E

lemma chain_det {n m : ℕ} (h : n = m) {a : Eu n → Eu n} {b c : Eu n → Eu m}
    {d : Eu m → Eu m} {t : Eu n}
    (ha : DifferentiableAt ℝ a t) (hb : DifferentiableAt ℝ b (a t))
    (hc : DifferentiableAt ℝ c t) (hd : DifferentiableAt ℝ d (c t))
    (he : b ∘ a =ᶠ[𝓝 t] d ∘ c) :
    jac h b (a t) * absJacobian a t = absJacobian d (c t) * jac h c t := by
  subst m
  have h' := congrArg (fun T : Eu n →L[ℝ] Eu n => |T.det|) he.fderiv_eq
  rw [fderiv_comp _ hb ha, fderiv_comp _ hd hc] at h'
  change |LinearMap.det ((fderiv ℝ b (a t)).toLinearMap.comp (fderiv ℝ a t).toLinearMap)| =
    |LinearMap.det ((fderiv ℝ d (c t)).toLinearMap.comp (fderiv ℝ c t).toLinearMap)| at h'
  rw [LinearMap.det_comp,LinearMap.det_comp,abs_mul,abs_mul] at h'
  exact h'

lemma transition_diff {k k' : A.atlas.Index} {x} (h : x ∈ region A k) (h' : x ∈ region A k') :
    DifferentiableAt ℝ (transition A.atlas k' k) (coordAt A k x) := by
  have ho : IsOpen (overlap A.atlas k' k) :=
    (A.atlas.chart k).symm.continuousOn.isOpen_inter_preimage
      (A.atlas.chart k).open_target (A.atlas.chart k').open_source
  exact ((A.atlas.smooth k' k).contDiffAt (ho.mem_nhds ((overlap_at k' h).mpr h'))).differentiableAt
    (by simp)

variable [Nonempty U] {k k' : A.atlas.Index} {l l' : B.atlas.Index} {W W' : Set U}
    (ha : region A k = i.f '' W) (hb : region B l = j.f '' W)
    (ha' : region A k' = i.f '' W') (hb' : region B l' = j.f '' W')

include ha hb ha' hb' in
lemma jac_change (hm : Closed M) (hn : Closed N) (hi : InverseSmooth i)
    {x} (hx : x ∈ W) (hx' : x ∈ W') :
    jac (common_dim i j) (shift i j A B k' l') (coordAt A k' (i.f x)) *
      absJacobian (transition A.atlas k' k) (coordAt A k (i.f x)) =
    absJacobian (transition B.atlas l' l) (coordAt B l (j.f x)) *
      jac (common_dim i j) (shift i j A B k l) (coordAt A k (i.f x)) := by
  have h := (i_mem ha).mpr hx
  have h' := (i_mem ha').mpr hx'
  have g := (i_mem hb).mpr hx
  have g' := (i_mem hb').mpr hx'
  have ho : IsOpen (overlap A.atlas k' k) :=
    (A.atlas.chart k).symm.continuousOn.isOpen_inter_preimage
      (A.atlas.chart k).open_target (A.atlas.chart k').open_source
  rw [← transition_at k' h,← shift_at ha j B l hx]
  apply chain_det _ (transition_diff h h')
  · rw [transition_at k' h]
    exact ((shift_smooth ha' hb' hm hn hi).contDiffAt
      ((patch A.atlas k').isOpen.mem_nhds (coord_mem h'))).differentiableAt (by simp)
  · exact ((shift_smooth ha hb hm hn hi).contDiffAt
      ((patch A.atlas k).isOpen.mem_nhds (coord_mem h))).differentiableAt (by simp)
  · rw [shift_at ha j B l hx]
    exact transition_diff g g'
  · filter_upwards [ho.mem_nhds ((overlap_at k' h).mpr h')] with t ht
    obtain ⟨y,hy,rfl⟩ := chart_surj ha ht.1
    have hy' := (i_mem ha').mp ((overlap_at k' ((i_mem ha).mpr hy)).mp ht)
    rw [Function.comp_apply,Function.comp_apply,transition_at k' ((i_mem ha).mpr hy),
      shift_at ha' j B l' hy',shift_at ha j B l hy,transition_at l' ((i_mem hb).mpr hy)]
end Change

section TransferTest
open BundleCalculus.Extension
open private transport_test transport pull wt from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus

variable {A : Presentation E F} {k k' l l' : A.atlas.Index}

def both (A : Presentation E F) (k k' : A.atlas.Index) (x y : M) :=
  (coordAt A k x,coordAt A k' y)

lemma mem_dom {x y} (hx : x ∈ region A k) (hy : y ∈ region A k') :
    both A k k' x y ∈ dom A.atlas (l,l') (k,k') ↔ x ∈ region A l ∧ y ∈ region A l' :=
  and_congr (overlap_at l hx) (overlap_at l' hy)

lemma unpair {z} (hz : z ∈ box A.atlas (k,k')) :
    ∃ x ∈ region A k, ∃ y ∈ region A k', both A k k' x y = z :=
  ⟨_,back_mem A k hz.1,_,back_mem A k' hz.2,Prod.ext (chart_back A k hz.1) (chart_back A k' hz.2)⟩

def moveTest (A : Presentation E F) (k k' l l' : A.atlas.Index) (r s u v)
    (φ : Test A.atlas (k,k')) (h : tsupport φ ⊆ dom A.atlas (l,l') (k,k')) :=
  (transport_test A.src A.dst r s u v φ h).choose

lemma moveTest_val (A : Presentation E F) (k k' l l' : A.atlas.Index) (r s u v)
    (φ : Test A.atlas (k,k')) (h : tsupport φ ⊆ dom A.atlas (l,l') (k,k')) :
    ⇑(moveTest A k k' l l' r s u v φ h) =
      (dom A.atlas (k,k') (l,l')).indicator (fun z =>
        A.dst.S k l z.1 r u * A.src.S l' k' (transition A.atlas k' l' z.2) v s *
        φ (transition A.atlas k l z.1, transition A.atlas k' l' z.2) *
        (absJacobian (transition A.atlas k l) z.1 : ℂ)) := by
  rw [moveTest,(transport_test A.src A.dst r s u v φ h).choose_spec]
  funext z
  change (dom A.atlas (k,k') (l,l')).indicator (fun y => wt A.src A.dst (k,k') (l,l') r s u v y * φ (move A.atlas (k,k') (l,l') y)) z = _
  by_cases hz : z ∈ dom A.atlas (k,k') (l,l')
  · rw [indicator_of_mem hz,indicator_of_mem hz,wt,mul_right_comm]
    rfl
  rw [indicator_of_notMem hz,indicator_of_notMem hz]

lemma moveTest_at {r s u v} {φ : Test A.atlas (k,k')} {h : tsupport φ ⊆ dom A.atlas (l,l') (k,k')}
    {x y} (hx : x ∈ region A l) (hy : y ∈ region A l') (hx' : x ∈ region A k) (hy' : y ∈ region A k') :
    moveTest A k k' l l' r s u v φ h (both A l l' x y) =
    A.dst.S k l (coordAt A l x) r u * A.src.S l' k' (coordAt A k' y) v s *
    φ (both A k k' x y) * (absJacobian (transition A.atlas k l) (coordAt A l x) : ℂ) := by
  rw [moveTest_val,indicator_of_mem ((mem_dom hx hy).mpr ⟨hx',hy'⟩)]
  simp only [both,transition_at k hx,transition_at k' hy]

lemma moveTest_out {r s u v} {φ : Test A.atlas (k,k')} {h : tsupport φ ⊆ dom A.atlas (l,l') (k,k')}
    {x y} (hx : x ∈ region A l) (hy : y ∈ region A l') (ho : ¬(x ∈ region A k ∧ y ∈ region A k')) :
    moveTest A k k' l l' r s u v φ h (both A l l' x y) = 0 := by
  rw [moveTest_val,indicator_of_notMem (mt (mem_dom hx hy).mp ho)]

lemma moveTest_pair (L : BundleKernel A.src A.dst) (r s) (φ : Test A.atlas (k,k'))
    (h : tsupport φ ⊆ dom A.atlas (l,l') (k,k')) :
    L.val k k' r s φ =
      ∑ u, ∑ v, L.val l l' u v (moveTest A k k' l l' r s u v φ h) := by
  obtain ⟨ψ,hψ,eq⟩ := L.glue k k' l l' r s φ h
  rw [eq]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  exact congrArg (L.val l l' u v) (TestFunction.ext (fun z =>
    congrFun ((hψ u v).trans (moveTest_val A k k' l l' r s u v φ h).symm) z))
end TransferTest

/- The two ways of moving a test around an overlap agree after summing
   over frames. This supplies the gluing equation for the new kernel. -/
section Commute
open BundleCalculus.Extension

lemma double_sum {p q : ℕ} (α : Fin p → ℂ) (β : Fin q → ℂ)
    (γ : Fin p → ℂ) (δ : Fin q → ℂ) (j k z : ℂ) :
    ∑ u, ∑ v, α u * β v * (γ u * δ v * j * z) * k =
    (∑ u, γ u * α u) * (∑ v, β v * δ v) * (j*k) * z := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma double_sum' {p q : ℕ} (α : Fin p → ℂ) (β : Fin q → ℂ)
    (γ : Fin p → ℂ) (δ : Fin q → ℂ) (j k z : ℂ) :
    ∑ u, ∑ v, α u * β v * j * (γ u * δ v * z * k) =
    (∑ u, γ u * α u) * (∑ v, β v * δ v) * (k*j) * z := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [Nonempty U] {A : Presentation E F} {B : Presentation G H}
    {k k' m m' : A.atlas.Index} {l l' n n' : B.atlas.Index} {W W' Z Z' : Set U}
    (ha : region A k = i.f '' W) (hb : region B l = j.f '' W)
    (ha' : region A k' = i.f '' W') (hb' : region B l' = j.f '' W')
    (hc : region A m = i.f '' Z) (hd : region B n = j.f '' Z)
    (hc' : region A m' = i.f '' Z') (hd' : region B n' = j.f '' Z')
    {a : ∀ x, G.fiber (j.f x) →ₗ[ℂ] E.fiber (i.f x)}
    {b : ∀ x, F.fiber (i.f x) →ₗ[ℂ] H.fiber (j.f x)}
    (hm : Closed M) (hn : Closed N) (hi : InverseSmooth i) (hj : InverseSmooth j)
    (ha₀ : MatrixOn j i G E a) (hb₀ : MatrixOn i j F H b)

lemma pull_at (r s u v) (φ : Test B.atlas (l,l')) {x y} (hx : x ∈ W) (hy : y ∈ W') :
    testPull ha hb ha' hb' hm hn hi hj ha₀ hb₀ r s u v φ (both A k k' (i.f x) (i.f y)) =
      matrixAt i j F H b (A.center k) (B.center l) x r u *
      matrixAt j i G E a (B.center l') (A.center k') y v s *
      (jac (common_dim i j) (shift i j A B k l) (coordAt A k (i.f x)) : ℂ) *
      φ (both B l l' (j.f x) (j.f y)) := by
  rw [testPull_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ⟨coord_mem ((i_mem ha).mpr hx),coord_mem ((i_mem ha').mpr hy)⟩]
  simp only [both,coeff,fromChart_at ha hx,fromChart_at ha' hy,shift_at ha j B l hx,
    shift_at ha' j B l' hy]

include hc hd hc' hd' in
lemma pull_overlap (r s u v) (φ : Test B.atlas (l,l'))
    (h : tsupport φ ⊆ dom B.atlas (n,n') (l,l')) :
    tsupport (testPull ha hb ha' hb' hm hn hi hj ha₀ hb₀ r s u v φ) ⊆
      dom A.atlas (m,m') (k,k') := by
  apply (test_support ha hb ha' hb' hm hn hi hj ha₀ hb₀ r s u v φ).trans
  rintro _ ⟨⟨p,q⟩,hp,rfl⟩
  obtain ⟨x,hx,rfl⟩ := chart_surj hb (φ.tsupport_subset hp).1
  obtain ⟨y,hy,rfl⟩ := chart_surj hb' (φ.tsupport_subset hp).2
  have hh := (mem_dom ((i_mem hb).mpr hx) ((i_mem hb').mpr hy)).mp (h hp)
  change (shift j i B A l k _,shift j i B A l' k' _) ∈ _
  rw [shift_at hb i A k hx,shift_at hb' i A k' hy]
  exact (mem_dom ((i_mem ha).mpr hx) ((i_mem ha').mpr hy)).mpr
    ⟨(i_mem hc).mpr ((i_mem hd).mp hh.1),(i_mem hc').mpr ((i_mem hd').mp hh.2)⟩

lemma tests_commute (r s c d) (φ : Test B.atlas (l,l'))
    (h : tsupport φ ⊆ dom B.atlas (n,n') (l,l'))
    (h' : ∀ u v, tsupport (testPull ha hb ha' hb' hm hn hi hj ha₀ hb₀ r s u v φ) ⊆
      dom A.atlas (m,m') (k,k')) :
    (∑ u, ∑ v, moveTest A k k' m m' u v c d
      (testPull ha hb ha' hb' hm hn hi hj ha₀ hb₀ r s u v φ) (h' u v)) =
    (∑ u, ∑ v, testPull hc hd hc' hd' hm hn hi hj ha₀ hb₀ u v c d
      (moveTest B l l' n n' r s u v φ h)) := by
  apply TestFunction.ext
  intro z
  by_cases hz : z ∈ box A.atlas (m,m')
  case neg => exact (TestFunction.zero_on_compl _ hz).trans (TestFunction.zero_on_compl _ hz).symm
  obtain ⟨p,hp,q,hq,rfl⟩ := unpair hz
  rw [hc] at hp
  rw [hc'] at hq
  obtain ⟨x,hx,rfl⟩ := hp
  obtain ⟨y,hy,rfl⟩ := hq
  let eval := FunLike.coeAddMonoidHom (Test A.atlas (m,m')) (Pair M.dim) ℂ
  change eval _ (both A m m' (i.f x) (i.f y)) = eval _ _
  simp only [map_sum,Finset.sum_apply,eval,FunLike.coeAddMonoidHom_apply,
    pull_at hc hd hc' hd' hm hn hi hj ha₀ hb₀ _ _ _ _ _ hx hy]
  have ax := (i_mem hc).mpr hx
  have ay := (i_mem hc').mpr hy
  have bx := (i_mem hd).mpr hx
  have by' := (i_mem hd').mpr hy
  by_cases hw : x ∈ W ∧ y ∈ W'
  case neg =>
    have h₁ := mt (and_congr (i_mem ha) (i_mem ha')).mp hw
    have h₂ := mt (and_congr (i_mem hb) (i_mem hb')).mp hw
    simp only [moveTest_out ax ay h₁,moveTest_out bx by' h₂,mul_zero,Finset.sum_const_zero]
  have ax' := (i_mem ha).mpr hw.1
  have ay' := (i_mem ha').mpr hw.2
  have bx' := (i_mem hb).mpr hw.1
  have by'' := (i_mem hb').mpr hw.2
  simp only [moveTest_at ax ay ax' ay',moveTest_at bx by' bx' by'',
    pull_at ha hb ha' hb' hm hn hi hj ha₀ hb₀ _ _ _ _ _ hw.1 hw.2]
  have eo := matrix_change i j b (A.center m) (A.center k) (B.center n) (B.center l) x
    _ _ (A.dst_change k m _ ax' ax) (B.dst_change l n _ bx' bx)
  have ei := matrix_change j i a (B.center l') (B.center n') (A.center k') (A.center m') y
    _ _ (B.src_change n' l' _ by' by'') (A.src_change m' k' _ ay ay')
  have ej := congrArg Complex.ofReal (jac_change hc hd ha hb hm hn hi hx hw.1)
  rw [Complex.ofReal_mul,Complex.ofReal_mul] at ej
  have eo' := congrArg (fun Z => Z r c) eo
  have ei' := congrArg (fun Z => Z d s) ei
  simp only [Matrix.mul_apply] at eo' ei'
  unfold coordAt at *
  rw [double_sum,double_sum',eo',ei',ej]

lemma sum4 {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
    (f : ι → κ → μ → ν → ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  simp_rw [← Fintype.sum_prod_type' (α₁ := μ) (α₂ := ν)]
  simp_rw [← Fintype.sum_prod_type' (α₁ := ι) (α₂ := κ)]
  rw [Finset.sum_comm]

lemma row_change (L : BundleKernel A.src A.dst) (r s) (φ : Test B.atlas (l,l'))
    (h : tsupport φ ⊆ dom B.atlas (n,n') (l,l')) :
    row ha hb ha' hb' hm hn hi hj ha₀ hb₀ L r s φ =
    ∑ u, ∑ v, row hc hd hc' hd' hm hn hi hj ha₀ hb₀ L u v
      (moveTest B l l' n n' r s u v φ h) := by
  have hs := fun u v => pull_overlap ha hb ha' hb' hc hd hc' hd' hm hn hi hj ha₀ hb₀ r s u v φ h
  simp only [row_apply,moveTest_pair L _ _ _ (hs _ _)]
  conv_lhs => rw [sum4]
  conv_rhs => rw [sum4]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have he := congrArg (L.val m m' c d)
    (tests_commute ha hb ha' hb' hc hd hc' hd' hm hn hi hj ha₀ hb₀ r s c d φ h hs)
  simpa only [map_sum] using he
end Commute

section Assemble
open BundleCalculus.Extension CalculusRectangles

variable [Nonempty U] {A : Presentation E F} {B : Presentation G H}
    {ι : Type} {W : ι → Set U} {K : Set U} {e : ι → A.atlas.Index} {f : ι → B.atlas.Index}
    (he : Adapted i K W A e) (hf : Adapted j K W B f)
    {a : ∀ x, G.fiber (j.f x) →ₗ[ℂ] E.fiber (i.f x)}
    {b : ∀ x, F.fiber (i.f x) →ₗ[ℂ] H.fiber (j.f x)}
    (hm : Closed M) (hn : Closed N) (hi : InverseSmooth i) (hj : InverseSmooth j)
    (ha₀ : MatrixOn j i G E a) (hb₀ : MatrixOn i j F H b)
    (h0 : ∀ x ∉ K, a x = 0 ∧ b x = 0)

include h0 in
lemma row_vanish (L : BundleKernel A.src A.dst) (k l : ι) (r s)
    (φ : Test B.atlas (f k,f l))
    (h : ∀ x ∈ W k, ∀ y ∈ W l, x ∈ K → y ∈ K → φ (both B (f k) (f l) (j.f x) (j.f y)) = 0) :
    row (he.1 k) (hf.1 k) (he.1 l) (hf.1 l) hm hn hi hj ha₀ hb₀ L r s φ = 0 := by
  rw [row_apply]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  suffices testPull (he.1 k) (hf.1 k) (he.1 l) (hf.1 l) hm hn hi hj ha₀ hb₀ r s u v φ = 0 by
    rw [this,map_zero]
  apply TestFunction.ext
  intro z
  by_cases hz : z ∈ box A.atlas (e k,e l)
  case neg => exact TestFunction.zero_on_compl _ hz
  obtain ⟨p,hp,q,hq,rfl⟩ := unpair hz
  rw [he.1 k] at hp
  rw [he.1 l] at hq
  obtain ⟨x,hx,rfl⟩ := hp
  obtain ⟨y,hy,rfl⟩ := hq
  rw [pull_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx hy]
  change _ = (0 : ℂ)
  by_cases h₁ : x ∈ K
  · by_cases h₂ : y ∈ K
    · rw [h x hx y hy h₁ h₂,mul_zero]
    · simp [matrixAt,LinearMap.toMatrix'_apply,(h0 y h₂).1]
  · simp [matrixAt,LinearMap.toMatrix'_apply,(h0 x h₁).2]

abbrev Rows (B : Presentation G H) :=
  ∀ k l : B.atlas.Index, Entries B.atlas (k,l) H.rank G.rank

lemma extend_rows (hfi : Function.Injective f)
    (X : ∀ k l, Entries B.atlas (f k,f l) H.rank G.rank) :
    ∃ R : Rows B, (∀ k l, R (f k) (f l) = X k l) ∧
      ∀ k l, (k ∉ range f ∨ l ∉ range f) → R k l = 0 := by
  classical
  have h (k l : B.atlas.Index) : ∃ r : Entries B.atlas (k,l) H.rank G.rank,
      (∀ x y, f x = k → f y = l → HEq r (X x y)) ∧
      ((k ∉ range f ∨ l ∉ range f) → r = 0) := by
    by_cases hm : k ∈ range f ∧ l ∈ range f
    · obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := hm
      refine ⟨X x y,?_,?_⟩
      · intro p q hp hq
        rw [hfi hp,hfi hq]
      · rintro (h|h)
        · exact (h ⟨x,rfl⟩).elim
        · exact (h ⟨y,rfl⟩).elim
    exact ⟨0,fun x y hx hy => (hm ⟨⟨x,hx⟩,⟨y,hy⟩⟩).elim,fun _ => rfl⟩
  choose R hR hz using h
  exact ⟨R,fun k l => eq_of_heq (hR _ _ k l rfl rfl),hz⟩

omit [Nonempty U] in
include hf in
lemma absent {k l : B.atlas.Index} (h : k ∉ range f ∨ l ∉ range f)
    {x y : U} (hx : x ∈ K) (hy : y ∈ K) : ¬(j.f x ∈ region B k ∧ j.f y ∈ region B l) := by
  rintro ⟨u,v⟩
  rcases h with h|h
  · exact Set.disjoint_left.mp (hf.2 _ h) u ⟨x,hx,rfl⟩
  · exact Set.disjoint_left.mp (hf.2 _ h) v ⟨y,hy,rfl⟩

include h0 in
lemma assemble_rows (hfi : Function.Injective f) (L : BundleKernel A.src A.dst) :
    ∃ R : BundleKernel B.src B.dst,
      (∀ k l, R.val (f k) (f l) =
        row (he.1 k) (hf.1 k) (he.1 l) (hf.1 l) hm hn hi hj ha₀ hb₀ L) ∧
      ∀ k l, (k ∉ range f ∨ l ∉ range f) → R.val k l = 0 := by
  obtain ⟨X,hx,hz⟩ := extend_rows (B := B) hfi
    (fun k l => row (he.1 k) (hf.1 k) (he.1 l) (hf.1 l) hm hn hi hj ha₀ hb₀ L)
  refine ⟨{val := X, glue := ?_},hx,hz⟩
  intro k l m n r s φ hφ
  refine ⟨fun u v => moveTest B k l m n r s u v φ hφ,
    fun u v => moveTest_val B k l m n r s u v φ hφ,?_⟩
  change X k l r s φ = ∑ u, ∑ v, X m n u v (moveTest B k l m n r s u v φ hφ)
  by_cases h : k ∈ range f ∧ l ∈ range f
  · obtain ⟨⟨k,rfl⟩,⟨l,rfl⟩⟩ := h
    rw [hx]
    by_cases g : m ∈ range f ∧ n ∈ range f
    · obtain ⟨⟨m,rfl⟩,⟨n,rfl⟩⟩ := g
      rw [hx]
      exact row_change _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · rw [hz m n (not_and_or.mp g)]
      simp only [Pi.zero_apply,zero_apply,Finset.sum_const_zero]
      apply row_vanish he hf hm hn hi hj ha₀ hb₀ h0
      intro x h₁ y h₂ h₃ h₄
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      exact absent hf (not_and_or.mp g) h₃ h₄ ((mem_dom ((i_mem (hf.1 k)).mpr h₁)
        ((i_mem (hf.1 l)).mpr h₂)).mp (hφ hs))
  · rw [hz k l (not_and_or.mp h)]
    symm
    by_cases g : m ∈ range f ∧ n ∈ range f
    · obtain ⟨⟨m,rfl⟩,⟨n,rfl⟩⟩ := g
      rw [hx]
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      apply row_vanish he hf hm hn hi hj ha₀ hb₀ h0
      intro x h₁ y h₂ h₃ h₄
      exact moveTest_out ((i_mem (hf.1 m)).mpr h₁) ((i_mem (hf.1 n)).mpr h₂)
        (absent hf (not_and_or.mp h) h₃ h₄)
    rw [hz m n (not_and_or.mp g)]
    simp

variable {L : BundleKernel A.src A.dst} {R : BundleKernel B.src B.dst}
  (hr : ∀ k l, R.val (f k) (f l) =
        row (he.1 k) (hf.1 k) (he.1 l) (hf.1 l) hm hn hi hj ha₀ hb₀ L)
  (hz : ∀ k l, (k ∉ range f ∨ l ∉ range f) → R.val k l = 0)

include hr hz in
lemma assembled_class (hL : ClassicalKernel 0 L) : ClassicalKernel 0 R := by
  constructor
  · intro k l
    change OffSmooth (A := B.atlas) (H := (k,l)) (R.val k l)
    by_cases h : k ∈ range f ∧ l ∈ range f
    · obtain ⟨⟨k,rfl⟩,⟨l,rfl⟩⟩ := h
      rw [hr]
      exact row_off _ _ _ _ _ _ _ _ _ _ hL
    rw [hz k l (not_and_or.mp h)]
    intro u v
    refine ⟨0,contDiffOn_const,?_⟩
    intro φ _
    simp
  · intro k u v
    change IsClassicalPsi 0 (R.val k k u v)
    by_cases h : k ∈ range f
    · obtain ⟨k,rfl⟩ := h
      rw [hr]
      exact row_class _ _ _ _ _ _ _ _ hL u v
    rw [hz k k (.inl h)]
    exact (zero_entry _).1

include hr in
lemma assembled_acts {P : Action E F} (hL : Acts A L P) :
    LocalActs i j W A B e f P a b R := by
  intro k l s t hs u hu ht v
  unfold bundleKernelAction
  rw [hr]
  exact action_row _ _ _ _ _ _ _ _ _ _ hL s t hs u hu ht v

include hz in
lemma assembled_zero : ExteriorZero B f R := by
  intro k l h u v
  simp [bundleKernelAction,hz k l h]

include hr hz in
lemma assembled_field (hL : ClassicalKernel 0 L) {g r} (hg : Psi.Leading 0 L g)
    (hr' : Psi.Leading 0 R r) {symb : Psi.Symbol E F} (hs : Represents A g symb) :
    FieldChange i j W B f symb a b r := by
  constructor
  · intro k x hx ξ hξ v
    have hm' := (i_mem (he.1 k)).mpr hx
    have hn' := (i_mem (hf.1 k)).mpr hx
    have ne {X : Manifold} (e : Inclusion U X) : push e x ξ ≠ 0 := by
      let u := (LinearEquiv.ofBijective (mfderiv U.model X.model e.f x).toLinearMap
        (e.regular x)).symm.dualMap
      exact fun h => hξ (u.injective (h.trans (map_zero u).symm))
    have eq : r (f k) (coordAt B (f k) (j.f x),localCov B (f k) _ (push j x ξ)) =
        matrixAt i j F H b (A.center (e k)) (B.center (f k)) x *
        g (e k) (coordAt A (e k) (i.f x),localCov A (e k) _ (push i x ξ)) *
        matrixAt j i G E a (B.center (f k)) (A.center (e k)) x := by
      ext u w
      symm
      apply (hr'.2 (f k) _ (coord_mem hn') _ (covector_ne B (f k) (ne j)) u w _).mp
      unfold diagonalKernel
      rw [hr]
      exact row_principal _ _ _ _ _ _ _ _ hL hg x hx ξ hξ u w
    change _ = Matrix.toLin' (r (f k) (coordAt B (f k) (j.f x),localCov B (f k) _ (push j x ξ))) _
    rw [eq,Matrix.toLin'_mul,Matrix.toLin'_mul,LinearMap.comp_apply,LinearMap.comp_apply,
      matrixAt_apply]
    have heq : F.coord (A.center (e k)) _ (symb _ (push i x ξ) (a x v)) =
        Matrix.toLin' (g (e k) (coordAt A (e k) (i.f x),localCov A (e k) _ (push i x ξ)))
          (E.coord (A.center (e k)) _ (a x v)) := hs _ _ hm' _ (ne i) _
    rw [← heq,matrixAt_apply]
  · intro k hk y hy η hη
    ext u v
    symm
    apply (hr'.2 k _ (coord_mem hy) _ (covector_ne B k hη) u v _).mp
    unfold diagonalKernel
    rw [hz k k (.inl hk)]
    exact (zero_entry _).2 _ (coord_mem hy) _
end Assemble

theorem rectangular_transfer : RectangularTransfer := by
  intro U M N _ hm hn i j hi hj E F G H A B ι K W e f hfi hk ho he hf P symb L g hL hcl hg hs
    a b ha hb h0
  obtain ⟨R,hr,hz⟩ := assemble_rows he hf hm hn hi hj ha hb h0 hfi L
  have hc := assembled_class he hf hm hn hi hj ha hb hr hz hcl
  obtain ⟨r,hr'⟩ := BundleCalculus.principal_conditional hc
  exact ⟨R,r,hc,hr',assembled_acts he hf hm hn hi hj ha hb hr hL,assembled_zero hz,
    assembled_field he hf hm hn hi hj ha hb hr hz hcl hg hr' hs⟩

theorem changeBase : ChangeBase := change_of_rectangles rectangular_transfer

end KernelTransfer

theorem kernel : kernelSpec := KernelTransfer.kernel_of_change KernelTransfer.changeBase

end IndexGeometry.GEO12.Excision
