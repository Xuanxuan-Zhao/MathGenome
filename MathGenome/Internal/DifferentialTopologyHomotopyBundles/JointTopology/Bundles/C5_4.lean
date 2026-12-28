import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTransgress
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_1
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.EulerGlobalAssembly
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.ChernWeil
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open SmoothManifolds ModelData InvariantData FormData
open Geo0702.Euler.EulerFrameComparison Geo0702.Euler.EulerGlobalAssembly
open Specs.Geo0702.Euler.Pfaffian (frameDomainValue)
open private smooth_comp smooth_to_open smooth_pair from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
universe u
variable {n m d k l : ℕ} {M N G P R : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace G] [Group G] [TopologicalSpace P] [TopologicalSpace R]
  {S : Manifold n .euclidean M} {T : Manifold m .euclidean N}
  {L : Manifold d .euclidean G} {H : LieStructure L}
  (B : SmoothPrincipalBundle S L H P)

private theorem compEq {r : ℕ} {U : Manifold r .euclidean R}
    {f : N → M} {g : M → R} {h : N → R} (hf : IsSmooth T S f)
    (hg : IsSmooth S U g) (hh : IsSmooth T U h) (e : ∀ x, g (f x) = h x)
    (α : smoothFormValue U k) :
    pullbackValue f hf k (pullbackValue g hg k α) = pullbackValue h hh k α := by
  have E : g ∘ f = h := funext e
  subst h
  exact pullback_comp_equality f g hf hg hh k α

private abbrev Chart := ↥B.charts
private abbrev dom (c : Chart B) : TopologicalSpace.Opens M :=
  ⟨c.val.baseSet,c.val.isOpen_baseSet⟩
private abbrev region (c : Chart B) :=
  frameDomainValue S (dom B c) (dom B c).isOpen

private theorem cover (x : M) : ∃ i : Chart B, x ∈ dom B i := by
  obtain ⟨c,h,e⟩ := B.covers x
  exact ⟨⟨c,h⟩,e⟩

private theorem sectionExists (c : Chart B) :
    ∃ s : (dom B c) → P, IsSmooth (region B c).manifold B.totalManifold s ∧
      ∀ x, B.proj (s x) = x.val := by
  obtain ⟨Z,_,hz⟩ := B.smooth_charts c.val c.property
  have hi := (region B c).smooth_inclusion
  have hx := smooth_to_open (dom B c).isOpen Subtype.val hi (fun x => x.property)
  have hp := smooth_pair Z _ _ hx (LieBrackets.constant_smooth (region B c).manifold 1)
  have he := (exists_openSubset_smoothManifold B.totalManifold (B.proj ⁻¹' c.val.baseSet)
    (c.val.isOpen_baseSet.preimage B.continuous_proj)).choose_spec.2.2
  refine ⟨_, smooth_comp (smooth_comp hp hz) he, fun x => ?_⟩
  exact (c.val.over_base (c.val.trivialization.symm (x,1))).symm.trans
    (congrArg (fun z => z.1.val) (c.val.trivialization.apply_symm_apply (x,1)))

private def Basic (α : smoothFormValue B.totalManifold k) : Prop :=
  ∀ {m : ℕ} {N : Type u} [TopologicalSpace N] {T : Manifold m .euclidean N}
    {a b : N → P} {g : N → G} (ha : IsSmooth T B.totalManifold a)
    (hb : IsSmooth T B.totalManifold b), IsSmooth T L g →
    (∀ x, b x = B.action.act (a x) (g x)) →
    pullbackValue a ha k α = pullbackValue b hb k α

private theorem same {α : smoothFormValue B.totalManifold k} (h : Basic B α)
    (c : Chart B) {a b : N → P} (ha : IsSmooth T B.totalManifold a)
    (hb : IsSmooth T B.totalManifold b) (e : ∀ x, B.proj (a x) = B.proj (b x))
    (hm : ∀ x, B.proj (b x) ∈ dom B c) :
    pullbackValue a ha k α = pullbackValue b hb k α := by
  let U := B.proj ⁻¹' c.val.baseSet
  have hu := c.val.isOpen_baseSet.preimage B.continuous_proj
  let i (x : N) : U := ⟨a x, by change B.proj (a x) ∈ c.val.baseSet; rw [e]; exact hm x⟩
  let j (x : N) : U := ⟨b x,hm x⟩
  obtain ⟨Z,hz,_⟩ := B.smooth_charts c.val c.property
  have hs := smooth_comp hz (differential_product _ _ Z.coordinates Z.manifold Z.atlas_eq).2.1
  have hi := smooth_comp (smooth_to_open hu a ha (fun x => (i x).property)) hs
  have hj := smooth_comp (smooth_to_open hu b hb (fun x => (j x).property)) hs
  let g (x : N) := (c.val.trivialization (i x)).2⁻¹ * (c.val.trivialization (j x)).2
  have hg : IsSmooth T L g := by
    exact smooth_comp (differential_pair L L T H.productCoordinates H.productManifold H.productAtlas _ _ (smooth_comp hi H.inversion_smooth) hj).1
      H.multiplication_smooth
  apply h ha hb hg
  intro x
  have hw : B.proj (B.action.act (a x) (g x)) ∈ c.val.baseSet := by
    rw [B.proj_act,e]; exact hm x
  let w : U := ⟨B.action.act (a x) (g x),hw⟩
  suffices j x = w from congrArg Subtype.val this
  apply c.val.trivialization.injective
  apply Prod.ext
  · apply Subtype.ext
    rw [c.val.over_base,c.val.over_base]
    exact ((B.proj_act _ _).trans (e x)).symm
  · exact ((c.val.equivariant (i x) (g x) hw).trans (mul_inv_cancel_left _ _)).symm

theorem projectionInjective : Function.Injective (pullbackValue B.proj B.smooth_proj k) := by
  intro α β h
  apply Subtype.ext
  funext x
  obtain ⟨c,hx⟩ := cover B x
  obtain ⟨s,hs,e⟩ := sectionExists B c
  have eq := congrArg (pullbackValue s hs k) h
  have eq := (compEq hs B.smooth_proj (region B c).smooth_inclusion e α).symm.trans
    (eq.trans (compEq hs B.smooth_proj (region B c).smooth_inclusion e β))
  have he := congrArg (ambientField (U := dom B c) (region B c)) eq
  rw [ambientField_pullback, ambientField_pullback] at he
  exact congrFun he ⟨x,hx⟩

private theorem descend {α : smoothFormValue B.totalManifold k} (h : Basic B α) :
    ∃ β : smoothFormValue S k, pullbackValue B.proj B.smooth_proj k β = α := by
  choose s hs e using sectionExists B
  let ω (c : Chart B) := pullbackValue (s c) (hs c) k α
  have compat (i j : Chart B) (x : M) (hi : x ∈ dom B i) (hj : x ∈ dom B j) :
      ambientField (U := dom B i) (region B i) (ω i) ⟨x,hi⟩ =
      ambientField (U := dom B j) (region B j) (ω j) ⟨x,hj⟩ := by
    let W := dom B i ⊓ dom B j
    let li : (W : Set M) ⊆ dom B i := fun _ h => h.1
    let lj : (W : Set M) ⊆ dom B j := fun _ h => h.2
    let p : W := ⟨x,hi,hj⟩
    have ei := congrFun (ambientField_inclus (S := S) W.isOpen (dom B i).isOpen li (ω i)) p
    have ej := congrFun (ambientField_inclus (S := S) W.isOpen (dom B j).isOpen lj (ω j)) p
    refine ei.symm.trans (Eq.trans ?_ ej)
    apply congrArg (fun β => ambientField (U := W) (frameDomainValue S W W.isOpen) β p)
    have ai := inclus_smooth (S := S) W.isOpen (dom B i).isOpen li
    have aj := inclus_smooth (S := S) W.isOpen (dom B j).isOpen lj
    have si := smooth_comp ai (hs i)
    have sj := smooth_comp aj (hs j)
    refine (compEq ai (hs i) si (fun _ => rfl) α).trans (Eq.trans ?_
      (compEq aj (hs j) sj (fun _ => rfl) α).symm)
    exact same B h j si sj (fun y => (e i (inclus li y)).trans (e j (inclus lj y)).symm)
      (fun y => by rw [e]; exact (inclus lj y).property)
  obtain ⟨β,hβ,_⟩ := glue_forms (dom B) (region B) (cover B) ω compat
  refine ⟨β,Subtype.ext ?_⟩
  funext x
  obtain ⟨i,hx⟩ := cover B (B.proj x)
  let V : TopologicalSpace.Opens P :=
    ⟨B.proj ⁻¹' (dom B i), (dom B i).isOpen.preimage B.continuous_proj⟩
  let O := frameDomainValue B.totalManifold V V.isOpen
  let a (z : V) : dom B i := ⟨B.proj z.val,z.property⟩
  have ha : IsSmooth O.manifold (region B i).manifold a := by
    have hu := smooth_to_open (dom B i).isOpen _ (smooth_comp O.smooth_inclusion B.smooth_proj)
      (fun z => (a z).property)
    change MapData.IsSmoothMap _ _ _
    unfold MapData.IsSmoothMap
    have hat : (region B i).manifold.smoothStructure.val =
        (openManifold S (dom B i) (dom B i).isOpen).smoothStructure.val :=
      (region B i).induced.trans
        (exists_openSubset_smoothManifold S (dom B i) (dom B i).isOpen).choose_spec.2.1.symm
    rw [hat]
    exact hu
  have eq : pullbackValue Subtype.val O.smooth_inclusion k
      (pullbackValue B.proj B.smooth_proj k β) = pullbackValue Subtype.val O.smooth_inclusion k α := by
    have hv := smooth_comp O.smooth_inclusion B.smooth_proj
    refine (compEq O.smooth_inclusion B.smooth_proj hv (fun _ => rfl) β).trans ?_
    refine (compEq ha (region B i).smooth_inclusion hv (fun _ => rfl) β).symm.trans ?_
    refine (congrArg (pullbackValue a ha k) (hβ i)).trans ?_
    have hi := smooth_comp ha (hs i)
    refine (compEq ha (hs i) hi (fun _ => rfl) α).trans ?_
    exact same B h i hi O.smooth_inclusion (fun z => e i (a z)) (fun z => z.property)
  have he := congrArg (ambientField (U := V) O) eq
  rw [ambientField_pullback,ambientField_pullback] at he
  exact congrFun he ⟨x,hx⟩

open FormRules InvariantRules Transgression Curvature ConnectionCharts
open Specs.Geo0702.Holonomy.PrincipalDifferential
open Geo0702.Euler.PfaffianLocalAlgebra
open Specs.Geo0702.Euler.Pfaffian (unitFormValue)
open private pullback_wedgeProduct eval_wedge pullback_unit from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra
open private actionDifferential_split from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalDifferential
open private removeVertical from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_3
open private evalShift from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BInvariantRules
open private evalPolar evalDshift ins contract_apply invariant transform pullMixed mixedEq path valAt from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTransgress

private theorem castShift (e : k = l) (α : smoothFormValue S k) :
    cast (congrArg (smoothFormValue S) e) α = shift e α := by cases e; rfl

private theorem charShift (Q : homogeneous H k) (A : LieForm S L 1) :
    characteristicForm Q A =
      shift (by simp [Nat.mul_comm] : (∑ _ : Fin k, (2:ℕ)) = 2*k)
        (polarizedForm (S := S) Q (fun _ => 2) (fun _ => localCurvature H A)) :=
  castShift (by simp [Nat.mul_comm] : (∑ _ : Fin k, (2:ℕ)) = 2*k) _

private theorem pullShift {f : N → M} (hf : IsSmooth T S f) (e : k = l)
    (α : smoothFormValue S k) :
    pullbackValue f hf _ (shift e α) = shift e (pullbackValue f hf _ α) := by cases e; rfl

private theorem pullChar {f : N → M} (hf : IsSmooth T S f)
    (Q : homogeneous H k) (A : LieForm S L 1) :
    pullbackValue f hf _ (characteristicForm Q A) =
      characteristicForm Q (vectorPullback f hf A) := by
  rw [charShift, pullShift, charShift, naturalCurvature]
  simp only [polarizedForm, multilinearWedge, map_sum, map_smul, pullback_wedgeProduct]
  rfl

private theorem closedChar (Q : homogeneous H k) (A : LieForm S L 1) :
    exteriorDerivativeValue S _ (characteristicForm Q A) = 0 := by
  apply eval_injective
  intro x
  rw [charShift, evalDshift, derivativeRule Q A, map_sum, map_zero]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, ins, Curvature.bianchi, map_zero, MultilinearMap.map_update_zero, smul_zero]

private theorem gaugeCurv (ω : PrincipalConnection B) {a b : N → P} {g : N → G}
    (ha : IsSmooth T B.totalManifold a) (hb : IsSmooth T B.totalManifold b)
    (hg : IsSmooth T L g) (e : ∀ x, b x = B.action.act (a x) (g x)) (x : N)
    (v w : TangentData.TangentSpace T x) :
    eval₂ (L := L) (vectorPullback b hb (principalCurvature B ω)) x v w =
    principalAdjoint H (g x)⁻¹
      (eval₂ (L := L) (vectorPullback a ha (principalCurvature B ω)) x v w) := by
  cases funext e
  rw [evalPull,evalPull,actionDifferential_split B _ ha _ hg,
    actionDifferential_split B _ ha _ hg,orbit,orbit,removeVertical]
  exact (tensorial B ω).2 _ _ _ _

private theorem basicChar (Q : homogeneous H k) (ω : PrincipalConnection B) :
    Basic B (characteristicForm Q ω.form) := by
  intro m N _ T a b g ha hb hg e
  rw [pullChar, pullChar]
  apply eval_injective
  intro x
  rw [charShift,charShift,evalShift,evalShift,evalPolar,evalPolar,
    naturalCurvature,naturalCurvature]
  symm
  apply invariant Q (g x)⁻¹
  intro i j
  apply transform H (g x)⁻¹ x _ _ _ j
  intro v
  have hv : v = ![v 0,v 1] := by funext r; fin_cases r <;> rfl
  rw [hv]
  exact gaugeCurv B ω ha hb hg e x (v 0) (v 1)

private theorem basicMixed (Q : homogeneous H (k+1)) (ω η : PrincipalConnection B) (t : ℝ) :
    Basic B (integrand Q ω.form η.form t) := by
  intro m N _ T a b g ha hb hg e
  cases funext e
  unfold integrand
  rw [pullMixed,pullMixed]
  symm
  apply mixedEq Q _ _ _ _ (fun y => (g y)⁻¹) _
    (gaugeCurv B (path B ω η t) ha hb hg (fun _ => rfl))
  intro x v
  let l := valAt (S := T) L x (fun _ : Fin 1 => v)
  have law (ρ : PrincipalConnection B) :
      l (vectorPullback _ hb ρ.form) =
      principalAdjoint H (g x)⁻¹ (l (vectorPullback a ha ρ.form)) +
        (1:ℝ) • theta H (g x) (differential T L g hg x v) := by
    change ev (L := L) (vectorPullback _ hb ρ.form) x v =
      principalAdjoint H (g x)⁻¹ (ev (L := L) (vectorPullback _ ha ρ.form) x v) + _
    rw [ev_pull,ev_pull]
    exact chart B 1 ρ.form (conn_laws ρ) T _ ha g hg x v
  have sub {f : N → P} (hf : IsSmooth T B.totalManifold f) :
      vectorPullback f hf (η.form - ω.form) =
        vectorPullback f hf η.form - vectorPullback f hf ω.form := by
    funext i
    exact map_sub (pullbackValue f hf 1) _ _
  rw [sub,sub]
  change l (_ - _) = principalAdjoint H (g x)⁻¹ (l (_ - _))
  rw [map_sub l,map_sub l,law,law]
  have cancel {V : Type u} [AddCommGroup V] [Module ℝ V] (m : V →ₗ[ℝ] V) (x y z : V) :
      m x + z - (m y + z) = m (x-y) := by rw [map_sub,add_sub_add_right_eq_sub]
  exact cancel (V := PrincipalLieAlgebra L) (principalAdjoint H (g x)⁻¹) _ _ _

private theorem pullD {f : N → M} (hf : IsSmooth T S f) (α : smoothFormValue S k) :
    pullbackValue f hf _ (exteriorDerivativeValue S k α) =
      exteriorDerivativeValue T k (pullbackValue f hf _ α) :=
  (Geo06.DeRhamComplex.pullback (canonicalCalculusValue T) (canonicalCalculusValue S)
    f hf).comm k α

private theorem representative (Q : homogeneous H k) (ω : PrincipalConnection B) :
    ∃ α : ClosedForm S (2*k), pullbackValue B.proj B.smooth_proj _ α.val =
      characteristicForm Q ω.form := by
  obtain ⟨α,hα⟩ := descend B (basicChar B Q ω)
  refine ⟨⟨α,?_⟩,hα⟩
  change exteriorDerivativeValue S _ α = 0
  apply projectionInjective B
  rw [pullD,hα,closedChar,map_zero]

def form (k : ℕ) (Q : homogeneous H k) (ω : PrincipalConnection B) :=
  (representative B Q ω).choose

theorem projects (k : ℕ) (Q : homogeneous H k) (ω : PrincipalConnection B) :
    pullbackValue B.proj B.smooth_proj _ (form B k Q ω).val =
      characteristicForm Q ω.form := (representative B Q ω).choose_spec

private theorem sectionPull {U : Set M} {hu : IsOpen U} (s : LocalSection B U hu)
    (α : smoothFormValue S k) :
    pullbackValue _ s.smooth _ (pullbackValue B.proj B.smooth_proj _ α) = restrictForm hu α :=
  compEq s.smooth B.smooth_proj (exists_openSubset_smoothManifold S U hu).choose_spec.2.2
    s.projects α

private theorem dualExt {V : Type*} [AddCommGroup V] [Module ℝ V] (x y : V)
    (h : ∀ l : V →ₗ[ℝ] ℝ, l x = l y) : x = y := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro l
  rw [map_sub,h,sub_self]

private theorem localIntegral (Q : homogeneous H (k+1)) (A C : LieForm S L 1)
    {I : smoothFormValue S (2*k+1)} (hi : Integral (integrand Q A C) I) :
    characteristicForm Q C - characteristicForm Q A =
      Transgression.diff S k (((k+1 : ℕ) : ℝ) • I) := by
  let c : ℝ := ((k+1 : ℕ) : ℝ)
  let D := Transgression.diff S k
  apply dualExt (V := smoothFormValue S (2*(k+1)))
  intro l
  have hh := hi (l.comp (c • D))
  have hc : Continuous (fun t => l (c • D (integrand Q A C t))) := hh.1
  have he : l (c • D I) = ∫ t in (0:ℝ)..1, l (c • D (integrand Q A C t)) := hh.2
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ => l (characteristicForm Q (A + r • (C-A))))
    (fun t _ => (variation Q A C).1 t l) (hc.intervalIntegrable 0 1)
  have endpoints {V : Type u} [AddCommGroup V] [Module ℝ V] (x y : V) :
      x + (1:ℝ) • (y-x) = y ∧ x + (0:ℝ) • (y-x) = x := by
    rw [one_smul,add_comm x,sub_add_cancel,zero_smul,add_zero]
    exact ⟨rfl,rfl⟩
  obtain ⟨one,zero⟩ := endpoints (V := LieForm S L 1) A C
  rw [one,zero] at ft
  rw [map_sub l (characteristicForm Q C) (characteristicForm Q A),map_smul (Transgression.diff S k) c I]
  exact ft.symm.trans he.symm

private theorem pullIntegrand {f : N → M} (hf : IsSmooth T S f)
    (Q : homogeneous H (k+1)) (A C : LieForm S L 1) (t : ℝ) :
    pullbackValue f hf _ (integrand Q A C t) =
      integrand Q (vectorPullback f hf A) (vectorPullback f hf C) t := by
  have sub : vectorPullback f hf (C-A) = vectorPullback f hf C - vectorPullback f hf A := by
    funext i
    exact map_sub (pullbackValue f hf 1) _ _
  have aff : vectorPullback f hf (A + t • (C-A)) =
      vectorPullback f hf A + t • (vectorPullback f hf C - vectorPullback f hf A) := by
    rw [← sub]
    funext i
    exact (map_add (pullbackValue f hf 1) _ _).trans
      (congrArg (_ + ·) (map_smul (pullbackValue f hf 1) t ((C-A) i)))
  unfold integrand
  rw [pullMixed,← naturalCurvature,aff,sub]

theorem transgress (k : ℕ) (Q : homogeneous H (k+1)) (ω η : PrincipalConnection B) :
    ∃ I : smoothFormValue S (2*k+1),
      (∀ {U : Set M} {hu : IsOpen U} (s : LocalSection B U hu),
        Integral (integrand Q (localForm B ω s) (localForm B η s)) (restrictForm hu I)) ∧
      (form B _ Q η).val - (form B _ Q ω).val =
        Transgression.diff S k (((k+1 : ℕ) : ℝ) • I) := by
  obtain ⟨J,hj,_⟩ := (variation Q ω.form η.form).2
  have basic : Basic B J := by
    intro m N _ T a b g ha hb hg e
    have hi := hj.map (W := smoothFormValue T (2*k+1)) (pullbackValue _ ha _)
    rw [funext (fun t => basicMixed B Q ω η t ha hb hg e)] at hi
    exact hi.unique (hj.map (W := smoothFormValue T (2*k+1)) (pullbackValue _ hb _))
  obtain ⟨I,hI⟩ := descend B basic
  refine ⟨I,?_,?_⟩
  · intro U hu s
    rw [← sectionPull B s,hI]
    have hi := hj.map (W := smoothFormValue (openManifold S U hu) (2*k+1))
      (pullbackValue _ s.smooth _)
    simpa only [pullIntegrand,localForm] using hi
  · apply projectionInjective B
    unfold Transgression.diff
    rw [map_sub (pullbackValue B.proj B.smooth_proj _) (form B _ Q η).val (form B _ Q ω).val,
      projects,projects,LinearMap.comp_apply,pullShift,pullD,
      map_smul (pullbackValue B.proj B.smooth_proj _) (((k+1 : ℕ) : ℝ)) I,hI]
    exact localIntegral Q ω.form η.form hj

private theorem charAdd (Q Z : homogeneous H k) (A : LieForm S L 1) :
    characteristicForm (Q+Z) A = characteristicForm Q A + characteristicForm Z A := by
  have e : polarization Q + polarization Z = polarization (Q + Z) := by
    apply (polarizationRule (Q + Z)).2.2.1
    · intro x
      exact congrArg₂ (· + ·) ((polarizationRule Q).1 x) ((polarizationRule Z).1 x)
    · intro σ v
      exact congrArg₂ (· + ·) ((polarizationRule Q).2.1 σ v) ((polarizationRule Z).2.1 σ v)
  simp only [charShift,polarizedForm,← e,multilinearWedge,
    MultilinearMap.add_apply,add_smul,Finset.sum_add_distrib,map_add]

private theorem charScale (Q : homogeneous H k) (c : ℝ) (A : LieForm S L 1) :
    characteristicForm (c • Q) A = c • characteristicForm Q A := by
  have e : c • polarization Q = polarization (c • Q) := by
    apply (polarizationRule (c • Q)).2.2.1
    · intro x
      exact congrArg (c • ·) ((polarizationRule Q).1 x)
    · intro σ v
      exact congrArg (c • ·) ((polarizationRule Q).2.1 σ v)
  simp only [charShift,polarizedForm,← e,multilinearWedge,
    MultilinearMap.smul_apply,smul_assoc,← Finset.smul_sum,map_smul]

private theorem charMul (Q : homogeneous H k) (Z : homogeneous H l) (A : LieForm S L 1) :
    shift (Nat.mul_add 2 k l) (characteristicForm (product Q Z) A) =
      wedgeValue (characteristicForm Q A) (characteristicForm Z A) := by
  apply eval_injective
  intro x
  have e := congrArg (evalForm x _) (multiplicationRule Q Z (localCurvature H A) even_two)
  simp only [charShift,evalShift,eval_wedge,evenEval] at e ⊢
  exact e

private theorem charZero (Q : homogeneous H 0) (A : LieForm S L 1) :
    characteristicForm Q A = Q.val 0 • unitFormValue S := by
  apply eval_injective
  intro x
  rw [charShift,evalShift,evalPolar,contract_apply,map_smul,eval_unit]
  rw [Fintype.sum_unique]
  have e : (lieBasisVector L ∘ (default : Fin 0 → Fin d)) =
      (fun _ => (0 : PrincipalLieAlgebra L)) := funext fun i => Fin.elim0 i
  rw [e,(polarizationRule Q).1,MultilinearMap.mkPiAlgebraFin_apply]
  simp

private theorem classEq {r s : ℕ} (h : r+1 = s) (α β : ClosedForm S s)
    (η : smoothFormValue S r)
    (he : β.val - α.val = shift h (exteriorDerivativeValue S r η)) :
    deRhamClassValue S s α = deRhamClassValue S s β := by
  subst s
  symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (Geo06.DeRhamComplex.class_zero_iff_exact (canonicalCalculusValue S).val _ _).mpr
  exact ⟨η,he.symm⟩

theorem independence (k : ℕ) (Q : homogeneous H k) (ω η : PrincipalConnection B) :
    deRhamClassValue S _ (form B k Q ω) = deRhamClassValue S _ (form B k Q η) := by
  cases k with
  | zero =>
    apply congrArg
    apply Subtype.ext
    apply projectionInjective B
    rw [projects,projects,charZero,charZero]
  | succ k =>
    obtain ⟨I,_,e⟩ := transgress B k Q ω η
    exact classEq (by omega : 2*k+1+1 = 2*(k+1)) _ _ (((k+1 : ℕ) : ℝ) • I) e

private def linearForm (ω : PrincipalConnection B) (k : ℕ) :
    homogeneous H k →ₗ[ℝ] ClosedForm S (2*k) where
  toFun Q := form B k Q ω
  map_add' Q Z := by
    apply Subtype.ext
    apply projectionInjective B
    change pullbackValue _ B.smooth_proj _ (form B k (Q+Z) ω).val =
      pullbackValue _ B.smooth_proj _ ((form B k Q ω).val + (form B k Z ω).val)
    rw [map_add,projects,projects,projects,charAdd]
  map_smul' c Q := by
    apply Subtype.ext
    apply projectionInjective B
    change pullbackValue _ B.smooth_proj _ (form B k (c • Q) ω).val =
      pullbackValue _ B.smooth_proj _ (c • (form B k Q ω).val)
    rw [map_smul,projects,projects,charScale]

private theorem classCast (e : k = l) (α : ClosedForm S k) (β : ClosedForm S l)
    (h : shift e α.val = β.val) :
    cast (congrArg (fun r => deRhamValue S (.ofNat r)) e) (deRhamClassValue S k α) =
      deRhamClassValue S l β := by
  subst l
  exact congrArg (deRhamClassValue S k) (Subtype.ext h)

def assignment (ω : PrincipalConnection B) : Assignment B where
  form := form B
  projects := projects B
  glues := by
    intro k Q η U hu s
    rw [← sectionPull B s,projects,pullChar]
    rfl
  transgression := transgress B
  hom k := (deRhamClassValue S _).comp (linearForm B ω k)
  represents k Q η := independence B k Q ω η
  unit := by
    obtain ⟨ε,hε,he⟩ := (deRhamAlgebraValue S).property.unit_class
    change deRhamClassValue S 0 (form B 0 (constant H 1) ω) = _
    rw [he]
    apply congrArg (deRhamClassValue S 0)
    apply Subtype.ext
    have h : ε.val = unitFormValue S := Subtype.ext hε
    rw [h]
    apply projectionInjective B
    rw [projects,charZero,pullback_unit]
    exact one_smul ℝ _
  mul := by
    intro k l Q Z
    obtain ⟨γ,hγ,he⟩ := (deRhamAlgebraValue S).property.wedge_class _ _
      (form B k Q ω) (form B l Z ω)
    refine (classCast (Nat.mul_add 2 k l) (form B _ (product Q Z) ω) γ ?_).trans he.symm
    have h : γ.val = wedgeValue (form B k Q ω).val (form B l Z ω).val := Subtype.ext hγ
    rw [h]
    apply projectionInjective B
    rw [pullShift,(scalar B.totalManifold S B.proj B.smooth_proj _ _).1,
      projects,projects,projects,charMul]

private theorem classPull {f : N → M} (hf : IsSmooth T S f)
    (α : ClosedForm S k) (β : ClosedForm T k) (e : pullbackValue f hf k α.val = β.val) :
    deRhamPullbackValue f hf _ (deRhamClassValue S k α) = deRhamClassValue T k β := by
  let D := Geo06.DeRhamComplex.pullback (canonicalCalculusValue T) (canonicalCalculusValue S) f hf
  exact (Geo06.DeRhamComplex.pullback_class D k α).trans
    (congrArg (deRhamClassValue T k) (Subtype.ext e))

theorem result : resultType.{u} := by
  intro n d M G P _ _ _ _ S L H B
  obtain ⟨ω⟩ := (Connections.result.{u,u}.2 B).1
  refine ⟨⟨assignment B ω⟩,?_⟩
  intro m N R _ _ T D f hf g hg e eg A C k Q
  obtain ⟨η,hη,_⟩ := Curvature.pullback B D g hg eg ω
  rw [A.represents k Q ω,C.represents k Q η]
  apply classPull
  apply projectionInjective D
  have h := smooth_comp D.smooth_proj hf
  refine (compEq D.smooth_proj hf h (fun _ => rfl) (A.form k Q ω).val).trans ?_
  refine (compEq hg B.smooth_proj h e (A.form k Q ω).val).symm.trans ?_
  rw [A.projects,C.projects,hη,pullChar]

end JointTopology.Bundles.ChernWeil
