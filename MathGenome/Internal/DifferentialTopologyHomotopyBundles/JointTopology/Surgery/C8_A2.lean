import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_A2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STubeEndpoint
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STubeShrink
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.InjectiveShrinking

namespace JointTopology.TubeAssembly
open SmoothManifolds BundleMetricData Bundle TubeData TubeEndpoint Set Filter Topology
noncomputable section
universe u v w z t k
variable {n m : ℕ} {a b : ModelKind} {A : Type u} {M : Type v}
  [TopologicalSpace A] [TopologicalSpace M] {S : Manifold n a A} {T : Manifold m b M}
  {i : A → M} {J : Type k} (P : TubeProblem.{u,v,w,z,t,k} S T i J)
set_option maxHeartbeats 600000

section
variable {ι : Type u} {E : A → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean (m-n)) E)]
  (B : SmoothVectorBundle S (m-n) ι E)
variable (F : (TotalSpace (Euclidean (m-n)) E) → M)

def RegularPoint (x : (TotalSpace (Euclidean (m-n)) E)) : Prop :=
  ManifoldContDiffAt ⊤ B.totalManifold.smoothStructure.val T.smoothStructure.val F x ∧
  Preserved P.H (F x) (i x.proj) ∧
  (∀ j, F x ∈ P.C j → Preserved (P.constraint j) (F x) (i x.proj)) ∧
  ∃ G : M → (TotalSpace (Euclidean (m-n)) E), ManifoldContDiffAt ⊤ T.smoothStructure.val
    B.totalManifold.smoothStructure.val G (F x) ∧
    (∀ᶠ p : (TotalSpace (Euclidean (m-n)) E) in 𝓝 x, G (F p) = p) ∧ ∀ᶠ y in 𝓝 (F x), F (G y) = y
set_option autoImplicit false

/-- Global injectivity near the zero section for either model kind. -/
theorem shrinkEmbedding (hzero : ∀ p, F ⟨p,0⟩ = i p)
    (O : Set (TotalSpace (Euclidean (m-n)) E)) (ho : IsOpen O) (hz : ∀ p, ⟨p,0⟩ ∈ O)
    (hr : ∀ x ∈ O, RegularPoint P B F x) :
    ∃ V : Set (TotalSpace (Euclidean (m-n)) E), IsOpen V ∧ V ⊆ O ∧ (∀ p, ⟨p,0⟩ ∈ V) ∧ InjOn F V := by
  let Z : A → O := fun p => ⟨⟨p,0⟩,hz p⟩
  let f : O → M := fun p => F p.val
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    (hr _ x.property).1.1.comp continuousAt_subtype_val
  have he : IsEmbedding Z :=
    Function.LeftInverse.isEmbedding (f := fun x : O => x.val.proj) (g := Z) (fun p => rfl)
      ((STubeShrink.projCont B).comp continuous_subtype_val)
      ((STubeShrink.zeroCont B).subtype_mk _)
  obtain ⟨e,heq⟩ := P.embedded.2.2.2
  have hi : IsEmbedding i := by
    rw [show i = Subtype.val ∘ e from funext fun x => (heq x).symm]
    exact IsEmbedding.subtypeVal.comp e.isEmbedding
  have hem : IsEmbedding (fun x : range Z => f x.val) := by
    have eq : (fun x : range Z => f x.val) = i ∘ he.toHomeomorph.symm := by
      funext x
      obtain ⟨x,p,rfl⟩ := x
      simpa [f,Z] using hzero p
    rw [eq]
    exact hi.comp he.toHomeomorph.symm.isEmbedding
  have hcl : IsLocallyClosed (f '' range Z) := by
    rw [← range_comp,show f ∘ Z = i from funext hzero]
    exact P.locallyClosed
  have hl : ∀ x ∈ range Z, ∃ U : Set O, IsOpen U ∧ x ∈ U ∧ InjOn f U := by
    intro x _
    obtain ⟨G,_,h,_⟩ := (hr _ x.property).2.2.2
    obtain ⟨U,hU,hu,hx⟩ := mem_nhds_iff.mp h
    refine ⟨Subtype.val ⁻¹' U,hu.preimage continuous_subtype_val,hx,?_⟩
    intro y hy z hz' h'
    exact Subtype.ext ((hU hy).symm.trans ((congrArg G h').trans (hU hz')))
  obtain ⟨U,hu,hz',hin⟩ := injective_shrinking T.topologicalManifold f (range Z) hc hem hcl hl
  refine ⟨Subtype.val '' U,ho.isOpenMap_subtype_val _ hu,?_,fun p => ⟨Z p,hz' ⟨p,rfl⟩,rfl⟩,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    exact congrArg Subtype.val (hin hx hy h)

theorem globalize (hzero : ∀ p, F ⟨p,0⟩ = i p)
    (hreg : ∀ p, ∀ᶠ x in 𝓝 (⟨p,0⟩ : TotalSpace (Euclidean (m-n)) E),
      RegularPoint P B F x) : solution P := by
  classical
  obtain ⟨V,hV,hsub,hz,hin⟩ := shrinkEmbedding P B F hzero
    (interior {x | RegularPoint P B F x}) isOpen_interior
    (fun p => mem_interior_iff_mem_nhds.mpr (hreg p)) (fun _ h => interior_subset (s := {x | RegularPoint P B F x}) h)
  obtain ⟨g⟩ := BundleMetrics.exists_smoothFiberMetric B
  obtain ⟨s,_,hs,ho,hD⟩ := STubeShrink.shrink g V hV hz
  let D := disk g s
  let W := F '' D
  have hr : ∀ x ∈ D, RegularPoint P B F x :=
    fun _ h => interior_subset (s := {x | RegularPoint P B F x}) (hsub (hD h))
  let f : D → W := fun x => ⟨F x.val,x.val,x.property,rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun x y h => Subtype.ext (hin (hD x.property) (hD y.property) (congrArg Subtype.val h))
    · rintro ⟨_,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  let e := Equiv.ofBijective f hf
  have back (y : W) : F (e.symm y).val = y.val := congrArg Subtype.val (e.apply_symm_apply y)
  have inv (y : W) : W ∈ 𝓝 y.val ∧
      ∃ H : M → TotalSpace (Euclidean (m-n)) E,
        ManifoldContDiffAt ⊤ T.smoothStructure.val B.totalManifold.smoothStructure.val H y.val ∧
        ∀ z : W, H z.val = (e.symm z).val := by
    obtain ⟨G,hg,hl,hr'⟩ := (hr _ (e.symm y).property).2.2.2
    have heq := hl.self_of_nhds
    rw [back] at hg hr' heq
    have he : ∀ᶠ z in 𝓝 y.val, G z ∈ D ∧ F (G z) = z :=
      (hg.1.tendsto.eventually (ho.eventually_mem (heq.symm ▸ (e.symm y).property))).and hr'
    let H := fun z : M => if h : z ∈ W then (e.symm ⟨z,h⟩).val else G z
    refine ⟨he.mono (fun z h => ⟨G z,h.1,h.2⟩),H,manifoldContDiffAt_congr hg ?_,?_⟩
    · filter_upwards [he] with z h
      have hz' : z ∈ W := ⟨_,h.1,h.2⟩
      unfold H
      rw [dite_eq_left hz']
      exact hin (hD h.1) (hD (e.symm ⟨z,hz'⟩).property) (h.2.trans (back ⟨z,hz'⟩).symm)
    · intro z
      simp only [H,dite_eq_left z.property]
  have hb : SmoothOnOpen T B.totalManifold W (fun y => (e.symm y).val) := fun y => (inv y).2
  have hc : Continuous (fun y : W => (e.symm y).val) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨H,hH,he⟩ := hb y
    exact (hH.1.comp continuousAt_subtype_val).congr (Eventually.of_forall he)
  have cf : Continuous (fun x : D => F x.val) := continuous_iff_continuousAt.mpr
    fun x => (hr _ x.property).1.1.comp continuousAt_subtype_val
  let q : Tube S T i g :=
    { center := P.center
      ambient := P.ambient
      embedded := P.embedded
      radius := s
      positive := hs
      open_disk := ho
      domain := W
      open_domain := isOpen_iff_mem_nhds.mpr fun y hy => (inv ⟨y,hy⟩).1
      chart := ⟨e,cf.subtype_mk _,hc.subtype_mk _⟩
      forward := fun x => ⟨F,(hr _ x.property).1,fun _ => rfl⟩
      backward := hb
      zero := fun x _ => hzero x }
  refine ⟨ι,E,_,_,_,B,g,q,?_⟩
  intro y
  have h := hr _ (e.symm y).property
  obtain ⟨_,hH,hC,_⟩ := h
  rw [back] at hH hC
  exact ⟨hH,hC⟩
end

open TubeVector FrameData FiniteRegularity
open private jac transI transD from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STubeVector
open private interiorMem from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STubeEndpoint
variable {P} {D : ∀ s, Patch P s} {ρ : A → A → ℝ} {O : Set (A × M)}
open InteriorInverse
/-- A fixed complementary slice and a coordinate inverse on that slice. -/
structure Slice (D : ∀ s, Patch P s) (ρ : A → A → ℝ) (O : Set (A × M)) (p : A) where
  c : ModelChart n a A
  e : ModelChart m b M
  hc : AtChart S p c
  he : AtChart T (i p) e
  R : Euclidean (m-n) →L[ℝ] Euclidean m
  inv : ((chartDerivative c e i p).coprod R).IsInvertible
  F : Euclidean n × Euclidean m → Euclidean m
  G : Euclidean m → Euclidean n × Euclidean (m-n)
  smooth : ∀ᶠ x in 𝓝 ((c p).val, (0 : Euclidean (m-n))),
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => F (z.1,R z.2)) x
  back : ∀ᶠ y in 𝓝 (e (i p)).val, ContDiffAt ℝ (⊤ : ℕ∞) G y ∧
    F ((G y).1,R (G y).2) = y
  left : ∀ᶠ z in 𝓝 ((c p).val, (0 : Euclidean (m-n))), G (F (z.1,R z.2)) = z
  paths : ∀ᶠ z in 𝓝 (p, (0 : Euclidean (m-n))), ∃ γ, Path D ρ O e z.1 (R z.2) γ ∧
    γ 1 ∈ e.source ∧ F ((c z.1).val,R z.2) = (e (γ 1)).val ∧
    (z.2 = 0 → γ 1 = i z.1) ∧ Preserved P.H (γ 1) (i z.1) ∧
    (∀ j, γ 1 ∈ P.C j → Preserved (P.constraint j) (γ 1) (i z.1)) ∧
    ∀ e', AtChart T (i z.1) e' → ∀ u η,
      Path D ρ O e' z.1 (chartDerivative e e' id (i z.1) (R z.2) +
        chartDerivative c e' i z.1 u) η → γ 1 = η 1

theorem slices (h : Endpoints D ρ O) (p : A) : Nonempty (Slice D ρ O p) := by
  obtain ⟨c,hc,hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨e,he,hi⟩ := T.smoothStructure.property.1.1 (i p)
  obtain ⟨U,F,ho,hu,hf,_,⟨K,hK,g,hg,hr,hl⟩,hpath⟩ :=
    h p c e ⟨hc,hp⟩ ⟨he,hi⟩
  let L := chartDerivative c e i p
  have hj : Function.Injective L := by
    obtain ⟨_,X,Y,A,hA,hj⟩ := P.embedded.2.2.1 p
    exact (MapClasses.differential_chart_invariants S T i p X Y c e hc he hp hi A hA).2.1.mp hj
  have hd := Submodule.finrank_add_eq_of_isCompl hK
  rw [LinearMap.finrank_range_of_inj (show Function.Injective L.toLinearMap from hj)] at hd
  simp only [ModelData.Euclidean,Module.finrank_pi,Fintype.card_fin] at hd
  let l : Euclidean (m-n) ≃L[ℝ] K := ContinuousLinearEquiv.ofFinrankEq (by
    simp only [ModelData.Euclidean,Module.finrank_pi,Fintype.card_fin]; omega)
  let R := K.subtypeL.comp l.toContinuousLinearMap
  let B := L.coprod R
  have bij : Function.Bijective B := by
    constructor
    · intro x y heq
      have hh : L (x.1-y.1) = R (y.2-x.2) := by
        change L x.1 + R x.2 = L y.1 + R y.2 at heq
        rw [map_sub,map_sub,sub_eq_sub_iff_add_eq_add,add_comm (R y.2)]
        exact heq
      have hz := Submodule.disjoint_def.mp hK.disjoint _ (show R (y.2-x.2) ∈
        LinearMap.range L.toLinearMap from ⟨_,hh⟩) (l _).property
      have hz' : l (y.2-x.2) = 0 := Subtype.ext hz
      exact Prod.ext (sub_eq_zero.mp (hj (hh.trans (hz.trans (map_zero L).symm))))
        (sub_eq_zero.mp (l.injective (hz'.trans (map_zero l).symm))).symm
    · intro y
      obtain ⟨_,⟨u,rfl⟩,v,hv,rfl⟩ := Submodule.mem_sup.mp
        (show y ∈ LinearMap.range L.toLinearMap ⊔ K by rw [hK.sup_eq_top]; trivial)
      obtain ⟨w,hw⟩ := l.surjective ⟨v,hv⟩
      exact ⟨(u,w),congrArg (fun t : K => L u + t.val) hw⟩
  have hin : B.IsInvertible :=
    ⟨(LinearEquiv.ofBijective B.toLinearMap bij).toContinuousLinearEquiv,rfl⟩
  let j := (ContinuousLinearEquiv.refl ℝ (Euclidean n)).prodCongr l
  let r := (ContinuousLinearMap.fst ℝ (Euclidean n) (Euclidean (m-n))).prod
    (R.comp (ContinuousLinearMap.snd ℝ (Euclidean n) (Euclidean (m-n))))
  have hz : r ((c p).val,0) = ((c p).val,0) := Prod.ext rfl (map_zero R)
  have hz' : j ((c p).val,0) = ((c p).val,0) := Prod.ext rfl (map_zero l)
  have hn := r.continuous.continuousAt (x := ((c p).val,0)) |>.tendsto
  rw [hz] at hn
  refine ⟨⟨c,e,⟨hc,hp⟩,⟨he,hi⟩,R,hin,F,j.symm ∘ g,?_,?_,?_,?_⟩⟩
  · filter_upwards [hn (ho.mem_nhds hu)] with x hx
    exact (hf.contDiffAt (ho.mem_nhds hx)).comp x r.contDiff.contDiffAt
  · filter_upwards [hg,hr] with y hy hy'
    refine ⟨j.symm.contDiff.contDiffAt.comp y hy,?_⟩
    change F ((g y).1,(l (l.symm (g y).2)).val) = y
    rwa [l.apply_symm_apply]
  · rw [← hz'] at hl
    filter_upwards [j.continuous.continuousAt.tendsto.eventually hl] with x hx
    exact (congrArg j.symm hx).trans (j.symm_apply_apply x)
  · have ht : ContinuousAt (fun z : A × Euclidean (m-n) => ((c z.1).val,R z.2)) (p,0) :=
      (continuous_subtype_val.continuousAt.comp ((c.continuousAt hp).comp continuousAt_fst)).prodMk
        (R.continuous.continuousAt.comp continuousAt_snd)
    filter_upwards [ht.preimage_mem_nhds (ho.mem_nhds (by simpa using hu)),
      continuousAt_fst.preimage_mem_nhds (c.open_source.mem_nhds hp)] with z hz hc'
    obtain ⟨_,γ,hγ,hs,heq,h0,hH,hC,hun⟩ := hpath _ hc' _ hz
    exact ⟨γ,hγ,(hs 1 (by simp)).1,heq,fun h => h0 (by rw [h,map_zero]),hH,hC,
      fun d hd u η hη => hun d hd u η hη (show (1 : ℝ) ∈ Icc 0 1 by simp)⟩
namespace Slice
variable {p q s t' : A} (L : Slice D ρ O p) (N : Slice D ρ O s) (K : Slice D ρ O t')

def block (q : A) := (chartDerivative L.c L.e i q).coprod L.R
def base := {q | q ∈ L.c.source ∧ i q ∈ L.e.source ∧ (L.block q).IsInvertible}

theorem mem : p ∈ L.base := ⟨L.hc.2,L.he.2,L.inv⟩

theorem smoothBlock (h : q ∈ L.base) :
    VectorSmoothAt S.smoothStructure.val L.block q := by
  have H := jac (S := S) (T := T) (P.embedded.1 q) ⟨L.hc.1,h.1⟩ ⟨L.he.1,h.2.1⟩
  let v := ContinuousLinearMap.fst ℝ (Euclidean n) (Euclidean (m-n))
  let w := ContinuousLinearMap.snd ℝ (Euclidean n) (Euclidean (m-n))
  exact H.postcomp (h := fun f => f.comp v + L.R.comp w)
    ((contDiff_id.clm_comp contDiff_const).add contDiff_const)

theorem opened : IsOpen L.base := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact (L.c.open_source.eventually_mem hx.1).and
    (((P.embedded.1 x).1.tendsto.eventually (L.e.open_source.eventually_mem hx.2.1)).and
      ((L.smoothBlock hx).1.tendsto.eventually hx.2.2.eventually_nhds))

def proj (q : A) := (ContinuousLinearMap.snd ℝ (Euclidean n) (Euclidean (m-n))).comp
    (L.block q).inverse

def change (q : A) := (N.proj q).comp ((chartDerivative L.e N.e id (i q)).comp L.R)

theorem decompose (h : q ∈ L.base) (v : Euclidean m) :
    ∃ u, L.R (L.proj q v) = v + chartDerivative L.c L.e i q u := by
  have hh := h.2.2.inverse_apply_eq.mp (rfl : (L.block q).inverse v = _)
  let z := (L.block q).inverse v
  change v = chartDerivative L.c L.e i q z.1 + L.R z.2 at hh
  refine ⟨-z.1,?_⟩
  change L.R z.2 = v + _
  rw [map_neg,← sub_eq_add_neg,eq_sub_iff_add_eq,add_comm]
  exact hh.symm

theorem kill (h : q ∈ L.base) (u : Euclidean n) :
    L.proj q (chartDerivative L.c L.e i q u) = 0 := by
  have he : chartDerivative L.c L.e i q u = L.block q (u,0) := by
    change _ = _ + L.R 0
    rw [map_zero,add_zero]
    rfl
  rw [he]
  exact congrArg Prod.snd (h.2.2.inverse_apply_eq.mpr (rfl : L.block q (u,0) = _))

theorem selfChange (h : q ∈ L.base) (v : Euclidean (m-n)) : L.change L q v = v := by
  change L.proj q (chartDerivative L.e L.e id (i q) (L.R v)) = v
  have he : L.R v = L.block q (0,v) := by
    change _ = chartDerivative L.c L.e i q 0 + L.R v
    rw [map_zero,zero_add]
  rw [show chartDerivative L.e L.e id (i q) = ContinuousLinearMap.id ℝ _ from chartDerivative_id _ _ h.2.1,ContinuousLinearMap.id_apply,he]
  exact congrArg Prod.snd (h.2.2.inverse_apply_eq.mpr (rfl : L.block q (0,v) = _))

theorem compChange (h : q ∈ L.base) (h' : q ∈ N.base) (hk : q ∈ K.base)
    (v : Euclidean (m-n)) : N.change K q (L.change N q v) = L.change K q v := by
  obtain ⟨u,hu⟩ := N.decompose h' (chartDerivative L.e N.e id (i q) (L.R v))
  change K.proj q (chartDerivative N.e K.e id (i q)
    (N.R (N.proj q (chartDerivative L.e N.e id (i q) (L.R v))))) = _
  have l : AtChart T (i q) L.e := ⟨L.he.1,h.2.1⟩
  have d : AtChart T (i q) N.e := ⟨N.he.1,h'.2.1⟩
  have e : AtChart T (i q) K.e := ⟨K.he.1,hk.2.1⟩
  rw [hu,map_add,transD l d e, transI P.embedded.1 (show AtChart S q N.c from
    ⟨N.hc.1,h'.1⟩) (show AtChart S q K.c from ⟨K.hc.1,hk.1⟩) d e,
    map_add,K.kill hk,add_zero]
  rfl

theorem smoothChange (h : q ∈ L.base) (h' : q ∈ N.base) :
    VectorSmoothAt S.smoothStructure.val (L.change N) q := by
  have hi := manifoldContDiff_id ⊤ _ T.smoothStructure.property.1
  have h1 := jac (S := T) (T := T) (hi (i q)) (show AtChart T (i q) L.e from
    ⟨L.he.1,h.2.1⟩) (show AtChart T (i q) N.e from ⟨N.he.1,h'.2.1⟩)
  have h2 := h1.comp (g := i) T.smoothStructure.property.1.1 (P.embedded.1 q)
  have h3 := (N.smoothBlock h').inverse h'.2.2
  unfold change proj
  exact (h3.prod h2).postcomp
    ((contDiff_const.clm_comp contDiff_fst).clm_comp (contDiff_snd.clm_comp contDiff_const))

def equiv (q : A) : Euclidean (m-n) ≃L[ℝ] Euclidean (m-n) := by
  classical
  exact if h : q ∈ L.base ∩ N.base then
    { toLinearMap := (L.change N q).toLinearMap
      invFun := N.change L q
      left_inv := fun v => (L.compChange N L h.1 h.2 h.1 v).trans (L.selfChange h.1 v)
      right_inv := fun v => (N.compChange L N h.2 h.1 h.2 v).trans (N.selfChange h.2 v)
      continuous_toFun := (L.change N q).continuous
      continuous_invFun := (N.change L q).continuous }
    else ContinuousLinearEquiv.refl ℝ _

theorem equiv_eq (h : q ∈ L.base) (h' : q ∈ N.base) :
    (L.equiv N q).toContinuousLinearMap = L.change N q := by
  unfold equiv
  rw [dite_eq_left (show q ∈ L.base ∩ N.base from ⟨h,h'⟩)]
  rfl

variable (W : ∀ p, Slice D ρ O p)
def cocycle : BundleData.SmoothCocycle S (m-n) A where
  baseSet p := (W p).base
  isOpen_baseSet p := (W p).opened
  covers p := ⟨p,(W p).mem⟩
  g p s := (W p).equiv (W s)
  self p x h := by
    apply ContinuousLinearEquiv.ext
    funext v
    change ((W p).equiv (W p) x).toContinuousLinearMap v = v
    rw [equiv_eq _ _ h h,selfChange _ h]
  comp p s t x h k l := by
    rw [equiv_eq _ _ k l,equiv_eq _ _ h k,equiv_eq _ _ h l]
    exact ContinuousLinearMap.ext (compChange _ _ _ h k l)
  smooth p s x h := by
    apply ((W p).smoothChange (W s) h.1 h.2).congr
    filter_upwards [((W p).opened.inter (W s).opened).mem_nhds h] with y hy
    exact (equiv_eq _ _ hy.1 hy.2).symm

end Slice

private theorem smoothChartGerm {p : A} {f : A → M}
    {c : ModelChart n a A} {d : ModelChart m b M}
    (hc : AtChart S p c) (hd : AtChart T (f p) d)
    (F : Euclidean n → Euclidean m)
    (hs : ∀ᶠ z in 𝓝 (c p).val, ContDiffAt ℝ (⊤ : ℕ∞) F z)
    (he : ∀ᶠ x in 𝓝 p, f x ∈ d.source ∧ F (c x).val = (d (f x)).val) :
    ManifoldContDiffAt ⊤ S.smoothStructure.val T.smoothStructure.val f p := by
  obtain ⟨U,hu,ho,hp⟩ := mem_nhds_iff.mp hs
  have ht : ContinuousAt (fun x => F (c x).val) p :=
    hs.self_of_nhds.continuousAt.comp (f := fun x => (c x).val)
      (continuous_subtype_val.continuousAt.comp (c.continuousAt hc.2))
  have ht' : ContinuousAt (fun x => d (f x)) p :=
    IsInducing.subtypeVal.continuousAt_iff.mpr (ht.congr (he.mono fun _ h => h.2))
  apply (manifoldContDiffAt_iff_oneChart _ _ _ S.smoothStructure.property.1
    T.smoothStructure.property.1 _ _).mpr
  refine ⟨((d.symm.continuousAt (d.map_source hd.2)).comp (f := fun x => d (f x)) ht').congr ?_,
    c,hc.1,d,hd.1,hc.2,hd.2,U,ho,hp,F,fun z hz => (show ContDiffAt ℝ (⊤ : ℕ∞) F z from hu hz).contDiffWithinAt,
    he.mono fun _ h => h.2⟩
  exact he.mono fun _ h => d.left_inv h.1

/-- Transfer two inverse coordinate germs to the manifolds. -/
private theorem inverseGerm {p : A} {f : A → M}
    {c : ModelChart n a A} {d : ModelChart m b M}
    (hc : AtChart S p c) (hd : AtChart T (f p) d)
    (hpc : p ∈ (ambientChart c).source)
    (F : Euclidean n → Euclidean m) (G : Euclidean m → Euclidean n)
    (hs : ∀ᶠ z in 𝓝 (c p).val, ContDiffAt ℝ (⊤ : ℕ∞) F z ∧ G (F z) = z)
    (hg : ∀ᶠ y in 𝓝 (d (f p)).val, ContDiffAt ℝ (⊤ : ℕ∞) G y ∧ F (G y) = y)
    (he : ∀ᶠ x in 𝓝 p, f x ∈ d.source ∧ F (c x).val = (d (f x)).val) :
    ManifoldContDiffAt ⊤ S.smoothStructure.val T.smoothStructure.val f p ∧
    ∃ g : M → A, ManifoldContDiffAt ⊤ T.smoothStructure.val S.smoothStructure.val g (f p) ∧
      (∀ᶠ x in 𝓝 p, g (f x) = x) ∧ ∀ᶠ y in 𝓝 (f p), f (g y) = y := by
  let C := ambientChart c
  let g := fun y => C.symm (G (d y).val)
  have h0 : G (d (f p)).val = C p := by
    rw [← he.self_of_nhds.2]
    exact hs.self_of_nhds.2
  have h1 : g (f p) = p := (congrArg C.symm h0).trans (C.left_inv hpc)
  have ht : ContinuousAt (fun y => (d y).val) (f p) :=
    continuous_subtype_val.continuousAt.comp (d.continuousAt hd.2)
  have hu : ∀ᶠ y in 𝓝 (f p), G (d y).val ∈ C.target :=
    (hg.self_of_nhds.1.continuousAt.comp (f := fun y => (d y).val) ht).tendsto.eventually
      (C.open_target.eventually_mem (show G (d (f p)).val ∈ C.target from h0.symm ▸ C.map_source hpc))
  have hb : ManifoldContDiffAt ⊤ T.smoothStructure.val S.smoothStructure.val g (f p) :=
    smoothChartGerm hd ⟨hc.1,h1.symm ▸ hc.2⟩ G (hg.mono fun _ h => h.1)
      (hu.mono fun _ h => ⟨(C.map_target h).1,(C.right_inv h).symm⟩)
  refine ⟨smoothChartGerm hc hd F (hs.mono fun _ h => h.1) he,g,hb,?_,?_⟩
  · filter_upwards [he,C.open_source.mem_nhds hpc,
      (C.continuousAt hpc).tendsto.eventually hs] with x hx hxc hx'
    exact (congrArg C.symm ((congrArg G hx.2.symm).trans hx'.2)).trans (C.left_inv hxc)
  · have ht' := hb.1.tendsto
    rw [h1] at ht'
    filter_upwards [ht'.eventually he,hu,ht.tendsto.eventually hg,
      d.open_source.mem_nhds hd.2] with y hy hy' hy'' hyd
    apply d.injOn hy.1 hyd
    apply Subtype.ext
    exact hy.2.symm.trans ((congrArg F (C.right_inv hy')).trans hy''.2)
section
variable (W : ∀ p, Slice D ρ O p)
  {E : A → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean (m-n)) E)]
  (B : SmoothVectorBundle S (m-n) A E)
  (real : BundleData.Realizes (Slice.cocycle W) B)

def coord (p : A) (x : TotalSpace (Euclidean (m-n)) E) :=
  ((B.trivialization p) x).2

def Represents (x : TotalSpace (Euclidean (m-n)) E) (y : M) : Prop :=
  ∃ s : A, x.proj ∈ (W s).base ∧ ∃ γ,
    Path D ρ O (W s).e x.proj ((W s).R (coord B s x)) γ ∧ γ 1 = y

def endpointMap (x : TotalSpace (Euclidean (m-n)) E) : M := by
  classical
  exact if h : ∃ y, Represents W B x y then h.choose else i x.proj

theorem represented {x : TotalSpace (Euclidean (m-n)) E}
    (h : ∃ y, Represents W B x y) : Represents W B x (endpointMap W B x) := by
  classical
  unfold endpointMap
  rw [dite_eq_left h]
  exact h.choose_spec

include real
theorem baseMem {p q : A} (h : q ∈ (W p).base) : q ∈ (B.trivialization p).baseSet := by
  rw [B.trivialization_baseSet,real.1]
  exact h

theorem coordZero (p : A) : coord B p ⟨p,0⟩ = 0 :=
  map_zero (B.fiberCoordinates p p (by rw [real.1]; exact (W p).mem))

theorem compareLifts (x : TotalSpace (Euclidean (m-n)) E) {p s : A}
    (hp : x.proj ∈ (W p).base) (hs : x.proj ∈ (W s).base) :
    ∃ u, (W s).R (coord B s x) =
      chartDerivative (W p).e (W s).e id (i x.proj) ((W p).R (coord B p x)) +
      chartDerivative (W p).c (W s).e i x.proj u := by
  have he : coord B s x = ((W p).equiv (W s) x.proj).toContinuousLinearMap (coord B p x) :=
    B.coordinates_transition real p s x.proj hp hs x.snd
  rw [Slice.equiv_eq _ _ hp hs] at he
  obtain ⟨u,hu⟩ := (W s).decompose hs
    (chartDerivative (W p).e (W s).e id (i x.proj) ((W p).R (coord B p x)))
  have hd : AtChart T (i x.proj) (W s).e := ⟨(W s).he.1,hs.2.1⟩
  have h := transI P.embedded.1
    (show AtChart S x.proj (W s).c from ⟨(W s).hc.1,hs.1⟩)
    (show AtChart S x.proj (W p).c from ⟨(W p).hc.1,hp.1⟩) hd hd u
  rw [show chartDerivative (W s).e (W s).e id (i x.proj) = ContinuousLinearMap.id ℝ _
      from chartDerivative_id _ _ hs.2.1,ContinuousLinearMap.id_apply] at h
  refine ⟨chartDerivative (W s).c (W p).c id x.proj u,?_⟩
  rw [he,← h]
  exact hu

theorem localFormula (p : A) :
    ∀ᶠ x in 𝓝 (⟨p,0⟩ : TotalSpace (Euclidean (m-n)) E),
      let y := endpointMap W B x
      y ∈ (W p).e.source ∧
      (W p).F (((W p).c x.proj).val,(W p).R (coord B p x)) = ((W p).e y).val ∧
      (coord B p x = 0 → y = i x.proj) ∧ Preserved P.H y (i x.proj) ∧
      ∀ j, y ∈ P.C j → Preserved (P.constraint j) y (i x.proj) := by
  let Z : TotalSpace (Euclidean (m-n)) E := ⟨p,0⟩
  have ht : ContinuousAt (coord B p) Z :=
    ((B.trivialization p).continuousAt ((B.trivialization p).mem_source.mpr
      (baseMem W B real (W p).mem))).snd
  have ht' := ((STubeShrink.projCont B).continuousAt.prodMk ht).tendsto
  change Tendsto (fun x => (x.proj,coord B p x)) (𝓝 Z) (𝓝 (p,coord B p ⟨p,0⟩)) at ht'
  rw [coordZero W B real] at ht'
  filter_upwards [ht'.eventually (W p).paths,
    (STubeShrink.projCont B).continuousAt.preimage_mem_nhds
      ((W p).opened.mem_nhds (W p).mem)] with x hx hp
  obtain ⟨γ,hγ,hm,hf,hz,hH,hC,hun⟩ := hx
  obtain ⟨s,hs,η,hη,he⟩ := represented W B (x := x) ⟨γ 1,p,hp,γ,hγ,rfl⟩
  obtain ⟨u,hu⟩ := compareLifts W B real x hp hs
  rw [hu] at hη
  have eq := (hun _ ⟨(W s).he.1,hs.2.1⟩ u η hη).trans he
  dsimp only
  rw [← eq]
  exact ⟨hm,hf,hz,hH,hC⟩

theorem atZero (p : A) : endpointMap W B ⟨p,0⟩ = i p :=
  (localFormula W B real p).self_of_nhds.2.2.1 (coordZero W B real p)


/-- Every zero vector has a neighborhood with smooth inverse germs in bundle charts. -/
theorem nearZero (p : A) :
    ∀ᶠ x in 𝓝 (⟨p,0⟩ : TotalSpace (Euclidean (m-n)) E),
      RegularPoint P B (endpointMap W B) x := by
  let Z : TotalSpace (Euclidean (m-n)) E := ⟨p,0⟩
  let L := W p
  let c := BundleData.bundleChart B.coordinates (B.trivialization p) L.c
  let d := L.e
  let C := B.coordinates.linearEquiv
  let f := endpointMap W B
  let F := fun z => L.F ((C.symm z).1,L.R (C.symm z).2)
  let G := fun y => C (L.G y)
  have hbase := baseMem W B real L.mem
  have hc : Z ∈ c.source :=
    (BundleData.mem_bundleChart_source _ _ _ _).mpr ⟨hbase,L.hc.2⟩
  have hcoord : ∀ x ∈ c.source,
      C.symm (c x).val = ((L.c x.proj).val,coord B p x) := by
    intro x hx
    have h := (BundleData.mem_bundleChart_source _ _ _ _).mp hx
    unfold c
    rw [BundleData.bundleChart_val _ _ _ _ h.1]
    exact C.symm_apply_apply _
  have hc0 : C.symm (c Z).val = ((L.c p).val,0) :=
    (hcoord _ hc).trans (Prod.ext rfl (coordZero W B real p))
  have hpc : Z ∈ (ambientChart c).source := by
    refine ⟨hc,?_⟩
    change (c Z).val ∈ interior (ModelData.modelSet _ _)
    apply mem_interior_iff_mem_nhds.mpr
    have hp : (L.c p).val ∈ interior (ModelData.modelSet n a) :=
      (interiorMem P.center L.hc).2
    have ht := (C.symm.continuous.continuousAt (x := (c Z).val)).fst.tendsto
    change Tendsto (fun z => (C.symm z).1) _ (𝓝 (C.symm (c Z).val).1) at ht
    rw [hc0] at ht
    filter_upwards [ht (mem_interior_iff_mem_nhds.mp hp)] with z hz
    have hm := (B.coordinates.mem_model (C.symm z)).mpr ⟨hz,mem_univ _⟩
    exact C.apply_symm_apply z ▸ (show C (C.symm z) ∈ ModelData.modelSet _ _ from hm)
  have hs : ∀ᶠ z in 𝓝 (c Z).val, ContDiffAt ℝ (⊤ : ℕ∞) F z ∧ G (F z) = z := by
    have ht := (C.symm.continuous.continuousAt (x := (c Z).val)).tendsto
    rw [hc0] at ht
    filter_upwards [ht.eventually (L.smooth.and L.left)] with z hz
    exact ⟨hz.1.comp z C.symm.contDiff.contDiffAt,(congrArg C hz.2).trans (C.apply_symm_apply z)⟩
  have hg : ∀ᶠ y in 𝓝 (d (f Z)).val, ContDiffAt ℝ (⊤ : ℕ∞) G y ∧ F (G y) = y := by
    have h0 : f Z = i p := atZero W B real p
    rw [h0]
    filter_upwards [L.back] with y hy
    refine ⟨C.contDiff.contDiffAt.comp y hy.1,?_⟩
    unfold F G
    rw [C.symm_apply_apply]
    exact hy.2
  have he : ∀ᶠ x in 𝓝 Z, f x ∈ d.source ∧ F (c x).val = (d (f x)).val := by
    filter_upwards [localFormula W B real p,c.open_source.mem_nhds hc] with x hx hxc
    refine ⟨hx.1,?_⟩
    unfold F
    rw [hcoord x hxc]
    exact hx.2.1
  have hcc : c ∈ B.totalManifold.smoothStructure.val := B.chart_mem _ _ L.hc.1
  have hdd : AtChart T (f Z) d := ⟨L.he.1,he.self_of_nhds.1⟩
  have hf := smoothChartGerm (show AtChart B.totalManifold Z c from ⟨hcc,hc⟩)
    hdd F (hs.mono fun _ h => h.1) he
  have ht : ContinuousAt (fun x => (d (f x)).val) Z :=
    continuous_subtype_val.continuousAt.comp ((d.continuousAt hdd.2).comp hf.1)
  filter_upwards [(ambientChart c).open_source.mem_nhds hpc,
    ((ambientChart c).continuousAt hpc).tendsto.eventually hs.eventually_nhds,
    ht.tendsto.eventually hg.eventually_nhds,he.eventually_nhds,
    localFormula W B real p] with x hx hx' hy he' hl
  have hinv := inverseGerm (show AtChart B.totalManifold x c from ⟨hcc,hx.1⟩)
    (show AtChart T (f x) d from ⟨L.he.1,hl.1⟩) hx F G hx' hy he'
  exact ⟨hinv.1,hl.2.2.2.1,hl.2.2.2.2,hinv.2⟩

end

/-- TOP02-8-A2. The glued linear coordinates parametrize normal classes.
The endpoint can be computed in any admissible slice. -/
theorem assembly : assemblyType.{u,v,w,z,t,k} := by
  intro n m a b A M _ _ S T i J P
  obtain ⟨D,ρ,O,_,h⟩ := TubeEndpoint.endpoint P
  let W := fun p => Classical.choice (slices h p)
  obtain ⟨R⟩ := exists_gluedBundle (Slice.cocycle W)
  let := R.addCommGroup
  let := R.module
  let := R.topology
  exact globalize P R.bundle (endpointMap W R.bundle) (atZero W R.bundle R.realizes)
    (nearZero W R.bundle R.realizes)
end
end JointTopology.TubeAssembly
