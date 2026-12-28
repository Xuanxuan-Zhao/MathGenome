import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGysinTubeEquality
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGysinLeftAction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.VCompare

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open CategoryTheory P202Specs.RelativeSingularChains
open Top03Specs.LocalSingular (postcompose vertex)
namespace JointTopology.EmbeddingGysin
open EmbeddingSpec ThomClassSpec ThomSpec LocalSystems BundleOrientationSpec BOrientationSpec
open GysinTubeEquality (exciseOpen chartPair chartComplement normalMap radialHomotopy
  cancelLine cancelPure cancelNatural)
open SmoothManifolds hiding Euclidean
open ModelData AtlasData BundleOperationsData AbstractTubularData
  BundleMetricData TubeContracts Set
attribute [local instance] normalTopology
universe u v w
variable {R : Type u} [CommRing R] {m n : ℕ} {P M : Type w}
  [TopologicalSpace P] [TopologicalSpace M]
  {T : Manifold m .euclidean P} {S : Manifold n .euclidean M}
  {i : C(P,M)} (N : NormalBundle T S i)

lemma presentationRank (D : Comparison.Presentation (normalBundle N)) :
    D.V.rank = n-m := by
  unfold VBundle.rank
  rw [D.model.finrank_eq]
  simp [Euclidean]

lemma presentationExists : Nonempty (Comparison.Presentation (normalBundle N)) := by
  obtain ⟨D,_⟩ := Comparison.present (normalBundle N) (Euclidean (n-m)) (LinearEquiv.refl ℝ _)
  exact ⟨D⟩

include N in
lemma clopen_of_rank_zero (A : TubularNeighborhood N)
    (hc : IsClosed (range i)) (h : n-m = 0) : IsClopen (range i) := by
  refine ⟨hc,?_⟩
  suffices range i = A.target by rw [this]; exact A.isOpen_target
  apply Subset.antisymm A.inclusion_mem
  intro y hy
  obtain ⟨z,hz⟩ := A.homeomorph.surjective ⟨y,hy⟩
  obtain ⟨k,hk⟩ := (normalBundle N).covers z.val.proj
  have hv : z.val.snd = 0 := by
    apply ((normalBundle N).fiberCoordinates k z.val.proj hk).injective
    funext j
    exact False.elim (by have := j.isLt; omega)
  have he : z = ⟨normalZero N z.val.proj,A.zero_mem _⟩ :=
    Subtype.ext (congrArg (fun t => (⟨z.val.proj,t⟩ : NormalTotal N)) hv)
  exact ⟨z.val.proj, (A.zero_eq _).symm.trans
    (congrArg Subtype.val ((congrArg A.homeomorph he.symm).trans hz))⟩

section Forget
variable (Q : Pair.{w}) (A : System.{u,v} R Q.space)

def forgetCochain (q : ℕ) : RelativeCochain Q A q →ₗ[R] RelativeCochain (absPair Q.space) A q :=
  Submodule.inclusion (fun _ _ _ h => (h (Top03Specs.LocalSingular.initial _)).elim)

def forgetCycles (q : ℕ) : cycles R Q A q →ₗ[R] Z A q :=
  (forgetCochain Q A q).restrict (by
    intro a ha
    apply LinearMap.mem_ker.mpr
    have hz : relativeCoboundary Q A q a = 0 := LinearMap.mem_ker.mp ha
    exact (congrArg (forgetCochain Q A (q+1)) hz).trans (map_zero _))

def forgetMap (q : ℕ) : localH R Q A q →ₗ[R] Coh A q :=
  Submodule.mapQ _ _ (forgetCycles Q A q) (by
    intro a ha
    change a.val ∈ boundaries R Q A q at ha
    change forgetCochain Q A q a.val ∈ boundaries R (absPair Q.space) A q
    cases q with
    | zero =>
      change a.val = 0 at ha
      rw [ha,map_zero]
      exact Submodule.zero_mem _
    | succ q =>
      obtain ⟨b,hb⟩ := ha
      exact ⟨forgetCochain Q A q b, congrArg (forgetCochain Q A (q+1)) hb⟩)

lemma forgetRep (q : ℕ) (d : cycles R Q A q) :
    ∃ t : Z A q, t.val.val = d.val.val ∧
      forgetMap Q A q (Submodule.Quotient.mk d) = Submodule.Quotient.mk t :=
  ⟨forgetCycles Q A q d, rfl, rfl⟩
end Forget

section Zero
open P202Specs.SingularChains (Simplex simplexEquiv)
open Top03Specs.LocalSingular (realize straightPath initial)
variable (L : System.{u,v} R M)

lemma simplexDichotomy (h : IsClopen (range i)) (e : P ≃ₜ range i)
    (he : ∀ x, (e x).val = i x) {q : ℕ} (s : Simplex (TopCat.of M) q) :
    inside (supportPair i) s ∨ ∃ t : Simplex (TopCat.of P) q, postcompose (TopCat.ofHom i) t = s := by
  by_cases hs : inside (supportPair i) s
  · exact Or.inl hs
  right
  unfold inside at hs
  push Not at hs
  obtain ⟨x,hx⟩ := hs
  have hx' : realize s x ∈ range i := not_not.mp hx
  have allIn : ∀ y, realize s y ∈ range i := by
    intro y
    let p := straightPath x y
    have hu := (h.preimage ((realize s).continuous.comp p.continuous)).eq_univ
      ⟨0,by change realize s (p 0) ∈ range i; rwa [p.source]⟩
    have hh := hu.symm ▸ (Set.mem_univ (1 : unitInterval))
    change realize s (p 1) ∈ range i at hh
    rwa [p.target] at hh
  let t := (⟨e.symm,e.symm.continuous⟩ : C(range i,P)).comp (⟨fun y => ⟨realize s y, allIn y⟩, (realize s).continuous.subtype_mk _⟩ : C(Top03Specs.LocalSingular.Domain (Opposite.op ⟨q⟩),range i))
  refine ⟨(simplexEquiv (TopCat.of P) q).symm t, ?_⟩
  apply (simplexEquiv _ _).injective
  ext y
  change i (simplexEquiv (TopCat.of P) q ((simplexEquiv (TopCat.of P) q).symm t) y) = realize s y
  rw [Equiv.apply_symm_apply,← he]
  exact congrArg Subtype.val (e.apply_symm_apply _)

def toImage (i : C(P,M)) : absPair (TopCat.of P) ⟶ supportPair i :=
  ⟨TopCat.ofHom i,fun _ hx => hx.elim⟩

def restrictImage (i : C(P,M)) (q : ℕ) (L : System.{u,v} R M) :=
  relativePull (toImage i) (L := res i L) (K := L) (𝟙 _) q

lemma restrictBijective (h : IsClopen (range i)) (e : P ≃ₜ range i)
    (he : ∀ x, (e x).val = i x) (hi : Function.Injective i) (q : ℕ) :
    Function.Bijective (restrictImage i q L) := by
  classical
  let f : Simplex (TopCat.of P) q → Simplex (TopCat.of M) q := postcompose (TopCat.ofHom i)
  have hf : Function.Injective f := by
    intro s t hst
    apply (simplexEquiv _ _).injective
    ext x
    apply hi
    exact congrArg (fun w => realize w x) hst
  constructor
  · intro a b hab
    apply Subtype.ext
    funext s
    rcases simplexDichotomy h e he s with hs|⟨t,rfl⟩
    · exact (a.property s hs).trans (b.property s hs).symm
    · exact congrArg (fun c => c.val t) hab
  · intro a
    have liftAt (s : Simplex (TopCat.of M) q) :
        ∃ v : Fiber (X := TopCat.of M) L s, (inside (supportPair i) s → v = 0) ∧
          ∀ t, f t = s → HEq v (a.val t) := by
      by_cases hs : ∃ t, f t = s
      · obtain ⟨t,rfl⟩ := hs
        refine ⟨a.val t, fun hin => False.elim (hin (initial _) ⟨realize t (initial _),rfl⟩),?_⟩
        intro u hu
        rw [hf hu]
      · exact ⟨0,fun _ => rfl, fun t ht => False.elim (hs ⟨t,ht⟩)⟩
    choose c hc using liftAt
    refine ⟨⟨c,fun s => (hc s).1⟩,Subtype.ext ?_⟩
    funext t
    exact eq_of_heq ((hc (f t)).2 t rfl)

section Extension
variable (hp : Compare.pairsType.{u,v,w})
  (h : IsClopen (range i)) (e : P ≃ₜ range i)
  (he : ∀ x, (e x).val = i x) (hi : Function.Injective i)
include hp in
lemma inverseCommutes (r : ∀ q, Function.Bijective (restrictImage i q L)) (q : ℕ)
    (a : RelativeCochain (absPair (TopCat.of P)) (res i L) q) :
    relativeCoboundary (supportPair i) L q
        ((LinearEquiv.ofBijective _ (r q)).symm a) =
      (LinearEquiv.ofBijective _ (r (q+1))).symm
        (relativeCoboundary (absPair (TopCat.of P)) (res i L) q a) := by
  let E := fun n => LinearEquiv.ofBijective _ (r n)
  apply (E (q+1)).injective
  rw [show E (q+1) = LinearEquiv.ofBijective _ (r (q+1)) from rfl,
    LinearEquiv.apply_symm_apply]
  exact ((((hp _ (res i L) q).2 (toImage i) (B := L)).2 (𝟙 _)).1
    ((E q).symm a)).symm.trans (congrArg (relativeCoboundary _ _ q) ((E q).apply_symm_apply a))

variable (r : ∀ q, Function.Bijective (restrictImage i q L))
def extCycles (hp : Compare.pairsType.{u,v,w}) (r : ∀ q, Function.Bijective (restrictImage i q L))
    (q : ℕ) : Z (res i L) q →ₗ[R] cycles R (supportPair i) L q :=
  (LinearEquiv.ofBijective _ (r q)).symm.toLinearMap.restrict (by
    intro a ha
    apply LinearMap.mem_ker.mpr
    exact (inverseCommutes L hp r q a).trans (by rw [LinearMap.mem_ker.mp ha,map_zero]))

def extH (hp : Compare.pairsType.{u,v,w}) (r : ∀ q, Function.Bijective (restrictImage i q L))
    (q : ℕ) : Coh (res i L) q →ₗ[R] localH R (supportPair i) L q :=
  Submodule.mapQ _ _ (extCycles L hp r q) (by
    intro a ha
    change a.val ∈ boundaries R (absPair (TopCat.of P)) (res i L) q at ha
    change (LinearEquiv.ofBijective _ (r q)).symm a.val ∈ boundaries R (supportPair i) L q
    cases q with
    | zero =>
      change a.val = 0 at ha
      rw [ha,map_zero]
      exact Submodule.zero_mem _
    | succ q =>
      obtain ⟨b,hb⟩ := ha
      exact ⟨_, (inverseCommutes L hp r q b).trans
        (congrArg (LinearEquiv.ofBijective _ (r (q+1))).symm hb)⟩)
end Extension

def imageCycle (hp : Compare.pairsType.{u,v,w}) (q : ℕ) (z : cycles R (supportPair i) L q) :
    Z (res i L) q := by
  refine ⟨restrictImage i q L z.val,LinearMap.mem_ker.mpr ?_⟩
  have H := (((hp (absPair (TopCat.of P)) (res i L) q).2 (toImage i) (B := L)).2 (𝟙 _)).1 z.val
  rw [LinearMap.mem_ker.mp z.property,map_zero] at H
  exact H

lemma leftRestriction {d q : ℕ} (b : Cochain (constLine R M) d) (x : Cochain (X := TopCat.of M) L q) :
    CupCapSpec.restrictAlong (TopCat.ofHom i) (A := L) (left (X := TopCat.of M) L rfl b x) =
    left (res i L) rfl (CupCapSpec.restrictAlong (TopCat.ofHom i) (A := constLine R M) b)
      (CupCapSpec.restrictAlong (TopCat.ofHom i) (A := L) x) := by rfl

/-- Restricting to the clopen image inverts extension by zero on supported
cochains. The relative left action preserves that support. -/
lemma zeroConstruction (hp : Compare.pairsType.{u,v,w})
    (F : ∀ q, localH R (supportPair i) L q →ₗ[R] Coh (X := TopCat.of M) L q)
    (hf : ∀ q (d : cycles R (supportPair i) L q),
      ∃ t : Z (X := TopCat.of M) L q, t.val.val = d.val.val ∧
        F q (Submodule.Quotient.mk d) = Submodule.Quotient.mk t)
    (hi : IsSmoothEmbedding T S i) (h : IsClopen (range i)) : extension i L := by
  obtain ⟨e,he⟩ := hi.2.2.2
  let r := restrictBijective L h e he hi.2.1
  let G := fun q => (F q).comp (extH L hp r q)
  have rep (q : ℕ) (a : Z (res i L) q) :
      CupCapSpec.restrictAlong (TopCat.ofHom i) (A := L) (extCycles L hp r q a).val.val = a.val.val :=
    congrArg Subtype.val ((LinearEquiv.ofBijective _ (r q)).apply_symm_apply a.val)
  refine ⟨h,G,?_,fun q a => ⟨extCycles L hp r q a,rep q a,hf q _⟩⟩
  intro d q b a c hc
  let x := extCycles L hp r q a
  obtain ⟨y,hy,hy'⟩ := hf q x
  have hyc : (Submodule.Quotient.mk y : Coh (X := TopCat.of M) L q) = Submodule.Quotient.mk c :=
    hy'.symm.trans hc
  let z := GysinLeftAction.act (P := supportPair i) (A := L) rfl b x
  let s := imageCycle L hp (d+q) z
  have hs : s.val.val = left (res i L) rfl
      (CupCapSpec.restrictAlong (TopCat.ofHom i) (A := constLine R M) b.val.val) a.val.val := by
    rw [← rep q a]
    exact leftRestriction L b.val.val x.val.val
  have hz : extCycles L hp r (d+q) s = z :=
    Subtype.ext ((LinearEquiv.ofBijective _ (r (d+q))).symm_apply_apply z.val)
  obtain ⟨w,hw,hw'⟩ := hf _ z
  let t := GysinLeftAction.act (P := absPair (TopCat.of M)) (A := L) rfl b c
  refine ⟨s,t,hs,rfl,?_⟩
  change F _ (Submodule.Quotient.mk (extCycles L hp r (d+q) s)) = _
  rw [hz,hw']
  apply GysinLeftAction.leftCongr (P := absPair (TopCat.of M)) (A := L) rfl b y c hyc w t _ rfl
  rw [hw,hy]
  rfl

lemma zeroCase (hi : IsSmoothEmbedding T S i) (hc : IsClosed (range i))
    (A : TubularNeighborhood N) (h : n-m = 0) : extension i L :=
  zeroConstruction L Compare.pairs
    (forgetMap (supportPair i) L) (forgetRep (supportPair i) L) hi (clopen_of_rank_zero N A hc h)
end Zero

variable (L : System.{u,v} R M) (D : Comparison.Presentation (normalBundle N))
lemma tubeCoordinates (A : TubularNeighborhood N) :
    ∃ j : (tubePair i N A).space ⟶ (punctured D.V).space,
      (∀ z : A.domain, j z = ⟨z.val.proj, D.e z.val.proj z.val.snd⟩) ∧
      Topology.IsOpenEmbedding j ∧
      ∀ z : A.domain, j z ∈ (punctured D.V).subspace ↔ z.val.snd ≠ 0 := by
  obtain ⟨f,hf⟩ := D.total
  let j : (tubePair i N A).space ⟶ (punctured D.V).space :=
    TopCat.ofHom ⟨fun z => f z.val, f.continuous.comp continuous_subtype_val⟩
  have hj (z : A.domain) : j z = ⟨z.val.proj, D.e z.val.proj z.val.snd⟩ := hf _ _
  refine ⟨j,hj,f.isOpenEmbedding.comp A.isOpen_domain.isOpenEmbedding_subtypeVal,?_⟩
  intro z
  rw [hj]
  exact not_congr (D.e z.val.proj).map_eq_zero_iff

variable (V : VBundle ℝ P) (O : Orientation V) (K : System.{u,v} R P)
lemma normalThom (hr : 0 < V.rank) :
  ∃ (e : Lift V) (_ : ∀ x, LiftCompatible V x (e x))
    (a : cycles ℤ (punctured V) (coeff V O) V.rank)
    (b : cycles R (punctured V) (twist V R O.system) V.rank),
    normalized V O e (Submodule.Quotient.mk a) ∧ ThomIsoSpec.reduces V O R a b ∧
    ∀ q, ∃ Φ : Coh (X := TopCat.of P) K q ≃ₗ[R]
          localH R (punctured V) (ThomIsoSpec.target V O R K) (q+V.rank),
        ∀ c : Z (X := TopCat.of P) K q,
          ∃ d : cycles R (punctured V) (ThomIsoSpec.target V O R K) (q+V.rank),
            d.val.val = ThomIsoSpec.right V O R K q c.val.val b.val.val ∧
            Φ (Submodule.Quotient.mk c) = Submodule.Quotient.mk d := by
  choose e he using fun x => (BundleOrientation.bridge V x).1
  obtain ⟨z,hz,_⟩ := ThomClass.unique V O hr e he
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨b,hb,hΦ⟩ := ThomIso.product.{u,v,w} V O hr e he a hz R
  exact ⟨e,he,a,b,hz,hb,hΦ K⟩

section ExcisionMaps
open LocalHomology
variable {X Y : Pair.{w}}
def IsRestriction (f : X ⟶ Y) (A : System.{u,v} R Y.space) (k : ℕ) : Prop :=
  ∃ E : localH R Y A k ≃ₗ[R] localH R X (pullback f.map A) k,
    ∀ c : cycles R Y A k, ∃ d : cycles R X (pullback f.map A) k,
      d.val.val = CupCapSpec.restrictAlong f.map (A := A) c.val.val ∧
      E (Submodule.Quotient.mk c) = Submodule.Quotient.mk d

lemma ofInverse (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g = 𝟙 X) (h' : g ≫ f = 𝟙 Y)
    (A : System.{u,v} R Y.space) (k : ℕ) : IsRestriction f A k := by
  let H : ContinuousMap.Homotopy (g ≫ f).map.hom (𝟙 Y : Y ⟶ Y).map.hom :=
    { toFun := fun z => z.2
      continuous_toFun := continuous_snd
      map_zero_left := fun y => by rw [h']; rfl
      map_one_left := fun _ => rfl }
  exact ThomIso.restriction_of_quasi f A
    (ThomIso.retract_quasi LocalHomology.homotopy f g h H (fun _ y => y.property) A) k

lemma openRestriction (f : X ⟶ Y) (A : System.{u,v} R Y.space)
    (ho : Topology.IsOpenEmbedding f.map) (ha : IsOpen Y.subspace)
    (hs : Y.subspaceᶜ ⊆ range f.map)
    (hr : ∀ x, f.map x ∈ Y.subspace → x ∈ X.subspace) (k : ℕ) :
    IsRestriction f A k := by
  let U := range f.map
  let e := ho.toIsEmbedding.toHomeomorph
  let j : X ⟶ cut Y U := ⟨TopCat.ofHom ⟨e,e.continuous⟩,fun _ hx => f.mapsTo hx⟩
  let l : cut Y U ⟶ X := ⟨TopCat.ofHom ⟨e.symm,e.symm.continuous⟩,by
    intro y hy
    apply hr
    change (e (e.symm y)).val ∈ Y.subspace
    rw [e.apply_symm_apply]
    exact hy⟩
  have h : j ≫ l = 𝟙 X := by
    apply PairMap.ext
    ext x
    exact e.symm_apply_apply x
  have h' : l ≫ j = 𝟙 (cut Y U) := by
    apply PairMap.ext
    apply TopCat.hom_ext
    exact ContinuousMap.ext (fun y => e.apply_symm_apply y)
  obtain ⟨E,hE⟩ := exciseOpen Y A U ho.isOpen_range ha hs k
  obtain ⟨B,hB⟩ := ofInverse j l h h' (LocalHomology.res Y A U) k
  refine ⟨E.trans B,fun c => ?_⟩
  obtain ⟨d,hd,ed⟩ := hE c
  obtain ⟨b,hb,eb⟩ := hB d
  refine ⟨b,?_,?_⟩
  · rw [hb,hd]
    rfl
  · exact (congrArg B ed).trans eb
end ExcisionMaps

lemma chartExcision (A : TubularNeighborhood N) (hc : IsClosed (range i)) (k : ℕ) :
    IsRestriction (chartPair N A) L k := by
  apply openRestriction
  · exact A.isOpen_target.isOpenEmbedding_subtypeVal.comp A.homeomorph.isOpenEmbedding
  · exact hc.isOpen_compl
  · intro y hy
    have hy' : y ∈ range i := not_not.mp hy
    let z : A.target := ⟨y,A.inclusion_mem hy'⟩
    exact ⟨A.homeomorph.symm z,congrArg Subtype.val (A.homeomorph.apply_symm_apply z)⟩
  · exact fun z => (chartComplement N A z).mp

lemma puncturedOpen : IsOpen (punctured D.V).subspace := by
  obtain ⟨f,_⟩ := D.total
  let : T2Space (NormalTotal N) := (normalBundle N).totalManifold.topologicalManifold.hausdorff
  let : T2Space D.V.Total := f.t2Space
  let zero : P → D.V.Total := Bundle.zeroSection D.V.F D.V.E
  have hz : Continuous zero := Bundle.Trivialization.continuous_zeroSection ℝ
  have he : (punctured D.V).subspace = {x : D.V.Total | x = zero (D.V.proj x)}ᶜ := by
    ext x
    apply not_congr
    constructor
    · exact fun h => congrArg (fun t => (⟨x.proj,t⟩ : D.V.Total)) h
    · intro h
      exact eq_of_heq (by
        have hh := congrArg (fun z : D.V.Total => (⟨z.proj,z.snd⟩ : Σ x, D.V.E x)) h
        exact (Sigma.mk.inj hh).2)
  rw [he]
  exact (isClosed_eq continuous_id (hz.comp (FiberBundle.continuous_proj D.V.F D.V.E))).isOpen_compl

lemma normalExcision {A : TubularNeighborhood N}
    (j : (tubePair i N A).space ⟶ (punctured D.V).space)
    (hj : ∀ z : A.domain, j z = ⟨z.val.proj, D.e z.val.proj z.val.snd⟩)
    (ho : Topology.IsOpenEmbedding j)
    (hn : ∀ z : A.domain, j z ∈ (punctured D.V).subspace ↔ z.val.snd ≠ 0)
    (B : System.{u,v} R (punctured D.V).space) (k : ℕ) :
    IsRestriction (normalMap N D A j hj) B k := by
  apply openRestriction _ _ ho (puncturedOpen N D) _ (fun z => (hn z).mp)
  intro z hz
  have h : z.snd = 0 := not_not.mp hz
  refine ⟨⟨normalZero N z.proj,A.zero_mem _⟩,?_⟩
  change j _ = z
  rw [hj]
  exact congrArg (fun t => (⟨z.proj,t⟩ : D.V.Total)) ((D.e z.proj).map_zero.trans h.symm)

namespace CoefficientChange
universe t
variable {Q : Pair.{w}} {A : System.{u,v} R Q.space} {B : System.{u,t} R Q.space}
  (η : ∀ x, A.obj x ≃ₗ[R] B.obj x)
  (hn : ∀ x y (p : x ⟶ y) a, η y (A.map p a) = B.map p (η x a))

open GysinTubeEquality.CoefficientChange (rel rel_d)

include hn in
lemma induced (q : ℕ) :
    ∃ E : localH R Q A q ≃ₗ[R] localH R Q B q, ∀ c : cycles R Q A q,
      ∃ d : cycles R Q B q, (∀ s, d.val.val s = η ⟨vertex s 0⟩ (c.val.val s)) ∧
        E (Submodule.Quotient.mk c) = Submodule.Quotient.mk d := by
  let U := rel Q (A := A) (B := B) η
  have h := rel_d (Q := Q) (A := A) (B := B) η hn
  let Z : cycles R Q A q ≃ₗ[R] cycles R Q B q := (U q).ofSubmodules _ _ (by
    ext c
    obtain ⟨a,rfl⟩ := (U q).surjective c
    rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply,cycles,cycles,
      LinearMap.mem_ker,LinearMap.mem_ker,h]
    exact (map_eq_zero_iff _ (U (q+1)).injective).symm)
  refine ⟨Submodule.Quotient.equiv _ _ Z ?_, fun c => ⟨Z c,fun _ => rfl,rfl⟩⟩
  ext c
  obtain ⟨a,rfl⟩ := Z.surjective c
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
  change a.val ∈ boundaries R Q A q ↔ U q a.val ∈ boundaries R Q B q
  cases q with
  | zero => exact (map_eq_zero_iff _ (U 0).injective).symm
  | succ q =>
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨U q b,(h q b).trans (congrArg (U (q+1)) hb)⟩
    · rintro ⟨b,hb⟩
      obtain ⟨c,rfl⟩ := (U q).surjective b
      exact ⟨c,(U (q+1)).injective ((h q c).symm.trans hb)⟩
end CoefficientChange

open scoped TensorProduct in
lemma tubeCoefficients (O : Orientation D.V) (A : TubularNeighborhood N) :
    ∃ j : (tubePair i N A).space ⟶ (punctured D.V).space,
      (∀ z : A.domain, j z = ⟨z.val.proj, D.e z.val.proj z.val.snd⟩) ∧
      Topology.IsOpenEmbedding j ∧
      (∀ z : A.domain, j z ∈ (punctured D.V).subspace ↔ z.val.snd ≠ 0) ∧
      ∃ scaleMap : ∀ z : A.domain, (output i L N D O).obj ⟨j z⟩ ≃ₗ[R] L.obj ⟨chartMap i N A z⟩,
        (∀ x y : FundamentalGroupoid (tubePair i N A).space, ∀ (p : x ⟶ y) a,
          scaleMap y.as ((pullback j (output i L N D O)).map p a) =
            (pullback (chartMap i N A) L).map p (scaleMap x.as a)) ∧
        ∀ z : A.domain, ∃ p : Path (i (j z : D.V.Total).proj) (chartMap i N A z),
          (∀ t, ∃ h, p t = (A.homeomorph ⟨normalScale N t.val z.val,h⟩).val) ∧
          ∀ a : H D.V (j z : D.V.Total).proj, P202Specs.LocalOrientation.IsGenerator ℤ a →
          ∀ y : L.obj ⟨i (j z : D.V.Total).proj⟩,
            let o := BundleOrientationSpec.image D.V O R (j z : D.V.Total).proj a
            scaleMap z ((y ⊗ₜ[R] o) ⊗ₜ[R] o) = transport (X := TopCat.of M) L (.mk p) y := by
  obtain ⟨j,hj,ho,hn⟩ := tubeCoordinates N D A
  let H := radialHomotopy N D A j hj
  let p := fun z => H.evalAt z
  let θ := homotopyIso (f := j ≫ projection D.V ≫ TopCat.ofHom i)
    (g := chartMap i N A) H L
  obtain ⟨e,he⟩ := (BundleOrientation.scalar D.V O R).2
  let c := cancelLine (res i L) (line D.V O R) e
  let t := fun z => transport (X := TopCat.of M) L (.mk (p z))
  refine ⟨j,hj,ho,hn,fun z => (c ⟨(j z : D.V.Total).proj⟩).trans (t z),
    ?_, fun z => ⟨p z,fun t => ⟨A.star z.val z.property t.val t.property,rfl⟩,?_⟩⟩
  · intro x y f a
    obtain ⟨path,rfl⟩ := Path.Homotopic.Quotient.mk_surjective f
    let f : x ⟶ y := FundamentalGroupoid.fromPath (.mk path)
    let b := c ⟨(j x.as : D.V.Total).proj⟩ a
    have h := cancelNatural (res i L) (line D.V O R) e
      ((FundamentalGroupoid.map (j ≫ projection D.V).hom).map f) a
    refine (congrArg (t y.as) h).trans ?_
    exact ConcreteCategory.congr_hom (θ.hom.naturality f) b
  intro a ha y o
  have h : (show R from e.hom.app ⟨(j z : D.V.Total).proj⟩ (o ⊗ₜ[R] o)) = 1 := he _ a ha
  exact congrArg (t z) ((cancelPure (res i L) (line D.V O R) e
    ⟨(j z : D.V.Total).proj⟩ y o o).trans ((congrArg (fun r : R => r • y) h).trans (one_smul R y)))

section Transfer
universe t
variable {X Y W : Pair.{w}} (f : X ⟶ Y) (g : X ⟶ W)
  (A : System.{u,v} R Y.space) (B : System.{u,t} R W.space)
  (η : ∀ x : X.space, A.obj ⟨f.map x⟩ ≃ₗ[R] B.obj ⟨g.map x⟩)

lemma transfer (k : ℕ) (hf : IsRestriction f A k) (hg : IsRestriction g B k)
    (hn : ∀ x y : FundamentalGroupoid X.space, ∀ (p : x ⟶ y) a,
      η y.as ((pullback f.map A).map p a) = (pullback g.map B).map p (η x.as a)) :
    ∃ (E : localH R Y A k ≃ₗ[R] localH R W B k)
      (T : localH R W B k ≃ₗ[R] localH R X (pullback g.map B) k),
        (∀ c : cycles R W B k, ∃ d : cycles R X (pullback g.map B) k,
          d.val.val = CupCapSpec.restrictAlong g.map (A := B) c.val.val ∧
          T (Submodule.Quotient.mk c) = Submodule.Quotient.mk d) ∧
        ∀ c : cycles R Y A k, ∃ b : cycles R X (pullback g.map B) k,
          (∀ s, b.val.val s = η (vertex s 0) (CupCapSpec.restrictAlong f.map (A := A) c.val.val s)) ∧
          T (E (Submodule.Quotient.mk c)) = Submodule.Quotient.mk b := by
  obtain ⟨F,hF⟩ := hf
  obtain ⟨T,hT⟩ := hg
  obtain ⟨C,hC⟩ := CoefficientChange.induced (Q := X)
    (A := pullback f.map A) (B := pullback g.map B) (fun x => η x.as) hn k
  refine ⟨(F.trans C).trans T.symm,T,hT,fun c => ?_⟩
  obtain ⟨d,hd,ed⟩ := hF c
  obtain ⟨b,hb,eb⟩ := hC d
  refine ⟨b,fun s => ?_,?_⟩
  · exact (hb s).trans (congrArg (η (vertex s 0)) (congrFun hd s))
  · exact (T.apply_symm_apply _).trans ((congrArg C ed).trans eb)
end Transfer

lemma singleTube (O : Orientation D.V) (hc : IsClosed (range i))
    (A : TubularNeighborhood N) (k : ℕ) :
    ∃ (E : localH R (punctured D.V) (output i L N D O) k ≃ₗ[R]
        localH R (supportPair i) L k)
      (j : (tubePair i N A).space ⟶ (punctured D.V).space),
      (∀ z : A.domain, j z = ⟨z.val.proj, D.e z.val.proj z.val.snd⟩) ∧
      matching i L N D O A j k E := by
  obtain ⟨j,hj,ho,hn,η,hη,hp⟩ := tubeCoefficients N L D O A
  let f := normalMap N D A j hj
  have hf : IsRestriction f (output i L N D O) k :=
    normalExcision N D (A := A) j hj ho hn (output i L N D O) k
  obtain ⟨E,B,hB,hE⟩ := transfer f (chartPair N A) (output i L N D O) L η k hf
    (chartExcision N L A hc k) hη
  exact ⟨E,j,hj,η,hp,B,hB,hE⟩

/-- Compare the chosen equivalence to the one constructed separately in each
normalized tube. The comparison takes place before forgetting support. -/
lemma allTubes (hi : IsSmoothEmbedding T S i) (hc : IsClosed (range i))
    (hr : 0 < D.V.rank) (O : Orientation D.V)
    (metric : SmoothFiberMetric (normalBundle N))
    (A : TubularNeighborhood N) (hA : NormalCompatible N A) (k : ℕ)
    (j : (tubePair i N A).space ⟶ (punctured D.V).space)
    (hj : ∀ z : A.domain, j z = ⟨z.val.proj, D.e z.val.proj z.val.snd⟩)
    (E : localH R (punctured D.V) (output i L N D O) k ≃ₗ[R] localH R (supportPair i) L k)
    (hm : matching i L N D O A j k E) :
    ∀ A' : TubularNeighborhood N, NormalCompatible N A' →
      ∃ j' : (tubePair i N A').space ⟶ (punctured D.V).space,
        (∀ z : A'.domain, j' z = ⟨z.val.proj, D.e z.val.proj z.val.snd⟩) ∧
        matching i L N D O A' j' k E := by
  intro A' hA'
  obtain ⟨E',j',hj',hm'⟩ := singleTube N L D O hc A' k
  have eq := GysinTubeEquality.unique i hi hc N D hr O R L metric A A' hA hA'
    k j j' E E' hj hj' hm hm'
  exact ⟨j',hj',eq.symm ▸ hm'⟩

set_option maxHeartbeats 4000000 in
/-- Use a single coefficient identification in every degree of the chosen
tube, so that its comparison with scalar multiplication applies to the
same family of maps as the comparison between tubes. -/
lemma positiveCase (hi : IsSmoothEmbedding T S i) (hc : IsClosed (range i))
    (hr : 0 < D.V.rank) (O : Orientation D.V)
    (metric : SmoothFiberMetric (normalBundle N))
    (A : TubularNeighborhood N) (hA : NormalCompatible N A) :
    positive i L N D O := by
  obtain ⟨e,he,a,b,ha,hb,hΦ⟩ := normalThom D.V O (input i L N D O) hr
  choose Φ hΦ using hΦ
  obtain ⟨j,hj,ho,hn,η,hη,hp⟩ := tubeCoefficients N L D O A
  let f := normalMap N D A j hj
  have hf (k : ℕ) : IsRestriction f (output i L N D O) k :=
    normalExcision N D (A := A) j hj ho hn (output i L N D O) k
  choose E hE using fun q => transfer f (chartPair N A) (output i L N D O) L η
    (q+D.V.rank) (hf _) (chartExcision N L A hc _) hη
  let G := fun q => (forgetMap (supportPair i) L (q+D.V.rank)).comp
    ((E q).toLinearMap.comp (Φ q).toLinearMap)
  have hG (q : ℕ) (c : Coh (input i L N D O) q)
      (d : cycles R (supportPair i) L (q+D.V.rank))
      (h : E q (Φ q c) = Submodule.Quotient.mk d) :
      ∃ t : Z (X := TopCat.of M) L (q+D.V.rank), t.val.val = d.val.val ∧
        G q c = Submodule.Quotient.mk t := by
    obtain ⟨t,ht,ht'⟩ := forgetRep (supportPair i) L _ d
    exact ⟨t,ht,(congrArg (forgetMap (supportPair i) L _) h).trans ht'⟩
  refine ⟨e,he,a,b,ha,hb,G,?_,?_⟩
  · exact GysinLeftAction.projection T S i hi hc N D hr O R L A hA j hj
      (radialHomotopy N D A j hj) η hη hp b G (fun q => ⟨Φ q,E q,hΦ q,hE q,hG q⟩)
  · intro q
    exact ⟨Φ q,E q,hΦ q,allTubes N L D hi hc hr O metric A hA (q+D.V.rank)
      j hj (E q) ⟨η,hp,hE q⟩,hG q⟩

/-- TOP06-2.6. The embedding supplies the normal bundle, a normalized tube
and a metric, independently of the ring and the local coefficients. -/
theorem gysin : EmbeddingSpec.gysinType.{u,v,w} := by
  intro m n P M _ _ T S i hi hc
  obtain ⟨N,A,hA,⟨metric⟩⟩ := Tubular.tubular T S i hi
  refine ⟨N,⟨A,hA⟩,presentationExists N,?_⟩
  intro R _ L
  exact ⟨zeroCase N L hi hc A,fun D =>
    ⟨presentationRank N D,fun hr O => positiveCase N L D hi hc hr O metric A hA⟩⟩

end JointTopology.EmbeddingGysin
