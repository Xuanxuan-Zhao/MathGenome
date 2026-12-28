import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BThomClass
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BNormalOrder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.ThomLocal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
  P202Specs.SingularChains SmoothManifolds SmoothManifolds.AtlasData
  SmoothManifolds.BundleOperationsData SmoothManifolds.AbstractTubularData
open scoped TensorProduct
attribute [local instance] normalTopology
namespace JointTopology.NormalOrder
open EmbeddingSpec BundleOrientationSpec BOrientationSpec ThomSpec ThomClassSpec
  LocalSystems NormalOrderSpec
universe w

open ExteriorAlgebra in
lemma commute {X : Type w} [AddCommGroup X] [Module ℝ X] (r s : ℕ)
    (ν : ⋀[ℝ]^r X) (τ : ⋀[ℝ]^s X) :
    ν.val * τ.val = ((-1 : ℤˣ) ^ (s*r)) • (τ.val * ν.val) := by
  have a : ν.val ∈ ⋀[ℝ]^r X := ν.property
  have b : τ.val ∈ ⋀[ℝ]^s X := τ.property
  rw [← (Submodule.ext_iff.mp (ιMulti_span_fixedDegree ℝ _))] at a b
  refine Submodule.span_induction₂ (p := fun x y _ _ =>
    x * y = ((-1 : ℤˣ) ^ (s*r)) • (y * x)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ a b
  · rintro x y ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ιMulti_mul_ιMulti_anticomm ℝ u v
  all_goals simp +contextual [add_mul, mul_add]
  all_goals
    intros
    rw [Units.smul_def, Units.smul_def]
    exact smul_comm _ _ _

theorem order : orderType.{w} := by
  intro X _ _ r s ν τ
  rw [map_zsmul]
  change ((-1 : ℤ)^(r*s)) • (τ.val * ν.val) = ν.val * τ.val
  rw [commute r s ν τ, Nat.mul_comm s r, Units.smul_def]
  simp

theorem diagonal : diagonalType.{w} := by
  intro X _ _ _ s hs
  refine ⟨LinearEquiv.neg ℝ, fun v w => neg_sub _ _, ?_, ?_⟩
  · rw [LinearEquiv.coe_det]
    have h : (LinearEquiv.neg ℝ : X ≃ₗ[ℝ] X).toLinearMap =
        (-1 : ℝ) • (1 : X →ₗ[ℝ] X) := by ext; simp
    rw [h, LinearMap.det_smul, hs, map_one, mul_one]
  · rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two s, Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one s with h|h <;> simp [h]

theorem sign : signType.{w} := by
  intro m n d P M _ _ _ T S i hi N hd R _ o c hc k
  let ε : ℤ := (-1)^k
  have inv : ε * ε = 1 := by
    unfold ε
    rw [← mul_pow]
    simp
  let t : P202Specs.ThomClass.Orientation R N d := {
    generator := fun x => ε • o.generator x
    generates := by
      intro x
      have h : Function.Involutive (fun v : relativeCohomology R R
          (P202Specs.ThomClass.fiberPair N x) d => ε • v) := by
        intro v
        simp only [smul_smul, inv, one_smul]
      convert h.bijective.comp (o.generates x) using 1
      funext r
      exact smul_comm _ _ _
    locally_constant := by
      intro p
      obtain ⟨a,U,hU,hp,h,g,hg⟩ := o.locally_constant p
      refine ⟨a,U,hU,hp,h,ε • g,fun q hq => ?_⟩
      exact (map_zsmul ((relativeCohomologyFunctor R R d).map
        (P202Specs.ThomClass.fiberCoordinates N a q (h hq)).op).hom ε g).trans
          (congrArg (ε • ·) (hg q hq)) }
  refine ⟨t,fun _ => rfl,fun b => ?_⟩
  have ht : embedded R N t (ε • c) := by
    intro K hk a p hp ρ hρ h
    dsimp only
    let F := relativeCohomologyFunctor R R d
    let j := normalIn N K a p hp ρ h
    exact (map_zsmul (F.map (j ≫ P202Specs.ThomClass.sliceToAmbient N K p).op).hom ε c).trans
      ((congrArg (ε • ·) (hc K hk a p hp ρ hρ h)).trans
        (map_zsmul (F.map (j ≫ P202Specs.ThomClass.sliceToFiber N K p).op).hom ε (o.generator p)).symm)
  exact ⟨fun hb => (ThomLocal.normalized R hi N hd t).2.unique hb ht, fun h => h.symm ▸ ht⟩

section Representatives
variable {R : Type} [CommRing R] {A : Pair.{w}} {r : ℕ}
  {f : Simplex A.space r → R} {c b : relativeCohomology R R A r}

lemma represents_unique (hc : represents R A r f c) (hb : represents R A r f b) : c = b := by
  obtain ⟨u,hu,vu⟩ := hc
  obtain ⟨v,hv,vv⟩ := hb
  apply (cohomologyQuotientEquiv R (relativeCochains R R A) r).injective
  rw [← hu, ← hv]
  congr 1
  apply Subtype.ext
  apply (quotientCochainsEquiv R R A r).injective
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [Submodule.Quotient.mk_add, map_add, hx, hy]
  | single s t =>
    rw [show Finsupp.single s t = t • Finsupp.single s (1:R) by simp,
      Submodule.Quotient.mk_smul, map_smul, map_smul, vu, vv]

lemma represents_smul (hc : represents R A r f c) (k : ℤ) :
    represents R A r (fun s => k • f s) (k • c) := by
  obtain ⟨u,hu,vu⟩ := hc
  refine ⟨k • u, ?_, fun s => ?_⟩
  · rw [map_zsmul, ← hu]
    rfl
  · change quotientCochainsEquiv R R A r (k • u.val) _ = _
    rw [map_zsmul, LinearMap.smul_apply, vu]

lemma changes_smul {z : relativeCohomology ℤ ℤ A r} (h : changes R A r z c) (k : ℤ) :
    changes R A r (k • z) (k • c) := by
  obtain ⟨g,hz,hc⟩ := h
  refine ⟨_, represents_smul hz k, ?_⟩
  simpa only [zsmul_eq_mul, Int.cast_mul, Int.cast_id] using represents_smul hc k

lemma extension_signed {P M : Type w} [TopologicalSpace P] [TopologicalSpace M]
    (i : C(P,M)) (σ : P → ℤˣ) (a : Z (res i (constLine R M)) 0)
    (ha : ∀ s, a.val.val s = ((σ (Top03Specs.LocalSingular.vertex s 0)).val : R))
    (d : cycles R (supportPair i) (constLine R M) 0)
    (hd : CupCapSpec.restrictAlong (TopCat.ofHom i) (A := constLine R M) d.val.val = a.val.val)
    (b : relativeCohomology R R (P202Specs.ThomClass.ambientPair i) 0)
    (hb : represents R (P202Specs.ThomClass.ambientPair i) 0 d.val.val b) :
    signedPoints R i σ b := by
  obtain ⟨u,hu,hf⟩ := hb
  refine ⟨u,hu,fun p => ?_⟩
  let s := (simplexEquiv (TopCat.of P) 0).symm (ContinuousMap.const _ p)
  rw [hf]
  exact (congrFun hd s).trans (ha s)
end Representatives

open Top03Specs.LocalSingular (vertex)

lemma parallelUnit {m n : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M]
    {T : Manifold m .euclidean P} {S : Manifold n .euclidean M}
    (i : C(P,M)) (N : NormalBundle T S i) (D : Comparison.Presentation (normalBundle N))
    (O : Orientation D.V) (g : ∀ x, H D.V x) (R : Type) [CommRing R]
    (h : ∀ (x y : FundamentalGroupoid P) (p : x ⟶ y),
      (line D.V O R).map p (image D.V O R x.as (g x.as)) = image D.V O R y.as (g y.as)) :
    ∃ a, unitValues i N R D O g a := by
  let L := unitSystem i N R D O
  let v : ∀ x : FundamentalGroupoid P, L.obj x :=
    fun x => (1 : R) ⊗ₜ[R] image D.V O R x.as (g x.as)
  have hv (x y : FundamentalGroupoid P) (p : x ⟶ y) :
      L.map p (v x) = v y :=
    congrArg (fun z : (line D.V O R).obj y => (1 : R) ⊗ₜ[R] z) (h x y p)
  let a : RelativeCochain (absPair (TopCat.of P)) L 0 :=
    ⟨fun s => v ⟨vertex s 0⟩, fun _ hs => (hs (Top03Specs.LocalSingular.initial _)).elim⟩
  refine ⟨⟨a,LinearMap.mem_ker.mpr ?_⟩,fun _ => rfl⟩
  apply Subtype.ext
  funext s
  have ht (j : Fin 2) : (faceTransport L j s).symm (a.val (P202Specs.SingularChains.face j s)) =
      v ⟨vertex s 0⟩ := by
    apply (faceTransport L j s).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (hv _ _ _).symm
  change coboundary L 0 a.val s = 0
  unfold coboundary
  rw [LinearMap.pi_apply, LinearMap.sum_apply]
  change (∑ j : Fin 2, (-1 : ℤ)^j.val • (faceTransport L j s).symm (a.val (face j s))) = 0
  rw [Fin.sum_univ_two]
  simp only [ht]
  simp

theorem units : unitsType.{w} := by
  intro m n P M _ _ T S i N D O g
  constructor
  · intro hg R _
    obtain ⟨e,he⟩ := (BundleOrientation.orientation D.V O g hg).2
    apply parallelUnit
    intro x y p
    have h : O.system.map p (O.fiber x.as (g x.as)) = O.fiber y.as (g y.as) := by
      rw [← he, ← he]
      exact congrArg (fun f => (f : (constLine ℤ P).obj x ⟶ O.system.obj y) (1 : ℤ))
        (e.hom.naturality p).symm
    exact congrArg (BundleOrientation.includeFiber R _) h
  · intro hg
    obtain ⟨e,he⟩ := BundleOrientation.modTwo D.V O
    apply parallelUnit
    intro x y p
    apply (ConcreteCategory.bijective_of_isIso (e.hom.app y)).injective
    rw [he _ _ (hg _)]
    have h := congrArg (fun f => (f : (line D.V O (ZMod 2)).obj x ⟶
      (constLine (ZMod 2) P).obj y) (image D.V O (ZMod 2) x.as (g x.as))) (e.hom.naturality p)
    exact h.trans (he _ _ (hg _))

section ConstantComparison
variable (R : Type) [CommRing R] (A : Pair.{w})
abbrev constantRel (n : ℕ) := RelativeCochain A (constLine R A.space) n

def ordinaryForm (n : ℕ) : constantRel R A n ≃ₗ[R] (relativeCochains R R A).X (n : ℤ) :=
  (((Compare.constants (ModuleCat.of R R) n).2.1 A).2.choose).trans
    (quotientCochainsEquiv R R A n).symm

lemma form_on_chain (n : ℕ) (b : constantRel R A n) (x : P202Specs.SingularChains.Chains R A.space n) :
    quotientCochainsEquiv R R A n (ordinaryForm R A n b) (Submodule.Quotient.mk x) =
    Compare.evaluate A.space (ModuleCat.of R R) n b.val x := by
  unfold ordinaryForm
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact ((Compare.constants (ModuleCat.of R R) n).2.1 A).2.choose_spec b x

lemma form_absolute (n : ℕ) (b : constantRel R A n) :
    ordinaryCochainsEquiv R R A.space n
      ((relativeToAbsolute R R A).f n (ordinaryForm R A n b)) =
    Compare.evaluate A.space (ModuleCat.of R R) n b.val := by
  apply LinearMap.ext
  intro x
  rw [← P202.CohomologyPairs.quotient_identification R R]
  exact form_on_chain R A n b x

lemma form_closed (n : ℕ) (b : cycles R A (constLine R A.space) n) :
    ordinaryForm R A n b.val ∈ ((relativeCochains R R A).sc (n : ℤ)).g.hom.ker := by
  let I := relativeToAbsolute R R A
  let M := ModuleCat.of R R
  apply LinearMap.mem_ker.mpr
  change (relativeCochains R R A).d (n : ℤ) ((ComplexShape.up ℤ).next n) (ordinaryForm R A n b.val) = 0
  rw [(ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel (n : ℤ) ((n+1 : ℕ) : ℤ) from (Nat.cast_succ n).symm)]
  apply (ModuleCat.mono_iff_injective (I.f ((n+1 : ℕ) : ℤ))).mp
    (P202.CohomologyPairs.short_exact R R A _).mono_f
  rw [map_zero, ← ModuleCat.comp_apply, ← I.comm, ModuleCat.comp_apply]
  unfold I
  rw [← (ordinaryCochainsEquiv R R A.space n).symm_apply_apply ((relativeToAbsolute R R A).f n (ordinaryForm R A n b.val)),
    form_absolute]
  apply (ordinaryCochainsEquiv R R A.space (n+1)).injective
  rw [map_zero]
  apply LinearMap.ext
  intro x
  refine (P202.CohomologyPairs.natural_coboundary R R A.space n _ x).trans ?_
  rw [← ((Compare.constants M n).1 A.space).2.2.2]
  have h : LocalSystems.coboundary (constLine R A.space) n b.val.val = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp b.property)
  rw [h, map_zero]

lemma ordinary_class (n : ℕ) (b : cycles R A (constLine R A.space) n) :
    ∃! c, represents R A n b.val.val c := by
  let K := relativeCochains R R A
  let u : (K.sc (n : ℤ)).g.hom.ker := ⟨_,form_closed R A n b⟩
  let e := cohomologyQuotientEquiv R K n
  let c := e.symm (Submodule.Quotient.mk u)
  have h : represents R A n b.val.val c := by
    refine ⟨u,(e.apply_symm_apply _).symm,fun s => ?_⟩
    exact (form_on_chain R A n b.val _).trans
      (((Compare.constants (ModuleCat.of R R) n).1 A.space).2.1 _ _)
  exact ⟨c,h,fun _ h' => represents_unique h' h⟩
end ConstantComparison

lemma signed_extension {P M : Type w} [TopologicalSpace P] [TopologicalSpace M]
    (i : C(P,M)) (R : Type) [CommRing R] (σ : P → ℤˣ)
    (a : Z (res i (constLine R M)) 0)
    (ha : ∀ s, a.val.val s = ((σ (Top03Specs.LocalSingular.vertex s 0)).val : R))
    (he : extension i (constLine R M)) :
    ∃ d : cycles R (supportPair i) (constLine R M) 0,
      CupCapSpec.restrictAlong (TopCat.ofHom i) (A := constLine R M) d.val.val = a.val.val ∧
      ∃! c, represents R (P202Specs.ThomClass.ambientPair i) 0 d.val.val c ∧ signedPoints R i σ c := by
  obtain ⟨_,_,_,h⟩ := he
  obtain ⟨d,hd,_⟩ := h 0 a
  obtain ⟨c,hc,hu⟩ := ordinary_class R (supportPair i) 0 d
  exact ⟨d,hd,c,⟨hc,extension_signed i σ a ha d hd c hc⟩,fun y hy => hu y hy.1⟩

section FiberRestriction
open P202.ThomClass P202Specs.ThomClass
variable {m n : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M]
  {T : AtlasData.SmoothManifold m .euclidean P} {S : AtlasData.SmoothManifold n .euclidean M} {i : P → M}
  (N : NormalBundle T S i) (R : Type) [CommRing R]

lemma product_slices (X : TopCat.{w}) (B : Pair.{w}) {x y : X} (γ : Path x y) (q : ℤ) :
    (relativeCohomologyFunctor R R q).map (secondProductFiberInclusion X B x).op =
      (relativeCohomologyFunctor R R q).map (secondProductFiberInclusion X B y).op := by
  have h : P202Specs.PrismHomotopy.PairHomotopy (secondProductFiberInclusion X B x)
      (secondProductFiberInclusion X B y) :=
    { homotopy := {
        toFun := fun z => (γ z.1,z.2)
        continuous_toFun := (γ.continuous.comp continuous_fst).prodMk continuous_snd
        map_zero_left := fun z => congrArg (fun t => (t,z)) γ.source
        map_one_left := fun z => congrArg (fun t => (t,z)) γ.target }
      preserves := fun _ z => z.property }
  exact (P202.CohomologyPairs.homotopy_invariant R R).2 h q

lemma oriented_restriction (d : ℕ) (c : relativeCohomology R R (P202.ThomClass.normalPair N) d)
    (h : ∀ p, Function.Bijective (fun r : R => r •
      (relativeCohomologyFunctor R R d).map (fiberToNormal N p).op c)) :
    ∃ o : P202Specs.ThomClass.Orientation R N d, ∀ p,
      (relativeCohomologyFunctor R R d).map (fiberToNormal N p).op c = o.generator p := by
  refine ⟨⟨fun p => (relativeCohomologyFunctor R R d).map (fiberToNormal N p).op c,h,?_⟩,fun p => rfl⟩
  intro p
  let := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace T.topologicalManifold
  obtain ⟨a,hp⟩ := (normalBundle N).covers p
  have ho : IsOpen ((normalBundle N).baseSet a) := by
    rw [← (normalBundle N).trivialization_baseSet a]
    exact ((normalBundle N).trivialization a).open_baseSet
  obtain ⟨U,⟨hu,hm,hc⟩,hs⟩ := (isOpen_isPathConnected_basis p).mem_iff.mp (ho.mem_nhds hp)
  let := isPathConnected_iff_pathConnectedSpace.mp hc
  let F := relativeCohomologyFunctor R R d
  let j : normalOverPair N U ⟶ P202.ThomClass.normalPair N :=
    { map := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
      mapsTo := fun _ h => h }
  let B := P202Specs.ThomClass.modelPair.{w} (n-m)
  let b := F.map (normalChartPairIso N a U hs).inv.op (F.map j.op c)
  refine ⟨a,U,hu,hm,hs,F.map (secondProductFiberInclusion (TopCat.of U) B ⟨p,hm⟩).op b,?_⟩
  intro x hx
  let γ : Path (⟨p,hm⟩ : U) ⟨x,hx⟩ := PathConnectedSpace.somePath _ _
  have he : F.map (secondProductFiberInclusion (TopCat.of U) B ⟨p,hm⟩).op =
      F.map (secondProductFiberInclusion (TopCat.of U) B ⟨x,hx⟩).op :=
    product_slices R (TopCat.of U) B γ d
  rw [he]
  refine (normalChart_fiberRestriction R N a U hs x hx d (F.map j.op c)).trans ?_
  change (F.map j.op ≫ F.map (fiberToNormalOver N U x hx).op) c = _
  rw [← F.map_comp, ← op_comp]
  have hf : fiberToNormalOver N U x hx ≫ j = fiberToNormal N x := PairMap.ext _ _ rfl
  rw [hf]

lemma value_repr (A : Pair.{w}) (c : relativeCohomology R R A 0)
    (b : ((relativeCochains R R A).sc 0).g.hom.ker)
    (hb : Submodule.Quotient.mk b = cohomologyQuotientEquiv R (relativeCochains R R A) 0 c)
    (x : A.space) :
    relativeZeroValue R R A c x =
      quotientCochainsEquiv R R A 0 b.val
        (Submodule.Quotient.mk (Finsupp.single (constantSimplex A.space x 0) 1)) := by
  let K := relativeCochains R R A
  let z := (K.sc 0).moduleCatCyclesIso.inv b
  have hz : K.homologyπ 0 z = c := by
    refine (ConcreteCategory.congr_hom (K.sc 0).moduleCatCyclesIso_inv_π b).trans ?_
    change (cohomologyQuotientEquiv R K 0).symm (Submodule.Quotient.mk b) = c
    rw [hb]
    exact LinearEquiv.symm_apply_apply _ _
  have hv : relativeZeroCochain R R A c = b.val := by
    rw [← hz]
    change K.iCycles 0 ((K.isoHomologyπ (-1) 0 (by simp) _).inv (K.homologyπ 0 z)) = _
    have he := ConcreteCategory.congr_hom
      (K.isoHomologyπ_hom_inv_id (-1) 0 (by simp)
        (((P202.CohomologyPairs.negative R R).2 A (-1) (by decide)).1.eq_of_src _ _)) z
    change (K.isoHomologyπ (-1) 0 (by simp) _).inv (K.homologyπ 0 z) = z at he
    rw [he]
    exact ConcreteCategory.congr_hom (K.sc 0).moduleCatCyclesIso_inv_iCycles b
  unfold relativeZeroValue relativeZeroCocycle
  rw [hv,P202.CohomologyPairs.quotient_identification]
  rfl

lemma value_smul (A : Pair.{w}) (c : relativeCohomology R R A 0) (x : A.space) (r : R) :
    relativeZeroValue R R A (r • c) x = r * relativeZeroValue R R A c x := by
  unfold relativeZeroValue relativeZeroCocycle
  rw [show relativeZeroCochain R R A (r • c) = r • relativeZeroCochain R R A c from
    map_smul (relativeZeroCochain R R A).hom r c]
  rfl

lemma zero_generator (hr : n-m = 0) (p : P) (u : ℤˣ)
    (c : relativeCohomology R R (ambientPair i) 0)
    (hc : relativeZeroValue R R (ambientPair i) c (i p) = (u.val : R)) :
    Function.Bijective (fun r : R =>
      r • (relativeCohomologyFunctor R R 0).map (fiberToAmbientRankZero N hr p).op c) := by
  let A := P202Specs.ThomClass.fiberPair N p
  let e := (relativeCohomologyFunctor R R 0).map (fiberToAmbientRankZero N hr p).op c
  let v := Units.map (Int.castRingHom R).toMonoidHom u
  have hv (r : R) (x : A.space) : relativeZeroValue R R A (r • e) x = r * v.val := by
    rw [value_smul, relativeZeroValue_natural]
    exact congrArg (r * ·) hc
  constructor
  · intro a b h
    exact v.isUnit.mul_left_inj.mp ((hv a (fiberOrigin N p)).symm.trans
      ((congrArg (fun y => relativeZeroValue R R A y (fiberOrigin N p)) h).trans
        (hv b (fiberOrigin N p))))
  · intro y
    refine ⟨relativeZeroValue R R A y (fiberOrigin N p) * ↑v⁻¹, ?_⟩
    apply relativeZeroValue_ext
    intro x
    rw [hv, mul_assoc, (show (↑v⁻¹ : R) * v.val = 1 from v.inv_val), mul_one, fiber_eq_origin_of_rank_zero N hr p x]

lemma fiber_orientation [CompactSpace P] (hi : MapClassData.IsSmoothEmbedding T S i)
    (K : TubularNeighborhood N) (hk : NormalCompatible N K)
    (d : ℕ) (c : relativeCohomology R R (ambientPair i) d)
    (g : ∀ p, relativeCohomology R R (P202Specs.ThomClass.fiberPair N p) d)
    (hg : ∀ p, Function.Bijective (fun r : R => r • g p))
    (hs : ∀ p, (relativeCohomologyFunctor R R d).map (sliceToAmbient N K p).op c =
      (relativeCohomologyFunctor R R d).map (sliceToFiber N K p).op (g p)) :
    ∃ o : P202Specs.ThomClass.Orientation R N d, (∀ p, o.generator p = g p) ∧ HasFiberValues R o c := by
  let F := relativeCohomologyFunctor R R d
  let u := ambientNormalCohomologyEquiv hi N K R d c
  have h (p : P) : F.map (fiberToNormal N p).op u = g p := by
    have := sliceToFiber_isIso N K p R d
    apply (ConcreteCategory.bijective_of_isIso (F.map (sliceToFiber N K p).op)).injective
    exact (ambientNormalCohomologyEquiv_restrict hi N K R d p c).symm.trans (hs p)
  obtain ⟨o,ho⟩ := oriented_restriction N R d u (fun p => by
    change Function.Bijective (fun r : R => r • F.map (fiberToNormal N p).op u)
    rw [h]
    exact hg p)
  have eq (p) := (ho p).symm.trans (h p)
  refine ⟨o,eq,hasFiberValues_of_one_normalized R hi N d o c K hk ?_⟩
  intro p
  rw [eq]
  exact hs p

lemma zero_orientation [CompactSpace P] (hi : MapClassData.IsSmoothEmbedding T S i)
    (hr : n-m = 0) (σ : P → ℤˣ) (c : relativeCohomology R R (ambientPair i) 0)
    (h : ∀ p, relativeZeroValue R R (ambientPair i) c (i p) = ((σ p).val : R)) :
    ∃ o : P202Specs.ThomClass.Orientation R N 0, HasFiberValues R o c := by
  obtain ⟨K,hk⟩ := normalized_tubular_exists hi N
  let F := relativeCohomologyFunctor R R 0
  let g := fun p => F.map (fiberToAmbientRankZero N hr p).op c
  have hs (p) : F.map (sliceToAmbient N K p).op c = F.map (sliceToFiber N K p).op (g p) := by
    rw [← sliceToAmbient_factor_rank_zero N hr K p, op_comp, F.map_comp]
    rfl
  obtain ⟨o,_,ho⟩ := fiber_orientation N R hi K hk 0 c g
    (fun p => zero_generator N R hr p (σ p) c (h p)) hs
  exact ⟨o,ho⟩
end FiberRestriction

open P202.ThomClass in
lemma point_local (R : Type) [CommRing R] (A : Pair.{w}) [LocallyPathConnectedSpace A.space]
    (c : relativeCohomology R R A 0) : IsLocallyConstant (relativeZeroValue R R A c) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  obtain ⟨U,⟨ho,hm,hp⟩,_⟩ := (isOpen_isPathConnected_basis p).mem_iff.mp
    (Filter.univ_mem : Set.univ ∈ nhds p)
  refine ⟨U,ho,hm,?_⟩
  intro x hx
  obtain ⟨γ,_⟩ := hp.joinedIn x hx p hm
  have h : P202Specs.PrismHomotopy.PairHomotopy (pointToPair A x) (pointToPair A p) :=
    { homotopy := {
        toFun := fun z => γ z.1
        continuous_toFun := γ.continuous.comp continuous_fst
        map_zero_left := fun _ => γ.source
        map_one_left := fun _ => γ.target }
      preserves := fun _ z => False.elim z.property }
  have e := (P202.CohomologyPairs.homotopy_invariant R R).2 h 0
  exact (relativeZeroValue_natural R R (pointToPair A x) c PUnit.unit).symm.trans
    ((congrArg (fun k => relativeZeroValue R R pointPair k PUnit.unit)
      (ConcreteCategory.congr_hom e c)).trans
        (relativeZeroValue_natural R R (pointToPair A p) c PUnit.unit))

open P202.ThomClass in
lemma local_zero_cycle (R : Type) [CommRing R] (A : Pair.{w}) (b : LocallyConstant A.space R)
    (hb : ∀ x ∈ A.subspace, b x = 0) :
    ∃ d : cycles R A (constLine R A.space) 0, ∀ s, d.val.val s = b (vertex s 0) := by
  let L := constLine R A.space
  let a : RelativeCochain A L 0 :=
    ⟨fun s => b (vertex s 0), fun s hs => hb _ (hs (Top03Specs.LocalSingular.initial _))⟩
  refine ⟨⟨a,LinearMap.mem_ker.mpr ?_⟩,fun s => rfl⟩
  apply Subtype.ext
  funext s
  change LocalSystems.coboundary L 0 a.val s = 0
  rw [Compare.coboundary_eval, Fin.sum_univ_two]
  have h := b.isLocallyConstant.comp_continuous (simplexEquiv A.space 1 s).continuous
  have e := h.apply_eq_of_preconnectedSpace
    (faceInclusion (0 : Fin 2) (Convexity.StdSimplex.single 0))
    (faceInclusion (1 : Fin 2) (Convexity.StdSimplex.single 0))
  have ee : b (vertex (face 0 s) 0) = b (vertex (face 1 s) 0) := by
    change b (simplexEquiv A.space 0 (face 0 s) _) = b (simplexEquiv A.space 0 (face 1 s) _)
    rw [P202.SingularChains.simplexEquiv_face, P202.SingularChains.simplexEquiv_face]
    exact e
  change (-1 : ℤ)^0 • b (vertex (face 0 s) 0) + (-1 : ℤ)^1 • b (vertex (face 1 s) 0) = 0
  simp [ee]

open P202.ThomClass P202Specs.ThomClass in
theorem zero : NormalOrderSpec.zeroType.{w} := by
  intro m n P M _ _ _ T S i hi hr N R _ σ a ha
  let := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace T.topologicalManifold
  let A := absPair (TopCat.of P)
  obtain ⟨c,⟨u,hu,hf⟩,_⟩ := ordinary_class R A 0 a
  have hv (x : P) : relativeZeroValue R R A c x = ((σ x).val : R) := by
    refine (value_repr R A c u hu x).trans ?_
    exact (hf (constantSimplex A.space x 0)).trans (ha _)
  let b : LocallyConstant P R := ⟨relativeZeroValue R R A c,point_local R A c⟩
  obtain ⟨K,_⟩ := normalized_tubular_exists hi N
  obtain ⟨g,hg,hg0⟩ := exists_locallyConstant_extension_rank_zero hi N hr K b
  obtain ⟨d,hd⟩ := local_zero_cycle R (supportPair i) g hg0
  have hd' : CupCapSpec.restrictAlong (TopCat.ofHom i) (A := constLine R M) d.val.val = a.val.val := by
    funext s
    exact (hd (Top03Specs.LocalSingular.postcompose (TopCat.ofHom i) s)).trans
      ((hg (vertex s 0)).trans ((hv _).trans (ha s).symm))
  obtain ⟨y,hy,_⟩ := ordinary_class R (supportPair i) 0 d
  have hs := extension_signed i σ a ha d hd' y hy
  have hv' : ∀ p, relativeZeroValue R R (ambientPair i) y (i p) = ((σ p).val : R) := by
    obtain ⟨v,he,hh⟩ := hs
    exact fun p => (value_repr R _ y v he _).trans (hh p)
  obtain ⟨o,ho⟩ := zero_orientation N R hi hr σ y hv'
  exact ⟨d,hd',o,y,hy,hs,(ThomLocal.disk R N o y).mp ho⟩

namespace Scalar
open LocalSystems
variable (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    (A : Pair.{w})
abbrev C := relativeCochains R M A
abbrev Forms (n : ℕ) := RelativeCochain A (constant A.space (ModuleCat.of R M)) n

def decode (n : ℕ) : (C R M A).X (n : ℤ) ≃ₗ[R] Forms R M A n :=
  (quotientCochainsEquiv R M A n).trans
    ((Compare.constants (ModuleCat.of R M) n).2.1 A).2.choose.symm

lemma dec_chain (n : ℕ) (b : (C R M A).X (n : ℤ))
    (x : P202Specs.SingularChains.Chains R A.space n) :
    Compare.evaluate A.space (ModuleCat.of R M) n (decode R M A n b).val x =
      quotientCochainsEquiv R M A n b (Submodule.Quotient.mk x) := by
  rw [← ((Compare.constants (ModuleCat.of R M) n).2.1 A).2.choose_spec]
  unfold decode
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

lemma dec_single (n : ℕ) (b : (C R M A).X (n : ℤ)) (s : Simplex A.space n) :
    (decode R M A n b).val s = quotientCochainsEquiv R M A n b
      (Submodule.Quotient.mk (Finsupp.single s 1)) :=
  (((Compare.constants (ModuleCat.of R M) n).1 A.space).2.1 _ _).symm.trans
    (dec_chain R M A n b _)

lemma dec_abs (n : ℕ) (b : (C R M A).X (n : ℤ)) :
    ordinaryCochainsEquiv R M A.space n ((relativeToAbsolute R M A).f n b) =
      Compare.evaluate A.space (ModuleCat.of R M) n (decode R M A n b).val := by
  apply LinearMap.ext
  intro x
  rw [dec_chain, P202.CohomologyPairs.quotient_identification]

lemma dec_d (n : ℕ) (b : (C R M A).X (n : ℤ)) (s : Simplex A.space (n+1)) :
    (decode R M A (n+1) ((C R M A).d n (n+1 : ℕ) b)).val s =
      ∑ j : Fin (n+2), (-1 : ℤ)^j.val • (show M from (decode R M A n b).val (face j s)) := by
  let L := ModuleCat.of R M
  rw [dec_single, P202.CohomologyPairs.quotient_identification, ← ModuleCat.comp_apply,
    ← (relativeToAbsolute R M A).comm, ModuleCat.comp_apply]
  rw [← (ordinaryCochainsEquiv R M A.space n).symm_apply_apply ((relativeToAbsolute R M A).f n b),
    dec_abs, P202.CohomologyPairs.natural_coboundary, ← ((Compare.constants L n).1 A.space).2.2.2,
    ((Compare.constants L (n+1)).1 A.space).2.1, Compare.coboundary_eval]
  rfl

variable {R M} {S N : Type} [CommRing S] [AddCommGroup N] [Module S N]
variable (S) (f : M →+ N)

def send (n : ℕ) : (C R M A).X (n : ℤ) →+ (C S N A).X (n : ℤ) where
  toFun b := (decode S N A n).symm ⟨fun s => f ((decode R M A n b).val s),
    fun s hs => (congrArg f ((decode R M A n b).property s hs)).trans (map_zero f)⟩
  map_zero' := by
    apply (decode S N A n).injective
    simp only [LinearEquiv.apply_symm_apply, map_zero]
    exact Subtype.ext (funext fun _ => map_zero f)
  map_add' x y := by
    apply (decode S N A n).injective
    simp only [LinearEquiv.apply_symm_apply, map_add]
    exact Subtype.ext (funext fun _ => map_add f _ _)

lemma sent (n : ℕ) (b : (C R M A).X (n : ℤ)) (s : Simplex A.space n) :
    (decode S N A n (send (R := R) A S f n b)).val s = f ((decode R M A n b).val s) := by
  simp only [send, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearEquiv.apply_symm_apply]

lemma send_d (n : ℕ) (b : (C R M A).X (n : ℤ)) :
    (C S N A).d n (n+1 : ℕ) (send (R := R) A S f n b) =
      send (R := R) A S f (n+1) ((C R M A).d n (n+1 : ℕ) b) := by
  apply (decode S N A (n+1)).injective
  apply Subtype.ext
  funext s
  simp only [dec_d, sent, map_sum, map_zsmul]

abbrev Zc (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (A : Pair.{w}) (n : ℕ) :=
  ((C R M A).sc (n : ℤ)).g.hom.ker

def sendZ (n : ℕ) : Zc R M A n →+ Zc S N A n where
  toFun b := ⟨send (R := R) A S f n b.val, by
    apply LinearMap.mem_ker.mpr
    have hb := LinearMap.mem_ker.mp b.property
    change (C R M A).d n ((ComplexShape.up ℤ).next n) b.val = 0 at hb
    change (C S N A).d n ((ComplexShape.up ℤ).next n) _ = 0
    rw [(ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel (n : ℤ) ((n+1 : ℕ) : ℤ) from
      (Nat.cast_succ n).symm)] at hb ⊢
    rw [send_d,hb,map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

lemma boundaries (n : ℕ) (a : Zc R M A n)
    (ha : a ∈ ((C R M A).sc (n : ℤ)).moduleCatToCycles.range) :
    sendZ (R := R) A S f n a ∈ ((C S N A).sc (n : ℤ)).moduleCatToCycles.range := by
  obtain ⟨b,hb⟩ := ha
  have h : (C R M A).d ((ComplexShape.up ℤ).prev n) n b = a.val := congrArg Subtype.val hb
  suffices ∃ y, (C S N A).d ((ComplexShape.up ℤ).prev n) n y = send (R := R) A S f n a.val by
    obtain ⟨y,hy⟩ := this
    exact ⟨y,Subtype.ext hy⟩
  clear hb
  change (C R M A).X ((ComplexShape.up ℤ).prev n) at b
  cases n with
  | zero =>
    have he : (ComplexShape.up ℤ).prev 0 = -1 := (ComplexShape.up ℤ).prev_eq' (by
      change (-1 : ℤ)+1 = 0
      decide)
    have hz : (ComplexShape.up ℤ).prev (↑(0 : ℕ)) < 0 := by rw [Nat.cast_zero,he]; decide
    have := ModuleCat.subsingleton_of_isZero (((P202.CohomologyPairs.negative R M).2 A _ hz).1)
    refine ⟨0,?_⟩
    rw [← h, show b = 0 from Subsingleton.elim _ _, map_zero, map_zero, map_zero]
  | succ n =>
    have he := (ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (n : ℤ)
      ((n+1 : ℕ) : ℤ) from (Nat.cast_succ n).symm)
    revert b
    rw [he]
    intro b h
    exact ⟨send (R := R) A S f n b, (send_d A S f n b).trans (congrArg _ h)⟩

def cls (n : ℕ) (a : Zc R M A n) : relativeCohomology R M A n :=
  (cohomologyQuotientEquiv R (C R M A) n).symm (Submodule.Quotient.mk a)

lemma cls_surj (n : ℕ) : Function.Surjective (cls (R := R) (M := M) A n) := by
  intro c
  obtain ⟨a,h⟩ := Submodule.Quotient.mk_surjective _ (cohomologyQuotientEquiv R (C R M A) n c)
  exact ⟨a,by unfold cls; rw [h, LinearEquiv.symm_apply_apply]⟩

lemma respects (n : ℕ) {a b : Zc R M A n} (h : cls A n a = cls A n b) :
    cls A n (sendZ A S f n a) = cls A n (sendZ A S f n b) := by
  unfold cls at *
  apply congrArg
  apply (Submodule.Quotient.eq _).mpr
  rw [← map_sub]
  exact boundaries A S f n _ ((Submodule.Quotient.eq _).mp
    ((cohomologyQuotientEquiv R (C R M A) n).symm.injective h))

def change (n : ℕ) (c : relativeCohomology R M A n) : relativeCohomology S N A n :=
  cls A n (sendZ A S f n ((cls_surj A n) c).choose)

lemma change_cls (n : ℕ) (a : Zc R M A n) :
    change A S f n (cls A n a) = cls A n (sendZ A S f n a) :=
  respects A S f n ((cls_surj A n) _).choose_spec

lemma cls_eq (n : ℕ) (a : Zc R M A n) :
    cls A n a = (C R M A).homologyπ n (((C R M A).sc n).moduleCatCyclesIso.inv a) :=
  (ConcreteCategory.congr_hom ((C R M A).sc n).moduleCatCyclesIso_inv_π a).symm

def pullZ {B : Pair.{w}} (j : B ⟶ A) (n : ℕ) (a : Zc R M A n) : Zc R M B n := by
  let F := (relativeCochainFunctor R M).map j.op
  refine ⟨F.f n a.val, ?_⟩
  change (C R M B).d n _ (F.f n a.val) = 0
  rw [← ModuleCat.comp_apply,F.comm,ModuleCat.comp_apply]
  exact (congrArg (F.f _) (LinearMap.mem_ker.mp a.property)).trans (map_zero _)

lemma pull_cls {B : Pair.{w}} (j : B ⟶ A) (n : ℕ) (a : Zc R M A n) :
    (relativeCohomologyFunctor R M n).map j.op (cls A n a) = cls B n (pullZ A j n a) := by
  let F := (relativeCochainFunctor R M).map j.op
  change HomologicalComplex.homologyMap F _ _ = _
  rw [cls_eq,cls_eq,← ModuleCat.comp_apply,HomologicalComplex.homologyπ_naturality,
    ModuleCat.comp_apply]
  congr 1
  apply (ModuleCat.mono_iff_injective ((C R M B).iCycles n)).mp inferInstance
  rw [← ModuleCat.comp_apply,HomologicalComplex.cyclesMap_i,ModuleCat.comp_apply]
  exact (congrArg (F.f n) (ConcreteCategory.congr_hom
    ((C R M A).sc n).moduleCatCyclesIso_inv_iCycles a)).trans
    (ConcreteCategory.congr_hom ((C R M B).sc n).moduleCatCyclesIso_inv_iCycles (pullZ A j n a)).symm

open HomologicalComplex
open Top03Specs.LocalSingular (postcompose) in
lemma dec_pull {B : Pair.{w}} (j : B ⟶ A) (n : ℕ) (a : Zc R M A n) (s : Simplex B.space n) :
    (decode R M B n (pullZ A j n a).val).val s =
      (decode R M A n a.val).val (postcompose j.map s) := by
  rw [dec_single,dec_single,P202.CohomologyPairs.quotient_identification,
    P202.CohomologyPairs.quotient_identification]
  let x := Finsupp.single s (1 : R)
  let p := P202Specs.RelativeSingularChains.projection (ordinaryFunctor R R)
  let u := (ordinaryNonnegativeIso R R B.space n).inv
  let v := (ordinaryNonnegativeIso R R A.space n).inv
  let J := relativeMap (ordinaryFunctor R R) j
  have h : u ≫ (p B).f n ≫ J.f n = (chainMap R R j.map).f n ≫ v ≫ (p A).f n := by
    unfold J p u v
    rw [← HomologicalComplex.comp_f, projection_map, HomologicalComplex.comp_f]
    change _ ≫ (extendMap (chainMap R R j.map) (degreeEmbedding 0)).f _ ≫ _ = _
    rw [extendMap_f _ _ (show (degreeEmbedding 0).f n = (n : ℤ) by
      change (0 : ℤ) + n = n; omega)]
    simp [ordinaryNonnegativeIso]
  have he : J.f n ((p B).f n (u x)) = (p A).f n (v (Finsupp.mapDomain (postcompose j.map) x)) :=
    ConcreteCategory.congr_hom h x
  unfold x at he
  rw [Finsupp.mapDomain_single] at he
  exact congrArg (show (ordinary R R A).X n →ₗ[R] M from a.val) he

lemma change_pull {B : Pair.{w}} (j : B ⟶ A) (n : ℕ) (c : relativeCohomology R M A n) :
    change B S f n ((relativeCohomologyFunctor R M n).map j.op c) =
      (relativeCohomologyFunctor S N n).map j.op (change A S f n c) := by
  obtain ⟨a,rfl⟩ := cls_surj A n c
  rw [pull_cls,change_cls,change_cls,pull_cls]
  apply congrArg
  apply Subtype.ext
  apply (decode S N B n).injective
  apply Subtype.ext
  funext s
  rw [dec_pull]
  change (decode S N B n (send (R := R) B S f n _)).val s =
    (decode S N A n (send (R := R) A S f n _)).val _
  rw [sent, sent, dec_pull]
end Scalar
namespace Scalar

section Eval
attribute [-instance] AddCommGroup.toIntModule
variable {M N : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
  (A : Pair.{w}) (f : M →+ N)

lemma sent_value (n : ℕ) (a : Zc ℤ M A n) (y : (ordinary ℤ ℤ A).X (n : ℤ)) :
    (show (ordinary ℤ ℤ A).X (n : ℤ) →ₗ[ℤ] N from (sendZ A ℤ f n a).val) y =
      f ((show (ordinary ℤ ℤ A).X (n : ℤ) →ₗ[ℤ] M from a.val) y) := by
  let v := (sendZ A ℤ f n a).val
  let E := coords A n
  have h (x : P202Specs.SingularChains.Chains ℤ A.space n) :
      quotientCochainsEquiv ℤ N A n v (Submodule.Quotient.mk x) =
      f (quotientCochainsEquiv ℤ M A n a.val (Submodule.Quotient.mk x)) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [Submodule.Quotient.mk_add,map_add,hx,hy]
    | single s t =>
      rw [show Finsupp.single s t = t • Finsupp.single s (1:ℤ) by simp,
        Submodule.Quotient.mk_smul,map_zsmul,map_zsmul,← dec_single,← dec_single]
      exact (congrArg (t • ·) (sent A ℤ f n a.val s)).trans (map_zsmul f _ _).symm
  obtain ⟨x,hx⟩ := Submodule.Quotient.mk_surjective _ (E y)
  specialize h x
  rw [hx] at h
  change (show (ordinary ℤ ℤ A).X (n : ℤ) →ₗ[ℤ] N from v) (E.symm (E y)) =
    f ((show (ordinary ℤ ℤ A).X (n : ℤ) →ₗ[ℤ] M from a.val) (E.symm (E y))) at h
  rw [E.symm_apply_apply] at h
  exact h

lemma eval_change (n : ℕ) (c : relativeCohomology ℤ M A n) (z : relativeHomology ℤ ℤ A n) :
    JointTopology.Chains.relativePairing_value ℤ N A n (change A ℤ f n c) z =
      f (JointTopology.Chains.relativePairing_value ℤ M A n c z) := by
  let K := ordinary ℤ ℤ A
  obtain ⟨a,rfl⟩ := cls_surj A n c
  obtain ⟨b,hb⟩ := Submodule.Quotient.mk_surjective _
    ((K.sc (n : ℤ)).moduleCatHomologyIso.toLinearEquiv z)
  have hz : z = cycleValue K n b :=
    ((K.sc (n : ℤ)).moduleCatHomologyIso.toLinearEquiv.eq_symm_apply.mpr hb.symm)
  rw [hz,change_cls]
  exact (P202.UniversalCoefficientsCohomology.evaluation_formula ℤ N K n (sendZ A ℤ f n a) b).trans
    ((sent_value A f n a b.val).trans
      (congrArg f (P202.UniversalCoefficientsCohomology.evaluation_formula ℤ M K n a b)).symm)
end Eval
section

variable {R M : Type} [CommRing R]
  [AddCommGroup M] [Module R M]
  (A : Pair.{w})
variable (S : Type) [CommRing S] {N : Type} [AddCommGroup N] [Module S N] (f : M →+ N)

lemma change_inverse (n : ℕ) (c : relativeCohomology R M A n) (g : N →+ M)
    (hg : Function.LeftInverse g f) :
    change A R g n (change A S f n c) = c := by
  obtain ⟨a,rfl⟩ := cls_surj A n c
  rw [change_cls,change_cls]
  apply congrArg
  apply Subtype.ext
  apply (decode R M A n).injective
  apply Subtype.ext
  funext s
  change (decode R M A n (send (R := S) A R g n (send (R := R) A S f n a.val))).val s = _
  rw [sent,sent,hg _]

lemma change_zero (n : ℕ) :
    change A S f n (0 : relativeCohomology R M A n) = 0 := by
  have h (T : Type) [CommRing T] (V : Type) [AddCommGroup V] [Module T V] :
      cls A n (0 : Zc T V A n) = 0 := by
    exact map_zero (cohomologyQuotientEquiv T (C T V A) n).symm
  rw [← h R M,change_cls,map_zero,h]

lemma change_comp (n : ℕ) {T W : Type} [CommRing T] [AddCommGroup W] [Module T W]
    (g : N →+ W) (c : relativeCohomology R M A n) :
    change A T g n (change A S f n c) = change A T (g.comp f) n c := by
  obtain ⟨a,rfl⟩ := cls_surj A n c
  rw [change_cls,change_cls,change_cls]
  apply congrArg
  apply Subtype.ext
  apply (decode T W A n).injective
  apply Subtype.ext
  funext s
  change (decode T W A n (send (R := S) A T g n (send (R := R) A S f n a.val))).val s =
    (decode T W A n (send (R := R) A T (g.comp f) n a.val)).val s
  rw [sent,sent,sent]
  rfl

lemma changes_iff (n : ℕ) (c : relativeCohomology ℤ ℤ A n) (b : relativeCohomology S S A n) :
    NormalOrderSpec.changes S A n c b ↔ change A S (Int.castRingHom S).toAddMonoidHom n c = b := by
  let h := (Int.castRingHom S).toAddMonoidHom
  constructor
  · rintro ⟨u,⟨a,ha,hf⟩,hb⟩
    have eq : c = cls A n a := by unfold cls; rw [ha]; exact (LinearEquiv.symm_apply_apply _ _).symm
    rw [eq,change_cls]
    refine represents_unique ?_ hb
    refine ⟨sendZ A S h n a, (LinearEquiv.apply_symm_apply _ _).symm,fun s => ?_⟩
    dsimp only
    rw [← dec_single, ← hf, ← dec_single]
    exact sent A S h n a.val s
  · rintro rfl
    obtain ⟨a,rfl⟩ := cls_surj A n c
    rw [change_cls]
    refine ⟨(decode ℤ ℤ A n a.val).val,⟨a,(LinearEquiv.apply_symm_apply _ _).symm,fun s =>
      (dec_single ℤ ℤ A n a.val s).symm⟩,sendZ A S h n a,(LinearEquiv.apply_symm_apply _ _).symm,?_⟩
    intro s
    rw [← dec_single]
    exact sent A S h n a.val s
end

section RationalFiber
open P202Specs.ThomClass
open P202.Cohomology.RealProjectiveRing.ModTwoOrientation (modelZeroDiskIso)

def modelHom (R : Type) [CommRing R] (d : ℕ) :
    relativeHomology R R (modelPair.{w} d) (d : ℤ) ≃ₗ[R] R := by
  cases d with
  | zero =>
    let e := (relativeHomologyFunctor R R 0).mapIso modelZeroDiskIso.{w}
    exact e.toLinearEquiv.trans (Classical.choice
      ((P202.Homology.DiskBridge.referenceDiskHomology R R 0 0).1 rfl))
  | succ k =>
    exact (P202.ThomClass.modelHomologySelfIso R k).toLinearEquiv.trans ULift.moduleEquiv

def ratCoordinate (d : ℕ) :
    relativeCohomology ℚ ℚ (modelPair.{w} d) (d : ℤ) ≃ₗ[ℚ] ℚ := by
  let j := P202Specs.UniversalCoefficients.evaluation ℚ ℚ
    (ordinary ℚ ℚ (modelPair.{w} d)) (d : ℤ)
  let e := LinearEquiv.ofBijective j (P202.UniversalCoefficients.evaluation_bijective ℚ
    (ordinary ℚ ℚ (modelPair.{w} d)) (d : ℤ))
  exact e.trans ((LinearEquiv.arrowCongr (modelHom ℚ d)
    (LinearEquiv.refl ℚ ℚ)).trans (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ))

lemma rat_generator (A : Pair.{w}) (d : ℕ)
    (e : relativeHomology ℤ ℤ A d ≃ₗ[ℤ] ℤ)
    (l : relativeCohomology ℚ ℚ A d ≃ₗ[ℚ] ℚ)
    (a : relativeCohomology ℤ ℤ A d) (ha : P202Specs.LocalOrientation.IsGenerator ℤ a) :
    Function.Bijective (fun r : ℚ => r • change A ℚ (Int.castRingHom ℚ).toAddMonoidHom d a) := by
  let f := (Int.castRingHom ℚ).toAddMonoidHom
  let z := e.symm 1
  let t := change A ℚ f d a
  have hn : t ≠ 0 := by
    intro ht
    have h0 : change A ℤ f d a = 0 := by
      have h := change_comp A ℚ f d (T := ℤ) (AddMonoidHom.id ℚ) a
      change change A ℤ (AddMonoidHom.id ℚ) d t = change A ℤ f d a at h
      rw [ht, change_zero] at h
      exact h.symm
    let ev := JointTopology.Chains.relativePairing_value ℤ ℤ A d
    have hx : ev a z = 0 := by
      have h := eval_change A f d a z
      rw [h0, map_zero, LinearMap.zero_apply] at h
      exact Int.cast_injective (α := ℚ) (h.symm.trans (Int.cast_zero (R := ℚ)).symm)
    obtain ⟨_,_,_,_,surj,_⟩ := (P202.UniversalCoefficientsCohomology.all_degrees ℤ ℤ).2 A d
    obtain ⟨b,hb⟩ := surj e.toLinearMap
    obtain ⟨r,hr⟩ := ha.2 b
    have h1 : ev b z = 1 := (DFunLike.congr_fun hb z).trans (e.apply_symm_apply 1)
    rw [← hr, ev.map_smul] at h1
    change r • ev a z = (1 : ℤ) at h1
    rw [hx,smul_zero] at h1
    exact zero_ne_one h1
  have hl : l t ≠ 0 := fun h => hn (l.injective (h.trans (map_zero l).symm))
  have hj : Function.Bijective (fun r : ℚ => r * l t) :=
    ⟨fun _ _ h => mul_right_cancel₀ hl h, fun y => ⟨y / l t,div_mul_cancel₀ y hl⟩⟩
  have H : (fun r : ℚ => r • t) = l.symm ∘ (fun r : ℚ => r * l t) := by
    funext r
    apply l.injective
    rw [Function.comp_apply,l.apply_symm_apply,map_smul,smul_eq_mul]
  rw [show (fun r : ℚ => r • change A ℚ f d a) = _ from H]
  exact l.symm.bijective.comp hj
end RationalFiber

section
open P202Specs.ThomClass
variable {m n : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M]
  {T : AtlasData.SmoothManifold m .euclidean P} {S : AtlasData.SmoothManifold n .euclidean M}
  {i : P → M}

lemma fiber_rat_gen (N : NormalBundle T S i) (p : P) (d : ℕ) (hd : d = n-m)
    (a : relativeCohomology ℤ ℤ (P202Specs.ThomClass.fiberPair N p) d)
    (ha : P202Specs.LocalOrientation.IsGenerator ℤ a) :
    Function.Bijective (fun r : ℚ =>
      r • change _ ℚ (Int.castRingHom ℚ).toAddMonoidHom d a) := by
  subst d
  obtain ⟨j,hj⟩ := (normalBundle N).covers p
  let E := P202.ThomClass.fiberCoordinatesIso N j p hj
  let e := ((relativeHomologyFunctor ℤ ℤ ((n-m : ℕ) : ℤ)).mapIso E).toLinearEquiv
  let l := ((relativeCohomologyFunctor ℚ ℚ ((n-m : ℕ) : ℤ)).mapIso E.op).toLinearEquiv
  exact rat_generator _ _ (e.trans (modelHom ℤ _)) (l.symm.trans (ratCoordinate _)) a ha
end
end Scalar

open P202Specs.ThomClass Scalar in
theorem rational : NormalOrderSpec.rationalType.{w} := by
  intro m n d P M _ _ _ T S i hi N hd o c hc
  let f := (Int.castRingHom ℚ).toAddMonoidHom
  let y := Scalar.change (ambientPair i) ℚ f d c
  let g := fun p => Scalar.change (P202Specs.ThomClass.fiberPair N p) ℚ f d (o.generator p)
  obtain ⟨K,hk⟩ := P202.ThomClass.normalized_tubular_exists hi N
  have hs (p : P) : (relativeCohomologyFunctor ℚ ℚ d).map (sliceToAmbient N K p).op y =
      (relativeCohomologyFunctor ℚ ℚ d).map (sliceToFiber N K p).op (g p) := by
    unfold y g
    rw [← change_pull,← change_pull, (ThomLocal.disk ℤ N o c).mpr hc K hk p]
  obtain ⟨t,ht,hy⟩ := fiber_orientation N ℚ hi K hk d y g
    (fun p => fiber_rat_gen N p d (hd p) _ (o.generates p)) hs
  refine ⟨t,fun p => (changes_iff _ ℚ _ _ _).mpr (ht p).symm,fun b => ?_⟩
  rw [changes_iff]
  have h := (ThomLocal.disk ℚ N t y).mp hy
  exact ⟨fun hb => (ThomLocal.normalized ℚ hi N hd t).2.unique h hb, fun e => e ▸ h⟩
open Scalar

section FiberIso
variable {m n : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M]
  {T : Manifold m .euclidean P} {S : Manifold n .euclidean M}
  (i : C(P,M)) (N : NormalBundle T S i) (D : Comparison.Presentation (normalBundle N))

lemma fiber_iso (x : P) :
    ∃ J : ThomSpec.fiberPair D.V x ≅ P202Specs.ThomClass.fiberPair N x,
      ∀ z, (J.hom.map z).val = ⟨x,(D.e x).symm z.down⟩ := by
  let A := ThomSpec.fiberPair D.V x
  let B := P202Specs.ThomClass.fiberPair N x
  obtain ⟨h,hh⟩ := D.total
  let j : A.space → B.space := fun z => ⟨⟨x,(D.e x).symm z.down⟩,rfl⟩
  let k : D.V.E x → D.V.Total := Bundle.TotalSpace.mk x
  have eq (z : A.space) : h (j z).val = k z.down := by
    unfold j
    rw [hh,LinearEquiv.apply_symm_apply]
  have hk := FiberBundle.totalSpaceMk_isEmbedding D.V.F D.V.E x
  have bij : Function.Bijective j := by
    constructor
    · intro a b he
      apply ULift.ext
      apply hk.injective
      exact (eq a).symm.trans ((congrArg (fun z : B.space => h z.val) he).trans (eq b))
    · rintro ⟨⟨y,v⟩,hy⟩
      change y = x at hy
      subst y
      refine ⟨ULift.up (D.e x v),Subtype.ext ?_⟩
      change (⟨x,(D.e x).symm (D.e x v)⟩ : NormalTotal N) = ⟨x,v⟩
      rw [LinearEquiv.symm_apply_apply]
  let E := Equiv.ofBijective j bij
  have hc : Continuous j := by
    apply continuous_induced_rng.mpr
    apply h.isInducing.continuous_iff.mpr
    exact (show h ∘ Subtype.val ∘ j = k ∘ ULift.down from funext eq).symm ▸
      hk.continuous.comp continuous_uliftDown
  have hd : Continuous E.symm := by
    have hv : Continuous (fun z => (E.symm z).down) := by
      apply hk.isInducing.continuous_iff.mpr
      have hf : k ∘ (fun z => (E.symm z).down) = h ∘ Subtype.val := by
        funext z
        refine (eq (E.symm z)).symm.trans ?_
        exact congrArg (fun t : B.space => h t.val) (E.apply_symm_apply z)
      rw [hf]
      exact h.continuous.comp continuous_subtype_val
    exact continuous_uliftUp.comp hv
  have hz : j (ULift.up 0) = P202Specs.ThomClass.fiberOrigin N x := by
    apply Subtype.ext
    change (⟨x,(D.e x).symm 0⟩ : NormalTotal N) = ⟨x,0⟩
    rw [map_zero]
  refine ⟨⟨⟨TopCat.ofHom ⟨j,hc⟩,?_⟩,⟨TopCat.ofHom ⟨E.symm,hd⟩,?_⟩,?_,?_⟩,fun z => rfl⟩
  · intro z hne he
    exact hne (congrArg ULift.down (bij.1 (he.trans hz.symm)))
  · intro z hne he
    apply hne
    exact (E.apply_symm_apply z).symm.trans ((congrArg j (ULift.ext he)).trans hz)
  · exact PairMap.ext _ _ (TopCat.hom_ext (ContinuousMap.ext E.symm_apply_apply))
  · exact PairMap.ext _ _ (TopCat.hom_ext (ContinuousMap.ext E.apply_symm_apply))
end FiberIso

section Evaluation
variable (A : Pair.{w}) (R : Type) [CommRing R] (n : ℕ)
def evaluateAt (z : relativeHomology ℤ ℤ A n) (c : relativeCohomology R R A n) : R :=
  JointTopology.Chains.relativePairing_value ℤ R A n (Scalar.change A ℤ (AddMonoidHom.id R) n c) z

lemma change_mul (r : R) (c : relativeCohomology R R A n) :
    Scalar.change A R (AddMonoidHom.mulLeft r) n c = r • c := by
  obtain ⟨a,rfl⟩ := cls_surj A n c
  rw [change_cls]
  have h : sendZ A R (AddMonoidHom.mulLeft r) n a = r • a := by
    apply Subtype.ext
    apply (decode R R A n).injective
    apply Subtype.ext
    funext s
    change (decode R R A n (send (R := R) A R (AddMonoidHom.mulLeft r) n a.val)).val s =
      (decode R R A n (r • a.val)).val s
    rw [sent,map_smul]
    rfl
  rw [h]
  unfold cls
  rw [Submodule.Quotient.mk_smul,map_smul]

lemma eval_mul (z : relativeHomology ℤ ℤ A n) (c : relativeCohomology R R A n) (r : R) :
    evaluateAt A R n z (r • c) = r * evaluateAt A R n z c := by
  unfold evaluateAt
  rw [← change_mul, change_comp]
  let m := AddMonoidHom.mulLeft r
  have h := change_comp A ℤ (AddMonoidHom.id R) n (T := ℤ) m c
  exact (congrArg (fun y => JointTopology.Chains.relativePairing_value ℤ R A n y z) h.symm).trans
    (eval_change A m n _ z)

lemma evaluation_generates {P : Type w} [TopologicalSpace P] (V : VBundle ℝ P) (p : P)
    (z : orientationFiber V p) (hz : P202Specs.LocalOrientation.IsGenerator ℤ z)
    (c : relativeCohomology R R (ThomSpec.fiberPair V p) V.rank)
    (hc : evaluateAt _ R V.rank z c = 1) :
    Function.Bijective (fun r : R => r • c) := by
  let B := ThomSpec.fiberPair V p
  let E := evaluateAt B R V.rank z
  have he (r : R) : E (r • c) = r := (eval_mul B R V.rank z c r).trans (by rw [hc,mul_one])
  refine ⟨Function.LeftInverse.injective (g := E) he, fun y => ⟨E y,?_⟩⟩
  let φ := Scalar.change (R := R) B ℤ (AddMonoidHom.id R) V.rank
  have hi : Function.Injective φ :=
    Function.LeftInverse.injective (g := Scalar.change (R := ℤ) B R (AddMonoidHom.id R) V.rank)
      (fun b => change_inverse B ℤ _ V.rank b _ (fun _ => rfl))
  apply hi
  let ev := JointTopology.Chains.relativePairing_value ℤ R B V.rank
  have eq : ev (φ (E y • c)) = ev (φ y) := BundleOrientation.ext_gen hz (he (E y))
  exact (BundleOrientation.identity V p R (ev (φ y))).unique eq rfl
end Evaluation

section Representatives
variable {R : Type} [CommRing R] {A B : Pair.{w}} {n : ℕ}

lemma represented {c : relativeCohomology R R A n} {u : Simplex A.space n → R} :
    represents R A n u c ↔ ∃ a : Zc R R A n,
      cls A n a = c ∧ ∀ s, (decode R R A n a.val).val s = u s := by
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨a,(LinearEquiv.symm_apply_eq _).mpr ha,fun s => (dec_single R R A n _ s).trans (h s)⟩
  · rintro ⟨a,rfl,h⟩
    exact ⟨a,(LinearEquiv.apply_symm_apply _ _).symm,fun s => (dec_single R R A n _ s).symm.trans (h s)⟩

lemma represented_pull (j : B ⟶ A) {c : relativeCohomology R R A n}
    {u : Simplex A.space n → R} (h : represents R A n u c) :
    represents R B n (fun s => u (Top03Specs.LocalSingular.postcompose j.map s))
      ((relativeCohomologyFunctor R R n).map j.op c) := by
  obtain ⟨a,rfl,ha⟩ := represented.mp h
  exact represented.mpr ⟨pullZ A j n a,(pull_cls A j n a).symm,
    fun s => (dec_pull A j n a s).trans (ha _)⟩

lemma represented_congr {a b : cycles R A (constLine R A.space) n}
    (h : (Submodule.Quotient.mk a : localH R A (constLine R A.space) n) = Submodule.Quotient.mk b)
    {c y : relativeCohomology R R A n}
    (hc : represents R A n a.val.val c) (hy : represents R A n b.val.val y) : c = y := by
  have hm := (Submodule.Quotient.eq _).mp h
  change a.val - b.val ∈ ThomSpec.boundaries R A (constLine R A.space) n at hm
  cases n with
  | zero =>
    have he := sub_eq_zero.mp (show a.val - b.val = 0 from hm)
    rw [he] at hc
    exact represents_unique hc hy
  | succ n =>
    obtain ⟨u,hu⟩ := hm
    obtain ⟨v,rfl,hv⟩ := represented.mp hc
    obtain ⟨w,rfl,hw⟩ := represented.mp hy
    unfold cls
    apply congrArg
    apply (Submodule.Quotient.eq _).mpr
    suffices ∃ z, (C R R A).d ((ComplexShape.up ℤ).prev (↑(n+1 : ℕ))) (n+1 : ℕ) z =
        v.val - w.val by
      obtain ⟨z,hz⟩ := this
      exact ⟨z,Subtype.ext hz⟩
    rw [(ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (n : ℤ)
      ((n+1 : ℕ) : ℤ) from (Nat.cast_succ n).symm)]
    refine ⟨(decode R R A n).symm u,?_⟩
    apply (decode R R A (n+1)).injective
    apply Subtype.ext
    funext s
    rw [dec_d,map_sub,LinearEquiv.apply_symm_apply]
    change _ = (decode R R A _ v.val).val s - (decode R R A _ w.val).val s
    rw [hv, hw]
    have h' := congrArg (fun z => z.val s) hu
    exact (Compare.coboundary_eval (constLine R A.space) n u.val s).symm.trans h'
end Representatives

section Extract
open P202Specs.LocalOrientation (IsGenerator)
open Top03Specs.LocalSingular (postcompose)
variable {P : Type w} [TopologicalSpace P] (V : VBundle ℝ P)
  (O : Orientation V) (R : Type) [CommRing R] (x : P) (g : H V x) (hg : IsGenerator ℤ g)

def coefficient (hg : IsGenerator ℤ g) : (line V O ℤ).obj ⟨x⟩ →+ R :=
  (Int.castRingHom R).toAddMonoidHom.comp
    (BundleOrientation.basisOf (BundleOrientation.image_gen V O ℤ x g hg)).symm.toLinearMap.toAddMonoidHom

include hg in
lemma coefficient_one : coefficient V O R x g hg (image V O ℤ x g) = 1 := by
  let E := BundleOrientation.basisOf (BundleOrientation.image_gen V O ℤ x g hg)
  have h : E.symm (image V O ℤ x g) = 1 :=
    E.symm_apply_eq.mpr (BundleOrientation.basis_one _).symm
  exact (congrArg (Int.castRingHom R) h).trans (map_one _)

include hg in
lemma coefficient_eq (z : H V x) :
    image V O R x z = coefficient V O R x g hg (image V O ℤ x z) • image V O R x g := by
  let u (S : Type) [CommRing S] : H V x →+ (line V O S).obj ⟨x⟩ :=
    (BundleOrientation.includeFiber S _).comp (O.fiber x).toLinearMap.toAddMonoidHom
  obtain ⟨k,hk⟩ := hg.2 z
  have he : z = k • g := hk.symm.trans (int_smul_eq_zsmul _ k g)
  change u R z = coefficient V O R x g hg (u ℤ z) • u R g
  rw [he, map_zsmul, map_zsmul, map_zsmul]
  have h : coefficient V O R x g hg (u ℤ g) = 1 := coefficient_one V O R x g hg
  rw [h, zsmul_eq_mul, mul_one, Int.cast_smul_eq_zsmul]

variable (e : Lift V)
include hg in
lemma extract (u : cycles ℤ (punctured V) (coeff V O) V.rank)
    (hu : ThomClass.fiberTest V O e x u.val) :
    ∃ c : relativeCohomology R R (ThomSpec.fiberPair V x) V.rank,
      represents R _ _ (fun s => coefficient V O R x g hg
        (u.val.val (postcompose (fiberIn V x).map s))) c ∧
      evaluateAt _ R V.rank (e x g) c = 1 := by
  let F := ThomSpec.fiberPair V x
  let φ := coefficient V O R x g hg
  obtain ⟨a,ha,hz⟩ := hu
  let y := cls F V.rank a
  refine ⟨Scalar.change F R φ V.rank y,?_,?_⟩
  · unfold y
    rw [change_cls]
    refine represented.mpr ⟨_,rfl,fun s => ?_⟩
    exact (sent F R φ V.rank a.val s).trans
      (congrArg φ ((dec_single _ _ F _ a.val s).trans (ha s)))
  · unfold evaluateAt
    rw [change_comp]
    refine (eval_change F φ V.rank y (e x g)).trans ?_
    have h := hz (e x g)
    rw [LinearEquiv.symm_apply_apply] at h
    exact (congrArg φ h).trans (coefficient_one V O R x g hg)
end Extract

section FinalTest
open P202Specs.ThomClass (ambientPair sliceToAmbient sliceToFiber NormalCompatible)
variable {m n : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M] [CompactSpace P]
  {T : Manifold m .euclidean P} {S : Manifold n .euclidean M}
  (i : C(P,M)) (N : NormalBundle T S i) (D : Comparison.Presentation (normalBundle N))
  (R : Type) [CommRing R]
local notation "V" => D.V
local notation "sysL" => constLine R M

lemma dual_of_eval (p : P) (j : ThomSpec.fiberPair V p ⟶ P202Specs.ThomClass.fiberPair N p)
    (z : orientationFiber V p)
    (c : relativeCohomology R R (P202Specs.ThomClass.fiberPair N p) (V).rank)
    (h : evaluateAt _ R (V).rank z
      ((relativeCohomologyFunctor R R (V).rank).map j.op c) = 1) :
    NormalOrderSpec.dual i N R D p j z c := by
  obtain ⟨a,ha⟩ := cls_surj _ _ ((relativeCohomologyFunctor R R (V).rank).map j.op c)
  refine ⟨(decode R R _ _ a.val).val, represented.mpr ⟨a,ha,fun _ => rfl⟩,
    sendZ _ ℤ (AddMonoidHom.id R) _ a,fun s => ?_,?_⟩
  · rw [← dec_single]
    exact sent _ ℤ (AddMonoidHom.id R) _ a.val s
  · unfold evaluateAt at h
    rw [← ha,change_cls] at h
    exact h

lemma finish (hi : IsSmoothEmbedding T S i) (hr : ∀ _ : P, (V).rank = n-m)
    (K : TubularNeighborhood N) (hk : NormalCompatible N K)
    (z : ∀ p, orientationFiber V p) (hz : ∀ p, P202Specs.LocalOrientation.IsGenerator ℤ (z p))
    (J : ∀ p, ThomSpec.fiberPair V p ≅ P202Specs.ThomClass.fiberPair N p)
    (hj : ∀ p w, ((J p).hom.map w).val = ⟨p,(D.e p).symm w.down⟩)
    (v : ∀ p, relativeCohomology R R (ThomSpec.fiberPair V p) (V).rank)
    (hv : ∀ p, evaluateAt _ R (V).rank (z p) (v p) = 1)
    (t : localH R (supportPair i) sysL (V).rank)
    (hs : ∀ (y : cycles R (supportPair i) sysL (V).rank),
      t = Submodule.Quotient.mk y → ∀ c, represents R (ambientPair i) (V).rank y.val.val c →
      ∀ p, (relativeCohomologyFunctor R R (V).rank).map (sliceToAmbient N K p).op c =
        (relativeCohomologyFunctor R R (V).rank).map (sliceToFiber N K p ≫ (J p).inv).op (v p)) :
    ∃ o : P202Specs.ThomClass.Orientation R N (V).rank,
      (∀ x, ∃ j : ThomSpec.fiberPair V x ⟶ P202Specs.ThomClass.fiberPair N x,
        (∀ w, (j.map w).val = ⟨x,(D.e x).symm w.down⟩) ∧
        NormalOrderSpec.dual i N R D x j (z x) (o.generator x)) ∧
      ∀ c, embedded R N o c ↔
        ∃ y : cycles R (supportPair i) sysL (V).rank,
          HEq t (Submodule.Quotient.mk y : localH R (supportPair i) sysL (V).rank) ∧
          represents R (ambientPair i) (V).rank y.val.val c := by
  let F := relativeCohomologyFunctor R R (V).rank
  let w := fun p => F.map (J p).inv.op (v p)
  have hw (p) : Function.Bijective (fun r : R => r • w p) :=
    BundleOrientation.send_gen (F.mapIso (J p).op).symm.toLinearEquiv
      (evaluation_generates R V p (z p) (hz p) (v p) (hv p))
  obtain ⟨y,hy⟩ := Submodule.Quotient.mk_surjective _ t
  obtain ⟨c,hc,_⟩ := ordinary_class R (supportPair i) (V).rank y
  obtain ⟨o,ho,h⟩ := fiber_orientation N R hi K hk (V).rank c w hw
    (fun p => (hs y hy.symm c hc p).trans (ThomLocal.pull_comp R _ _ _ _))
  have he := (ThomLocal.disk R N o c).mp h
  refine ⟨o,fun p => ⟨(J p).hom,hj p,dual_of_eval i N D R p _ _ _ ?_⟩,fun b => ?_⟩
  · have eq : F.map (J p).hom.op (o.generator p) = v p := by
      rw [ho]
      exact (F.mapIso (J p).op).toLinearEquiv.apply_symm_apply _
    exact (congrArg (evaluateAt _ R _ (z p)) eq).trans (hv p)
  constructor
  · intro hb
    rw [(ThomLocal.normalized R hi N hr o).2.unique hb he]
    exact ⟨y,heq_of_eq hy.symm,hc⟩
  · rintro ⟨u,hu,hb⟩
    have eq := represented_congr (hy.trans (eq_of_heq hu)) hc hb
    exact eq ▸ he
end FinalTest

section Product
open Top03Specs.LocalSingular (postcompose precompose simplexArrow)
open P202Specs.AlexanderWhitney (intervalInclusion)
variable {m n : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M]
  {T : Manifold m .euclidean P} {S : Manifold n .euclidean M}
  (i : C(P,M)) (N : NormalBundle T S i) (D : Comparison.Presentation (normalBundle N))
  (O : Orientation D.V) (R : Type) [CommRing R]
local notation "V" => D.V
local notation "sysL" => constLine R M
local notation "sysA" => input i (constLine R M) N D O
local notation "sysB" => output i (constLine R M) N D O

def rightIn (q : ℕ) (hq : 0+(V).rank=q) (a : Cochain sysA 0)
    (b : Cochain (twist V R O.system) (V).rank) : Cochain sysB q :=
  fun s => CupCapSpec.readFace (CupCapSpec.restrictAlong (projection V) (A := sysA) a)
    (intervalInclusion 0 0 _ (by omega)) s ⊗ₜ[R]
      CupCapSpec.readFace b (intervalInclusion 0 (V).rank q hq.le) s

lemma product_value (g : ∀ x, H V x) (a : Z sysA 0) (ha : unitValues i N R D O g a)
    (b : Cochain (twist V R O.system) (V).rank) (x : P)
    (s : Simplex (ThomSpec.fiberPair V x).space (V).rank) :
    let t := postcompose (fiberIn V x).map s
    rightIn i N D O R (V).rank (Nat.zero_add _) a.val.val b t =
      ((1 : R) ⊗ₜ[R] image V O R x (g x)) ⊗ₜ[R] b t := by
  intro t
  let f := intervalInclusion 0 0 (V).rank (by omega)
  let K := pullback (projection V) sysA
  have first : CupCapSpec.readFace (CupCapSpec.restrictAlong (projection V) (A := sysA)
      a.val.val) f t = (1 : R) ⊗ₜ[R] image V O R x (g x) := by
    apply (CupCapSpec.along K f t).injective
    rw [CupCapSpec.readFace, LinearEquiv.apply_symm_apply]
    change a.val.val (postcompose (projection V) (precompose f.op t)) =
      (sysA).map (𝟙 (FundamentalGroupoid.mk (X := P) x)) ((1 : R) ⊗ₜ[R] image V O R x (g x))
    rw [ha,(sysA).map_id]
    rfl
  have last : CupCapSpec.readFace b (intervalInclusion 0 (V).rank (V).rank (by omega)) t = b t := by
    have hid : intervalInclusion 0 (V).rank (V).rank (by omega) = 𝟙 _ := by ext j; simp [intervalInclusion]
    rw [hid]
    apply (CupCapSpec.along (twist V R O.system) (𝟙 _) t).injective
    rw [CupCapSpec.readFace, LinearEquiv.apply_symm_apply]
    change b (precompose (𝟙 _).op t) =
      (line V O R).map (𝟙 (FundamentalGroupoid.mk (X := P) x)) (b t)
    rw [(line V O R).map_id]
    have he : precompose (𝟙 _).op t = t := by simp [precompose]
    have dep : ∀ u v, u = v → HEq (b u) (b v) := by rintro u _ rfl; rfl
    exact eq_of_heq (dep _ _ he)
  unfold rightIn
  rw [last,first]
end Product
set_option maxHeartbeats 2600000

section Product
open Top03Specs.LocalSingular (postcompose precompose simplexArrow)
open P202Specs.AlexanderWhitney (intervalInclusion)
variable {m n : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M]
  {T : Manifold m .euclidean P} {S : Manifold n .euclidean M}
  (i : C(P,M)) (N : NormalBundle T S i) (D : Comparison.Presentation (normalBundle N))
  (O : Orientation D.V) (R : Type) [CommRing R]
local notation "V" => D.V
local notation "sysL" => constLine R M
local notation "sysA" => input i (constLine R M) N D O
local notation "sysB" => output i (constLine R M) N D O
open P202Specs.ThomClass (sliceToAmbient sliceToFiber slicePair)
variable (K : TubularNeighborhood N) (j : (tubePair i N K).space ⟶ (punctured D.V).space)
    (hj : ∀ z : K.domain, j z = ⟨z.val.proj,D.e z.val.proj z.val.snd⟩)
    (x : P) (J : ThomSpec.fiberPair D.V x ≅ P202Specs.ThomClass.fiberPair N x)
    (hJ : ∀ w, (J.hom.map w).val = ⟨x,(D.e x).symm w.down⟩)

def inclusion : slicePair N K x ⟶ tubePair i N K where
  map := TopCat.ofHom ⟨fun z => ⟨z.val,z.property.2⟩,continuous_subtype_val.subtype_mk _⟩
  mapsTo := by
    rintro ⟨⟨p,v⟩,hp,hv⟩ h he
    change p = x at hp
    subst p
    change v = 0 at he
    subst v
    exact h rfl

include hj hJ in
lemma slice_comm (q : ℕ) (s : Simplex (slicePair N K x).space q) :
    postcompose j (postcompose (inclusion i N K x).map s) =
      postcompose (fiberIn V x).map (postcompose (sliceToFiber N K x ≫ J.inv).map s) := by
  have h (z : (P202Specs.ThomClass.fiberPair N x).space) :
      (⟨z.val.proj,D.e z.val.proj z.val.snd⟩ : (V).Total) =
        (fiberIn V x).map (J.inv.map z) := by
    have heq : J.hom.map (J.inv.map z) = z := ConcreteCategory.congr_hom (congrArg PairMap.map J.inv_hom_id) z
    let f : NormalTotal N → (V).Total := fun a => ⟨a.proj,D.e a.proj a.snd⟩
    exact (congrArg f ((congrArg Subtype.val heq.symm).trans (hJ (J.inv.map z)))).trans
      (congrArg (fun u : (V).E x => (⟨x,u⟩ : (V).Total)) ((D.e x).apply_symm_apply (J.inv.map z).down))
  have e : (inclusion i N K x).map ≫ j =
      (sliceToFiber N K x ≫ J.inv).map ≫ (fiberIn V x).map := by
    apply ConcreteCategory.hom_ext
    intro z
    exact (hj ((inclusion i N K x).map z)).trans (h ((sliceToFiber N K x).map z))
  exact congrArg (fun a : (slicePair N K x).space ⟶ (punctured V).space => postcompose a s) e
end Product

section Product
open Top03Specs.LocalSingular (postcompose precompose simplexArrow)
open P202Specs.AlexanderWhitney (intervalInclusion)
variable {m n : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M]
  {T : Manifold m .euclidean P} {S : Manifold n .euclidean M}
  (i : C(P,M)) (N : NormalBundle T S i) (D : Comparison.Presentation (normalBundle N))
  (O : Orientation D.V) (R : Type) [CommRing R]
local notation "V" => D.V
local notation "sysL" => constLine R M
local notation "sysA" => input i (constLine R M) N D O
local notation "sysB" => output i (constLine R M) N D O
open P202Specs.LocalOrientation (IsGenerator)
variable (g : ∀ x, H D.V x) (hg : ∀ x, IsGenerator ℤ (g x))
  (a : Z (input i (constLine R M) N D O) 0) (ha : unitValues i N R D O g a)
  (u : cycles ℤ (punctured D.V) (coeff D.V O) (D.V).rank)
  (b : cycles R (punctured D.V) (twist D.V R O.system) (D.V).rank)
  (hb : ThomIsoSpec.reduces D.V O R u b)

include ha hb in
lemma contraction (x : P) (s : Simplex (ThomSpec.fiberPair V x).space (V).rank)
    (t : Simplex (punctured V).space (V).rank) (ht : t = postcompose (fiberIn V x).map s)
    (k : LocalSystems.Fiber sysB t ≃ₗ[R] R)
    (hk : ∀ z : H V ((V).proj (vertex t 0)), IsGenerator ℤ z →
      let y := image V O R ((V).proj (vertex t 0)) z
      k (((1 : R) ⊗ₜ[R] y) ⊗ₜ[R] y) = 1) :
    k (rightIn i N D O R (V).rank (Nat.zero_add _) a.val.val b.val.val t) =
      coefficient V O R x (g x) (hg x) (u.val.val (postcompose (fiberIn V x).map s)) := by
  subst t
  obtain ⟨z,hz,hz'⟩ := hb (postcompose (fiberIn V x).map s)
  dsimp only at hk
  have h := hk (g x) (hg x)
  rw [product_value i N D O R g a ha b.val.val x s, hz,hz']
  let r := coefficient V O R x (g x) (hg x) (image V O ℤ x z)
  let y := image V O R x (g x)
  have eq : image V O R x z = r • y := coefficient_eq V O R x (g x) (hg x) z
  exact (congrArg (fun w : (line V O R).obj ⟨x⟩ => k (((1 : R) ⊗ₜ[R] y) ⊗ₜ[R] w)) eq).trans
    ((congrArg k (TensorProduct.tmul_smul (R := R) r ((1 : R) ⊗ₜ[R] y) y)).trans
      ((map_smul k r _).trans ((congrArg (fun w : R => r • w) h).trans (mul_one r))))
end Product

section Product
open Top03Specs.LocalSingular (postcompose precompose simplexArrow)
open P202Specs.AlexanderWhitney (intervalInclusion)
variable {m n : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M]
  {T : Manifold m .euclidean P} {S : Manifold n .euclidean M}
  (i : C(P,M)) (N : NormalBundle T S i) (D : Comparison.Presentation (normalBundle N))
  (O : Orientation D.V) (R : Type) [CommRing R]
local notation "V" => D.V
local notation "sysL" => constLine R M
local notation "sysA" => input i (constLine R M) N D O
local notation "sysB" => output i (constLine R M) N D O
open P202Specs.LocalOrientation (IsGenerator)
variable (g : ∀ x, H D.V x) (hg : ∀ x, IsGenerator ℤ (g x))
  (a : Z (input i (constLine R M) N D O) 0) (ha : unitValues i N R D O g a)
  (u : cycles ℤ (punctured D.V) (coeff D.V O) (D.V).rank)
  (b : cycles R (punctured D.V) (twist D.V R O.system) (D.V).rank)
  (hb : ThomIsoSpec.reduces D.V O R u b)

open P202Specs.ThomClass (sliceToAmbient sliceToFiber ambientPair)
include ha hb in
lemma match_slice (K : TubularNeighborhood N) (j : (tubePair i N K).space ⟶ (punctured V).space)
    (hj : ∀ z : K.domain, j z = ⟨z.val.proj,D.e z.val.proj z.val.snd⟩)
    (E : localH R (punctured V) sysB (V).rank ≃ₗ[R] localH R (supportPair i) sysL (V).rank)
    (hm : matching i sysL N D O K j (V).rank E)
    (d : cycles R (punctured V) sysB (V).rank)
    (hd : d.val.val = rightIn i N D O R (V).rank (Nat.zero_add _) a.val.val b.val.val)
    (y : cycles R (supportPair i) sysL (V).rank)
    (hy : E (Submodule.Quotient.mk d) = Submodule.Quotient.mk y)
    (c : relativeCohomology R R (ambientPair i) (V).rank)
    (hc : represents R (ambientPair i) (V).rank y.val.val c)
    (x : P) (J : ThomSpec.fiberPair V x ≅ P202Specs.ThomClass.fiberPair N x)
    (hJ : ∀ w, (J.hom.map w).val = ⟨x,(D.e x).symm w.down⟩)
    (v : relativeCohomology R R (ThomSpec.fiberPair V x) (V).rank)
    (hv : represents R _ _ (fun s => coefficient V O R x (g x) (hg x)
        (u.val.val (postcompose (fiberIn V x).map s))) v) :
    (relativeCohomologyFunctor R R (V).rank).map (sliceToAmbient N K x).op c =
      (relativeCohomologyFunctor R R (V).rank).map (sliceToFiber N K x ≫ J.inv).op v := by
  obtain ⟨k,hk,F,hF,hF'⟩ := hm
  obtain ⟨p,hp,hp'⟩ := hF y
  obtain ⟨q,hq,hq'⟩ := hF' d
  have eq : Submodule.Quotient.mk p =
      (Submodule.Quotient.mk q : localH R (tubePair i N K) (pullback (chartMap i N K) sysL) (V).rank) :=
    hp'.symm.trans ((congrArg F hy.symm).trans hq')
  obtain ⟨r,hr,_⟩ := ordinary_class R (tubePair i N K) (V).rank p
  obtain ⟨t,ht,_⟩ := ordinary_class R (tubePair i N K) (V).rank q
  have eq' := represented_congr (A := tubePair i N K) (R := R) (a := p) (b := q) eq hr ht
  let l := inclusion i N K x
  have he : (relativeCohomologyFunctor R R (V).rank).map (sliceToAmbient N K x).op c =
      (relativeCohomologyFunctor R R (V).rank).map l.op r := by
    have h := represented_pull l hr
    rw [hp] at h
    exact represents_unique (represented_pull (sliceToAmbient N K x) hc) h
  rw [he,eq']
  have e (s : Simplex (P202Specs.ThomClass.slicePair N K x).space (V).rank) :
      q.val.val (postcompose l.map s) =
        coefficient V O R x (g x) (hg x) (u.val.val (postcompose (fiberIn V x).map
          (postcompose (sliceToFiber N K x ≫ J.inv).map s))) := by
    rw [hq,hd]
    let z := vertex (postcompose l.map s) 0
    apply contraction i N D O R g hg a ha u b hb x _
      (postcompose j (postcompose l.map s)) (slice_comm i N D K j hj x J hJ _ s) (k z)
    intro w hw
    obtain ⟨p,_,hk'⟩ := hk z
    exact hk' w hw (1 : R)
  have h := represented_pull l ht
  simp only [e] at h
  exact represents_unique h (represented_pull (sliceToFiber N K x ≫ J.inv) hv)
end Product
set_option maxHeartbeats 4000000

section Product
open Top03Specs.LocalSingular (postcompose precompose simplexArrow)
open P202Specs.AlexanderWhitney (intervalInclusion)
variable {m n : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M]
  {T : Manifold m .euclidean P} {S : Manifold n .euclidean M}
  (i : C(P,M)) (N : NormalBundle T S i) (D : Comparison.Presentation (normalBundle N))
  (O : Orientation D.V) (R : Type) [CommRing R]
local notation "V" => D.V
local notation "sysL" => constLine R M
local notation "sysA" => input i (constLine R M) N D O
local notation "sysB" => output i (constLine R M) N D O

lemma align (K : TubularNeighborhood N) (a : Cochain sysA 0) (b : Cochain (twist V R O.system) (V).rank)
    (q : ℕ) (hq : 0+(V).rank=q)
    (j : (tubePair i N K).space ⟶ (punctured V).space)
    (E : localH R (punctured V) sysB q ≃ₗ[R] localH R (supportPair i) sysL q)
    (hm : matching i sysL N D O K j q E)
    (d : cycles R (punctured V) sysB q)
    (hd : d.val.val = rightIn i N D O R q hq a b) :
    ∃ (E' : localH R (punctured V) sysB (V).rank ≃ₗ[R] localH R (supportPair i) sysL (V).rank)
      (d' : cycles R (punctured V) sysB (V).rank),
      matching i sysL N D O K j (V).rank E' ∧
      d'.val.val = rightIn i N D O R (V).rank (Nat.zero_add _) a b ∧
      HEq (E (Submodule.Quotient.mk d)) (E' (Submodule.Quotient.mk d')) := by
  have h : (V).rank = q := (Nat.zero_add _).symm.trans hq
  subst h
  exact ⟨E,d,hm,hd,HEq.rfl⟩
end Product

theorem positive : NormalOrderSpec.positiveType.{w} := by
  intro m n P M _ _ _ T S i hi N D hr O R _ g hg a ha e he u b hu hb
  dsimp only
  intro E hm d hd
  obtain ⟨K,hk⟩ := P202.ThomClass.normalized_tubular_exists hi N
  obtain ⟨j,hj,hM⟩ := hm K hk
  obtain ⟨E',d',hM',hd',ht⟩ := align i N D O R K a.val.val b.val.val _ rfl j E hM d hd
  choose J hJ using fiber_iso i N D
  have tests := (ThomClass.normalized_iff D.V O e u).mp hu
  choose v hv hv' using fun x => extract D.V O R x (g x) (hg x) e u (tests x)
  have hRank : D.V.rank = n-m := by
    unfold VBundle.rank
    rw [D.model.finrank_eq]
    simp [ModelData.Euclidean]
  obtain ⟨o,ho,hy⟩ := finish i N D R hi (fun _ => hRank) K hk
    (fun x => e x (g x)) (fun x => BundleOrientation.send_gen (e x) (hg x))
    J hJ v hv' (E' (Submodule.Quotient.mk d'))
    (fun y h c hc x => match_slice i N D O R g hg a ha u b hb K j hj E' hM' d' hd' y h c hc x (J x) (hJ x) (v x) (hv x))
  refine ⟨o,ho,fun c => ?_⟩
  rw [hy]
  constructor
  · rintro ⟨y,h,hc⟩
    exact ⟨y,ht.trans h,hc⟩
  · rintro ⟨y,h,hc⟩
    exact ⟨y,ht.symm.trans h,hc⟩
end JointTopology.NormalOrder
