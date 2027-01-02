import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CapSquare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result5_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSphereRank
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_2
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Manifold ContDiff
open P202Specs.CohomologyPairs JointTopology Characteristic P202Specs.SingularChains P202Specs.CupProduct
namespace IndexGeometry.TOP08.CapNumbers
open IndexGeometry.TOP08.Geometry CapSpec DualCells Bundle JointTopology.Bundles.Frames JointTopology.Bundles.FrameEquivalence
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
open private transport from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSphereRank

variable {U W' : VBundle ℝ Base}
lemma isoOf (f : ∀ x, U.E x →ₗ[ℝ] W'.E x)
    (rank : U.rank = W'.rank) (hi : ∀ x, Function.Injective (f x))
    (hc : Continuous fun p : U.Total => (⟨p.1,f p.1 p.2⟩ : W'.Total)) :
    Nonempty (U.Iso W') := by
  have eq (x : Base) : Module.finrank ℝ (U.E x) = Module.finrank ℝ (W'.E x) := by
    rw [VectorBundle.finrank_eq ℝ U.F U.E, VectorBundle.finrank_eq ℝ W'.F W'.E]
    exact rank
  let e x := LinearEquiv.ofBijective (f x)
    ⟨hi x,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (eq x)).mp (hi x)⟩
  refine ⟨e,hc,?_⟩
  apply localCont
  intro z
  let t := trivializationAt U.F U.E z.1
  let O := {p : W'.Total | p.1 ∈ t.baseSet}
  refine ⟨O,t.open_baseSet.preimage (FiberBundle.continuous_proj W'.F W'.E),
    FiberBundle.mem_baseSet_trivializationAt _ _ _,?_⟩
  let x := fun p : O => p.val.1
  have hx : Continuous x := (FiberBundle.continuous_proj W'.F W'.E).comp continuous_subtype_val
  let l := fun p : O => coordinates U t (x p) p.property
  let a := fun p : O => (l p).symm.trans (e (x p))
  have ha (v) : Continuous fun p : O => (⟨x p,a p v⟩ : W'.Total) :=
    hc.comp (from_std U t hx (fun p => p.property) (continuous_const (y := v)))
  have inv (n : ℕ) (hn : n = W'.rank) (b : ∀ p : O, Std ℝ n ≃ₗ[ℝ] W'.E (x p))
      (hb : ∀ v, Continuous fun p : O => (⟨x p,b p v⟩ : W'.Total)) :
      Continuous fun p => (b p).symm p.val.2 := by
    subst n
    exact inverse_cont (V := W') x hx b hb (fun p => p.val.2) continuous_subtype_val
  have hh := inv _ rank a ha
  have h := from_std U t hx (fun p => p.property) hh
  simp only [a,l,LinearEquiv.symm_trans_apply,LinearEquiv.symm_symm,
    LinearEquiv.symm_apply_apply] at h
  exact h

lemma bundleAdd {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] (L : VBundle ℝ X)
    (x : Z → X) (v w : ∀ p, L.E (x p))
    (hv : Continuous fun p => (⟨x p,v p⟩ : L.Total))
    (hw : Continuous fun p => (⟨x p,w p⟩ : L.Total)) :
    Continuous fun p => (⟨x p,v p + w p⟩ : L.Total) := by
  have hx : Continuous x := (FiberBundle.continuous_proj L.F L.E).comp hv
  apply localCont
  intro z
  let t := trivializationAt L.F L.E (x z)
  let O := x ⁻¹' t.baseSet
  refine ⟨O,t.open_baseSet.preimage hx,FiberBundle.mem_baseSet_trivializationAt _ _ _,?_⟩
  have hh (p : O) : x p.val ∈ t.baseSet := p.property
  have h := from_std L t (hx.comp continuous_subtype_val) hh
    ((to_std L t hh (hv.comp continuous_subtype_val)).add
      (to_std L t hh (hw.comp continuous_subtype_val)))
  apply h.congr
  intro p
  dsimp only [Function.comp_apply,Pi.add_apply]
  rw [← map_add,LinearEquiv.symm_apply_apply]

def TS : VBundle ℝ Base where
  F := V
  E := TangentSpace 𝓘(ℝ,V) (M := Base)

variable {E : DiskBundle} {d : Attachment E}
lemma smooth_zero (E : DiskBundle) : ContMDiff 𝓘(ℝ,V) E.A.model ∞ E.zero := by
  intro x
  have h : ContMDiff 𝓘(ℝ,V) (𝓘(ℝ,V).prod 𝓘(ℝ,V)) ∞ (fun y : Base => (y,(0 : V))) :=
    contMDiff_id.prodMk contMDiff_const
  have hh : ContMDiffOn 𝓘(ℝ,V) E.A.model ∞ (fun y => E.param x (y,0)) (E.U x) :=
    (E.write x).comp h.contMDiffOn (fun y hy => ⟨hy,by simp⟩)
  exact (hh.congr (fun y hy => (E.origin x y hy).symm)).contMDiffAt
    ((E.opened x).mem_nhds (E.covers x))

def sectionD (E : DiskBundle) (x : Base) : TS.E x →ₗ[ℝ] GEO12.Tangent E.A (E.zero x) :=
  (mfderiv 𝓘(ℝ,V) E.A.model E.zero x).toLinearMap

lemma section_left (x : Base) (v : TS.E x) :
    mfderiv E.A.model 𝓘(ℝ,V) E.π (E.zero x) (sectionD E x v) = v := by
  have h := mfderiv_comp x ((E.smooth _).mdifferentiableAt (by simp))
    ((smooth_zero E x).mdifferentiableAt (by simp))
  have iden : E.π ∘ E.zero = id := funext E.section_eq
  rw [iden,mfderiv_id] at h
  exact DFunLike.congr_fun h.symm v

abbrev Tpull (G : Gluing d) := (tangent G.X).pullback (G.j.comp E.zero)
lemma split (D : Vertical E) (G : Gluing d) :
    Nonempty ((D.D.sum TS).Iso (Tpull G)) := by
  let f : ∀ x, (D.D.sum TS).E x →ₗ[ℝ] (Tpull G).E x := fun x =>
    (mfderiv E.A.model G.X.model G.j (E.zero x)).toLinearMap.comp
      ((D.incl x).coprod (sectionD E x))
  apply isoOf f
  · change Module.finrank ℝ (D.D.F × V) = Module.finrank ℝ (Fin G.X.dim → ℝ)
    rw [Module.finrank_prod,show Module.finrank ℝ D.D.F = 4 from D.rank]
    simp [V,G.dim]
  · intro x
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v,w⟩ h
    have e : D.incl x v + sectionD E x w = 0 :=
      G.left.1.2 _ (h.trans (map_zero _).symm)
    have t := congrArg (mfderiv E.A.model 𝓘(ℝ,V) E.π (E.zero x)) e
    rw [map_add,D.vertical,section_left,zero_add,map_zero] at t
    subst w
    rw [map_zero,add_zero] at e
    exact Prod.ext (D.inj x (e.trans (map_zero _).symm)) rfl
  · have h := (FiberBundle.Prod.isInducing_diag D.D.F D.D.E TS.F TS.E).continuous
    have hz := (smooth_zero E).continuous_tangentMap (by simp)
    have hj := G.left.1.1.continuous_tangentMap (by simp)
    apply (inducing_pullbackTotalSpaceEmbedding (tangent G.X).F (tangent G.X).E
      (G.j.comp E.zero)).continuous_iff.mpr
    exact (FiberBundle.continuous_proj (D.D.sum TS).F (D.D.sum TS).E).prodMk
      (hj.comp (bundleAdd (tangent E.A) (fun p : (D.D.sum TS).Total => E.zero p.1)
        (fun p => D.incl p.1 p.2.1) (fun p => sectionD E p.1 p.2.2)
        (D.cont.comp h.fst) (hz.comp h.snd)))

open scoped InnerProductSpace
abbrev eps (n : ℕ) := VBundle.trivial ℝ Base n
abbrev Ambient := EuclideanSpace ℝ (Fin (4+1))
def inclS : Base → Ambient := Subtype.val
def di (x : Base) : TS.E x →ₗ[ℝ] Ambient :=
  (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,Ambient) inclS x).toLinearMap

def radial (x : Base) : (TS.sum (eps 1)).E x →ₗ[ℝ] (eps 5).E x :=
  (EuclideanSpace.equiv (Fin 5) ℝ).toLinearEquiv.toLinearMap.comp
    ((di x).coprod ((LinearMap.proj 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ).smulRight x.val))

local instance ambient_dim : Fact (Module.finrank ℝ Ambient = 4+1) := ⟨by simp [Ambient]⟩
lemma radial_inj (x : Base) : Function.Injective (radial x) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨v,r⟩ h
  have e : di x v + r 0 • x.val = 0 :=
    (EuclideanSpace.equiv (Fin 5) ℝ).injective (h.trans (map_zero _).symm)
  let L := Submodule.span ℝ ({x.val} : Set Ambient)
  have h1 : di x v ∈ Lᗮ := by
    rw [show Lᗮ = _ from (range_mvfderiv_subtypeVal (n := 4) x).symm]
    exact ⟨v,rfl⟩
  have h2 : di x v ∈ L := by
    rw [eq_neg_of_add_eq_zero_left e]
    exact L.neg_mem (L.smul_mem _ (Submodule.subset_span (Set.mem_singleton _)))
  have hv : di x v = 0 := (Submodule.disjoint_def.mp L.orthogonal_disjoint) _ h2 h1
  rw [hv,zero_add] at e
  have hx : x.val ≠ 0 := by
    exact norm_ne_zero_iff.mp (by simp)
  refine Prod.ext (injective_mvfderiv_subtypeVal_sphere (n := 4) x (hv.trans (map_zero _).symm)) ?_
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact (smul_eq_zero.mp e).resolve_right hx

lemma radial_cont : Continuous fun p : (TS.sum (eps 1)).Total =>
    (⟨p.1,radial p.1 p.2⟩ : (eps 5).Total) := by
  have h := (FiberBundle.Prod.isInducing_diag TS.F TS.E (eps 1).F (eps 1).E).continuous
  have hs : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,Ambient) ∞ inclS := contMDiff_coe_sphere
  have hd : Continuous fun p : (TS.sum (eps 1)).Total => di p.1 p.2.1 :=
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,Ambient)).continuous.comp
      ((hs.continuous_tangentMap (by simp)).comp h.fst)).snd
  have ht := (Bundle.Trivial.isInducing_toProd Base (Fin 1 → ℝ)).continuous.comp h.snd
  apply (Bundle.Trivial.isInducing_toProd Base (Fin 5 → ℝ)).continuous_iff.mpr
  exact ht.fst.prodMk ((EuclideanSpace.equiv (Fin 5) ℝ).continuous.comp
    (hd.add (((continuous_apply 0).comp ht.snd).smul (hs.continuous.comp ht.fst))))

lemma stabilize (D : Vertical E) :
    Nonempty (((D.D.sum TS).sum (eps 1)).Iso (D.D.sum (eps 5))) := by
  let f : ∀ x, ((D.D.sum TS).sum (eps 1)).E x →ₗ[ℝ] (D.D.sum (eps 5)).E x :=
    fun x => (LinearMap.prodMap (LinearMap.id : D.D.E x →ₗ[ℝ] D.D.E x) (radial x)).comp
      (LinearEquiv.prodAssoc ℝ (D.D.E x) (TS.E x) ((eps 1).E x)).toLinearMap
  apply isoOf f
  · change Module.finrank ℝ ((D.D.F × V) × (Fin 1 → ℝ)) =
      Module.finrank ℝ (D.D.F × (Fin 5 → ℝ))
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_prod]
    simp [V,add_assoc]
  · intro x
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩ e
    have t := radial_inj x (a₁ := (b,c)) (a₂ := (b',c')) (congrArg Prod.snd e)
    have e1 : a = a' := congrArg Prod.fst e
    cases t
    cases e1
    rfl
  · have h := (FiberBundle.Prod.isInducing_diag (D.D.sum TS).F (D.D.sum TS).E
      (eps 1).F (eps 1).E).continuous
    have k := (FiberBundle.Prod.isInducing_diag D.D.F D.D.E TS.F TS.E).continuous.comp h.fst
    apply (FiberBundle.Prod.isInducing_diag D.D.F D.D.E (eps 5).F (eps 5).E).continuous_iff.mpr
    refine k.fst.prodMk (radial_cont.comp (f := fun p : ((D.D.sum TS).sum (eps 1)).Total =>
      (⟨p.1,p.2.1.2,p.2.2⟩ : (TS.sum (eps 1)).Total)) ?_)
    apply (FiberBundle.Prod.isInducing_diag TS.F TS.E (eps 1).F (eps 1).E).continuous_iff.mpr
    exact k.snd.prodMk h.snd

lemma pIso (μ : TOP05.ChernSpec.ZRing) (i : U.Iso W')
    (A : Complexification U) (B : Complexification W') :
    pontryaginValue μ A 1 = pontryaginValue μ B 1 := by
  let x : Base := ⟨EuclideanSpace.single 0 1,by simp⟩
  have h := (i.equiv x).finrank_eq
  rw [VectorBundle.finrank_eq ℝ U.F U.E,VectorBundle.finrank_eq ℝ W'.F W'.E] at h
  exact (pontryaginNatural (Y := Base) μ (transport i h A) B 1).1

lemma restriction (D : Vertical E) (G : Gluing d) (μ : TOP05.ChernSpec.ZRing)
    (A : Complexification D.D) (T : Complexification (tangent G.X)) :
    hPullback ℤ (TopCat.ofHom (G.j.comp E.zero)) 4 (pontryaginValue μ T 1) =
      pontryaginValue μ A 1 := by
  obtain ⟨i⟩ := split D G
  obtain ⟨j⟩ := stabilize D
  obtain ⟨B⟩ := complexificationExists (Tpull G)
  obtain ⟨C⟩ := complexificationExists (D.D.sum TS)
  obtain ⟨L⟩ := complexificationExists ((D.D.sum TS).sum (eps 1))
  obtain ⟨R⟩ := complexificationExists (D.D.sum (eps 5))
  exact ((pontryaginNatural μ T T 1).2 (G.j.comp E.zero) B).symm.trans
    ((pIso μ i C B).symm.trans ((pontryaginStable μ C 1 L 1).symm.trans
      ((pIso μ j L R).trans (pontryaginStable μ A 5 R 1))))

lemma positive_line : signature (LinearMap.mul ℝ ℝ) = 1 := by
  let q := LinearMap.BilinMap.toQuadraticMap (LinearMap.mul ℝ ℝ)
  have h := le_sigPos_of_posDef q (V := ⊤) (by
    intro x hx
    exact mul_self_pos.mpr (show x.val ≠ 0 from fun e => hx (Subtype.ext e)))
  have t := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := q)
  simp only [finrank_top,Module.finrank_self] at h t
  change (sigPos q : ℤ) - sigNeg q = 1
  omega

lemma all_caps (G : Gluing d) {s : ZChain Base 4} (hs : fundamental ∅ s)
    {u : C4 E.A ℤ} (hu : Thom E u) (he : pull E.zero u s = 1) :
    Invariants G u s := by
  have : CompactSpace G.X := G.compact.1
  let M : P202Specs.LocalOrientation.Manifold 8 G.X :=
    G.dim ▸ CapSquare.topological G.X G.compact
  obtain ⟨o⟩ := CapSquare.cap_orientation G M
  exact CapSquare.orient_cap G hs hu he
    (CapSquare.sphere_middle hs (CapSquare.pull_closed _ hu.1) he)
    (CapSquare.cap_middle G hs hu he) (CapSquare.middle_duality M o)

lemma real_exact {X : Type} [TopologicalSpace X] {a z : C4 X ℤ} {b : ℤ}
    (h : exact4 (a - b • z)) : exact4 (realify a - (b : ℝ) • realify z) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨(Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap.comp v,fun w => ?_⟩
  change (a w : ℝ) - b * (z w : ℝ) =
    ((v (boundary ℤ ℤ (TopCat.of X) 3 w) : ℤ) : ℝ)
  rw [← hv]
  simp

lemma coefficient (D : Vertical E) (G : Gluing d) (μ : TOP05.ChernSpec.ZRing)
    (A : Complexification D.D) (T : Complexification (tangent G.X))
    (s : ZChain Base 4) (b : ℤ)
    (hb : ∀ a : cycles4 Base, cls a = pontryaginValue μ A 1 → value a s = b)
    (a : cycles4 G.X) (ha : cls a = pontryaginValue μ T 1) :
    pull (G.j.comp E.zero) (value a) s = b := by
  let i := TopCat.ofHom (G.j.comp E.zero)
  have h : hPullback ℤ i 4 (cls a) = pontryaginValue μ A 1 := by
    rw [ha]; exact restriction D G μ A T
  have t := hb _ ((P202.CupProduct.hPullback_homologyπ ℤ i 4 a).symm.trans h)
  unfold value at t
  rw [P202.CupProduct.cocycleValue_pullback ℤ i 4 a] at t
  exact t

theorem cap_invariants : statement := by
  intro E D d s hs u hu he μ A b hb
  refine ⟨CapSquare.glue_cap E d,fun G => ?_⟩
  obtain ⟨_,_,c,z,hc,hz,_,_,res,dual,gen,_,hr,basis,gram⟩ := all_caps G hs hu he
  refine ⟨c,z,LinearMap.mul ℝ ℝ,hc,hz,res,dual,⟨hr,basis,gram⟩,positive_line,?_⟩
  intro T
  obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective
    ((ordinaryCochains ℤ ℤ (TopCat.of G.X)).homologyπ 4)).mp inferInstance
      (pontryaginValue μ T 1)
  have hcl : closed (value a) := fun w => LinearMap.congr_fun
    (P202.CupProduct.cocycleValue_delta ℤ (TopCat.of G.X) 4 a) w
  let i := G.j.comp E.zero
  have one : pull i z s = 1 := by
    have t := CapSquare.eval_exact hs res
    exact (sub_eq_zero.mp (show pull i z s - pull E.zero u s = 0 from t)).trans he
  have ev : pull i (value a) s = b := coefficient D G μ A T s b hb a ha
  obtain ⟨m,hm,_⟩ := gen _ hcl
  have em : m = b := by
    have t := CapSquare.eval_exact hs (CapSquare.pull_exact i hm)
    change pull i (value a) s - m * pull i z s = 0 at t
    rw [ev,one,mul_one] at t
    exact (sub_eq_zero.mp t).symm
  subst m
  refine ⟨a,ha,hm,?_⟩
  have r := CapSquare.real_closed hcl
  have e := gram _ _ r r _ _ (real_exact hm) (real_exact hm)
  rw [CapSquare.real_pairing,← pow_two] at e
  exact_mod_cast e

end IndexGeometry.TOP08.CapNumbers
