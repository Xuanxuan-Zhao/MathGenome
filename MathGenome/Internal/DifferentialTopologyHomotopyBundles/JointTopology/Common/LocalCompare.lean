import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.LocalCompare
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.LocalSingularComplexes
noncomputable section
open CategoryTheory Opposite Classical
open scoped Simplicial DirectSum
open P202Specs.SingularChains (Simplex face chainMap)
open P202Specs.RelativeSingularChains (Pair chainQuotient)
open P202Specs.CohomologyPairs (quotientCochains)
open Top03Specs.LocalSingular (vertex postcompose chainDegree cochainDegree)
open JointTopology.LocalSystems
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace JointTopology.Compare
universe u v w
variable {R : Type u} [CommRing R] {X Y Z : TopCat.{w}}

private lemma chain_induct {L : System.{u,v} R X} {n : ℕ} {p : Chain L n → Prop}
    (c : Chain L n) (hz : p 0) (hg : ∀ s a, p (generator L s a))
    (ha : ∀ x y, p x → p y → p (x+y)) : p c :=
  DirectSum.induction_on c hz hg ha

lemma boundary_gen (L : System.{u,v} R X) (n : ℕ) (s : Simplex X (n+1)) (a : Fiber L s) :
    boundary L n (generator L s a) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • generator L (face i s) (faceTransport L i s a) := by
  unfold boundary generator
  rw [DirectSum.toModule_lof, LinearMap.sum_apply]
  rfl

lemma coboundary_eval (L : System.{u,v} R X) (n : ℕ) (b : Cochain L n) (s : Simplex X (n+1)) :
    coboundary L n b s =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • (faceTransport L i s).symm (b (face i s)) := by
  unfold coboundary
  rw [LinearMap.pi_apply, LinearMap.sum_apply]
  rfl

variable {L : System.{u,v} R X} {K : System.{u,v} R Y} {N : System.{u,v} R Z}

lemma push_gen (f : X ⟶ Y) (a : L ⟶ pullback f K) (n : ℕ) (s : Simplex X n) (x : Fiber L s) :
    push f a n (generator L s x) = generator K (postcompose f s) (a.app ⟨vertex s 0⟩ x) := by
  unfold push generator
  rw [DirectSum.toModule_lof]
  rfl

private lemma compare_d (L : System.{u,v} R X) (n : ℕ) (c : Chain L (n+1)) :
    (chainDegree (forgetSystem L) n).inv (boundary L n c) =
    (Top03Specs.LocalSingular.chains (forgetSystem L)).d ((n+1 : ℕ) : ℤ) n
      ((chainDegree (forgetSystem L) (n+1)).inv c) := by
  induction c using chain_induct with
  | hz => simp only [map_zero]
  | ha x y hx hy => simp only [map_add, hx, hy]
  | hg s a =>
    apply (chainDegree (forgetSystem L) n).toLinearEquiv.injective
    rw [CategoryTheory.Iso.toLinearEquiv_apply, Iso.inv_hom_id_apply, boundary_gen]
    exact (Top03.LocalSingular.differential X (forgetSystem L) n s a 0).1.symm

private lemma compare_δ (L : System.{u,v} R X) (n : ℕ) (b : Cochain L n) :
    (cochainDegree (forgetSystem L) (n+1)).inv (coboundary L n b) =
    (Top03Specs.LocalSingular.cochains (forgetSystem L)).d n ((n+1 : ℕ) : ℤ)
      ((cochainDegree (forgetSystem L) n).inv b) := by
  apply (cochainDegree (forgetSystem L) (n+1)).toLinearEquiv.injective
  rw [CategoryTheory.Iso.toLinearEquiv_apply, Iso.inv_hom_id_apply]
  funext s
  rw [coboundary_eval]
  exact (Top03.LocalSingular.differential X (forgetSystem L) n s 0 b).2.symm

theorem absolute : absoluteType.{u,v,w} := by
  intro R _ X L n
  refine ⟨⟨compare_d L n, compare_δ L n, ?_, ?_⟩, ?_, ?_⟩
  · intro c
    apply (chainDegree (forgetSystem L) n).symm.toLinearEquiv.injective
    rw [map_zero]
    change (chainDegree _ _).inv _ = _
    rw [compare_d, compare_d, ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
    rfl
  · intro b
    apply (cochainDegree (forgetSystem L) (n+2)).symm.toLinearEquiv.injective
    rw [map_zero]
    change (cochainDegree _ _).inv _ = _
    rw [compare_δ, compare_δ, ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
    rfl
  · intro c
    induction c using chain_induct with
    | hz => simp
    | ha x y hx hy => rw [map_add, hx, hy]
    | hg s a => rw [push_gen]; rfl
  · intro b; rfl

private lemma push_compare (f : X ⟶ Y) (a : L ⟶ pullback f K) (n : ℕ) (c : Chain L n) :
    push f a n c = Top03Specs.LocalSingular.chainsPostcomposeTerm f (forgetSystem K) (op ⦋n⦌)
    (Top03Specs.LocalSingular.chainsCoeffTerm
      (Functor.whiskerRight a (ModuleCat.restrictScalars (Int.castRingHom R))) (op ⦋n⦌) c) := by
  induction c using chain_induct with
  | hz => simp only [map_zero]
  | ha x y hx hy => simp only [map_add, hx, hy]
  | hg s x =>
    rw [push_gen]
    let t : forgetSystem L ⟶ Top03Specs.LocalSingular.pullback f (forgetSystem K) :=
      Functor.whiskerRight a (ModuleCat.restrictScalars (Int.castRingHom R))
    change _ = Top03Specs.LocalSingular.chainsPostcomposeTerm f (forgetSystem K) (op ⦋n⦌)
      (Top03Specs.LocalSingular.chainsCoeffTerm t _ (Top03Specs.LocalSingular.generator (forgetSystem L) s x))
    rw [Top03Specs.LocalSingular.chainsCoeffTerm_generator,
      Top03Specs.LocalSingular.chainsPostcomposeTerm_generator]
    rfl

open Top03Specs.LocalSingular (simplexArrow)

private lemma transport_natural (f : X ⟶ Y) (a : L ⟶ pullback f K) {n : ℕ}
    (s : Simplex X (n+1)) (i : Fin (n+2)) (x : Fiber L s) :
    a.app ⟨vertex (face i s) 0⟩ (faceTransport L i s x) =
      faceTransport K i (postcompose f s) (a.app ⟨vertex s 0⟩ x) :=
  congrArg (fun h : Fiber L s ⟶ Fiber K (face i (postcompose f s)) => h x)
    (a.naturality (simplexArrow (SimplexCategory.δ i).op s))

private lemma inverse_natural (f : X ⟶ Y) (a : pullback f K ⟶ L) {n : ℕ}
    (s : Simplex X (n+1)) (i : Fin (n+2)) (x : Fiber K (face i (postcompose f s))) :
    (faceTransport L i s).symm (a.app ⟨vertex (face i s) 0⟩ x) =
      a.app ⟨vertex s 0⟩ ((faceTransport K i (postcompose f s)).symm x) := by
  apply (faceTransport L i s).injective
  rw [LinearEquiv.apply_symm_apply]
  have h : ∀ y : Fiber K (postcompose f s),
      a.app ⟨vertex (face i s) 0⟩ (faceTransport K i (postcompose f s) y) =
      faceTransport L i s (a.app ⟨vertex s 0⟩ y) := fun y =>
    congrArg (fun h : Fiber K (postcompose f s) ⟶ Fiber L (face i s) => h y)
      (a.naturality (simplexArrow (SimplexCategory.δ i).op s))
  rw [← h, LinearEquiv.apply_symm_apply]

lemma pull_eval (f : X ⟶ Y) (a : pullback f K ⟶ L) (n : ℕ) (b : Cochain K n) (s : Simplex X n) :
    pull f a n b s = a.app ⟨vertex s 0⟩ (b (postcompose f s)) := rfl

theorem maps : mapsType.{u,v,w} := by
  intro R _ X Y L K f n
  constructor
  · intro a
    refine ⟨⟨push_compare f a n, ?_⟩, ?_⟩
    · intro c
      induction c using chain_induct with
      | hz => simp only [map_zero]
      | ha x y hx hy => simp only [map_add, hx, hy]
      | hg s x =>
        rw [push_gen, boundary_gen, boundary_gen, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_zsmul, push_gen, transport_natural]
        rfl
    · intro Z N g b c
      induction c using chain_induct with
      | hz => simp only [map_zero]
      | ha x y hx hy => simp only [map_add, hx, hy]
      | hg s x => rw [push_gen, push_gen, push_gen]; rfl
  · intro a
    refine ⟨⟨fun _ => rfl, ?_⟩, ?_⟩
    · intro b
      funext s
      rw [coboundary_eval, pull_eval, coboundary_eval, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul, pull_eval, inverse_natural]
      rfl
    · intro Z N g b c; rfl

def subPush (P : Pair.{w}) (A : System.{u,v} R P.space) (n : ℕ) :=
  push P.inclusion (K := A) (𝟙 (pullback P.inclusion A)) n

lemma supported_range (P : Pair.{w}) (A : System.{u,v} R P.space) (n : ℕ) :
    supported P A n = (subPush P A n).range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, x, rfl⟩
    obtain ⟨t, rfl⟩ := (P202.RelativeSingularChains.simplex_image P n s).mpr hs
    refine ⟨generator (pullback P.inclusion A) t x, ?_⟩
    unfold subPush
    rw [push_gen]
    rfl
  · rintro _ ⟨c, rfl⟩
    induction c using chain_induct with
    | hz => rw [map_zero]; exact Submodule.zero_mem _
    | ha x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | hg s x =>
      unfold subPush
      rw [push_gen]
      exact Submodule.subset_span ⟨postcompose P.inclusion s, fun y =>
        (Top03Specs.LocalSingular.realize s y).property, _, rfl⟩

open Top03Specs.LocalSingular (chainInclusion simplicialPostcompose chainsPostcomposeTerm)
open P202Specs.SingularChains (degreeEmbedding)

lemma inclusion_degree (P : Pair.{w}) (A : System.{u,v} R P.space) (n : ℕ)
    (c : Chain (pullback P.inclusion A) n) :
    (chainInclusion P (forgetSystem A)).f (n : ℤ)
      ((chainDegree (forgetSystem (pullback P.inclusion A)) n).inv c) =
      (chainDegree (forgetSystem A) n).inv (subPush P A n c) := by
  let f := (AlgebraicTopology.alternatingFaceMapComplex _).map
    (simplicialPostcompose P.inclusion (forgetSystem A))
  have hf : (chainInclusion P (forgetSystem A)).f (n : ℤ) =
      (chainDegree (forgetSystem (pullback P.inclusion A)) n).hom ≫ f.f n ≫
        (chainDegree (forgetSystem A) n).inv :=
    HomologicalComplex.extendMap_f f (degreeEmbedding 0) (i := n) (i' := (n : ℤ)) (Int.zero_add _)
  erw [hf, ModuleCat.comp_apply, Iso.inv_hom_id_apply, ModuleCat.comp_apply]

theorem pairs : pairsType.{u,v,w} := by
  intro R _ P A n
  obtain ⟨⟨_, _, hd, hδ⟩, hi, hj⟩ := absolute A n
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c
      rw [supported_range]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨_, inclusion_degree P A n x⟩
      · rintro ⟨x, hx⟩
        refine ⟨(chainDegree (forgetSystem (pullback P.inclusion A)) n).hom x, ?_⟩
        apply (chainDegree (forgetSystem A) n).symm.toLinearEquiv.injective
        change (chainDegree (forgetSystem A) n).inv _ = _
        rw [← inclusion_degree, Iso.hom_inv_id_apply]
        exact hx
    · intro b
      change Top03Specs.LocalSingular.IsVanishing P (forgetSystem A) n b ↔ _
      rw [← Top03.LocalSingular.relative_cochains_vanishing]
      apply exists_congr
      intro z
      constructor
      · intro h
        rw [← h, Iso.hom_inv_id_apply]
      · intro h
        rw [h, Iso.inv_hom_id_apply]
    · intro c
      obtain ⟨x, rfl⟩ := (supported P A (n+2)).mkQ_surjective c
      change (supported P A n).mkQ (boundary A n (boundary A (n+1) x)) = 0
      rw [hd, map_zero]
    · exact fun b => Subtype.ext (hδ b.val)
    · intro c
      obtain ⟨x, rfl⟩ := (supported P A n).mkQ_surjective c
      exact congrArg (supported P A n).mkQ (hi x)
    · exact fun b => Subtype.ext (hj b.val)
  · intro Q B f
    obtain ⟨h, k⟩ := maps (L := A) (K := B) f.map n
    constructor
    · intro a
      constructor
      · intro c
        obtain ⟨x, rfl⟩ := (supported P A (n+1)).mkQ_surjective c
        exact congrArg (supported Q B n).mkQ ((h a).1.2 x)
      · intro D E g b c
        obtain ⟨x, rfl⟩ := (supported P A n).mkQ_surjective c
        exact congrArg (supported D E n).mkQ ((h a).2 g.map b x)
    · intro a
      exact ⟨fun c => Subtype.ext ((k a).1.2 c.val),
        fun g b c => Subtype.ext ((k a).2 g.map b c.val)⟩

lemma coordinates_gen (X : TopCat.{w}) (M : ModuleCat.{v} R) (n : ℕ)
    (s : Simplex X n) (a : M) :
    coordinates X M n (generator (constant X M) s a) = Finsupp.single s a := by
  change (finsuppLEquivDirectSum R M (Simplex X n)).symm
    (DirectSum.lof R _ (fun _ : Simplex X n => M) s a) = _
  simp

lemma evaluate_single (X : TopCat.{w}) (M : ModuleCat.{v} R) (n : ℕ)
    (b : Cochain (constant X M) n) (s : Simplex X n) :
    evaluate X M n b (Finsupp.single s 1) = b s := by
  simp [evaluate, Finsupp.llift, Finsupp.lift_apply]

private lemma compare_constant (X : TopCat.{w}) (M : ModuleCat.{v} R) (n : ℕ) :
    constantComparison X M n := by
  refine ⟨coordinates_gen X M n, evaluate_single X M n, ?_, ?_⟩
  · intro c
    induction c using chain_induct with
    | hz => simp only [map_zero]
    | ha x y hx hy => simp only [map_add, hx, hy]
    | hg s x =>
      rw [coordinates_gen, P202.SingularChains.boundary_single, boundary_gen, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul, coordinates_gen]
      rfl
  · intro b
    apply LinearMap.congr_fun (g := (evaluate X M n b).comp
      (P202Specs.SingularChains.boundary R R X n))
    apply Finsupp.lhom_ext'
    intro s
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, evaluate_single, coboundary_eval]
    erw [P202.SingularChains.boundary_single R R X n s 1, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    erw [map_zsmul, evaluate_single]
    rfl

private lemma compare_constant_map (f : X ⟶ Y) {M W : ModuleCat.{v} R} (g : M ⟶ W) (n : ℕ) :
    constantNaturality f g n := by
  constructor
  · intro c
    induction c using chain_induct with
    | hz => simp only [map_zero]
    | ha x y hx hy => simp only [map_add, hx, hy]
    | hg s x =>
      rw [push_gen, coordinates_gen, coordinates_gen, P202.SingularChains.chainMap_single]
      exact (Finsupp.mapRange_single (f := g.hom) (hf := g.hom.map_zero)).symm
  · intro b
    apply LinearMap.congr_fun (g := g.hom.comp ((evaluate Y M n b).comp
      ((chainMap R R f).f n).hom))
    apply Finsupp.lhom_ext'
    intro s
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, evaluate_single, pull_eval]
    erw [P202.SingularChains.chainMap_single R R f n s 1, evaluate_single]
    rfl

private lemma constant_support (P : Pair.{w}) (M : ModuleCat.{v} R) (n : ℕ) :
    (supported P (constant P.space M) n).map (coordinates P.space M n).toLinearMap =
      ((chainMap R M P.inclusion).f n).hom.range := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, x, rfl⟩
    obtain ⟨t, rfl⟩ := (P202.RelativeSingularChains.simplex_image P n s).mpr hs
    refine ⟨Finsupp.single t x, ?_⟩
    rw [P202.SingularChains.chainMap_single, LinearEquiv.coe_coe, coordinates_gen]
  · rintro _ ⟨c, rfl⟩
    obtain ⟨z, rfl⟩ := (coordinates P.sub M n).surjective c
    induction z using chain_induct with
    | hz => rw [map_zero, map_zero]; exact Submodule.zero_mem _
    | ha x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
    | hg s x =>
      rw [coordinates_gen, P202.SingularChains.chainMap_single]
      exact ⟨_, Submodule.subset_span ⟨postcompose P.inclusion s, fun y =>
        (Top03Specs.LocalSingular.realize s y).property, x, rfl⟩,
        coordinates_gen P.space M n _ x⟩

private lemma compare_constant_relative (P : Pair.{w}) (M : ModuleCat.{v} R) (n : ℕ) :
    constantRelative P M n := by
  constructor
  · exact ⟨Submodule.Quotient.equiv _ _ (coordinates P.space M n) (constant_support P M n),
      fun _ => rfl⟩
  · obtain ⟨e, he⟩ := P202.CohomologyPairs.quotient_vanishing R M P n
    have h : (vanishing P (constant P.space M) n).map (evaluate P.space M n).toLinearMap =
        P202Specs.CohomologyPairs.vanishingCochains R M P n := by
      ext a
      obtain ⟨b, rfl⟩ := (evaluate P.space M n).surjective a
      rw [P202.CohomologyPairs.vanishing_on_simplices]
      simp only [evaluate_single]
      constructor
      · rintro ⟨z, hz, heq⟩
        exact (evaluate P.space M n).injective heq ▸ hz
      · exact fun hb => ⟨b, hb, rfl⟩
    let d := (evaluate P.space M n).ofSubmodules _ _ h
    refine ⟨d.trans e.symm, fun b c => ?_⟩
    rw [LinearEquiv.trans_apply, ← he, LinearEquiv.apply_symm_apply]
    rfl

theorem constants : constantsType.{u,v,w} := by
  intro R _ M n
  exact ⟨fun X => compare_constant X M n, fun P => compare_constant_relative P M n,
    fun f _ g => compare_constant_map f g n⟩


open CategoryTheory.Limits
open Top03Specs.LocalSingular (relativeChains relativeCochains chainProjection cochainInclusion
  relativeChainDegree)
universe t

theorem families : familiesType.{v,t} := by
  intro ι U V _ _ e
  refine ⟨⟨AddEquiv.piCongrRight e, fun _ _ => rfl⟩, DirectSum.congrAddEquiv e, ?_⟩
  intro i x
  exact DirectSum.map_of (fun j => (e j).toAddMonoidHom) i x

private lemma chainEquivalence (P : Pair.{w}) (A : System.{u,v} R P.space) (n : ℕ) :
    ∃ e : RelativeChain P A n ≃+ (relativeChains P (forgetSystem A)).X (n : ℤ),
    ∀ c, e ((supported P A n).mkQ c) = (chainProjection P (forgetSystem A)).f (n : ℤ)
      ((chainDegree (forgetSystem A) n).inv c) := by
  let S := supported P A n
  let F := forgetSystem A
  let q := (chainInclusion P F).f (n : ℤ)
  let d : Chain A n ≃ₗ[ℤ] (Top03Specs.LocalSingular.chains F).X (n : ℤ) :=
    (chainDegree F n).symm.toLinearEquiv.toAddEquiv.toIntLinearEquiv
      (modM := AddCommGroup.toIntModule (Chain A n)) (modM₂ := inferInstance)
  have h : (S.restrictScalars ℤ).map d.toLinearMap = q.hom.range := by
    ext x
    obtain ⟨c, rfl⟩ := d.surjective x
    have hc : c ∈ S ↔ d c ∈ q.hom.range := (pairs P A n).1.1 c
    rw [← hc]
    constructor
    · rintro ⟨b, hb, he⟩
      exact d.injective he ▸ hb
    · exact fun hc => ⟨c, hc, rfl⟩
  let r := relativeChainDegree P F n
  let e := (Submodule.Quotient.equiv _ _ d h).trans r.symm.toLinearEquiv
  refine ⟨(Submodule.Quotient.restrictScalarsEquiv ℤ S).symm.toAddEquiv.trans e.toAddEquiv, ?_⟩
  intro c
  apply r.toLinearEquiv.injective
  change r.hom (r.inv (q.hom.range.mkQ (d c))) =
    r.hom ((chainProjection P F).f (n : ℤ) (d c))
  rw [Iso.inv_hom_id_apply]
  let ev := HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℤ) (n : ℤ)
  have hp := congrArg (fun f => f (d c)) (PreservesCokernel.π_iso_hom ev (chainInclusion P F))
  change (PreservesCokernel.iso ev (chainInclusion P F)).hom
    ((chainProjection P F).f (n : ℤ) (d c)) = cokernel.π q (d c) at hp
  change _ = (ModuleCat.cokernelIsoRangeQuotient q).hom
    ((PreservesCokernel.iso ev (chainInclusion P F)).hom _)
  rw [hp]
  exact (congrArg (fun f : (Top03Specs.LocalSingular.chains F).X (n : ℤ) ⟶ _ => f (d c))
    (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom q)).symm

private lemma cochainEquivalence (P : Pair.{w}) (A : System.{u,v} R P.space) (n : ℕ) :
    ∃ d : RelativeCochain P A n ≃+ (relativeCochains P (forgetSystem A)).X (n : ℤ),
    ∀ b, (cochainInclusion P (forgetSystem A)).f (n : ℤ) (d b) =
      (cochainDegree (forgetSystem A) n).inv b.val := by
  let F := forgetSystem A
  let i := (cochainInclusion P F).f (n : ℤ)
  have hi : Function.Injective i := (ModuleCat.mono_iff_injective i).mp (by
    dsimp only [i, cochainInclusion]; infer_instance)
  let d := cochainDegree F n
  have hv := (pairs P A n).1.2.1
  choose f hf using fun b : RelativeCochain P A n => (hv b.val).mp b.property
  let g : RelativeCochain P A n →+ (relativeCochains P F).X (n : ℤ) :=
    { toFun := f
      map_zero' := by
        apply hi
        change i (f 0) = i 0
        erw [hf, map_zero, map_zero]
      map_add' := by
        intro b c
        apply hi
        change i (f (b+c)) = i (f b + f c)
        erw [map_add (ConcreteCategory.hom i), hf, hf, hf]
        exact map_add (ConcreteCategory.hom d.inv) b.val c.val }
  refine ⟨AddEquiv.ofBijective g ⟨?_, ?_⟩, hf⟩
  · intro b c h
    apply Subtype.ext
    apply d.symm.toLinearEquiv.injective
    exact (hf b).symm.trans ((congrArg (fun z => i z) h).trans (hf c))
  · intro z
    have hz : d.hom (i z) ∈ vanishing P A n := (hv _).mpr ⟨z, (Iso.hom_inv_id_apply d _).symm⟩
    refine ⟨⟨_, hz⟩, hi ?_⟩
    exact (hf ⟨_, hz⟩).trans (Iso.hom_inv_id_apply d _)

theorem relativeEquivalences : relativeEquivalencesType.{u,v,w} := by
  intro R _ P A
  choose e he using chainEquivalence P A
  choose d hd using cochainEquivalence P A
  refine ⟨e, d, fun n => ⟨he n, hd n, ?_, ?_⟩⟩
  · intro c
    obtain ⟨x, rfl⟩ := (supported P A (n+1)).mkQ_surjective c
    change e n ((supported P A n).mkQ (boundary A n x)) = _
    rw [he, he, compare_d]
    exact (congrArg (fun f => f ((chainDegree (forgetSystem A) (n+1)).inv x))
      ((chainProjection P (forgetSystem A)).comm ((n+1 : ℕ) : ℤ) n)).symm
  · intro b
    let i := cochainInclusion P (forgetSystem A)
    have hi : Function.Injective (i.f ((n+1 : ℕ) : ℤ)) :=
      (ModuleCat.mono_iff_injective _).mp (by dsimp only [i, cochainInclusion]; infer_instance)
    apply hi
    erw [hd]
    change (cochainDegree (forgetSystem A) (n+1)).inv (coboundary A n b.val) = _
    rw [compare_δ, ← hd n b]
    exact congrArg (fun f => f (d n b)) (i.comm n ((n+1 : ℕ) : ℤ))

end JointTopology.Compare
