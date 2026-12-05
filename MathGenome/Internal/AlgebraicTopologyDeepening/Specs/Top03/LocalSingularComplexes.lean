import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.LocalSystems
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.Pairs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-! Singular chains and cochains with a local system on an arbitrary space. -/

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial DirectSum
open Convexity

noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false
set_option linter.checkUnivs false

namespace Top03Specs.LocalSingular
universe u v

open P202Specs.SingularChains (Simplex simplexEquiv face degreeEmbedding)
open P202Specs.RelativeSingularChains (Pair)

abbrev Domain (n : SimplexCategoryᵒᵖ) := StdSimplex ℝ (Fin (n.unop.len + 1))

/-- The actual straight segment, before applying the singular simplex. -/
def straightPath {n : SimplexCategoryᵒᵖ} (a b : Domain n) : Path a b where
  toContinuousMap := ⟨fun t ↦ convexCombPair (R := ℝ) (unitInterval.symm t) t
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) a b,
    StdSimplex.continuous_convexCombPair a b⟩
  source' := by simp
  target' := by simp

private theorem domainContractible (n : SimplexCategoryᵒᵖ) : ContractibleSpace (Domain n) := by
  let f : Domain n → Fin (n.unop.len + 1) → ℝ := fun x ↦ x.weights
  have hf : Topology.IsEmbedding f := StdSimplex.isEmbedding_toFun_comp_weights _ _
  have hr : Set.range f = stdSimplex ℝ (Fin (n.unop.len + 1)) := by
    rw [StdSimplex.range_toFun_comp_weights]
    ext x
    simp [stdSimplex]
  haveI : ContractibleSpace (Set.range f) := by
    have hne := Set.range_nonempty f
    rw [hr] at hne ⊢
    exact (convex_stdSimplex ℝ _).contractibleSpace hne
  exact (hf.toHomeomorph).contractibleSpace_iff.mpr inferInstance

variable {X : TopCat.{u}}

abbrev Index (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ) := (TopCat.toSSet.obj X).obj n
abbrev realize (s : Index X n) : C(Domain n, X) := X.toSSetObjEquiv n s
abbrev initial (n : SimplexCategoryᵒᵖ) : Domain n := StdSimplex.single 0
abbrev vertex (s : Simplex X n) (i : Fin (n + 1)) : X :=
  simplexEquiv X n s (StdSimplex.single i)

abbrev precompose {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) (s : Index X i) : Index X j :=
  (TopCat.toSSet.obj X).map f s

/-- The path from the first vertex of a simplex to the first vertex of its
precomposition, traced in the original simplex. -/
def simplexArrow {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) (s : Index X i) :
    FundamentalGroupoid.mk (realize s (initial i)) ⟶
      FundamentalGroupoid.mk (realize (precompose f s) (initial j)) :=
  (FundamentalGroupoid.map (realize s)).map
    (FundamentalGroupoid.fromPath
      ⟦straightPath (initial i) ((SimplexCategory.toTop₀.map f.unop) (initial j))⟧)

private theorem map_path_heq {i : SimplexCategoryᵒᵖ} (f : C(Domain i, X))
    {a b c : Domain i} (h : b = c) (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient a c) :
    HEq ((FundamentalGroupoid.map f).map (FundamentalGroupoid.fromPath p))
      ((FundamentalGroupoid.map f).map (FundamentalGroupoid.fromPath q)) := by
  subst c
  letI := domainContractible i
  rw [Subsingleton.elim p q]

theorem simplexArrow_id {i : SimplexCategoryᵒᵖ} (s : Index X i) :
    HEq (simplexArrow (𝟙 i) s) (𝟙 (FundamentalGroupoid.mk (realize s (initial i)))) := by
  change HEq ((FundamentalGroupoid.map (realize s)).map
    (FundamentalGroupoid.fromPath ⟦straightPath (initial i) _⟧))
    ((FundamentalGroupoid.map (realize s)).map (𝟙 (FundamentalGroupoid.mk (initial i))))
  apply map_path_heq
  change (SimplexCategory.toTop₀.map (𝟙 i.unop)) (initial i) = initial i
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem simplexArrow_comp {i j k : SimplexCategoryᵒᵖ} (f : i ⟶ j) (g : j ⟶ k)
    (s : Index X i) :
    HEq (simplexArrow (f ≫ g) s) (simplexArrow f s ≫ simplexArrow g (precompose f s)) := by
  let F := FundamentalGroupoid.map (realize s)
  let G := FundamentalGroupoid.map (SimplexCategory.toTop₀.map f.unop).hom
  let H := FundamentalGroupoid.map (SimplexCategory.toTop₀.map g.unop).hom
  let a := initial i
  let b := initial j
  let c := initial k
  let p : FundamentalGroupoid.mk a ⟶ G.obj ⟨b⟩ :=
    FundamentalGroupoid.fromPath ⟦straightPath a (G.obj ⟨b⟩).as⟧
  let q : FundamentalGroupoid.mk b ⟶ H.obj ⟨c⟩ :=
    FundamentalGroupoid.fromPath ⟦straightPath b (H.obj ⟨c⟩).as⟧
  change HEq (simplexArrow (f ≫ g) s) (F.map p ≫ (G ⋙ F).map q)
  change HEq (simplexArrow (f ≫ g) s) (F.map p ≫ F.map (G.map q))
  rw [← F.map_comp]
  apply map_path_heq
  change (SimplexCategory.toTop₀.map (g.unop ≫ f.unop)) c =
    (SimplexCategory.toTop₀.map f.unop) ((SimplexCategory.toTop₀.map g.unop) c)
  rw [CategoryTheory.Functor.map_comp]
  rfl

private theorem precompose_id {i : SimplexCategoryᵒᵖ} (s : Index X i) :
    precompose (𝟙 i) s = s := congrArg (fun h : Index X i ⟶ Index X i ↦ h s) ((TopCat.toSSet.obj X).map_id i)

private theorem precompose_comp {i j k : SimplexCategoryᵒᵖ} (f : i ⟶ j) (g : j ⟶ k)
    (s : Index X i) :
    precompose (f ≫ g) s = precompose g (precompose f s) :=
  congrArg (fun h : Index X i ⟶ Index X k ↦ h s) ((TopCat.toSSet.obj X).map_comp f g)

abbrev Fiber (L : LocalSystem.{u,v} X) (s : Index X i) :=
  L.fiber (realize s (initial i))

abbrev ChainTerm (L : LocalSystem.{u,v} X) (i : SimplexCategoryᵒᵖ) :=
  ⨁ s : Index X i, Fiber L s

abbrev CochainTerm (L : LocalSystem.{u,v} X) (i : SimplexCategoryᵒᵖ) :=
  (s : Index X i) → Fiber L s

instance (priority := 1200) chainTermModule (L : LocalSystem.{u,v} X)
    (i : SimplexCategoryᵒᵖ) : Module ℤ (ChainTerm L i) :=
  DirectSum.instModule (M := fun s : Index X i ↦ Fiber L s)

instance (priority := 1200) cochainTermModule (L : LocalSystem.{u,v} X)
    (i : SimplexCategoryᵒᵖ) : Module ℤ (CochainTerm L i) :=
  Pi.module (Index X i) (fun s ↦ Fiber L s) ℤ

def generator (L : LocalSystem.{u,v} X) {i : SimplexCategoryᵒᵖ} (s : Index X i) :
    Fiber L s →ₗ[ℤ] ChainTerm L i :=
  DirectSum.lof ℤ (Index X i) (fun s ↦ Fiber L s) s

def chainOperator (L : LocalSystem.{u,v} X) {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    ChainTerm L i →ₗ[ℤ] ChainTerm L j :=
  DirectSum.toModule (M := fun s : Index X i ↦ Fiber L s) ℤ _ _ fun s ↦ (generator L (precompose f s)).comp
    (L.map (simplexArrow f s)).hom

def cochainOperator (L : LocalSystem.{u,v} X) {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    CochainTerm L j →ₗ[ℤ] CochainTerm L i :=
  LinearMap.pi (φ := fun s : Index X i ↦ Fiber L s) fun s ↦ (L.map (inv (simplexArrow f s))).hom.comp
    (LinearMap.proj (φ := fun t : Index X j ↦ Fiber L t) (precompose f s))

@[simp]
theorem chainOperator_generator (L : LocalSystem.{u,v} X) {i j : SimplexCategoryᵒᵖ}
    (f : i ⟶ j) (s : Index X i) (a : Fiber L s) :
    chainOperator L f (generator L s a) =
      generator L (precompose f s) (L.map (simplexArrow f s) a) :=
  DirectSum.toModule_lof _ _ _

@[simp]
theorem cochainOperator_apply (L : LocalSystem.{u,v} X) {i j : SimplexCategoryᵒᵖ}
    (f : i ⟶ j) (a : CochainTerm L j) (s : Index X i) :
    cochainOperator L f a s = L.map (inv (simplexArrow f s)) (a (precompose f s)) := rfl

private theorem generator_arrow_congr (L : LocalSystem.{u,v} X) {i j : SimplexCategoryᵒᵖ}
    (s : Index X i) {t t' : Index X j}
    (p : FundamentalGroupoid.mk (realize s (initial i)) ⟶
      FundamentalGroupoid.mk (realize t (initial j)))
    (q : FundamentalGroupoid.mk (realize s (initial i)) ⟶
      FundamentalGroupoid.mk (realize t' (initial j)))
    (h : t = t') (hp : HEq p q) (a : Fiber L s) :
    generator L t (L.map p a) = generator L t' (L.map q a) := by
  subst t'
  rw [eq_of_heq hp]

private theorem cochain_arrow_congr (L : LocalSystem.{u,v} X) {i j : SimplexCategoryᵒᵖ}
    (s : Index X i) {t t' : Index X j}
    (p : FundamentalGroupoid.mk (realize s (initial i)) ⟶
      FundamentalGroupoid.mk (realize t (initial j)))
    (q : FundamentalGroupoid.mk (realize s (initial i)) ⟶
      FundamentalGroupoid.mk (realize t' (initial j)))
    (h : t = t') (hp : HEq p q) (a : CochainTerm L j) :
    L.map (inv p) (a t) = L.map (inv q) (a t') := by
  subst t'
  rw [eq_of_heq hp]

/-- Chains with transport form a simplicial module. -/
def simplicialChains (L : LocalSystem.{u,v} X) : SimplicialObject (ModuleCat.{max u v} ℤ) where
  obj i := ModuleCat.of ℤ (ChainTerm L i)
  map f := ModuleCat.ofHom (chainOperator L f)
  map_id i := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro s
    ext a : 1
    change chainOperator L (𝟙 i) (generator L s a) = generator L s a
    rw [chainOperator_generator]
    trans generator L s (L.map (𝟙 (FundamentalGroupoid.mk (realize s (initial i)))) a)
    · exact generator_arrow_congr L s _ _ (precompose_id s) (simplexArrow_id s) a
    · rw [CategoryTheory.Functor.map_id]; rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro s
    ext a : 1
    change chainOperator L (f ≫ g) (generator L s a) =
      chainOperator L g (chainOperator L f (generator L s a))
    simp only [chainOperator_generator]
    rw [← ModuleCat.comp_apply, ← CategoryTheory.Functor.map_comp]
    exact generator_arrow_congr L s _ _ (precompose_comp f g s) (simplexArrow_comp f g s) a

/-- The reversed transports give a cosimplicial module of all cochain values. -/
def cosimplicialCochains (L : LocalSystem.{u,v} X) :
    CosimplicialObject (ModuleCat.{max u v} ℤ) where
  obj i := ModuleCat.of ℤ (CochainTerm L (op i))
  map f := ModuleCat.ofHom (cochainOperator L f.op)
  map_id i := by
    apply ModuleCat.hom_ext
    ext a s : 2
    change cochainOperator L (𝟙 (op i)) a s = a s
    rw [cochainOperator_apply]
    trans L.map (inv (𝟙 (FundamentalGroupoid.mk (realize s (initial (op i)))))) (a s)
    · exact cochain_arrow_congr L s _ _ (precompose_id s) (simplexArrow_id s) a
    · rw [IsIso.inv_id, CategoryTheory.Functor.map_id]; rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    ext a s : 2
    change cochainOperator L (g.op ≫ f.op) a s =
      cochainOperator L g.op (cochainOperator L f.op a) s
    simp only [cochainOperator_apply]
    rw [← ModuleCat.comp_apply, ← CategoryTheory.Functor.map_comp, ← IsIso.inv_comp]
    exact cochain_arrow_congr L s _ _ (precompose_comp g.op f.op s)
      (simplexArrow_comp g.op f.op s) a

def chainsNat (L : LocalSystem.{u,v} X) : ChainComplex (ModuleCat.{max u v} ℤ) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj (simplicialChains L)

def cochainsNat (L : LocalSystem.{u,v} X) : CochainComplex (ModuleCat.{max u v} ℤ) ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).obj (cosimplicialCochains L)

def cochainEmbedding : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℤ) :=
  ComplexShape.Embedding.mk' _ _ (fun n ↦ (n : ℤ))
    (by intro i j h; exact Int.ofNat_inj.mp h)
    (by intro i j; change i + 1 = j ↔ (i : ℤ) + 1 = j; omega)

instance : cochainEmbedding.IsRelIff := by unfold cochainEmbedding; infer_instance

def chains (L : LocalSystem.{u,v} X) : ChainComplex (ModuleCat.{max u v} ℤ) ℤ :=
  (chainsNat L).extend (degreeEmbedding 0)

def cochains (L : LocalSystem.{u,v} X) : CochainComplex (ModuleCat.{max u v} ℤ) ℤ :=
  (cochainsNat L).extend cochainEmbedding

abbrev homology (L : LocalSystem.{u,v} X) (n : ℤ) := (chains L).homology n
abbrev cohomology (L : LocalSystem.{u,v} X) (n : ℤ) := (cochains L).homology n

/-- Restriction of a local system along any continuous map. -/
abbrev pullback {Y : TopCat.{u}} (f : X ⟶ Y) (L : LocalSystem.{u,v} Y) :
    LocalSystem.{u,v} X := FundamentalGroupoid.map f.hom ⋙ L

abbrev postcompose {Y : TopCat.{u}} (f : X ⟶ Y) {i : SimplexCategoryᵒᵖ}
    (s : Index X i) : Index Y i := (TopCat.toSSet.map f).app i s

private theorem precompose_postcompose {Y : TopCat.{u}} (f : X ⟶ Y)
    {i j : SimplexCategoryᵒᵖ} (g : i ⟶ j) (s : Index X i) :
    postcompose f (precompose g s) = precompose g (postcompose f s) :=
  congrArg (fun h : Index X i ⟶ Index Y j ↦ h s) ((TopCat.toSSet.map f).naturality g)

private theorem postcompose_arrow {Y : TopCat.{u}} (f : X ⟶ Y)
    {i j : SimplexCategoryᵒᵖ} (g : i ⟶ j) (s : Index X i) :
    HEq ((FundamentalGroupoid.map f.hom).map (simplexArrow g s))
      (simplexArrow g (postcompose f s)) := by
  rfl

def chainsPostcomposeTerm {Y : TopCat.{u}} (f : X ⟶ Y) (L : LocalSystem.{u,v} Y)
    (i : SimplexCategoryᵒᵖ) : ChainTerm (pullback f L) i →ₗ[ℤ] ChainTerm L i :=
  DirectSum.toModule (M := fun s : Index X i ↦ Fiber (pullback f L) s) ℤ _ _
    (fun s ↦ generator L (postcompose f s))

@[simp]
theorem chainsPostcomposeTerm_generator {Y : TopCat.{u}} (f : X ⟶ Y)
    (L : LocalSystem.{u,v} Y) {i : SimplexCategoryᵒᵖ} (s : Index X i)
    (a : Fiber (pullback f L) s) :
    chainsPostcomposeTerm f L i (generator (pullback f L) s a) =
      generator L (postcompose f s) a :=
  DirectSum.toModule_lof _ _ _

def cochainsRestrictTerm {Y : TopCat.{u}} (f : X ⟶ Y) (L : LocalSystem.{u,v} Y)
    (i : SimplexCategoryᵒᵖ) : CochainTerm L i →ₗ[ℤ] CochainTerm (pullback f L) i :=
  LinearMap.pi (φ := fun s : Index X i ↦ Fiber (pullback f L) s)
    (fun s ↦ LinearMap.proj (φ := fun t : Index Y i ↦ Fiber L t) (postcompose f s))

@[simp]
theorem cochainsRestrictTerm_apply {Y : TopCat.{u}} (f : X ⟶ Y) (L : LocalSystem.{u,v} Y)
    {i : SimplexCategoryᵒᵖ} (a : CochainTerm L i) (s : Index X i) :
    cochainsRestrictTerm f L i a s = a (postcompose f s) := rfl

def simplicialPostcompose {Y : TopCat.{u}} (f : X ⟶ Y) (L : LocalSystem.{u,v} Y) :
    simplicialChains (pullback f L) ⟶ simplicialChains L where
  app i := ModuleCat.ofHom (chainsPostcomposeTerm f L i)
  naturality i j g := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro s
    ext a : 1
    change chainsPostcomposeTerm f L j (chainOperator (pullback f L) g
      (generator (pullback f L) s a)) =
      chainOperator L g (chainsPostcomposeTerm f L i (generator (pullback f L) s a))
    simp only [chainOperator_generator, chainsPostcomposeTerm_generator]
    exact generator_arrow_congr L (postcompose f s) _ _ (precompose_postcompose f g s)
      (postcompose_arrow f g s) a

def cosimplicialRestrict {Y : TopCat.{u}} (f : X ⟶ Y) (L : LocalSystem.{u,v} Y) :
    cosimplicialCochains L ⟶ cosimplicialCochains (pullback f L) where
  app i := ModuleCat.ofHom (cochainsRestrictTerm f L (op i))
  naturality i j g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    funext s
    change cochainsRestrictTerm f L (op j) (cochainOperator L g.op a) s =
      cochainOperator (pullback f L) g.op (cochainsRestrictTerm f L (op i) a) s
    simp only [cochainsRestrictTerm_apply, cochainOperator_apply]
    change _ = L.map ((FundamentalGroupoid.map f.hom).map (inv (simplexArrow g.op s))) _
    rw [(FundamentalGroupoid.map f.hom).map_inv (simplexArrow g.op s)]
    exact (cochain_arrow_congr L (postcompose f s) _ _ (precompose_postcompose f g.op s)
      (postcompose_arrow f g.op s) a).symm

def chainsPostcompose {Y : TopCat.{u}} (f : X ⟶ Y) (L : LocalSystem.{u,v} Y) :
    chains (pullback f L) ⟶ chains L :=
  (degreeEmbedding 0).extendFunctor _ |>.map
    ((AlgebraicTopology.alternatingFaceMapComplex _).map (simplicialPostcompose f L))

def cochainsRestrict {Y : TopCat.{u}} (f : X ⟶ Y) (L : LocalSystem.{u,v} Y) :
    cochains L ⟶ cochains (pullback f L) :=
  cochainEmbedding.extendFunctor _ |>.map
    ((AlgebraicTopology.alternatingCofaceMapComplex _).map (cosimplicialRestrict f L))

def chainsCoeffTerm {L K : LocalSystem.{u,v} X} (η : L ⟶ K) (i : SimplexCategoryᵒᵖ) :
    ChainTerm L i →ₗ[ℤ] ChainTerm K i :=
  DirectSum.toModule (M := fun s : Index X i ↦ Fiber L s) ℤ _ _
    (fun s ↦ (generator K s).comp (η.app (FundamentalGroupoid.mk (realize s (initial i)))).hom)

def cochainsCoeffTerm {L K : LocalSystem.{u,v} X} (η : L ⟶ K) (i : SimplexCategoryᵒᵖ) :
    CochainTerm L i →ₗ[ℤ] CochainTerm K i :=
  LinearMap.pi (φ := fun s : Index X i ↦ Fiber K s) (fun s ↦
    (η.app (FundamentalGroupoid.mk (realize s (initial i)))).hom.comp
      (LinearMap.proj (φ := fun t : Index X i ↦ Fiber L t) s))

@[simp]
theorem chainsCoeffTerm_generator {L K : LocalSystem.{u,v} X} (η : L ⟶ K)
    {i : SimplexCategoryᵒᵖ} (s : Index X i) (a : Fiber L s) :
    chainsCoeffTerm η i (generator L s a) =
      generator K s (LocalSystem.homApp η (realize s (initial i)) a) :=
  DirectSum.toModule_lof _ _ _

@[simp]
theorem cochainsCoeffTerm_apply {L K : LocalSystem.{u,v} X} (η : L ⟶ K)
    {i : SimplexCategoryᵒᵖ} (a : CochainTerm L i) (s : Index X i) :
    cochainsCoeffTerm η i a s = LocalSystem.homApp η (realize s (initial i)) (a s) := rfl

def simplicialCoeff {L K : LocalSystem.{u,v} X} (η : L ⟶ K) :
    simplicialChains L ⟶ simplicialChains K where
  app i := ModuleCat.ofHom (chainsCoeffTerm η i)
  naturality i j g := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro s
    ext a : 1
    change chainsCoeffTerm η j (chainOperator L g (generator L s a)) =
      chainOperator K g (chainsCoeffTerm η i (generator L s a))
    simp only [chainOperator_generator, chainsCoeffTerm_generator]
    congr 1
    exact congrArg (fun h : Fiber L s ⟶ Fiber K (precompose g s) ↦ h a)
      (η.naturality (simplexArrow g s))

def cosimplicialCoeff {L K : LocalSystem.{u,v} X} (η : L ⟶ K) :
    cosimplicialCochains L ⟶ cosimplicialCochains K where
  app i := ModuleCat.ofHom (cochainsCoeffTerm η (op i))
  naturality i j g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    funext s
    change cochainsCoeffTerm η (op j) (cochainOperator L g.op a) s =
      cochainOperator K g.op (cochainsCoeffTerm η (op i) a) s
    simp only [cochainsCoeffTerm_apply, cochainOperator_apply]
    exact congrArg (fun h : Fiber L (precompose g.op s) ⟶ Fiber K s ↦ h (a (precompose g.op s)))
      (η.naturality (inv (simplexArrow g.op s)))

def chainsCoeff {L K : LocalSystem.{u,v} X} (η : L ⟶ K) : chains L ⟶ chains K :=
  (degreeEmbedding 0).extendFunctor _ |>.map
    ((AlgebraicTopology.alternatingFaceMapComplex _).map (simplicialCoeff η))

def cochainsCoeff {L K : LocalSystem.{u,v} X} (η : L ⟶ K) : cochains L ⟶ cochains K :=
  cochainEmbedding.extendFunctor _ |>.map
    ((AlgebraicTopology.alternatingCofaceMapComplex _).map (cosimplicialCoeff η))


/-- Pulling back a coefficient morphism uses the same maps on the corresponding fibers. -/
abbrev pullbackCoeff {Y : TopCat.{u}} (f : X ⟶ Y) {L K : LocalSystem.{u,v} Y} (η : L ⟶ K) :
    pullback f L ⟶ pullback f K where
  app x := η.app ((FundamentalGroupoid.map f.hom).obj x)
  naturality _ _ p := η.naturality ((FundamentalGroupoid.map f.hom).map p)

private theorem simplicial_coeff_square {Y : TopCat.{u}} (f : X ⟶ Y)
    {L K : LocalSystem.{u,v} Y} (η : L ⟶ K) :
    simplicialPostcompose f L ≫ simplicialCoeff η =
      simplicialCoeff (pullbackCoeff f η) ≫ simplicialPostcompose f K := by
  apply NatTrans.ext
  funext i
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext
  intro s
  ext a : 1
  change chainsCoeffTerm η i (chainsPostcomposeTerm f L i (generator (pullback f L) s a)) =
    chainsPostcomposeTerm f K i (chainsCoeffTerm (pullbackCoeff f η) i (generator (pullback f L) s a))
  simp only [chainsCoeffTerm_generator, chainsPostcomposeTerm_generator]
  rfl

private theorem cosimplicial_coeff_square {Y : TopCat.{u}} (f : X ⟶ Y)
    {L K : LocalSystem.{u,v} Y} (η : L ⟶ K) :
    cosimplicialCoeff η ≫ cosimplicialRestrict f K =
      cosimplicialRestrict f L ≫ cosimplicialCoeff (pullbackCoeff f η) := by
  apply NatTrans.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  funext s
  change cochainsRestrictTerm f K (op i) (cochainsCoeffTerm η (op i) a) s =
    cochainsCoeffTerm (pullbackCoeff f η) (op i) (cochainsRestrictTerm f L (op i) a) s
  rfl

theorem chainsCoeff_square {Y : TopCat.{u}} (f : X ⟶ Y)
    {L K : LocalSystem.{u,v} Y} (η : L ⟶ K) :
    chainsPostcompose f L ≫ chainsCoeff η =
      chainsCoeff (pullbackCoeff f η) ≫ chainsPostcompose f K := by
  unfold chainsPostcompose chainsCoeff
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, simplicial_coeff_square]

theorem cochainsCoeff_square {Y : TopCat.{u}} (f : X ⟶ Y)
    {L K : LocalSystem.{u,v} Y} (η : L ⟶ K) :
    cochainsCoeff η ≫ cochainsRestrict f K =
      cochainsRestrict f L ≫ cochainsCoeff (pullbackCoeff f η) := by
  unfold cochainsRestrict cochainsCoeff
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, cosimplicial_coeff_square]

abbrev subspaceSystem (P : Pair.{u}) (L : LocalSystem.{u,v} P.space) :=
  pullback P.inclusion L

def chainInclusion (P : Pair.{u}) (L : LocalSystem.{u,v} P.space) :
    chains (subspaceSystem P L) ⟶ chains L := chainsPostcompose P.inclusion L

def cochainRestriction (P : Pair.{u}) (L : LocalSystem.{u,v} P.space) :
    cochains L ⟶ cochains (subspaceSystem P L) := cochainsRestrict P.inclusion L

/-- Quotient by the chains with restricted coefficients in the subspace. -/
def relativeChains (P : Pair.{u}) (L : LocalSystem.{u,v} P.space) :
    ChainComplex (ModuleCat.{max u v} ℤ) ℤ :=
  cokernel (chainInclusion P L)

/-- The kernel of restriction contains exactly the cochains vanishing on subspace simplices. -/
def relativeCochains (P : Pair.{u}) (L : LocalSystem.{u,v} P.space) :
    CochainComplex (ModuleCat.{max u v} ℤ) ℤ :=
  kernel (cochainRestriction P L)

abbrev chainProjection (P : Pair.{u}) (L : LocalSystem.{u,v} P.space) :
    chains L ⟶ relativeChains P L := cokernel.π (chainInclusion P L)

abbrev cochainInclusion (P : Pair.{u}) (L : LocalSystem.{u,v} P.space) :
    relativeCochains P L ⟶ cochains L := kernel.ι (cochainRestriction P L)


def relativeChainsCoeff (P : Pair.{u}) {L K : LocalSystem.{u,v} P.space} (η : L ⟶ K) :
    relativeChains P L ⟶ relativeChains P K :=
  cokernel.map _ _ (chainsCoeff (pullbackCoeff P.inclusion η)) (chainsCoeff η)
    (chainsCoeff_square P.inclusion η)

def relativeCochainsCoeff (P : Pair.{u}) {L K : LocalSystem.{u,v} P.space} (η : L ⟶ K) :
    relativeCochains P L ⟶ relativeCochains P K :=
  kernel.map _ _ (cochainsCoeff η) (cochainsCoeff (pullbackCoeff P.inclusion η))
    (cochainsCoeff_square P.inclusion η).symm

/-- In every integer degree the relative chain term is the ordinary module quotient. -/
def relativeChainDegree (P : Pair.{u}) (L : LocalSystem.{u,v} P.space) (n : ℤ) :
    (relativeChains P L).X n ≅
      @ModuleCat.of ℤ _ ((chains L).X n ⧸ ((chainInclusion P L).f n).hom.range) _
        (Submodule.Quotient.module _) :=
  PreservesCokernel.iso (HomologicalComplex.eval _ _ n) (chainInclusion P L) ≪≫
    ModuleCat.cokernelIsoRangeQuotient ((chainInclusion P L).f n)

abbrev relativeHomology (P : Pair.{u}) (L : LocalSystem.{u,v} P.space) (n : ℤ) :=
  (relativeChains P L).homology n

abbrev relativeCohomology (P : Pair.{u}) (L : LocalSystem.{u,v} P.space) (n : ℤ) :=
  (relativeCochains P L).homology n

def chainDegree (L : LocalSystem.{u,v} X) (n : ℕ) :
    (chains L).X (n : ℤ) ≅ ModuleCat.of ℤ (ChainTerm L (op ⦋n⦌)) :=
  (chainsNat L).extendXIso (degreeEmbedding 0) (i := n) (Int.zero_add _)

def cochainDegree (L : LocalSystem.{u,v} X) (n : ℕ) :
    (cochains L).X (n : ℤ) ≅ ModuleCat.of ℤ (CochainTerm L (op ⦋n⦌)) :=
  (cochainsNat L).extendXIso cochainEmbedding (i := n) rfl

/-- Transport along the image of the straight edge from vertex `i` to vertex `j`. -/
def edge {n : ℕ} (s : Simplex X n) (i j : Fin (n + 1)) :
    Path.Homotopic.Quotient (vertex s i) (vertex s j) :=
  ⟦(straightPath (n := op ⦋n⦌) (StdSimplex.single i) (StdSimplex.single j)).map
    (simplexEquiv X n s).continuous⟧

def faceTransport (L : LocalSystem.{u,v} X) {n : ℕ} (i : Fin (n + 2))
    (s : Simplex X (n + 1)) : Fiber L s ≃ₗ[ℤ] Fiber L (face i s) :=
  (L.mapIso ((Groupoid.isoEquivHom _ _).symm
    (simplexArrow (SimplexCategory.δ i).op s))).toLinearEquiv

def edgeCompositionType : Prop :=
  ∀ (X : TopCat.{u}) (n : ℕ) (s : Simplex X n) (i j k : Fin (n + 1)),
    (edge s i j).trans (edge s j k) = edge s i k

def faceTransportFormula : Prop :=
  ∀ (X : TopCat.{u}) (L : LocalSystem.{u,v} X) (n : ℕ) (s : Simplex X (n + 1)),
    HEq (faceTransport L 0 s) (LocalSystem.transport L (edge s 0 1)) ∧
    ∀ i : Fin (n + 2), i ≠ 0 →
      HEq (faceTransport L i s) (LinearEquiv.refl ℤ (Fiber L s))

def differentialType : Prop :=
  ∀ (X : TopCat.{u}) (L : LocalSystem.{u,v} X) (n : ℕ)
    (s : Simplex X (n + 1)) (a : Fiber L s) (b : CochainTerm L (op ⦋n⦌)),
    (chainDegree L n).hom ((chains L).d ((n+1 : ℕ) : ℤ) (n : ℤ)
      ((chainDegree L (n+1)).inv (generator L s a))) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • generator L (face i s) (faceTransport L i s a) ∧
    (cochainDegree L (n+1)).hom ((cochains L).d (n : ℤ) ((n+1 : ℕ) : ℤ)
      ((cochainDegree L n).inv b)) s =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • (faceTransport L i s).symm (b (face i s))

def zeroTermsType : Prop :=
  ∀ (X : TopCat.{u}) (L : LocalSystem.{u,v} X),
    (∀ n, (chains L).d 0 n = 0) ∧
    (∀ n : ℤ, n < 0 → IsZero ((chains L).X n) ∧ IsZero ((cochains L).X n))

def chainInclusionMono : Prop :=
  ∀ (P : Pair.{u}) (L : LocalSystem.{u,v} P.space) (n : ℤ),
    Mono ((chainInclusion P L).f n)

def IsVanishing (P : Pair.{u}) (L : LocalSystem.{u,v} P.space) (n : ℕ)
    (a : CochainTerm L (op ⦋n⦌)) : Prop :=
  ∀ s : Simplex P.space n, P202Specs.RelativeSingularChains.InSubspace P n s → a s = 0

def vanishingType : Prop :=
  ∀ (P : Pair.{u}) (L : LocalSystem.{u,v} P.space) (n : ℕ)
    (a : CochainTerm L (op ⦋n⦌)),
    (∃ b : (relativeCochains P L).X (n : ℤ),
      (cochainDegree L n).hom ((cochainInclusion P L).f n b) = a) ↔ IsVanishing P L n a

namespace ConstantComparison
open P202Specs.RelativeSingularChains (projection inclusion)
open P202Specs.CohomologyPairs
open P202Specs.SingularChains (ordinaryComplex ordinaryFunctor ordinaryNonnegativeIso)

/-- A single compatible comparison, with its maps fixed by the simplex coordinates. -/
def statement : Prop :=
  ∃ (chainIso : ∀ X : TopCat.{u}, chains (LocalSystem.constant X) ≅ ordinaryComplex ℤ ℤ X)
    (cochainIso : ∀ X : TopCat.{u}, cochains (LocalSystem.constant X) ≅ ordinaryCochains ℤ ℤ X)
    (relativeChainIso : ∀ P : Pair.{u},
      relativeChains P (LocalSystem.constant P.space) ≅ P202Specs.RelativeSingularChains.ordinary ℤ ℤ P)
    (relativeCochainIso : ∀ P : Pair.{u},
      relativeCochains P (LocalSystem.constant P.space) ≅
        P202Specs.CohomologyPairs.relativeCochains ℤ ℤ P),
    (∀ (X : TopCat.{u}) (n : ℕ) (s : Simplex X n) (a : ℤ),
      (ordinaryNonnegativeIso ℤ ℤ X n).hom ((chainIso X).hom.f (n : ℤ)
        ((chainDegree (LocalSystem.constant X) n).inv (generator (LocalSystem.constant X) s a))) =
        Finsupp.single s a) ∧
    (∀ (X : TopCat.{u}) (n : ℕ) (a : CochainTerm (LocalSystem.constant X) (op ⦋n⦌))
      (s : Simplex X n),
      ordinaryCochainsEquiv ℤ ℤ X n ((cochainIso X).hom.f (n : ℤ)
        ((cochainDegree (LocalSystem.constant X) n).inv a)) (Finsupp.single s 1) = a s) ∧
    (∀ (P : Pair.{u}) (n : ℕ) (b : (relativeCochains P (LocalSystem.constant P.space)).X (n : ℤ))
      (s : Simplex P.space n),
      quotientCochainsEquiv ℤ ℤ P n ((relativeCochainIso P).hom.f (n : ℤ) b)
        (((P202Specs.SingularChains.chainMap ℤ ℤ P.inclusion).f n).hom.range.mkQ
          (Finsupp.single s 1)) =
        (cochainDegree (LocalSystem.constant P.space) n).hom
          ((cochainInclusion P (LocalSystem.constant P.space)).f (n : ℤ) b) s) ∧
    ∀ P : Pair.{u},
      chainInclusion P (LocalSystem.constant P.space) ≫ (chainIso P.space).hom =
        (chainIso P.sub).hom ≫ inclusion (ordinaryFunctor ℤ ℤ) P ∧
      chainProjection P (LocalSystem.constant P.space) ≫ (relativeChainIso P).hom =
        (chainIso P.space).hom ≫ projection (ordinaryFunctor ℤ ℤ) P ∧
      (cochainIso P.space).hom ≫ restriction ℤ ℤ P =
        cochainRestriction P (LocalSystem.constant P.space) ≫ (cochainIso P.sub).hom ∧
      (relativeCochainIso P).hom ≫ relativeToAbsolute ℤ ℤ P =
        cochainInclusion P (LocalSystem.constant P.space) ≫ (cochainIso P.space).hom

end ConstantComparison

private abbrev typeOf {α : Sort _} (_ : α) := α

abbrev straightPathType := typeOf (@straightPath)

abbrev IndexType := typeOf (@Index.{u})

abbrev vertexType := typeOf (@vertex.{u})

abbrev FiberType := typeOf (@Fiber.{u,v})

abbrev ChainTermType := typeOf (@ChainTerm.{u,v})

abbrev CochainTermType := typeOf (@CochainTerm.{u,v})

abbrev generatorType := typeOf (@generator.{u,v})

abbrev edgeType := typeOf (@edge.{u})

abbrev faceTransportType := typeOf (@faceTransport.{u,v})

abbrev chainsNatType := typeOf (@chainsNat.{u,v})

abbrev cochainsNatType := typeOf (@cochainsNat.{u,v})

abbrev chainsType := typeOf (@chains.{u,v})

abbrev cochainsType := typeOf (@cochains.{u,v})

abbrev chainDegreeType := typeOf (@chainDegree.{u,v})

abbrev cochainDegreeType := typeOf (@cochainDegree.{u,v})

abbrev pullbackType := typeOf (@pullback.{u,v})

abbrev chainsPostcomposeType := typeOf (@chainsPostcompose.{u,v})

abbrev cochainsRestrictType := typeOf (@cochainsRestrict.{u,v})

abbrev chainsCoeffType := typeOf (@chainsCoeff.{u,v})

abbrev cochainsCoeffType := typeOf (@cochainsCoeff.{u,v})

abbrev chainInclusionType := typeOf (@chainInclusion.{u,v})

abbrev cochainRestrictionType := typeOf (@cochainRestriction.{u,v})

abbrev relativeChainsType := typeOf (@relativeChains.{u,v})

abbrev relativeCochainsType := typeOf (@relativeCochains.{u,v})

abbrev chainProjectionType := typeOf (@chainProjection.{u,v})

abbrev cochainInclusionType := typeOf (@cochainInclusion.{u,v})

abbrev relativeChainsCoeffType := typeOf (@relativeChainsCoeff.{u,v})

abbrev relativeCochainsCoeffType := typeOf (@relativeCochainsCoeff.{u,v})

abbrev relativeChainDegreeType := typeOf (@relativeChainDegree.{u,v})

abbrev homologyType := typeOf (@homology.{u,v})

abbrev cohomologyType := typeOf (@cohomology.{u,v})

abbrev relativeHomologyType := typeOf (@relativeHomology.{u,v})

abbrev relativeCohomologyType := typeOf (@relativeCohomology.{u,v})

end Top03Specs.LocalSingular
