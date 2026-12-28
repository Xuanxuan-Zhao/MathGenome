import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CW
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.LocalSystems
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.UniversalCoverDeckAction
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularChains

noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular P202Specs.Topology
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.CellularChains
open Top03.UniversalCoverDeckAction
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace JointTopology.CellularSpec
universe u v
variable {X E : Type u} [TopologicalSpace X] [CWStructure X]
  [TopologicalSpace E] [CWStructure E] {b : X}

/-- A presentation of the universal cover in the path model. The lifted CW
structure uses the pulled-back parametrizations of the disks. -/
structure Lifted (b : X) (E : Type u) [TopologicalSpace E] [CWStructure E] where
  connected : ConnectedSpace X
  chart : E ≃ₜ Cover b
  continuousDeck : DeckContinuous b
  project : ∀ n, Cell E n → Cell X n
  disk : ∀ n c z, endpoint b (chart (characteristic E n c z)) =
    characteristic X n (project n c) z
  stages : ∀ n, skeletonLT E n = (fun y => endpoint b (chart y)) ⁻¹' skeletonLT X n

variable (D : Lifted b E)
def proj (y : E) := endpoint b (D.chart y)

def deck (g : Pi1 X b) : C(E,E) :=
  ⟨fun y => D.chart.symm (rightPoint (D.chart y) g.unop),
    D.chart.symm.continuous.comp ((D.continuousDeck g.unop).comp D.chart.continuous)⟩

lemma deck_over (g : Pi1 X b) (y : E) : proj D (deck D g y) = proj D y := by
  change endpoint b (D.chart (D.chart.symm _)) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

variable (A : Subcomplex X) (B : Set X)
/-- Take B = univ for (X,A), or the carrier of a subcomplex for
(B,A ∩ B). The cover is always pulled back from X. -/
def stage (n : ℕ) : Set E :=
  proj D ⁻¹' (B ∩ (A.carrier ∪ skeletonLT X n))

def layer (n : ℕ) : Pair.{u} :=
  ⟨TopCat.of (stage D A B (n+1)), {y | y.val ∈ stage D A B n}⟩

abbrev Chain (n : ℕ) := relativeHomology ℤ ℤ (layer D A B n) (n : ℤ)

def flatten (n : ℕ) : (layer D A B (n+1)).sub ⟶ (layer D A B n).space :=
  TopCat.ofHom ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

def boundary (n : ℕ) : Chain D A B (n+1) ⟶ Chain D A B n :=
  pairConnecting ℤ ℤ (layer D A B (n+1)) n ≫
    (homologyFunctor ℤ ℤ (n : ℤ)).map (flatten D A B n) ≫
    homologyMap (projection (ordinaryFunctor ℤ ℤ) (layer D A B n)) (n : ℤ)

variable {B} {C : Set X}

def onLayer (h : B ⊆ C) (f : C(E,E)) (hf : ∀ y, proj D (f y) = proj D y)
    (n : ℕ) : layer D A B n ⟶ layer D A C n := by
  have hs : ∀ k, Set.MapsTo f (stage D A B k) (stage D A C k) := by
    intro k y hy
    change proj D (f y) ∈ C ∩ _
    rw [hf]
    exact ⟨h hy.1, hy.2⟩
  exact ⟨TopCat.ofHom ⟨fun y => ⟨f y.val, hs _ y.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩, fun _ hy => hs n hy⟩

def push (h : B ⊆ C) (f : C(E,E)) (hf : ∀ y, proj D (f y) = proj D y)
    (n : ℕ) : Chain D A B n ⟶ Chain D A C n :=
  (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (onLayer D A h f hf n)

lemma push_boundary (h : B ⊆ C) (f : C(E,E)) (hf : ∀ y, proj D (f y) = proj D y)
    (n : ℕ) :
    push D A h f hf (n+1) ≫ boundary D A C n =
    boundary D A B n ≫ push D A h f hf n := by
  let K := ordinaryFunctor ℤ ℤ
  let F := onLayer D A h f hf
  have hd := P202.Homology.pairConnecting_natural ℤ ℤ (F (n+1)) n
  have hp := congrArg (fun a => homologyMap a (n : ℤ)) (projection_map K (F n))
  simp only [homologyMap_comp] at hp
  have hl : flatten D A B n ≫ (F n).map = (F (n+1)).restrict ≫ flatten D A C n := rfl
  have hm := congrArg ((homologyFunctor ℤ ℤ (n : ℤ)).map ·) hl
  simp only [Functor.map_comp] at hm
  change homologyMap (relativeMap K (F (n+1))) ((n+1 : ℕ) : ℤ) ≫
    (pairConnecting ℤ ℤ _ n ≫ _ ≫ _) = (_ ≫ _ ≫ _) ≫ homologyMap (relativeMap K (F n)) (n : ℤ)
  simp only [Category.assoc]
  rw [← Category.assoc, ← hd, Category.assoc]
  congr 1
  change (homologyFunctor ℤ ℤ (n : ℤ)).map (F (n+1)).restrict ≫
    (homologyFunctor ℤ ℤ (n : ℤ)).map (flatten D A C n) ≫ _ =
    (homologyFunctor ℤ ℤ (n : ℤ)).map (flatten D A B n) ≫ _ ≫ _
  rw [← Category.assoc, ← hm, Category.assoc]
  exact congrArg (homologyMap (K.map (flatten D A B n)) (n : ℤ) ≫ ·) hp.symm

variable (B)
def translate (n : ℕ) (g : Pi1 X b) : Chain D A B n ⟶ Chain D A B n :=
  push D A (Set.Subset.refl B) (deck D g) (deck_over D g) n

abbrev Fiber (b : X) (L : LocalSystems.integral.{v,u} X) :=
  L.obj (FundamentalGroupoid.mk b)

variable (L : LocalSystems.integral.{v,u} X)

def action (g : Pi1 X b) : Fiber b L ≃ₗ[ℤ] Fiber b L :=
  (LocalSystems.transport (X := TopCat.of X) L (pathClass g)).symm

/-- Hom over the group ring, written as integral linear maps commuting
with every traversal-order loop. -/
def equivariant (n : ℕ) : Submodule ℤ (Chain D A B n →ₗ[ℤ] Fiber b L) where
  carrier := {f | ∀ g c, f (translate D A B n g c) = action L g (f c)}
  zero_mem' := fun _ _ => (map_zero _).symm
  add_mem' := by
    intro f k hf hk g c
    simp only [LinearMap.add_apply, hf g c, hk g c, map_add]
  smul_mem' := by
    intro r f hf g c
    change r • f (translate D A B n g c) = action L g (r • f c)
    rw [hf g c, map_zsmul]

abbrev Cochain (n : ℕ) := ↥(equivariant D A B L n)

def coboundary (n : ℕ) : Cochain D A B L n →ₗ[ℤ] Cochain D A B L (n+1) where
  toFun f := ⟨f.val.comp (boundary D A B n).hom, by
    intro g c
    have h := push_boundary D A (Set.Subset.refl B) (deck D g) (deck_over D g) n
    change f.val ((translate D A B (n+1) g ≫ boundary D A B n) c) = _
    unfold translate
    rw [h]
    exact f.property g (boundary D A B n c)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma square (n : ℕ) (f : Cochain D A B L n) :
    coboundary D A B L (n+1) (coboundary D A B L n f) = 0 := by
  have h : boundary D A B (n+1) ≫ boundary D A B n = 0 := by
    unfold boundary
    simp only [Category.assoc]
    rw [← Category.assoc (homologyMap (projection (ordinaryFunctor ℤ ℤ)
      (layer D A B (n+1))) ((n+1 : ℕ) : ℤ)), projection_pairConnecting]
    simp
  apply Subtype.ext
  apply LinearMap.ext
  intro c
  change f.val ((boundary D A B (n+1) ≫ boundary D A B n) c) = 0
  rw [h]
  exact f.val.map_zero

def cochains : CochainComplex (ModuleCat.{max u v} ℤ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of ℤ (Cochain D A B L n))
    (fun n => ModuleCat.ofHom (coboundary D A B L n)) (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact square D A B L n)

variable {B}
def inclusion (h : B ⊆ C) (n : ℕ) : Chain D A B n ⟶ Chain D A C n :=
  push D A h (ContinuousMap.id E) (fun _ => rfl) n

lemma inclusion_translate (h : B ⊆ C) (n : ℕ) (g : Pi1 X b) :
    translate D A B n g ≫ inclusion D A h n =
    inclusion D A h n ≫ translate D A C n g := by
  unfold translate inclusion push
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

def restrict (h : B ⊆ C) (n : ℕ) : Cochain D A C L n →ₗ[ℤ] Cochain D A B L n where
  toFun f := ⟨f.val.comp (inclusion D A h n).hom, by
    intro g c
    change f.val ((translate D A B n g ≫ inclusion D A h n) c) = _
    rw [inclusion_translate]
    exact f.property g (inclusion D A h n c)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Independent choices on the cells of B outside A. -/
def LiftChoice (B : Set X) :=
  ∀ n (c : Cell X n), closedCell X n c ⊆ B → c ∉ A.cells n →
    {d : Cell E n // D.project n d = c}

def liftedDisk (n : ℕ) (d : Cell E n) (hd : closedCell X n (D.project n d) ⊆ B) :
    referenceDiskPair.{u} n ⟶ layer D A B n := by
  have inside (x : Disk n) : proj D (characteristic E n d x) ∈ B := by
    unfold proj
    rw [D.disk]
    exact hd ⟨x, rfl⟩
  have hs (k : ℕ) (y : E) (hy : y ∈ skeletonLT E k) : proj D y ∈ skeletonLT X k := by
    rw [D.stages] at hy
    exact hy
  refine ⟨TopCat.ofHom ⟨fun x => ⟨characteristic E n d x.down,
    inside x.down, Or.inr (hs _ _ (diskToSkeleton E CWStructure.boundary_lands n d x.down).2)⟩,
    ((characteristic E n d).continuous.comp continuous_uliftDown).subtype_mk _⟩, ?_⟩
  intro x hx
  exact ⟨inside x.down, Or.inr (hs n _ ((characteristicPairMap n d).mapsTo hx))⟩

/-- Evaluate with a chosen lift and orientation of the reference disk. -/
def evaluate (s : LiftChoice D A B) (n : ℕ) (c : Cell X n)
    (h : closedCell X n c ⊆ B) (ha : c ∉ A.cells n)
    (orientation : ℤ ≃ₗ[ℤ] relativeHomology ℤ ℤ (referenceDiskPair.{u} n) (n : ℤ))
    (f : Cochain D A B L n) : Fiber b L :=
  let d := s n c h ha
  f.val ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map
    (liftedDisk D A n d.val (by rw [d.property]; exact h)) (orientation 1))

private abbrev typeOf {α : Sort _} (_ : α) := α
abbrev proj_value := @proj.{u}
abbrev proj_type := typeOf (@proj_value.{u})
abbrev deck_value := @deck.{u}
abbrev deck_type := typeOf (@deck_value.{u})
abbrev stage_value := @stage.{u}
abbrev stage_type := typeOf (@stage_value.{u})
abbrev layer_value := @layer.{u}
abbrev layer_type := typeOf (@layer_value.{u})
abbrev Chain_value := @Chain.{u}
abbrev Chain_type := typeOf (@Chain_value.{u})
abbrev boundary_value := @boundary.{u}
abbrev boundary_type := typeOf (@boundary_value.{u})
abbrev translate_value := @translate.{u}
abbrev translate_type := typeOf (@translate_value.{u})
abbrev Fiber_value := @Fiber.{u,v}
abbrev Fiber_type := typeOf (@Fiber_value.{u,v})
abbrev action_value := @action.{u,v}
abbrev action_type := typeOf (@action_value.{u,v})
abbrev Cochain_value := @Cochain.{u,v}
abbrev Cochain_type := typeOf (@Cochain_value.{u,v})
abbrev coboundary_value := @coboundary.{u,v}
abbrev coboundary_type := typeOf (@coboundary_value.{u,v})
abbrev cochains_value := @cochains.{u,v}
abbrev cochains_type := typeOf (@cochains_value.{u,v})
abbrev restrict_value := @restrict.{u,v}
abbrev restrict_type := typeOf (@restrict_value.{u,v})
abbrev LiftChoice_value := @LiftChoice.{u}
abbrev LiftChoice_type := typeOf (@LiftChoice_value.{u})
abbrev evaluate_value := @evaluate.{u,v}
abbrev evaluate_type := typeOf (@evaluate_value.{u,v})
end JointTopology.CellularSpec
