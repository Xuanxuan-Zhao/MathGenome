import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.LocalSingularComplexes
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-! Local coefficients on arbitrary spaces. Degreewise descriptions use the
same singular simplices and affine first-vertex paths as TOP-03. -/
noncomputable section
open CategoryTheory Opposite Classical
open scoped Simplicial DirectSum
open P202Specs.SingularChains (Simplex face)
open P202Specs.RelativeSingularChains (Pair)
open Top03Specs.LocalSingular (vertex simplexArrow postcompose realize)
set_option backward.isDefEq.respectTransparency false
set_option linter.checkUnivs false

namespace JointTopology.LocalSystems
universe u v w t

abbrev System (R : Type u) [CommRing R] (X : Type w) [TopologicalSpace X] :=
  FundamentalGroupoid X ⥤ ModuleCat.{v} R

abbrev integral (X : Type w) [TopologicalSpace X] := Top03Specs.LocalSystem.{w,v} X

variable {R : Type u} [CommRing R] {X Y : TopCat.{w}}

def transport (L : System.{u,v} R X) {x y : X} (p : Path.Homotopic.Quotient x y) :=
  (L.mapIso ((Groupoid.isoEquivHom (FundamentalGroupoid.mk x)
    (FundamentalGroupoid.mk y)).symm (FundamentalGroupoid.fromPath p))).toLinearEquiv

abbrev pullback (f : X ⟶ Y) (L : System.{u,v} R Y) : System.{u,v} R X :=
  FundamentalGroupoid.map f.hom ⋙ L

def homotopyIso {f g : X ⟶ Y} (H : ContinuousMap.Homotopy f.hom g.hom)
    (L : System.{u,v} R Y) : pullback f L ≅ pullback g L :=
  Functor.isoWhiskerRight (asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso H)) L

def constant (X : TopCat.{w}) (M : ModuleCat.{v} R) : System.{u,v} R X :=
  (Functor.const _).obj M

def tensor (L : System.{u,v} R X) (K : System.{u,t} R X) :
    System.{u,max v t} R X where
  obj x := ModuleCat.of R (TensorProduct R (L.obj x) (K.obj x))
  map p := ModuleCat.ofHom (TensorProduct.map (L.map p).hom (K.map p).hom)
  map_id x := by
    apply ModuleCat.hom_ext
    simp
  map_comp p q := by
    apply ModuleCat.hom_ext
    simp [TensorProduct.map_comp]

abbrev extend {S : Type t} [CommRing S] (φ : R →+* S) (L : System.{u,v} R X) :=
  L ⋙ ModuleCat.extendScalars φ

abbrev over (R : Type u) [CommRing R] (L : integral.{v,w} X) :=
  extend (Int.castRingHom R) L

abbrev Fiber (L : System.{u,v} R X) {n : ℕ} (s : Simplex X n) :=
  L.obj (FundamentalGroupoid.mk (vertex s 0))

abbrev Chain (L : System.{u,v} R X) (n : ℕ) := ⨁ s : Simplex X n, Fiber L s
abbrev Cochain (L : System.{u,v} R X) (n : ℕ) := (s : Simplex X n) → Fiber L s

def generator (L : System.{u,v} R X) {n : ℕ} (s : Simplex X n) :
    Fiber L s →ₗ[R] Chain L n :=
  DirectSum.lof R _ (fun s : Simplex X n => Fiber L s) s

/-- On face zero the affine inclusion sends vertex zero to vertex one.
All other faces retain the original first vertex. -/
def faceTransport (L : System.{u,v} R X) {n : ℕ} (i : Fin (n+2))
    (s : Simplex X (n+1)) : Fiber L s ≃ₗ[R] Fiber L (face i s) :=
  (L.mapIso ((Groupoid.isoEquivHom _ _).symm
    (simplexArrow (SimplexCategory.δ i).op s))).toLinearEquiv

def boundary (L : System.{u,v} R X) (n : ℕ) : Chain L (n+1) →ₗ[R] Chain L n :=
  DirectSum.toModule (M := fun s : Simplex X (n+1) => Fiber L s) R _ _ fun s =>
    ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
      (generator L (face i s)).comp (faceTransport L i s).toLinearMap

def coboundary (L : System.{u,v} R X) (n : ℕ) : Cochain L n →ₗ[R] Cochain L (n+1) :=
  LinearMap.pi (φ := fun s : Simplex X (n+1) => Fiber L s) fun s =>
    ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
      (faceTransport L i s).symm.toLinearMap.comp
        (LinearMap.proj (φ := fun t : Simplex X n => Fiber L t) (face i s))

def push (f : X ⟶ Y) {L : System.{u,v} R X} {K : System.{u,v} R Y}
    (η : L ⟶ pullback f K) (n : ℕ) : Chain L n →ₗ[R] Chain K n :=
  DirectSum.toModule (M := fun s : Simplex X n => Fiber L s) R _ _ fun s =>
    (generator K (postcompose f s)).comp (η.app ⟨vertex s 0⟩).hom

def pull (f : X ⟶ Y) {L : System.{u,v} R X} {K : System.{u,v} R Y}
    (η : pullback f K ⟶ L) (n : ℕ) : Cochain K n →ₗ[R] Cochain L n :=
  LinearMap.pi (φ := fun s : Simplex X n => Fiber L s) fun s =>
    (η.app ⟨vertex s 0⟩).hom.comp
      (LinearMap.proj (φ := fun t : Simplex Y n => Fiber K t) (postcompose f s))

variable (P : Pair.{w})

def inside {n : ℕ} (s : Simplex P.space n) : Prop :=
  ∀ x, realize s x ∈ P.subspace

def supported (L : System.{u,v} R P.space) (n : ℕ) : Submodule R (Chain L n) :=
  Submodule.span R {c | ∃ s : Simplex P.space n, inside P s ∧
    ∃ a : Fiber L s, generator L s a = c}

abbrev RelativeChain (L : System.{u,v} R P.space) (n : ℕ) :=
  Chain L n ⧸ supported P L n

def vanishing (L : System.{u,v} R P.space) (n : ℕ) : Submodule R (Cochain L n) where
  carrier := {c | ∀ s, inside P s → c s = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb s hs => by rw [Pi.add_apply, ha s hs, hb s hs, add_zero]
  smul_mem' := fun r _ ha s hs => by rw [Pi.smul_apply, ha s hs, smul_zero]

abbrev RelativeCochain (L : System.{u,v} R P.space) (n : ℕ) :=
  ↥(vanishing P L n)

lemma inside_face {n : ℕ} {s : Simplex P.space (n+1)} (h : inside P s)
    (i : Fin (n+2)) : inside P (face i s) :=
  fun x => h ((SimplexCategory.toTop₀.map (SimplexCategory.δ i)) x)

def relativeBoundary (L : System.{u,v} R P.space) (n : ℕ) :
    RelativeChain P L (n+1) →ₗ[R] RelativeChain P L n :=
  (supported P L (n+1)).mapQ (supported P L n) (boundary L n) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, a, rfl⟩
    change boundary L n (generator L s a) ∈ supported P L n
    unfold boundary generator
    rw [DirectSum.toModule_lof, LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    rw [LinearMap.smul_apply, LinearMap.comp_apply]
    exact (supported P L n).toAddSubgroup.zsmul_mem
      (Submodule.subset_span ⟨face i s, inside_face P hs i, _, rfl⟩) _)

def relativeCoboundary (L : System.{u,v} R P.space) (n : ℕ) :
    RelativeCochain P L n →ₗ[R] RelativeCochain P L (n+1) :=
  (coboundary L n).restrict (by
    intro c hc s hs
    unfold coboundary
    rw [LinearMap.pi_apply, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      hc _ (inside_face P hs i), map_zero, smul_zero])

variable {P} {Q : Pair.{w}} {L : System.{u,v} R P.space} {K : System.{u,v} R Q.space}

def relativePush (f : P ⟶ Q) (η : L ⟶ pullback f.map K) (n : ℕ) :
    RelativeChain P L n →ₗ[R] RelativeChain Q K n :=
  (supported P L n).mapQ (supported Q K n) (push f.map η n) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, a, rfl⟩
    change push f.map η n (generator L s a) ∈ supported Q K n
    unfold push generator
    rw [DirectSum.toModule_lof, LinearMap.comp_apply]
    exact Submodule.subset_span ⟨postcompose f.map s, fun x => f.mapsTo (hs x), _, rfl⟩)

def relativePull (f : P ⟶ Q) (η : pullback f.map K ⟶ L) (n : ℕ) :
    RelativeCochain Q K n →ₗ[R] RelativeCochain P L n :=
  (pull f.map η n).restrict (by
    intro c hc s hs
    change (η.app ⟨vertex s 0⟩).hom (c (postcompose f.map s)) = 0
    rw [hc _ (fun x => f.mapsTo (hs x)), map_zero])

private abbrev typeOf {α : Sort _} (_ : α) := α
abbrev System_value := @System.{u,v,w}
abbrev System_type := typeOf (@System_value.{u,v,w})

abbrev integral_value := @integral.{v,w}
abbrev integral_type := typeOf (@integral_value.{v,w})

abbrev transport_value := @transport.{u,v,w}
abbrev transport_type := typeOf (@transport_value.{u,v,w})

abbrev pullback_value := @pullback.{u,v,w}
abbrev pullback_type := typeOf (@pullback_value.{u,v,w})

abbrev homotopyIso_value := @homotopyIso.{u,v,w}
abbrev homotopyIso_type := typeOf (@homotopyIso_value.{u,v,w})

abbrev constant_value := @constant.{u,v,w}
abbrev constant_type := typeOf (@constant_value.{u,v,w})

abbrev tensor_value := @tensor.{u,v,w,t}
abbrev tensor_type := typeOf (@tensor_value.{u,v,w,t})

abbrev extend_value := @extend.{u,v,w,t}
abbrev extend_type := typeOf (@extend_value.{u,v,w,t})

abbrev over_value := @over.{u,v,w}
abbrev over_type := typeOf (@over_value.{u,v,w})

abbrev Fiber_value := @Fiber.{u,v,w}
abbrev Fiber_type := typeOf (@Fiber_value.{u,v,w})

abbrev Chain_value := @Chain.{u,v,w}
abbrev Chain_type := typeOf (@Chain_value.{u,v,w})

abbrev Cochain_value := @Cochain.{u,v,w}
abbrev Cochain_type := typeOf (@Cochain_value.{u,v,w})

abbrev generator_value := @generator.{u,v,w}
abbrev generator_type := typeOf (@generator_value.{u,v,w})

abbrev faceTransport_value := @faceTransport.{u,v,w}
abbrev faceTransport_type := typeOf (@faceTransport_value.{u,v,w})

abbrev boundary_value := @boundary.{u,v,w}
abbrev boundary_type := typeOf (@boundary_value.{u,v,w})

abbrev coboundary_value := @coboundary.{u,v,w}
abbrev coboundary_type := typeOf (@coboundary_value.{u,v,w})

abbrev push_value := @push.{u,v,w}
abbrev push_type := typeOf (@push_value.{u,v,w})

abbrev pull_value := @pull.{u,v,w}
abbrev pull_type := typeOf (@pull_value.{u,v,w})

abbrev inside_value := @inside.{w}
abbrev inside_type := typeOf (@inside_value.{w})

abbrev supported_value := @supported.{u,v,w}
abbrev supported_type := typeOf (@supported_value.{u,v,w})

abbrev RelativeChain_value := @RelativeChain.{u,v,w}
abbrev RelativeChain_type := typeOf (@RelativeChain_value.{u,v,w})

abbrev vanishing_value := @vanishing.{u,v,w}
abbrev vanishing_type := typeOf (@vanishing_value.{u,v,w})

abbrev RelativeCochain_value := @RelativeCochain.{u,v,w}
abbrev RelativeCochain_type := typeOf (@RelativeCochain_value.{u,v,w})

abbrev relativeBoundary_value := @relativeBoundary.{u,v,w}
abbrev relativeBoundary_type := typeOf (@relativeBoundary_value.{u,v,w})

abbrev relativeCoboundary_value := @relativeCoboundary.{u,v,w}
abbrev relativeCoboundary_type := typeOf (@relativeCoboundary_value.{u,v,w})

abbrev relativePush_value := @relativePush.{u,v,w}
abbrev relativePush_type := typeOf (@relativePush_value.{u,v,w})

abbrev relativePull_value := @relativePull.{u,v,w}
abbrev relativePull_type := typeOf (@relativePull_value.{u,v,w})

end JointTopology.LocalSystems
