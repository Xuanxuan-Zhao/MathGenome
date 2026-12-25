import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TransgressiveSkeletalCochains

/-! Normalized transgression on the actual skeletal pages of the based path fibration. -/

noncomputable section

open CategoryTheory HomologicalComplex Opposite
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.FilteredPage (almost toPage)
open AdvancedHomologicalAlgebra.MultiplicativePages (carrier reindex)
open scoped TensorProduct

universe u
set_option maxHeartbeats 1500000

namespace JointGeometry.TransgressivePageIdentification.Specs

open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂ HasHomotopyGroups)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs (endpoint fiber)
open JointGeometry.PathSerre.Specs
open JointGeometry.FilteredPages.Specs (FilteredPairing PagePairing object)
open JointGeometry.TransgressiveBasis.Specs (Cohomology Grade PairTransgression pathPair toLoop)
open JointGeometry.TransgressiveSkeletalCochains.Specs (baseSkeletonPair)
open P202Specs.CohomologyPairs (cochainSequence relativeToAbsolute)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev cupUnit (X : TopCat.{u}) : Cohomology X 0 :=
  (GradedMonoid.GOne.one : Grade X 0)

/-- The quotient class of a cochain in the actual almost-cycle subobject. -/
def classOfCochain {R : Type} [CommRing R] {K : CochainComplex (ModuleCat.{u} R) ℤ}
    {F : Filtration K} (D : F03Specs.PageData F) (r p k : ℤ) (x : K.X k)
    (hx : x ∈ carrier (almost F r p k)) : object D r p k :=
  let S := almost F r p k
  let e := LinearEquiv.ofInjective S.arrow.hom ((ModuleCat.mono_iff_injective S.arrow).1 inferInstance)
  toPage F r p k (D.containment r p k) (e.symm ⟨x, hx⟩)

/-- The actual cycle at bidegree `(p,k-p)` represents the specified class
on the next page under the canonical cohomology isomorphism. -/
def PageSuccessor {R : Type} [CommRing R] {K : CochainComplex (ModuleCat.{u} R) ℤ}
    {F : Filtration K} {D : F03Specs.PageData F} (C : PageCohomology.Data F D)
    (r p k : ℤ) (hr : 0 ≤ r) (a : object D r p k) (b : object D (r+1) p k) : Prop :=
  let S := PageCohomology.shortComplex F D r hr (p-r) (k-1)
  ∃ z : S.cycles,
    S.iCycles z = reindex (object D r) (by omega) (by omega) a ∧
    (C.nextIso r hr (p-r) (k-1)).inv (S.homologyπ z) =
      reindex (object D (r+1)) (by omega) (by omega) b

variable {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    {D : F03Specs.PageData F} (C : PageCohomology.Data F D)
    {P : FilteredPairing F F F} {M : PagePairing P D D D} (E : SecondPage D P M)

/-- The chosen pair transgression, realized by the correcting extension and
the pullback of the relative skeletal cocycle, on the normalized pages. -/
def NormalizedTransgression (d : ℕ) (x : Cohomology (fiber B) d)
    (y : Cohomology B.space (d+1)) : Prop :=
  let T := cochainSequence F₂ F₂ (pathPair B)
  let K := (relativeCochains F₂).obj (op (baseSkeletonPair B (d+1)))
  let n := ((d+1 : ℕ) : ℤ)
  let β := relativeToAbsolute F₂ F₂ (baseSkeletonPair B (d+1))
  ∃ (b : K.cycles n) (z : T.X₃.cycles (d : ℤ)) (c : T.X₂.X (d : ℤ)),
    let v := T.X₂.d (d : ℤ) n c
    homologyMap β n (K.homologyπ n b) = y ∧
    T.X₃.homologyπ _ z = (cohomologyFunctor F₂ (d : ℤ)).map (toLoop B).op x ∧
    T.g.f _ c = T.X₃.iCycles _ z ∧
    v = (β ≫ (cochains F₂).map (endpoint B).op).f n (K.iCycles n b) ∧
    (cochainRestriction (endpoint B) n).f n v = 0 ∧
    ∃ (a : ∀ r : ℤ, object D r 0 (d : ℤ))
      (b' : ∀ r : ℤ, object D r n n),
      a 2 = reindex (object D 2) rfl (by simp) (E.iso 0 d (cupUnit B.space ⊗ₜ[F₂] x)) ∧
      b' 2 = E.iso (d+1) 0 (y ⊗ₜ[F₂] cupUnit (fiber B)) ∧
      (∀ r, 2 ≤ r → r ≤ n →
        ∃ h : c ∈ carrier (almost F r 0 (d : ℤ)), a r = classOfCochain D r 0 (d : ℤ) c h) ∧
      (∀ r, 2 ≤ r →
        ∃ h : v ∈ carrier (almost F r n n), b' r = classOfCochain D r n n v h) ∧
      (∀ r (hr : 2 ≤ r), r < n → D.differential r (by omega) 0 (d : ℤ) (a r) = 0 ∧
        PageSuccessor C r 0 (d : ℤ) (by omega) (a r) (a (r+1))) ∧
      (∀ r (hr : 2 ≤ r), PageSuccessor C r n n (by omega) (b' r) (b' (r+1))) ∧
      reindex (object D n) (by omega) (by omega)
        (D.differential n (by omega) 0 (d : ℤ) (a n)) = b' n

/-- The tensor of the ordinary cup units survives nontrivially on every page. -/
def PersistentOrigin : Prop :=
  ∃ a : ∀ r : ℤ, object D r 0 0,
    a 2 = E.iso 0 0 (cupUnit B.space ⊗ₜ[F₂] cupUnit (fiber B)) ∧
    ∀ r (hr : 2 ≤ r), a r ≠ 0 ∧ PageSuccessor C r 0 0 (by omega) (a r) (a (r+1))

namespace Expected

def normalizedTransgression : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (B : BasedCW.{u}), HasHomotopyGroups (n+1) B →
    ∀ {F : Filtration (pathCochains B)} (D : F03Specs.PageData F)
      (C : PageCohomology.Data F D) (L : LayerComparison (endpoint B) F)
      (P : FilteredPairing F F F) (M : PagePairing P D D D) (E : SecondPage D P M),
    IsSkeletal (endpoint B) F → FirstQuadrant D → SecondPageNormalized D C L P M E →
    ∀ (d : ℕ), 0 < d → ∀ (x : Cohomology (fiber B) d) (y : Cohomology B.space (d+1)),
      PairTransgression B d x y → NormalizedTransgression C E d x y

def persistentOrigin : Prop :=
  ∀ (B : BasedCW.{u}) {F : Filtration (pathCochains B)} (D : F03Specs.PageData F)
    (C : PageCohomology.Data F D)
    (P : FilteredPairing F F F) (M : PagePairing P D D D) (E : SecondPage D P M),
    FirstQuadrant D → PersistentOrigin C E

end Expected
end JointGeometry.TransgressivePageIdentification.Specs
