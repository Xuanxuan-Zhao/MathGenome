import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularDegreeZero
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.MultiplicativePages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TransgressivePageIdentification
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathLayerIncidence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CohomologyRing
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_TransgressiveSkeletalCochains
import Mathlib.Topology.Homotopy.HSpaces

noncomputable section

universe u

namespace JointGeometry.TransgressivePageIdentification

open JointGeometry.TransgressivePageIdentification.Specs
open JointGeometry.EMSpaces.Specs (F₂)

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

section PageRepresentatives

open CategoryTheory CategoryTheory.Limits
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.FilteredPage (almost toPage)
open AdvancedHomologicalAlgebra.MultiplicativePages
  (carrier carrierEquiv arrow_carrierEquiv_symm mem_almost_iff mem_carrier_kernel)
open JointGeometry.FilteredPages.Specs (object)

variable {R : Type} [CommRing R]
variable {K : CochainComplex (ModuleCat.{u} R) ℤ} {F : Filtration K}
variable (D : F03Specs.PageData F)

/-- The page differential is computed by the cochain coboundary of the same
representative. -/
theorem classOfCochain_differential (r p n : ℤ) (hr : 0 ≤ r)
    (x : K.X n) (hx : x ∈ carrier (almost F r p n))
    (hdx : K.d n (n+1) x ∈ carrier (almost F r (p+r) (n+1))) :
    D.differential r hr p n (classOfCochain D r p n x hx) =
      classOfCochain D r (p+r) (n+1) (K.d n (n+1) x) hdx := by
  let a := (carrierEquiv (almost F r p n)).symm ⟨x,hx⟩
  let b := (carrierEquiv (almost F r (p+r) (n+1))).symm ⟨K.d n (n+1) x,hdx⟩
  have ha : (almost F r p n).arrow a = x := arrow_carrierEquiv_symm _ _
  have hb : (almost F r (p+r) (n+1)).arrow b = K.d n (n+1) x :=
    arrow_carrierEquiv_symm _ _
  have heq : D.restriction r hr p n a = b := by
    apply (ModuleCat.mono_iff_injective (almost F r (p+r) (n+1)).arrow).mp inferInstance
    have h := congrArg (fun f => f a) (D.restriction_arrow r hr p n)
    exact h.trans ((congrArg (fun t => K.d n (n+1) t) ha).trans hb.symm)
  change (toPage F r p n (D.containment r p n) ≫ D.differential r hr p n) a = _
  rw [D.representative_formula]
  exact congrArg (fun t => (toPage F r (p+r) (n+1) (D.containment r (p+r) (n+1))) t) heq

/-- A cochain representing a class on the next page gives a cycle on the
previous page with that same cochain as representative. -/
theorem classOfCochain_next (C : PageCohomology.Data F D) (r p n : ℤ) (hr : 0 ≤ r)
    (x : K.X (n+1)) (hx : x ∈ carrier (almost F (r+1) (p+r) (n+1)))
    (hx₀ : x ∈ carrier (almost F r (p+r) (n+1))) :
    ∃ z : (PageCohomology.shortComplex F D r hr p n).cycles,
      (PageCohomology.shortComplex F D r hr p n).iCycles z =
        classOfCochain D r (p+r) (n+1) x hx₀ ∧
      (C.nextIso r hr p n).inv ((PageCohomology.shortComplex F D r hr p n).homologyπ z) =
        classOfCochain D (r+1) (p+r) (n+1) x hx := by
  let S := PageCohomology.shortComplex F D r hr p n
  let a := (carrierEquiv (almost F (r+1) (p+r) (n+1))).symm ⟨x,hx⟩
  let b := (carrierEquiv (almost F r (p+r) (n+1))).symm ⟨x,hx₀⟩
  let leAlmost := Subobject.ofLE _ _ (PageCohomology.almost_succ_le F r (p+r) (n+1))
  have he : leAlmost a = b := by
    apply (ModuleCat.mono_iff_injective (almost F r (p+r) (n+1)).arrow).mp inferInstance
    have h := congrArg (fun f => f a)
      (Subobject.ofLE_arrow (PageCohomology.almost_succ_le F r (p+r) (n+1)))
    have ha : (almost F (r+1) (p+r) (n+1)).arrow a = x := arrow_carrierEquiv_symm _ _
    have hb : (almost F r (p+r) (n+1)).arrow b = x := arrow_carrierEquiv_symm _ _
    exact h.trans (ha.trans hb.symm)
  let z := S.liftCycles (PageCohomology.nextRepresentative F D r (p+r) (n+1))
    (C.next_cycle r hr p n) a
  refine ⟨z, ?_, ?_⟩
  · exact (congrArg (fun f => f a) (S.liftCycles_i _ _)).trans
      (congrArg (fun t => (toPage F r (p+r) (n+1) (D.containment r (p+r) (n+1))) t) he)
  · have h := congrArg (fun f => f a) (C.nextIso_formula r hr p n)
    change (C.nextIso r hr p n).hom (classOfCochain D (r+1) (p+r) (n+1) x hx) =
      S.homologyπ z at h
    rw [← h]
    exact congrArg (fun f => f (classOfCochain D (r+1) (p+r) (n+1) x hx))
      (C.nextIso r hr p n).hom_inv_id

/-- A representative one step deeper in the almost-cycle filtration
has zero outgoing differential on the current page. -/
theorem classOfCochain_differential_zero (r p n : ℤ) (hr : 0 ≤ r)
    (x : K.X n) (hx : x ∈ carrier (almost F r p n))
    (hxSucc : x ∈ carrier (almost F (r+1) p n)) :
    D.differential r hr p n (classOfCochain D r p n x hx) = 0 := by
  let a := (carrierEquiv (almost F (r+1) p n)).symm ⟨x,hxSucc⟩
  let b := (carrierEquiv (almost F r p n)).symm ⟨x,hx⟩
  let leAlmost := Subobject.ofLE _ _ (PageCohomology.almost_succ_le F r p n)
  have he : leAlmost a = b := by
    apply (ModuleCat.mono_iff_injective (almost F r p n).arrow).mp inferInstance
    have h := congrArg (fun f => f a) (Subobject.ofLE_arrow (PageCohomology.almost_succ_le F r p n))
    have ha : (almost F (r+1) p n).arrow a = x := arrow_carrierEquiv_symm _ _
    have hb : (almost F r p n).arrow b = x := arrow_carrierEquiv_symm _ _
    exact h.trans (ha.trans hb.symm)
  change D.differential r hr p n (toPage F r p n (D.containment r p n) b) = 0
  rw [← he]
  exact congrArg (fun f => f a) (PageCohomology.next_cycle_at F D r hr p n)

/-- Control of the first possible differential for a cochain whose
coboundary lies in a given filtration step. -/
theorem first_possible_differential (p n L : ℤ) (hL : 0 ≤ L)
    (x : K.X n) (hx : x ∈ carrier (F.piece p n))
    (hy : K.d n (n+1) x ∈ carrier (F.piece (p+L) (n+1))) :
    ∃ (classes : ∀ r : ℤ, r ≤ L → object D r p n)
      (hTop : K.d n (n+1) x ∈ carrier (almost F L (p+L) (n+1))),
      (∀ r (hr : 0 ≤ r) (hrL : r < L),
        D.differential r hr p n (classes r (by omega)) = 0) ∧
      D.differential L hL p n (classes L le_rfl) =
        classOfCochain D L (p+L) (n+1) (K.d n (n+1) x) hTop := by
  have hx' (r : ℤ) (hr : r ≤ L) : x ∈ carrier (almost F r p n) :=
    (mem_almost_iff F r p n x).mpr
      ⟨hx, MultiplicativePages.piece_mem_mono F (by omega) hy⟩
  have hdy : K.d (n+1) ((n+1)+1) (K.d n (n+1) x) = 0 :=
    congrArg (fun f => f x) (K.d_comp_d n (n+1) ((n+1)+1))
  have hTop : K.d n (n+1) x ∈ carrier (almost F L (p+L) (n+1)) :=
    (mem_almost_iff F L (p+L) (n+1) (K.d n (n+1) x)).mpr
      ⟨hy, by rw [hdy]; exact Submodule.zero_mem _⟩
  exact ⟨fun r hr => classOfCochain D r p n x (hx' r hr), hTop,
    fun r hr hrL => classOfCochain_differential_zero D r p n hr x _ (hx' (r+1) (by omega)),
    classOfCochain_differential D L p n hL x _ hTop⟩

open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.PathSerre.Specs (Cochains IsSkeletal cochainRestriction pathCochains)
open JointGeometry.PathLayers.Specs (stage stageSet skeletonBelow endpoint)

/-- Every cochain belongs to skeletal filtration step zero, since its
restriction is to the empty inverse image. -/
theorem skeletal_piece_zero {B : BasedCW.{u}} {X : TopCat.{u}} (f : X ⟶ B.space)
    {F₀ : Filtration (Cochains X)} (hf : IsSkeletal f F₀) (k : ℤ) (x : (Cochains X).X k) :
    x ∈ carrier (F₀.piece 0 k) := by
  rw [hf, mem_carrier_kernel]
  have he : skeletonBelow B 0 = ∅ := by
    let := B.hausdorff
    let := B.cells
    exact Topology.CWComplex.skeletonLT_zero_eq_empty
  let : IsEmpty (stage f 0) := ⟨fun x => by
    have hx := x.property
    simp [stageSet, he] at hx⟩
  let := ModuleCat.subsingleton_of_isZero
    (P202.SingularDegreeZero.emptyOrdinaryX F₂ F₂ (stage f 0) k)
  have hs : Subsingleton ((Cochains (stage f 0)).X k) := by
    change Subsingleton (((P202Specs.SingularChains.ordinaryComplex F₂ F₂ (stage f 0)).X k) →ₗ[F₂] F₂)
    infer_instance
  exact hs.elim _ _

/-- Once the coboundary of a fiber-cocycle extension vanishes on the
appropriate skeleton, the actual skeletal pages compute its first possible
differential by that coboundary. -/
theorem skeletal_first_possible_differential {B : BasedCW.{u}}
    {F₀ : Filtration (pathCochains B)} (D₀ : F03Specs.PageData F₀)
    (hf : IsSkeletal (endpoint B) F₀) (n L : ℤ) (hL : 0 ≤ L)
    (x : (pathCochains B).X n)
    (hvanishes : (cochainRestriction (endpoint B) L).f (n+1)
      ((pathCochains B).d n (n+1) x) = 0) :
    ∃ (classes : ∀ r : ℤ, r ≤ L → object D₀ r 0 n)
      (hTop : (pathCochains B).d n (n+1) x ∈ carrier (almost F₀ L (0+L) (n+1))),
      (∀ r (hr : 0 ≤ r) (hrL : r < L),
        D₀.differential r hr 0 n (classes r (by omega)) = 0) ∧
      D₀.differential L hL 0 n (classes L le_rfl) =
        classOfCochain D₀ L (0+L) (n+1) ((pathCochains B).d n (n+1) x) hTop := by
  apply first_possible_differential D₀ 0 n L hL x (skeletal_piece_zero (endpoint B) hf n x)
  rw [zero_add, hf, mem_carrier_kernel]
  exact hvanishes

end PageRepresentatives


section Successors

open CategoryTheory CategoryTheory.Limits
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.FilteredPage (almost)
open AdvancedHomologicalAlgebra.MultiplicativePages (carrier reindex)
open JointGeometry.FilteredPages.Specs (object)

variable {R : Type} [CommRing R]
variable {K : CochainComplex (ModuleCat.{u} R) ℤ} {F : Filtration K}
variable {D : F03Specs.PageData F}

private theorem reindex_self_page (r p k : ℤ) (a : object D r p k) :
    reindex (object D r) rfl rfl a = a := by
  change (eqToHom (rfl : object D r p k = object D r p k)) a = _
  rw [eqToHom_refl, ModuleCat.id_apply]

private theorem cochain_successor_at (C : PageCohomology.Data F D)
    (r a b p k : ℤ) (hr : 0 ≤ r) (hp : p = a+r) (hk : k = b+1)
    (x : K.X k) (hx : x ∈ carrier (almost F (r+1) p k))
    (hx₀ : x ∈ carrier (almost F r p k)) :
    ∃ z : (PageCohomology.shortComplex F D r hr a b).cycles,
      (PageCohomology.shortComplex F D r hr a b).iCycles z =
        reindex (object D r) hp hk (classOfCochain D r p k x hx₀) ∧
      (C.nextIso r hr a b).inv ((PageCohomology.shortComplex F D r hr a b).homologyπ z) =
        reindex (object D (r+1)) hp hk (classOfCochain D (r+1) p k x hx) := by
  subst p
  subst k
  rw [reindex_self_page, reindex_self_page]
  exact classOfCochain_next D C r a b hr x hx hx₀

theorem classOfCochain_successor (C : PageCohomology.Data F D)
    (r p k : ℤ) (hr : 0 ≤ r) (x : K.X k)
    (hx : x ∈ carrier (almost F (r+1) p k))
    (hx₀ : x ∈ carrier (almost F r p k)) :
    PageSuccessor C r p k hr (classOfCochain D r p k x hx₀)
      (classOfCochain D (r+1) p k x hx) :=
  cochain_successor_at C r (p-r) (k-1) p k hr (by omega) (by omega) x hx hx₀

/-- If both incident terms are zero, the canonical successor relation is
the graph of a linear equivalence. -/
private theorem successor_equiv (C : PageCohomology.Data F D)
    (r p n : ℤ) (hr : 0 ≤ r) (hf : IsZero (object D r (p-r) (n-1)))
    (hg : IsZero (object D r (p-r+r+r) (n-1+1+1))) :
    ∃ e : object D r p n ≃ₗ[R] object D (r+1) p n,
      ∀ x, PageSuccessor C r p n hr x (e x) := by
  let S := PageCohomology.shortComplex F D r hr (p-r) (n-1)
  have hf' : S.f = 0 := hf.eq_of_src _ _
  have hg' : S.g = 0 := hg.eq_of_tgt _ _
  let := S.isIso_iCycles hg'
  let := S.isIso_homologyπ hf'
  let i (s : ℤ) : object D s p n ≅ object D s (p-r+r) (n-1+1) :=
    eqToIso (by congr 2 <;> omega)
  let e := i r ≪≫ (asIso S.iCycles).symm ≪≫ asIso S.homologyπ ≪≫
    (C.nextIso r hr (p-r) (n-1)).symm ≪≫ (i (r+1)).symm
  refine ⟨e.toLinearEquiv, fun x => ?_⟩
  let z := (asIso S.iCycles).inv ((i r).hom x)
  have hi (s : ℤ) (v : object D s p n) :
      reindex (object D s) (by omega : p = p-r+r) (by omega : n = n-1+1) v =
        (i s).hom v := by
    rfl
  refine ⟨z, ?_, ?_⟩
  · rw [hi]
    exact congrArg (fun f => f ((i r).hom x)) (asIso S.iCycles).inv_hom_id
  · rw [hi]
    change _ = ((i (r+1)).inv ≫ (i (r+1)).hom) _
    rw [Iso.inv_hom_id, ModuleCat.id_apply]
    rfl

end Successors

section Origin

open CategoryTheory CategoryTheory.Limits
open AdvancedHomologicalAlgebra
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.PathLayers.Specs (fiber)
open JointGeometry.PathSerre.Specs
open JointGeometry.FilteredPages.Specs (object)
open scoped TensorProduct

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem cupUnit_ne_zero (X : TopCat.{u}) (x : X) : cupUnit X ≠ 0 := by
  open P202Specs.CupProduct P202.CupProduct in
  obtain ⟨a, ha, hu⟩ := (JointGeometry.CohomologyRing.Specs.naturalRing.ring X).unit_represents
  intro h
  change cupUnit X = _ at hu
  have hz := (P202.CupProduct.homologyπ_eq_zero_iff_zero F₂ X a).mp (hu.symm.trans h)
  subst a
  rw [P202.CupProduct.cocycleValue_zero] at ha
  let σ := (P202Specs.SingularChains.simplexEquiv X 0).symm (ContinuousMap.const _ x)
  have hσ := congrArg (fun f => f (Finsupp.single σ (1 : F₂))) ha
  have hu := P202.SingularChains.augmentationLinear_single F₂ F₂ X σ 1
  exact zero_ne_one (hσ.trans hu)

private theorem simpleTensor_ne_zero {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    [Module F₂ V] [Module F₂ W] {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) :
    v ⊗ₜ[F₂] w ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero F₂ hv
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero F₂ hw
  let e := (TensorProduct.lid F₂ F₂).toLinearMap.comp (TensorProduct.map f g)
  intro h
  have hh := congrArg e h
  simp only [e, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, smul_eq_mul, map_zero] at hh
  exact mul_ne_zero hf hg hh

private theorem persistentSequence {A : ℤ → Type u} [∀ r, Zero (A r)]
    (s : A 2) (hs : s ≠ 0)
    (e : ∀ r : ℤ, 2 ≤ r → A r ≃ A (r+1))
    (e₀ : ∀ r hr, e r hr 0 = 0) :
    ∃ a : ∀ r : ℤ, A r, a 2 = s ∧ ∀ r (hr : 2 ≤ r),
      a r ≠ 0 ∧ a (r+1) = e r hr (a r) := by
  let b : ∀ j : ℕ, A (Int.ofNat (j+2)) :=
    fun j => Nat.rec (motive := fun j => A (Int.ofNat (j+2))) s
      (fun j v => e (Int.ofNat (j+2)) (by change (2 : ℤ) ≤ ((j+2 : ℕ) : ℤ); omega) v) j
  let a (r : ℤ) : A r := if hr : 2 ≤ r then
    (show Int.ofNat ((r-2).toNat+2) = r by change (((r-2).toNat+2 : ℕ) : ℤ) = r; omega) ▸ b (r-2).toNat
    else 0
  have ha (j : ℕ) : a (Int.ofNat (j+2)) = b j := by
    have hj : (Int.ofNat (j+2)-2).toNat = j := by
      change (((j+2 : ℕ) : ℤ)-2).toNat = j
      omega
    unfold a
    rw [dite_eq_left (by change (2 : ℤ) ≤ ((j+2 : ℕ) : ℤ); omega)]
    apply eq_of_heq
    have hcongr (m k : ℕ) (h : m = k) : HEq (b m) (b k) := by subst k; rfl
    exact (eqRec_heq _ _).trans (hcongr _ _ hj)
  have hb (j : ℕ) : b j ≠ 0 := by
    induction j with
    | zero => exact hs
    | succ j ih =>
      change e (Int.ofNat (j+2)) _ (b j) ≠ 0
      exact fun h => ih ((e _ _).injective (h.trans (e₀ _ _).symm))
  refine ⟨a, ha 0, fun r hr => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, r = Int.ofNat (j+2) :=
    ⟨(r-2).toNat, by change r = (((r-2).toNat+2 : ℕ) : ℤ); omega⟩
  have hnext : a (Int.ofNat (j+2)+1) = b (j+1) := ha (j+1)
  rw [ha, hnext]
  exact ⟨hb j, rfl⟩

private theorem persistentPageOrigin {R : Type} [CommRing R]
    {K : CochainComplex (ModuleCat.{u} R) ℤ} {F : Filtration K} {D : F03Specs.PageData F}
    (C : PageCohomology.Data F D)
    (Q : ∀ r p k : ℤ, 1 ≤ r → (p < 0 ∨ k < p) → IsZero (object D r p k))
    (seed : object D 2 0 0) (hs : seed ≠ 0) :
    ∃ a : ∀ r : ℤ, object D r 0 0, a 2 = seed ∧
      ∀ r (hr : 2 ≤ r), a r ≠ 0 ∧ PageSuccessor C r 0 0 (by omega) (a r) (a (r+1)) := by
  have hstep (r : ℤ) (hr : 2 ≤ r) :
      ∃ e : object D r 0 0 ≃ₗ[R] object D (r+1) 0 0,
        ∀ x, PageSuccessor C r 0 0 (by omega) x (e x) :=
    successor_equiv C r 0 0 (by omega) (Q r _ _ (by omega) (Or.inl (by omega)))
      (Q r _ _ (by omega) (Or.inr (by omega)))
  classical
  let e (r : ℤ) (hr : 2 ≤ r) := (hstep r hr).choose
  obtain ⟨a, ha, H⟩ := persistentSequence seed hs (fun r hr => (e r hr).toEquiv)
    (fun r hr => (e r hr).map_zero)
  refine ⟨a, ha, fun r hr => ⟨(H r hr).1, ?_⟩⟩
  rw [(H r hr).2]
  exact (hstep r hr).choose_spec (a r)

theorem persistentOrigin_conditional : Expected.persistentOrigin.{u} := by
  intro B F D C P M E Q
  let t := cupUnit B.space ⊗ₜ[F₂] cupUnit (fiber B)
  have ht : t ≠ 0 := simpleTensor_ne_zero (cupUnit_ne_zero B.space B.point)
    (cupUnit_ne_zero (fiber B) (Path.refl B.point))
  let seed := E.iso 0 0 t
  have hs : seed ≠ 0 := (E.iso 0 0).map_ne_zero_iff.mpr ht
  exact persistentPageOrigin C Q seed hs

end Origin


section TransgressionTrajectory

open CategoryTheory
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.FilteredPage (almost)
open AdvancedHomologicalAlgebra.MultiplicativePages (carrier mem_almost_iff reindex piece_mem_mono)
open JointGeometry.FilteredPages.Specs (object)

variable {R : Type} [CommRing R]
variable {K : CochainComplex (ModuleCat.{u} R) ℤ} {F : Filtration K}
variable {D : F03Specs.PageData F}

private theorem reindex_classOfCochain_filtration (r p s n : ℤ) (hp : p = s)
    (x : K.X n) (hx : x ∈ carrier (almost F r p n)) (hy : x ∈ carrier (almost F r s n)) :
    reindex (object D r) hp rfl (classOfCochain D r p n x hx) =
      classOfCochain D r s n x hy := by
  subst s
  exact reindex_self_page r p n _

/-- Following one cochain and its coboundary through all the pages on which
they are almost cycles gives the complete successor and differential formulas. -/
theorem transgressionTrajectory (C : PageCohomology.Data F D)
    (d : ℤ) (hd : 1 ≤ d) (x : K.X d)
    (hx : x ∈ carrier (F.piece 0 d))
    (hy : K.d d (d+1) x ∈ carrier (F.piece (d+1) (d+1))) :
    let n := d+1
    let y := K.d d n x
    ∃ (a : ∀ r : ℤ, object D r 0 d) (b : ∀ r : ℤ, object D r n n),
      (∀ r, r ≤ n → ∃ h : x ∈ carrier (almost F r 0 d), a r = classOfCochain D r 0 d x h) ∧
      (∀ r, ∃ h : y ∈ carrier (almost F r n n), b r = classOfCochain D r n n y h) ∧
      (∀ r (hr : 0 ≤ r), r < n → D.differential r hr 0 d (a r) = 0 ∧
        PageSuccessor C r 0 d hr (a r) (a (r+1))) ∧
      (∀ r (hr : 0 ≤ r), PageSuccessor C r n n hr (b r) (b (r+1))) ∧
      reindex (object D n) (zero_add n) rfl (D.differential n (by omega) 0 d (a n)) = b n := by
  dsimp only
  let n := d+1
  let y := K.d d n x
  have hx' (r : ℤ) (hr : r ≤ n) : x ∈ carrier (almost F r 0 d) :=
    (mem_almost_iff F r 0 d x).mpr ⟨hx, piece_mem_mono F (by omega) hy⟩
  have hdy : K.d n (n+1) y = 0 := congrArg (fun f => f x) (K.d_comp_d d n (n+1))
  have hy' (r : ℤ) : y ∈ carrier (almost F r n n) :=
    (mem_almost_iff F r n n y).mpr ⟨hy, by rw [hdy]; exact Submodule.zero_mem _⟩
  let a (r : ℤ) : object D r 0 d :=
    if hr : r ≤ n then classOfCochain D r 0 d x (hx' r hr) else 0
  let b (r : ℤ) := classOfCochain D r n n y (hy' r)
  have ha (r : ℤ) (hr : r ≤ n) : a r = classOfCochain D r 0 d x (hx' r hr) := dite_eq_left hr
  refine ⟨a, b, fun r hr => ⟨_, ha r hr⟩, fun r => ⟨_, rfl⟩, ?_, ?_, ?_⟩
  · intro r hr hlt
    rw [ha r (by omega), ha (r+1) (by omega)]
    exact ⟨classOfCochain_differential_zero D r 0 d hr x _ (hx' (r+1) (by omega)),
      classOfCochain_successor C r 0 d hr x (hx' (r+1) (by omega)) _⟩
  · intro r hr
    exact classOfCochain_successor C r n n hr y (hy' (r+1)) (hy' r)
  · have htop : y ∈ carrier (almost F n (0+n) n) := by simpa only [zero_add] using hy' n
    rw [ha n le_rfl, classOfCochain_differential D n 0 d (by omega) x _ htop]
    exact reindex_classOfCochain_filtration n (0+n) n n (zero_add n) y htop (hy' n)

end TransgressionTrajectory


section Probes

open CategoryTheory
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers
open JointGeometry.PathLayers.Specs

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem diskGenerator_eq (p : ℕ) {g g' : HR F₂ (disk.{u} p) p}
    (hg : g ≠ 0) (hg' : g' ≠ 0) : g = g' := by
  obtain ⟨e⟩ := (disk_homology.{u} p p).1 rfl
  apply e.injective
  have h₁ : e g ≠ 0 := e.map_ne_zero_iff.mpr hg
  have h₂ : e g' ≠ 0 := e.map_ne_zero_iff.mpr hg'
  have one_of_ne_zero (x : F₂) (h : x ≠ 0) : x = 1 := by
    revert h
    exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) x
  exact (one_of_ne_zero _ h₁).trans (one_of_ne_zero _ h₂).symm

/-- On the homology in cell degree, endpoint projection is injective.
The accepted cell coordinates and the connectedness of the fiber give this
for the actual layer of the path space. -/
theorem layerEndpoint_injective (B : BasedCW.{u}) [SimplyConnectedSpace B.toBasedSpace]
    (p : ℕ) : Function.Injective ((relativeHomologyFunctor F₂ p).map (layerEndpointMap B p)) := by
  let : PathConnectedSpace (fiber B) := fiber_pathConnected B
  let e := P202.PoincareDuality.DegreeZero.augmentationH0Equiv F₂ (fiber B)
  obtain ⟨g, b, l, hg, hb, hl, h⟩ := exists_homologyRowCoordinates B p
  obtain ⟨a, ha⟩ := h 0
  exact layerEndpointMap_injective B p g hg b l a e hb hl ha

/-- Two normalized lifts of a disk give identical probes. Each probe is the
loop action on the pushforward by a disk section. Those two section classes
have the same endpoint projection, which is injective in cell degree. -/
theorem cellProbe_eq_of_diskLifts (B : BasedCW.{u}) [SimplyConnectedSpace B.toBasedSpace]
    (p q : ℕ) (i : Cell B p) (g : HR F₂ (disk p) p)
    {l l' : diskProduct B p ⟶ layer (endpoint B) p}
    (hl : IsDiskLift B p i l) (hl' : IsDiskLift B p i l') (z : H F₂ (fiber B) q) :
    cellProbe B p q g l z = cellProbe B p q g l' z := by
  obtain ⟨s, hs, hsl⟩ := diskLift_factors_through_loopAction B p i l hl
  obtain ⟨s', hs', hsl'⟩ := diskLift_factors_through_loopAction B p i l' hl'
  let H := relativeHomologyFunctor F₂ (p : ℤ)
  have he : H.map s g = H.map s' g := by
    apply layerEndpoint_injective B p
    change H.map (layerEndpointMap B p) (H.map s g) =
      H.map (layerEndpointMap B p) (H.map s' g)
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← H.map_comp, ← H.map_comp, hs, hs']
  calc
    cellProbe B p q g l z = loopActionHomology B p q z (H.map s g) := by
      rw [loopActionHomology_disk, hsl]
    _ = loopActionHomology B p q z (H.map s' g) := congrArg (loopActionHomology B p q z) he
    _ = cellProbe B p q g l' z := by rw [loopActionHomology_disk, hsl']

/-- The probes of the frozen normalization separate the actual cohomology
classes, even when that normalization chose its own disk lifts. -/
theorem layerEval_ext (B : BasedCW.{u}) [SimplyConnectedSpace B.toBasedSpace] (p q : ℕ)
    (g : HR F₂ (disk p) p) (hg : g ≠ 0)
    (l : Cell B p → (diskProduct B p ⟶ layer (endpoint B) p))
    (hl : ∀ i, IsDiskLift B p i (l i))
    {x y : HCR F₂ (layer (endpoint B) p) ((p+q : ℕ) : ℤ)}
    (h : ∀ i z, layerEval (layer (endpoint B) p) ((p+q : ℕ) : ℤ) x
        (cellProbe B p q g (l i) z) =
      layerEval (layer (endpoint B) p) ((p+q : ℕ) : ℤ) y (cellProbe B p q g (l i) z)) : x = y := by
  obtain ⟨g', _, l', e, hg', _, hl', hEval⟩ := exists_cohomologyRowCoordinates B p
  have hProbe (i : Cell B p) (z : H F₂ (fiber B) q) :
      cellProbe B p q g (l i) z = cellProbe B p q g' (l' i) z := by
    rw [diskGenerator_eq p hg hg']
    exact cellProbe_eq_of_diskLifts B p q i g' (hl i) (hl' i) z
  apply (e q).injective
  funext i
  apply (P202.UniversalCoefficients.evaluation_bijective F₂ ((chains F₂).obj (fiber B)) q).injective
  apply LinearMap.ext
  intro z
  change fiberEval B q (e q x i) z = fiberEval B q (e q y i) z
  rw [hEval, hEval, ← hProbe]
  exact h i z

private theorem modTwo_eq_one {a : F₂} (ha : a ≠ 0) : a = 1 :=
  (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) a ha

/-- In fiber degree zero, the projection of the normalized product probe
is the characteristic class times the evaluation of the ordinary fiber unit. -/
theorem layerEndpoint_cellProbe_zero (B : BasedCW.{u}) [SimplyConnectedSpace B.toBasedSpace]
    (p : ℕ) (i : Cell B p) (g : HR F₂ (disk p) p) (hg : g ≠ 0)
    {l : diskProduct B p ⟶ layer (endpoint B) p} (hl : IsDiskLift B p i l)
    (w : H F₂ (fiber B) 0) :
    (relativeHomologyFunctor F₂ p).map (layerEndpointMap B p) (cellProbe B p 0 g l w) =
      fiberEval B 0 (cupUnit (fiber B)) w •
        (relativeHomologyFunctor F₂ p).map (characteristic B p i) g := by
  by_cases hw : w = 0
  · subst w
    let A := Top03Specs.HomologyCrossProduct.absoluteToRelative F₂ (emptyPair (fiber B)) 0
    have hA : A 0 = 0 := A.hom.map_zero
    have heval : fiberEval B 0 (cupUnit (fiber B)) 0 = 0 :=
      (fiberEval B 0 (cupUnit (fiber B))).map_zero
    unfold cellProbe
    rw [hA, TensorProduct.tmul_zero, map_zero, heval, zero_smul]
    exact ((relativeHomologyFunctor F₂ p).map l ≫
      (relativeHomologyFunctor F₂ p).map (layerEndpointMap B p)).hom.map_zero
  let : PathConnectedSpace (fiber B) := fiber_pathConnected B
  let e : H F₂ (fiber B) 0 ≃ₗ[F₂] F₂ :=
    P202.PoincareDuality.DegreeZero.augmentationH0Equiv F₂ (fiber B)
  let ε : H F₂ (fiber B) 0 →ₗ[F₂] F₂ := fiberEval B 0 (cupUnit (fiber B))
  have he : e w = 1 := modTwo_eq_one (e.map_ne_zero_iff.mpr hw)
  have hu : ε w = 1 := by
    apply modTwo_eq_one
    intro h
    have hzero : ε = 0 := by
      apply LinearMap.ext
      intro v
      have hv : v = (e v) • w := by
        apply e.injective
        rw [e.map_smul, he, smul_eq_mul, mul_one]
      change ε v = 0
      rw [hv, map_smul, h, smul_zero]
    apply cupUnit_ne_zero (fiber B) (Path.refl B.point)
    apply (P202.UniversalCoefficients.evaluation_bijective F₂ ((chains F₂).obj (fiber B)) 0).injective
    exact hzero.trans (map_zero _).symm
  obtain ⟨g', _, l', hg', _, hl', hcoord⟩ := exists_homologyRowCoordinates B p
  obtain ⟨a, ha⟩ := hcoord 0
  have hProbe : cellProbe B p 0 g l w = a (Finsupp.single i w) := by
    rw [diskGenerator_eq p hg hg', ha]
    exact cellProbe_eq_of_diskLifts B p 0 i g' hl (hl' i) w
  have hnonzero : cellProbe B p 0 g l w ≠ 0 := by
    rw [hProbe]
    exact a.map_ne_zero_iff.mpr (fun h => hw
      ((Finsupp.single_eq_same (a := i) (b := w)).symm.trans
        ((congrArg (fun z : Cell B p →₀ H F₂ (fiber B) 0 => z i) h).trans rfl)))
  obtain ⟨c, hc⟩ := project_cellProbe_zero B p i g hg l hl w
  have hc' : c ≠ 0 := by
    intro h
    rw [h, zero_smul] at hc
    apply hnonzero
    apply layerEndpoint_injective B p
    exact hc.trans (map_zero _).symm
  change _ = ε w • _
  rw [hc, modTwo_eq_one hc', hu]


end Probes


section BaseEdge

open CategoryTheory HomologicalComplex Opposite
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.FilteredPage (almost gradedRepresentative)
open AdvancedHomologicalAlgebra.MultiplicativePages (carrier carrierEquiv arrow_carrierEquiv_symm reindex)
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers (layerEndpointMap)
open JointGeometry.PathLayers.Specs (endpoint fiber layer layerEval cellProbe)
open JointGeometry.PathSerre.Specs
open JointGeometry.FilteredPages.Specs (FilteredPairing PagePairing object)
open P202Specs.CohomologyPairs (cochainSequence cochainSequenceMap relativeToAbsolute)
open scoped TensorProduct

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The image of a quotient representative on the first page is computed
by restricting that cochain to the layer. -/
private theorem firstLayer_eq_of_restriction {B : BasedCW.{u}} {X : TopCat.{u}}
    {f : X ⟶ B.space} {F : Filtration (Cochains X)} {D : F03Specs.PageData F}
    (C : PageCohomology.Data F D) (L : LayerComparison f F) (p : ℕ) (k : ℤ)
    (x : (Cochains X).X k) (hx : x ∈ carrier (almost F 1 p k))
    (a : ((relativeCochains F₂).obj (op (layer f p))).cycles k)
    (ha : (relativeToAbsolute F₂ F₂ (layer f p)).f k
      (((relativeCochains F₂).obj (op (layer f p))).iCycles k a) =
        (cochainRestriction f ((p+1 : ℕ) : ℤ)).f k x) :
    ((C.firstIso p k) ≪≫ (homologyFunctor _ _ k).mapIso (L.iso p)).hom
      (classOfCochain D 1 p k x hx) =
        ((relativeCochains F₂).obj (op (layer f p))).homologyπ k a := by
  let K := (relativeCochains F₂).obj (op (layer f p))
  let A := almost F 1 p k
  let u := (carrierEquiv A).symm ⟨x,hx⟩
  let g := gradedRepresentative F p k A inf_le_left
  let v := (F.graded (p : ℤ)).liftCycles g (k+1) (by simp)
    (PageCohomology.firstRepresentative_cycle F p k) u
  let m := (L.iso p).hom
  have hu : A.arrow u = x := arrow_carrierEquiv_symm _ _
  have hv : (F.graded (p : ℤ)).iCycles k v = g u :=
    congrArg (fun t => t u) (liftCycles_i (F.graded (p : ℤ)) g (k+1) (by simp)
      (PageCohomology.firstRepresentative_cycle F p k))
  have hc : cyclesMap m k v = a := by
    apply (ModuleCat.mono_iff_injective (K.iCycles k)).mp inferInstance
    apply ((P202.CohomologyPairs.short_exact F₂ F₂ (layer f p) k).moduleCat_injective_f)
    change (relativeToAbsolute F₂ F₂ (layer f p)).f k (K.iCycles k (cyclesMap m k v)) =
      (relativeToAbsolute F₂ F₂ (layer f p)).f k (K.iCycles k a)
    refine Eq.trans ?_ ha.symm
    have hmap := congrArg (fun h => h v) (cyclesMap_i m k)
    change K.iCycles k (cyclesMap m k v) = m.f k ((F.graded (p : ℤ)).iCycles k v) at hmap
    rw [hmap, hv]
    let i : (A : ModuleCat F₂) ⟶ (F.step p).X k := Subobject.ofLE _ _ inf_le_left
    have hi : (F.piece p k).arrow (i u) = x :=
      (congrArg (fun t => t u) (Subobject.ofLE_arrow (inf_le_left : A ≤ F.piece p k))).trans hu
    have hl := congrArg (fun h => h.f k (i u)) (L.restriction p)
    exact hl.trans (congrArg ((cochainRestriction f ((p+1 : ℕ) : ℤ)).f k) hi)
  have hFirst := congrArg (fun h => h u) (C.firstIso_formula p k)
  change (C.firstIso p k).hom (classOfCochain D 1 p k x hx) =
    (F.graded (p : ℤ)).homologyπ k v at hFirst
  change (homologyMap m k) ((C.firstIso p k).hom (classOfCochain D 1 p k x hx)) = _
  rw [hFirst, ← hc]
  exact congrArg (fun h => h v) (homologyπ_naturality m k)

/-- A closed cochain belonging to a filtration step has a cocycle
representative in that step with exactly that image in the total cochains. -/
private theorem lift_skeletalCycle {K : CochainComplex (ModuleCat.{u} F₂) ℤ}
    (F : Filtration K) (p k : ℤ) (x : K.X k)
    (hx : x ∈ carrier (F.piece p k)) (hclosed : K.d k (k+1) x = 0) :
    ∃ a : (F.step p).cycles k, (F.inclusion p).f k ((F.step p).iCycles k a) = x := by
  let t := (carrierEquiv (F.piece p k)).symm ⟨x,hx⟩
  have ht : (F.inclusion p).f k t = x := arrow_carrierEquiv_symm _ _
  have hd : (F.step p).d k (k+1) t = 0 := by
    apply (ModuleCat.mono_iff_injective (F.piece p (k+1)).arrow).mp inferInstance
    calc
      (F.piece p (k+1)).arrow ((F.step p).d k (k+1) t) = K.d k (k+1) x :=
        (congrArg (fun h => h t) ((F.inclusion p).comm k (k+1)).symm).trans
          (congrArg (K.d k (k+1)) ht)
      _ = (F.piece p (k+1)).arrow 0 := hclosed.trans (map_zero _).symm
  let a := (F.step p).cyclesMk t (k+1) (by simp) hd
  have hcy : (F.step p).iCycles k a = t := (F.step p).i_cyclesMk _ _ _ _
  exact ⟨a, (congrArg ((F.inclusion p).f k) hcy).trans ht⟩


/-- A closed cochain pulled back from a base cochain in skeletal step p
represents the normalized tensor with the degree-zero fiber unit. -/
theorem baseRow_of_closed_pullback {B : BasedCW.{u}} [SimplyConnectedSpace B.toBasedSpace]
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (C : PageCohomology.Data F D) (L : LayerComparison (endpoint B) F)
    {P : FilteredPairing F F F} {M : PagePairing P D D D} (E : SecondPage D P M)
    (N : SecondPageNormalized D C L P M E) (p : ℕ)
    (a : (Cochains B.space).cycles (p : ℤ))
    (ha : (cochainRestriction (𝟙 B.space) p).f p ((Cochains B.space).iCycles p a) = 0)
    (x : (pathCochains B).X (p : ℤ))
    (hx : x = ((cochains F₂).map (endpoint B).op).f p ((Cochains B.space).iCycles p a))
    (hx₁ : x ∈ carrier (almost F 1 p p)) (hx₂ : x ∈ carrier (almost F 2 p p)) :
    classOfCochain D 2 p p x hx₂ = E.iso p 0 ((Cochains B.space).homologyπ p a ⊗ₜ[F₂]
      cupUnit (fiber B)) := by
  obtain ⟨G, L₀, g, l, hG, hg, hl, hN⟩ := N
  have ha' : (Cochains B.space).iCycles p a ∈ carrier (G.piece p p) := by
    rw [hG, MultiplicativePages.mem_carrier_kernel]
    exact ha
  obtain ⟨b, hb⟩ := lift_skeletalCycle G p p _ ha'
    (congrArg (fun f => f a) ((Cochains B.space).iCycles_d p ((p : ℤ)+1)))
  have hbc : cyclesMap (G.inclusion p) p b = a := by
    apply (ModuleCat.mono_iff_injective ((Cochains B.space).iCycles p)).mp inferInstance
    exact (congrArg (fun f => f b) (cyclesMap_i (G.inclusion p) p)).trans hb
  have habs : homologyMap (G.inclusion p) p ((G.step p).homologyπ p b) =
      (Cochains B.space).homologyπ p a :=
    (congrArg (fun f => f b) (homologyπ_naturality (G.inclusion p) p)).trans
      (congrArg ((Cochains B.space).homologyπ p) hbc)
  let u := G.projection (p : ℤ) ≫ (L₀.iso p).hom
  let f := layerEndpointMap B p
  let φ := cochainSequenceMap F₂ F₂ f
  let jbase := cyclesMap u p b
  let jpath := cyclesMap φ.τ₁ p jbase
  have habsLayer : (relativeToAbsolute F₂ F₂ (layer (endpoint B) p)).f p
      (((relativeCochains F₂).obj (op (layer (endpoint B) p))).iCycles p jpath) =
        (cochainRestriction (endpoint B) ((p+1 : ℕ) : ℤ)).f p x := by
    have h₁ := congrArg (fun t => t jbase) (cyclesMap_i φ.τ₁ p)
    have h₂ := congrArg (fun t => t b) (cyclesMap_i u p)
    dsimp only [jpath]
    rw [show ((relativeCochains F₂).obj (op (layer (endpoint B) p))).iCycles p
          (cyclesMap φ.τ₁ p jbase) = φ.τ₁.f p
            (((relativeCochains F₂).obj (op (layer (𝟙 B.space) p))).iCycles p jbase) from h₁]
    have hw := congrArg (fun f => f.f p
      (((relativeCochains F₂).obj (op (layer (𝟙 B.space) p))).iCycles p jbase)) φ.comm₁₂
    let jb := ((relativeCochains F₂).obj (op (layer (𝟙 B.space) p))).iCycles p jbase
    change (relativeToAbsolute F₂ F₂ (layer (endpoint B) p)).f p (φ.τ₁.f p jb) =
      φ.τ₂.f p ((relativeToAbsolute F₂ F₂ (layer (𝟙 B.space) p)).f p jb) at hw
    rw [hw]
    change φ.τ₂.f p ((relativeToAbsolute F₂ F₂ (layer (𝟙 B.space) p)).f p jb) = _
    have hjb : jb = u.f p ((G.step p).iCycles p b) := h₂
    rw [hjb]
    have hl₀ := congrArg (fun f => f.f p ((G.step p).iCycles p b)) (L₀.restriction p)
    change (relativeToAbsolute F₂ F₂ (layer (𝟙 B.space) p)).f p
      (u.f p ((G.step p).iCycles p b)) = _ at hl₀
    rw [hl₀]
    change φ.τ₂.f p ((cochainRestriction (𝟙 B.space) ((p+1 : ℕ) : ℤ)).f p
      ((G.inclusion p).f p ((G.step p).iCycles p b))) = _
    rw [hb, hx]
    have hsquare : f.map ≫ JointGeometry.PathLayers.Specs.stageToTotal (𝟙 B.space) (p+1) =
        JointGeometry.PathLayers.Specs.stageToTotal (endpoint B) (p+1) ≫ endpoint B := by
      apply TopCat.ext
      intro t
      rfl
    have hmap := congrArg (fun m : (layer (endpoint B) p).space ⟶ B.space =>
      ((cochains F₂).map m.op).f p ((Cochains B.space).iCycles p a)) hsquare
    simp only [op_comp, Functor.map_comp, comp_f, ModuleCat.comp_apply] at hmap
    exact hmap
  let I := C.firstIso p p ≪≫ (homologyFunctor _ _ (p : ℤ)).mapIso (L.iso p)
  have h₁ : I.hom (classOfCochain D 1 p p x hx₁) =
      (relativeCohomologyFunctor F₂ (p : ℤ)).map f.op
        (homologyMap u p ((G.step p).homologyπ p b)) := by
    refine (firstLayer_eq_of_restriction C L p p x hx₁ jpath habsLayer).trans ?_
    have hA := congrArg (fun t => t jbase) (homologyπ_naturality φ.τ₁ p)
    have hB := congrArg (fun t => t b) (homologyπ_naturality u p)
    exact hA.symm.trans (congrArg (homologyMap φ.τ₁ p) hB.symm)
  obtain ⟨z, hz, hEval⟩ := hN p 0 b (cupUnit (fiber B))
  let S := PageCohomology.shortComplex F D 1 (by omega) ((p : ℤ)-1) ((p : ℤ)-1)
  obtain ⟨z', hz₁, hz₂⟩ := cochain_successor_at C 1 ((p : ℤ)-1) ((p : ℤ)-1) p p
    (by omega) (by omega) (by omega) x hx₂ hx₁
  have heq : I.hom (reindex (object D 1) (by omega) (by omega) (S.iCycles z)) =
      I.hom (classOfCochain D 1 p p x hx₁) := by
    apply layerEval_ext B p 0 (g p) (hg p) (l p) (hl p)
    intro i w
    rw [h₁]
    have hnat := (JointGeometry.CohomologyRing.evaluationNaturality.{u}).2 f p
      (homologyMap u p ((G.step p).homologyπ p b)) (cellProbe B p 0 (g p) (l p i) w)
    change layerEval _ _ _ _ = _ at hnat
    refine (hEval i w).trans (Eq.trans ?_ hnat.symm)
    rw [layerEndpoint_cellProbe_zero B p i (g p) (hg p) (hl p i)]
    let eval : HR F₂ (layer (𝟙 B.space) p) p →ₗ[F₂] F₂ :=
      layerEval (layer (𝟙 B.space) p) p (homologyMap u p ((G.step p).homologyπ p b))
    let v := (relativeHomologyFunctor F₂ p).map (PathLayers.Specs.characteristic B p i) (g p)
    let scalar := PathLayers.Specs.fiberEval B 0 (cupUnit (fiber B)) w
    change eval v * scalar = eval (scalar • v)
    rw [eval.map_smul, smul_eq_mul, mul_comm]
  have htransport (r : ℤ) (s t p' k' : ℤ) (h₁ : s = p') (h₂ : t = k') :
      Function.Injective (reindex (object D r) h₁ h₂) := by
    subst p'; subst k'
    intro a b h
    simpa only [reindex_self_page] using h
  have hdouble (r : ℤ) (s t p' k' : ℤ) (h₁ : s = p') (h₂ : t = k')
      (x : object D r p' k') :
      reindex (object D r) h₁ h₂ (reindex (object D r) h₁.symm h₂.symm x) = x := by
    subst p'; subst k'
    simp only [reindex_self_page]
  have hz' : z = z' := by
    apply (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance
    apply htransport 1 _ _ p p (by omega) (by omega)
    apply (ModuleCat.mono_iff_injective I.hom).mp inferInstance
    rw [hz₁, hdouble]
    exact heq
  apply htransport 2 p p ((p : ℤ)-1+1) ((p : ℤ)-1+1) (by omega) (by omega)
  refine hz₂.symm.trans ?_
  rw [← hz']
  exact hz.trans (congrArg (fun v => reindex (object D 2) (by omega) (by omega)
    (E.iso p 0 (v ⊗ₜ[F₂] cupUnit (fiber B)))) habs)

end BaseEdge


section RelativeBaseEdge

open CategoryTheory HomologicalComplex Opposite
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.FilteredPage (almost)
open AdvancedHomologicalAlgebra.MultiplicativePages (carrier mem_almost_iff mem_carrier_kernel)
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs (endpoint fiber stageToTotal)
open JointGeometry.PathSerre.Specs
open JointGeometry.TransgressiveSkeletalCochains.Specs (baseSkeletonPair)
open JointGeometry.FilteredPages.Specs (FilteredPairing PagePairing)
open P202Specs.CohomologyPairs (cochainSequence relativeToAbsolute)
open scoped TensorProduct

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The relative base cocycle used to correct the extension determines the
normalized class on page two. -/
theorem baseRow_of_skeletal_relative {B : BasedCW.{u}} [SimplyConnectedSpace B.toBasedSpace]
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (C : PageCohomology.Data F D) (L : LayerComparison (endpoint B) F)
    {P : FilteredPairing F F F} {M : PagePairing P D D D} (E : SecondPage D P M)
    (N : SecondPageNormalized D C L P M E) (p : ℕ)
    (b : ((relativeCochains F₂).obj (op (baseSkeletonPair B p))).cycles p)
    (x : (pathCochains B).X (p : ℤ))
    (hx : x = (relativeToAbsolute F₂ F₂ (baseSkeletonPair B p) ≫
      (cochains F₂).map (endpoint B).op).f p
        (((relativeCochains F₂).obj (op (baseSkeletonPair B p))).iCycles p b))
    (hx₁ : x ∈ carrier (almost F 1 p p)) (hx₂ : x ∈ carrier (almost F 2 p p)) :
    classOfCochain D 2 p p x hx₂ = E.iso p 0
      (homologyMap (relativeToAbsolute F₂ F₂ (baseSkeletonPair B p)) p
        (((relativeCochains F₂).obj (op (baseSkeletonPair B p))).homologyπ p b) ⊗ₜ[F₂]
          cupUnit (fiber B)) := by
  let K := (relativeCochains F₂).obj (op (baseSkeletonPair B p))
  let β := relativeToAbsolute F₂ F₂ (baseSkeletonPair B p)
  let a := cyclesMap β p b
  have habs : (Cochains B.space).homologyπ p a = homologyMap β p (K.homologyπ p b) :=
    (congrArg (fun f => f b) (homologyπ_naturality β p)).symm
  have hi : (Cochains B.space).iCycles p a = β.f p (K.iCycles p b) :=
    congrArg (fun f => f b) (cyclesMap_i β p)
  have hres : β ≫ cochainRestriction (𝟙 B.space) p = 0 := by
    have ht : stageToTotal (𝟙 B.space) p = (baseSkeletonPair B p).inclusion := rfl
    have hc : cochainRestriction (𝟙 B.space) p =
        (cochains F₂).map (stageToTotal (𝟙 B.space) p).op := by simp [cochainRestriction]
    rw [hc, ht]
    exact (cochainSequence F₂ F₂ (baseSkeletonPair B p)).zero
  refine (baseRow_of_closed_pullback C L E N p a ?_ x ?_ hx₁ hx₂).trans ?_
  · rw [hi]
    exact congrArg (fun m => m.f p (K.iCycles p b)) hres
  · rw [hi]
    exact hx
  · exact congrArg (fun c => E.iso p 0 (c ⊗ₜ[F₂] cupUnit (fiber B))) habs

end RelativeBaseEdge

section PointCross

open CategoryTheory HomologicalComplex
open JointGeometry.Homology.Specs (H)
open P202Specs.SingularChains (Simplex complex)
open P202Specs.AlexanderWhitney (productSpace)
open P202Specs.ShuffleModel (castChains shuffleComponent)
open P202Specs.EilenbergZilber (ordinaryHomologyIso)
open P202.ShuffleBoundary (insertLeft)
open Top03Specs.HomologyCrossProduct (absoluteCrossProduct)
open scoped TensorProduct

abbrev absoluteCycleClass (X : TopCat.{u}) (n : ℕ) (a : (complex F₂ F₂ X).cycles n) :
    H F₂ X n :=
  (ordinaryHomologyIso F₂ X n).inv ((complex F₂ F₂ X).homologyπ n a)

def pointCycle {X : TopCat.{u}} (σ : Simplex X 0) : (complex F₂ F₂ X).cycles 0 :=
  ((complex F₂ F₂ X).cycles₀Iso).inv (Finsupp.single σ 1)

private theorem castCycleClass {X : TopCat.{u}} {n m : ℕ} (hnm : n = m)
    (z : (complex F₂ F₂ X).cycles n) (w : (complex F₂ F₂ X).cycles m)
    (h : castChains F₂ hnm ((complex F₂ F₂ X).iCycles n z) =
      (complex F₂ F₂ X).iCycles m w) :
    HEq (absoluteCycleClass X n z) (absoluteCycleClass X m w) := by
  subst m
  have hz : z = w := (ModuleCat.mono_iff_injective ((complex F₂ F₂ X).iCycles n)).mp
    inferInstance h
  subst w
  rfl

/-- The frozen shuffle product with a point in the first factor gives the
inclusion of the second factor at that point. -/
theorem absoluteCross_point_left {X Y : TopCat.{u}} (σ : Simplex X 0)
    (q : ℕ) (b : (complex F₂ F₂ Y).cycles q) :
    HEq (absoluteCrossProduct F₂ X Y 0 q
      (absoluteCycleClass X 0 (pointCycle σ) ⊗ₜ[F₂] absoluteCycleClass Y q b))
      ((JointGeometry.Homology.Specs.homologyFunctor F₂ q).map (insertLeft σ)
        (absoluteCycleClass Y q b)) := by
  let a := pointCycle σ
  let T := productSpace X Y
  let C := complex F₂ F₂ Y
  let J := P202Specs.SingularChains.chainMap F₂ F₂ (insertLeft (Y := Y) σ)
  obtain ⟨z, hz, hp⟩ := (P202.EilenbergZilber.externalProductData F₂).represents X Y 0 q a b
  have hprod : absoluteCrossProduct F₂ X Y 0 q
      (absoluteCycleClass X 0 a ⊗ₜ[F₂] absoluteCycleClass Y q b) =
        absoluteCycleClass T (0+q) z := by
    unfold absoluteCrossProduct
    rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul]
    change (ordinaryHomologyIso F₂ T (0+q)).inv
      ((P202.EilenbergZilber.externalProductData F₂).map X Y 0 q
        ((ordinaryHomologyIso F₂ X 0).hom (absoluteCycleClass X 0 a) ⊗ₜ[F₂]
          (ordinaryHomologyIso F₂ Y q).hom (absoluteCycleClass Y q b))) = _
    simp only [absoluteCycleClass, Iso.inv_hom_id_apply]
    exact congrArg ((ordinaryHomologyIso F₂ T (0+q)).inv) hp
  have hmap : (JointGeometry.Homology.Specs.homologyFunctor F₂ q).map (insertLeft σ)
      (absoluteCycleClass Y q b) = absoluteCycleClass T q (cyclesMap J q b) := by
    apply (ModuleCat.mono_iff_injective (ordinaryHomologyIso F₂ T q).hom).mp inferInstance
    have hn := congrArg (fun f => f (absoluteCycleClass Y q b))
      (P202.EilenbergZilber.ordinaryHomologyIso_natural F₂ (insertLeft (Y := Y) σ) q)
    change _ = homologyMap J q ((ordinaryHomologyIso F₂ Y q).hom (absoluteCycleClass Y q b)) at hn
    refine hn.trans ?_
    simp only [absoluteCycleClass, Iso.inv_hom_id_apply]
    exact congrArg (fun f => f b) (homologyπ_naturality J q)
  rw [hprod, hmap]
  apply castCycleClass (Nat.zero_add q)
  have hai : (complex F₂ F₂ X).iCycles 0 a = Finsupp.single σ 1 :=
    congrArg (fun f => f (Finsupp.single σ (1 : F₂))) ((asIso ((complex F₂ F₂ X).iCycles 0)).inv_hom_id)
  have hshuffle := LinearMap.congr_fun (P202.ShuffleBoundary.component_zero_left_map
    F₂ (Y := Y) σ q) (C.iCycles q b)
  change castChains F₂ (Nat.zero_add q)
    (shuffleComponent F₂ X Y 0 q (Finsupp.single σ 1 ⊗ₜ[F₂] C.iCycles q b)) =
      J.f q (C.iCycles q b) at hshuffle
  rw [hz, hai, hshuffle]
  exact (congrArg (fun f => f b) (cyclesMap_i J q)).symm

end PointCross

section VertexGeometry

open CategoryTheory
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers
open JointGeometry.PathLayers.Specs
open JointGeometry.TransgressiveBasis.Specs (pathPair toLoop)
open scoped unitInterval

/-- The actual degree-zero characteristic disk consists of its center. -/
def zeroDiskCenter : (disk.{u} 0).space :=
  ULift.up ⟨0, Metric.mem_closedBall_self zero_le_one⟩

private instance zeroDiskSubsingleton : Subsingleton (disk.{u} 0).space := by
  change Subsingleton (ULift (Disk 0))
  infer_instance

/-- The chosen basepoint is the image of the unique point of one of the
degree-zero characteristic disks. -/
theorem exists_basepoint_characteristic (B : BasedCW.{u}) :
    ∃ i : Cell B 0, ((characteristic B 0 i).map zeroDiskCenter).val = B.point := by
  let := B.hausdorff
  let := B.cells
  obtain ⟨i, hi⟩ := B.pointCell
  refine ⟨i, ?_⟩
  rw [Topology.CWComplex.openCell_zero_eq_singleton] at hi
  change Topology.RelCWComplex.map (C := (Set.univ : Set B.toBasedSpace)) 0 i 0 = B.point
  exact (congrArg (Topology.RelCWComplex.map (C := (Set.univ : Set B.toBasedSpace)) 0 i)
    (Subsingleton.elim _ _)).trans hi.symm

/-- Restrict a degree-zero disk lift at the chosen vertex to a map into
the actual endpoint preimage of the basepoint. -/
def vertexLiftToFiber (B : BasedCW.{u}) (i : Cell B 0)
    (hi : ((characteristic B 0 i).map zeroDiskCenter).val = B.point)
    (l : diskProduct B 0 ⟶ layer (endpoint B) 0) (hl : IsDiskLift B 0 i l) :
    fiber B ⟶ (pathPair B).sub := by
  let f (z : fiber B) := (l.map (zeroDiskCenter, z)).val
  have hf : Continuous f := continuous_subtype_val.comp
    (l.map.hom.continuous.comp (continuous_const.prodMk continuous_id))
  have hfiber (z : fiber B) : f z ∈ (pathPair B).subspace := by
    obtain ⟨s, hs⟩ := hl
    change (f z).val 1 = B.point
    exact (hs zeroDiskCenter z 1).trans ((Path.target _).trans hi)
  exact TopCat.ofHom ⟨fun z => ⟨f z, hfiber z⟩, hf.subtype_mk hfiber⟩

/-- At the chosen vertex, the extra appended path is nullhomotopic with
fixed endpoints. Removing it gives a homotopy to the identity of the loop
fiber, simultaneously in the input loop. -/
theorem vertexLiftToFiber_homotopic (B : BasedCW.{u}) [SimplyConnectedSpace B.toBasedSpace]
    (i : Cell B 0) (hi : ((characteristic B 0 i).map zeroDiskCenter).val = B.point)
    (l : diskProduct B 0 ⟶ layer (endpoint B) 0) (hl : IsDiskLift B 0 i l) :
    (vertexLiftToFiber B i hi l hl ≫ toLoop B).hom.Homotopic (𝟙 (fiber B) : fiber B ⟶ fiber B).hom := by
  have hLift := hl
  obtain ⟨s, hs⟩ := hLift
  let a : Path B.point B.point := (s zeroDiskCenter).cast rfl hi.symm
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic a (Path.refl B.point)
  let f : C(fiber B, fiber B) :=
    ⟨fun z => z.trans (Path.refl B.point), Continuous.path_trans continuous_id continuous_const⟩
  refine (show (vertexLiftToFiber B i hi l hl ≫ toLoop B).hom.Homotopic f from ?_).trans ?_
  · have hc : Continuous (fun w : unitInterval × fiber B => H.eval w.1) :=
      Path.continuous_uncurry_iff.mp (H.continuous.comp (continuous_fst.fst.prodMk continuous_snd))
    refine ⟨⟨⟨fun w => w.2.trans (H.eval w.1), Continuous.path_trans continuous_snd hc⟩, ?_, ?_⟩⟩
    · intro z
      change z.trans (H.eval 0) = _
      rw [H.eval_zero]
      ext t
      exact (hs zeroDiskCenter z t).symm
    · intro z
      change z.trans (H.eval 1) = z.trans (Path.refl B.point)
      rw [H.eval_one]
  · refine ⟨⟨⟨fun w => Path.delayReflRight w.1 w.2, Path.continuous_delayReflRight⟩,
      Path.delayReflRight_zero, Path.delayReflRight_one⟩⟩

end VertexGeometry


section PointEvaluation

open CategoryTheory HomologicalComplex
open JointGeometry.Homology.Specs
open P202Specs.SingularChains (Simplex complex degreeEmbedding)
open P202Specs.CupProduct (cocycleValue oneCochain)

private theorem evaluate_on_cycles (K : ChainComplex (ModuleCat.{u} F₂) ℤ) (n : ℤ)
    (a : (P202Specs.UniversalCoefficients.dualChain F₂ F₂ K).cycles n)
    (z : K.cycles n) :
    let A := P202Specs.UniversalCoefficients.dualChain F₂ F₂ K
    P202Specs.UniversalCoefficients.evaluation F₂ F₂ K n (A.homologyπ n a) (K.homologyπ n z) =
      (show K.X n →ₗ[F₂] F₂ from A.iCycles n a) (K.iCycles n z) := by
  dsimp only
  let A := P202Specs.UniversalCoefficients.dualChain F₂ F₂ K
  have hclass {c : ComplexShape ℤ} (L : HomologicalComplex (ModuleCat.{u} F₂) c)
      (v : L.cycles n) :
      P202Specs.UniversalCoefficientsCohomology.cycleClass F₂ L n
        ((L.sc n).moduleCatCyclesIso.hom v) = L.homologyπ n v := by
    rw [P202.UniversalCoefficientsCohomology.cycleClass_eq, Iso.hom_inv_id_apply]
  have h := P202.UniversalCoefficientsCohomology.evaluation_formula F₂ F₂ K n
    ((A.sc n).moduleCatCyclesIso.hom a) ((K.sc n).moduleCatCyclesIso.hom z)
  have hA := congrArg (fun f => f a) (A.sc n).moduleCatCyclesIso_hom_i
  have hK := congrArg (fun f => f z) (K.sc n).moduleCatCyclesIso_hom_i
  change ((A.sc n).moduleCatCyclesIso.hom a).val = A.iCycles n a at hA
  change ((K.sc n).moduleCatCyclesIso.hom z).val = K.iCycles n z at hK
  rw [hclass A a, hclass K z, hA, hK] at h
  exact h

/-- The ordinary degree-zero unit evaluates to one on a singular vertex. -/
theorem cupUnit_evaluate_point (X : TopCat.{u}) (σ : Simplex X 0) :
    kronecker F₂ X 0 (cupUnit X) (absoluteCycleClass X 0 (pointCycle σ)) = 1 := by
  obtain ⟨a, hval, ha⟩ := (JointGeometry.CohomologyRing.Specs.naturalRing.ring X).unit_represents
  let K := complex F₂ F₂ X
  let v := pointCycle σ
  let h : (degreeEmbedding 0).f 0 = (0 : ℤ) := rfl
  let e := K.extendCyclesIso (degreeEmbedding 0) h
  let z := e.inv v
  have hz := congrArg (fun t => t v) (K.homologyπ_extendHomologyIso_inv (degreeEmbedding 0) h)
  change absoluteCycleClass X 0 v = ((chains F₂).obj X).homologyπ 0 z at hz
  change cupUnit X = _ at ha
  rw [ha, hz]
  have hev := evaluate_on_cycles ((chains F₂).obj X) 0 a z
  refine hev.trans ?_
  have hi := congrArg (fun f => f v) (K.extendCyclesIso_inv_iCycles (degreeEmbedding 0) h)
  change ((chains F₂).obj X).iCycles 0 z =
    (P202Specs.SingularChains.ordinaryNonnegativeIso F₂ F₂ X 0).inv (K.iCycles 0 v) at hi
  have hc : K.iCycles 0 v = Finsupp.single σ 1 :=
    congrArg (fun f => f (Finsupp.single σ (1 : F₂))) ((asIso (K.iCycles 0)).inv_hom_id)
  rw [hi, hc]
  change cocycleValue F₂ X 0 a (Finsupp.single σ 1) = 1
  rw [hval]
  exact P202.SingularChains.augmentationLinear_single F₂ F₂ X σ 1

end PointEvaluation

section VertexProbe

open CategoryTheory HomologicalComplex
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open P202Specs.SingularChains (Simplex simplexEquiv complex)
open P202Specs.RelativeSingularChains (projection projection_map)
open P202.ShuffleBoundary (insertLeft)
open Top03Specs.HomologyCrossProduct
open scoped TensorProduct

private theorem absoluteToRelative_natural {P Q : Pair.{u}} (f : P ⟶ Q)
    (q : ℕ) (w : H F₂ P.space q) :
    (relativeHomologyFunctor F₂ q).map f (absoluteToRelative F₂ P q w) =
      absoluteToRelative F₂ Q q ((homologyFunctor F₂ q).map f.map w) := by
  have h := congrArg (fun k : (chains F₂).obj P.space ⟶ relativeChains F₂ Q =>
    homologyMap k (q : ℤ) w) (projection_map (chains F₂) f)
  rw [homologyMap_comp, homologyMap_comp] at h
  exact h

private def zeroDiskSimplex : Simplex (disk.{u} 0).space 0 :=
  (simplexEquiv _ 0).symm (ContinuousMap.const _ zeroDiskCenter)

private theorem zeroDisk_point_class_ne_zero :
    absoluteCycleClass (disk.{u} 0).space 0 (pointCycle zeroDiskSimplex) ≠ 0 := by
  intro h
  have hv := cupUnit_evaluate_point (disk.{u} 0).space zeroDiskSimplex
  rw [h, map_zero] at hv
  exact zero_ne_one hv

private theorem zeroDisk_generator_eq (g : HR F₂ (disk.{u} 0) 0) (hg : g ≠ 0) :
    g = absoluteToRelative F₂ (disk 0) 0
      (absoluteCycleClass (disk 0).space 0 (pointCycle zeroDiskSimplex)) := by
  let K := disk.{u} 0
  let : IsEmpty K.sub := ⟨fun x => by
    have h : x.val.down.val = 0 := Subsingleton.elim _ _
    have hx := x.property
    change x.val.down.val ∈ Metric.sphere 0 1 at hx
    rw [h, Metric.mem_sphere, dist_self] at hx
    exact zero_ne_one hx⟩
  let := P202.Homology.emptySubspace_projection_isIso F₂ F₂ K
  have hI : IsIso (absoluteToRelative F₂ K 0) := by
    change IsIso ((homologyFunctor (ModuleCat F₂) (ComplexShape.down ℤ) 0).map
      (projection (chains F₂) K))
    infer_instance
  apply diskGenerator_eq 0 hg
  exact fun h => zeroDisk_point_class_ne_zero
    ((ModuleCat.mono_iff_injective (absoluteToRelative F₂ K 0)).mp inferInstance
      (h.trans (absoluteToRelative F₂ K 0).hom.map_zero.symm))

private theorem apply_heq_at_nat {S T : ℕ → Type u} {m n : ℕ} (hmn : m = n)
    {a : S m} {b : S n} (h : HEq a b) (f : ∀ k, S k → T k) :
    HEq (f m a) (f n b) := by
  subst n
  cases h
  rfl

/-- The characteristic probe at a vertex is the image of the ordinary
fiber homology class under the disk lift evaluated at the unique disk point. -/
theorem cellProbe_zero_as_fiber (B : BasedCW.{u}) (q : ℕ)
    (g : HR F₂ (disk 0) 0) (hg : g ≠ 0)
    (l : diskProduct B 0 ⟶ layer (endpoint B) 0) (w : H F₂ (fiber B) q) :
    HEq (cellProbe B 0 q g l w)
      (absoluteToRelative F₂ (layer (endpoint B) 0) q
        ((homologyFunctor F₂ q).map
          (insertLeft (Y := fiber B) zeroDiskSimplex ≫ l.map) w)) := by
  let X := (disk.{u} 0).space
  let Y := fiber B
  let Q := emptyPair Y
  let T := diskProduct B 0
  let σ : Simplex X 0 := zeroDiskSimplex
  let a := absoluteCycleClass X 0 (pointCycle σ)
  have ha : g = absoluteToRelative F₂ (disk 0) 0 a := zeroDisk_generator_eq g hg
  obtain ⟨b, hb⟩ := (((ModuleCat.epi_iff_surjective
      (P202Specs.EilenbergZilber.ordinaryHomologyIso F₂ Y q).inv).mp inferInstance).comp
      ((ModuleCat.epi_iff_surjective ((complex F₂ F₂ Y).homologyπ q)).mp inferInstance)) w
  change absoluteCycleClass Y q b = w at hb
  have hCross := absoluteCross_point_left σ q b
  rw [hb] at hCross
  have hRel := LinearMap.congr_fun
    (Top03.Products.homologyCrossProduct_absolute F₂ (disk 0) Q 0 q) (a ⊗ₜ[F₂] w)
  have hRel' : cellProbe B 0 q g l w =
      absoluteToRelative F₂ (layer (endpoint B) 0) (0+q)
        ((homologyFunctor F₂ ((0+q : ℕ) : ℤ)).map l.map
          (absoluteCrossProduct F₂ X Y 0 q (a ⊗ₜ[F₂] w))) := by
    rw [ha]
    unfold cellProbe
    simp only [LinearMap.comp_apply] at hRel
    change _ = homologyCrossProduct F₂ (disk 0) Q 0 q
      (absoluteToRelative F₂ (disk 0) 0 a ⊗ₜ[F₂] absoluteToRelative F₂ Q q w) at hRel
    rw [← hRel]
    exact absoluteToRelative_natural l (0+q) _
  rw [hRel']
  have H := apply_heq_at_nat (Nat.zero_add q) hCross (fun k v =>
    absoluteToRelative F₂ (layer (endpoint B) 0) k ((homologyFunctor F₂ k).map l.map v))
  refine H.trans ?_
  rw [Functor.map_comp, ModuleCat.comp_apply]
  rfl

end VertexProbe


section FirstLayerCocycle

open CategoryTheory HomologicalComplex Opposite
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.FilteredPage (almost gradedRepresentative)
open AdvancedHomologicalAlgebra.MultiplicativePages (carrier carrierEquiv arrow_carrierEquiv_symm)
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs (layer)
open JointGeometry.PathSerre.Specs
open P202Specs.CohomologyPairs (relativeToAbsolute)

theorem firstLayer_cocycle {B : BasedCW.{u}} {X : TopCat.{u}} {f : X ⟶ B.space}
    {F : Filtration (Cochains X)} {D : F03Specs.PageData F}
    (C : PageCohomology.Data F D) (L : LayerComparison f F) (p : ℕ) (k : ℤ)
    (x : (Cochains X).X k) (hx : x ∈ carrier (almost F 1 p k)) :
    let K := (relativeCochains F₂).obj (op (layer f p))
    ∃ a : K.cycles k,
      (relativeToAbsolute F₂ F₂ (layer f p)).f k (K.iCycles k a) =
        (cochainRestriction f ((p+1 : ℕ) : ℤ)).f k x ∧
      K.homologyπ k a =
        ((C.firstIso p k) ≪≫ (homologyFunctor _ _ k).mapIso (L.iso p)).hom
          (classOfCochain D 1 p k x hx) := by
  let K := (relativeCochains F₂).obj (op (layer f p))
  let A := almost F 1 p k
  let u := (carrierEquiv A).symm ⟨x,hx⟩
  let g := gradedRepresentative F p k A inf_le_left
  let v := (F.graded (p : ℤ)).liftCycles g (k+1) (by simp)
    (PageCohomology.firstRepresentative_cycle F p k) u
  let m := (L.iso p).hom
  let a := cyclesMap m k v
  have hu : A.arrow u = x := arrow_carrierEquiv_symm _ _
  have hv : (F.graded (p : ℤ)).iCycles k v = g u :=
    congrArg (fun t => t u) (liftCycles_i (F.graded (p : ℤ)) g (k+1) (by simp)
      (PageCohomology.firstRepresentative_cycle F p k))
  have hmap : K.iCycles k a = m.f k ((F.graded (p : ℤ)).iCycles k v) :=
    congrArg (fun h => h v) (cyclesMap_i m k)
  have ha : (relativeToAbsolute F₂ F₂ (layer f p)).f k (K.iCycles k a) =
        (cochainRestriction f ((p+1 : ℕ) : ℤ)).f k x := by
    rw [hmap, hv]
    let i : (A : ModuleCat F₂) ⟶ (F.step p).X k := Subobject.ofLE _ _ inf_le_left
    have hi : (F.piece p k).arrow (i u) = x :=
      (congrArg (fun t => t u) (Subobject.ofLE_arrow (inf_le_left : A ≤ F.piece p k))).trans hu
    have hl := congrArg (fun h => h.f k (i u)) (L.restriction p)
    exact hl.trans (congrArg ((cochainRestriction f ((p+1 : ℕ) : ℤ)).f k) hi)
  exact ⟨a, ha, (firstLayer_eq_of_restriction C L p k x hx a ha).symm⟩

end FirstLayerCocycle

section FiberEdgeEvaluation

open CategoryTheory HomologicalComplex Opposite
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.FilteredPage (almost)
open AdvancedHomologicalAlgebra.MultiplicativePages (carrier)
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open JointGeometry.PathSerre.Specs
open JointGeometry.FilteredPages.Specs (object)
open JointGeometry.TransgressiveBasis.Specs (pathPair toLoop Cohomology)
open P202Specs.CohomologyPairs (relativeToAbsolute cochainSequence)
open P202.ShuffleBoundary (insertLeft)
open Top03Specs.HomologyCrossProduct (absoluteToRelative)

private theorem evaluate_absoluteToRelative (P : Pair.{u}) (q : ℕ) (a : HCR F₂ P q)
    (z : H F₂ P.space q) :
    layerEval P q a (absoluteToRelative F₂ P q z) =
      kronecker F₂ P.space q (homologyMap (relativeToAbsolute F₂ F₂ P) q a) z := by
  have h := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂
    (P202Specs.RelativeSingularChains.projection (chains F₂) P) LinearMap.id (q : ℤ) a z
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
  exact h.symm

/-- Evaluation of the actual first-layer class at the chosen vertex gives
the pairing with the restricted cocycle on the original loop fiber. -/
theorem firstLayer_vertexEval (B : BasedCW.{u}) [SimplyConnectedSpace B.toBasedSpace]
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (C : PageCohomology.Data F D) (L : LayerComparison (endpoint B) F)
    (i : Cell B 0) (hi : ((characteristic B 0 i).map zeroDiskCenter).val = B.point)
    (g : HR F₂ (disk 0) 0) (hg : g ≠ 0)
    (l : diskProduct B 0 ⟶ layer (endpoint B) 0) (hl : IsDiskLift B 0 i l)
    (q : ℕ) (c : (pathCochains B).X (q : ℤ)) (hc : c ∈ carrier (almost F 1 0 q))
    (x : Cohomology (fiber B) q)
    (z : (cochainSequence F₂ F₂ (pathPair B)).X₃.cycles q)
    (hz : (cochainSequence F₂ F₂ (pathPair B)).X₃.homologyπ q z =
      (cohomologyFunctor F₂ q).map (toLoop B).op x)
    (hres : (cochainSequence F₂ F₂ (pathPair B)).g.f q c =
      (cochainSequence F₂ F₂ (pathPair B)).X₃.iCycles q z)
    (w : H F₂ (fiber B) q) :
    layerEval (layer (endpoint B) 0) (q : ℤ)
      ((C.firstIso 0 q ≪≫ (HomologicalComplex.homologyFunctor _ _ (q : ℤ)).mapIso (L.iso 0)).hom
        (classOfCochain D 1 0 q c hc))
      (Eq.mp (congrArg (fun k : ℕ => ↥(HR F₂ (layer (endpoint B) 0) (k : ℤ))) (Nat.zero_add q))
        (cellProbe B 0 q g l w)) = fiberEval B q x w := by
  let P := layer (endpoint B) 0
  let K := (relativeCochains F₂).obj (op P)
  let β := relativeToAbsolute F₂ F₂ P
  let f := insertLeft (Y := fiber B) zeroDiskSimplex ≫ l.map
  let j := vertexLiftToFiber B i hi l hl
  let h₁ := (cochains F₂).map f.op
  let h₂ := (cochains F₂).map j.op
  obtain ⟨a, ha, hclass⟩ := firstLayer_cocycle C L 0 q c hc
  have hprobe : Eq.mp (congrArg (fun k : ℕ => ↥(HR F₂ P (k : ℤ))) (Nat.zero_add q))
      (cellProbe B 0 q g l w) =
        absoluteToRelative F₂ P q ((JointGeometry.Homology.Specs.homologyFunctor F₂ q).map f w) :=
    eq_of_heq ((cast_heq _ _).trans (cellProbe_zero_as_fiber B q g hg l w))
  have hclass' : K.homologyπ q a =
      (C.firstIso 0 q ≪≫ (HomologicalComplex.homologyFunctor _ _ (q : ℤ)).mapIso (L.iso 0)).hom
        (classOfCochain D 1 0 q c hc) := hclass
  rw [← hclass', hprobe]
  refine (evaluate_absoluteToRelative P q (K.homologyπ q a) _).trans ?_
  have hnat := (JointGeometry.CohomologyRing.evaluationNaturality.{u}).1 f q
    (homologyMap β q (K.homologyπ q a)) w
  refine hnat.symm.trans ?_
  have hcomp : f ≫ stageToTotal (endpoint B) 1 = j ≫ (pathPair B).inclusion := by
    apply TopCat.ext
    intro y
    change (l.map ((P202Specs.SingularChains.simplexEquiv _ 0 zeroDiskSimplex)
      (Convexity.StdSimplex.single 0), y)).val = (l.map (zeroDiskCenter,y)).val
    rw [show (P202Specs.SingularChains.simplexEquiv _ 0 zeroDiskSimplex)
      (Convexity.StdSimplex.single 0) = zeroDiskCenter from Subsingleton.elim _ _]
  have hcochain : h₁.f q ((cochainRestriction (endpoint B) 1).f q c) =
      h₂.f q ((cochainSequence F₂ F₂ (pathPair B)).g.f q c) := by
    have h := congrArg (fun m => ((cochains F₂).map m.op).f q c) hcomp
    simp only [op_comp, Functor.map_comp, comp_f, ModuleCat.comp_apply] at h
    exact h
  have hcy : cyclesMap (β ≫ h₁) q a = cyclesMap h₂ q z := by
    apply (ModuleCat.mono_iff_injective (((cochains F₂).obj (op (fiber B))).iCycles q)).mp
      inferInstance
    have e₁ := congrArg (fun m => m a) (cyclesMap_i (β ≫ h₁) q)
    have e₂ := congrArg (fun m => m z) (cyclesMap_i h₂ q)
    change _ = h₁.f q (β.f q (K.iCycles q a)) at e₁
    simp only [ModuleCat.comp_apply] at e₁ e₂
    refine e₁.trans (Eq.trans ?_ e₂.symm)
    exact (congrArg (h₁.f q) ha).trans (hcochain.trans (congrArg (h₂.f q) hres))
  have hcls : homologyMap h₁ q (homologyMap β q (K.homologyπ q a)) =
      homologyMap h₂ q ((cochainSequence F₂ F₂ (pathPair B)).X₃.homologyπ q z) := by
    have e₁ := congrArg (fun m => m a) (homologyπ_naturality (β ≫ h₁) q)
    have e₂ := congrArg (fun m => m z) (homologyπ_naturality h₂ q)
    simp only [homologyMap_comp, ModuleCat.comp_apply] at e₁ e₂
    exact e₁.trans ((congrArg (((cochains F₂).obj (op (fiber B))).homologyπ q) hcy).trans e₂.symm)
  have hid : (cohomologyFunctor F₂ (q : ℤ)).map (j ≫ toLoop B).op = 𝟙 _ := by
    obtain ⟨J⟩ := vertexLiftToFiber_homotopic B i hi l hl
    exact ((P202.CohomologyPairs.homotopy_invariant F₂ F₂).1 J q).trans
      ((cohomologyFunctor F₂ (q : ℤ)).map_id _)
  have heq : homologyMap h₂ q ((cochainSequence F₂ F₂ (pathPair B)).X₃.homologyπ q z) = x := by
    rw [hz]
    change (cohomologyFunctor F₂ q).map j.op ((cohomologyFunctor F₂ q).map (toLoop B).op x) = x
    rw [← ModuleCat.comp_apply, ← Functor.map_comp, ← op_comp, hid, ModuleCat.id_apply]
  exact congrArg (fun t => fiberEval B q t w) (hcls.trans heq)

end FiberEdgeEvaluation


section NormalizedFiber

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.FilteredPage (almost)
open AdvancedHomologicalAlgebra.MultiplicativePages (carrier reindex)
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open JointGeometry.PathSerre.Specs
open JointGeometry.FilteredPages.Specs (FilteredPairing PagePairing object)
open JointGeometry.TransgressiveBasis.Specs (pathPair toLoop Cohomology)
open P202Specs.CohomologyPairs (relativeToAbsolute cochainSequence)
open P202Specs.SingularChains (Simplex simplexEquiv)
open scoped TensorProduct

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem cupUnit_class (X : TopCat.{u}) :
    cupUnit X = (Cochains X).homologyπ 0 (P202.CupProduct.unitCycle F₂ X) := by
  obtain ⟨a, ha, hu⟩ := (JointGeometry.CohomologyRing.Specs.naturalRing.ring X).unit_represents
  have h : a = P202.CupProduct.unitCycle F₂ X :=
    (P202.CupProduct.cocycleValue_injective F₂ X 0)
      (ha.trans (P202.CupProduct.cocycleValue_unitCycle F₂ X).symm)
  simpa only [h] using hu

private theorem pullback_cupUnit {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (cohomologyFunctor F₂ 0).map f.op (cupUnit Y) = cupUnit X := by
  rw [cupUnit_class Y, cupUnit_class X]
  exact P202.CupProduct.unitClass_pullback F₂ f

private theorem cupUnit_spans_zero (X : TopCat.{u}) [PathConnectedSpace X] (x : X)
    (a : HC F₂ X 0) : ∃ c : F₂, a = c • cupUnit X := by
  let e : H F₂ X 0 ≃ₗ[F₂] F₂ := P202.PoincareDuality.DegreeZero.augmentationH0Equiv F₂ X
  let σ : Simplex X 0 := (simplexEquiv X 0).symm (ContinuousMap.const _ x)
  let v := absoluteCycleClass X 0 (pointCycle σ)
  have heval : kronecker F₂ X 0 (cupUnit X) v = 1 := cupUnit_evaluate_point X σ
  have hv : v ≠ 0 := by
    intro h
    rw [h, map_zero] at heval
    exact zero_ne_one heval
  have he : e v = 1 := modTwo_eq_one (e.map_ne_zero_iff.mpr hv)
  refine ⟨kronecker F₂ X 0 a v, ?_⟩
  apply (P202.UniversalCoefficients.evaluation_bijective F₂ ((chains F₂).obj X) 0).injective
  apply LinearMap.ext
  intro t
  have ht : t = e t • v := by
    apply e.injective
    rw [e.map_smul, he, smul_eq_mul, mul_one]
  change kronecker F₂ X 0 a t = kronecker F₂ X 0 (kronecker F₂ X 0 a v • cupUnit X) t
  rw [ht]
  rw [map_smul, map_smul, map_smul]
  simp only [LinearMap.smul_apply, heval, smul_eq_mul, mul_one]

private theorem tensor_cupUnit_left (X : TopCat.{u}) [PathConnectedSpace X] (x : X)
    {V : Type u} [AddCommGroup V] [Module F₂ V] (t : HC F₂ X 0 ⊗[F₂] V) :
    ∃ v : V, t = cupUnit X ⊗ₜ[F₂] v := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨s, rfl⟩ := cupUnit_spans_zero X x a
    exact ⟨s • b, (TensorProduct.smul_tmul' s (cupUnit X) b).symm.trans
      (TensorProduct.tmul_smul s (cupUnit X) b).symm⟩
  | add a b ha hb =>
    obtain ⟨v, rfl⟩ := ha
    obtain ⟨w, rfl⟩ := hb
    exact ⟨v+w, (TensorProduct.tmul_add (R := F₂) _ _ _).symm⟩

private theorem baseLayer_unit_evaluation (B : BasedCW.{u})
    {G : Filtration (Cochains B.space)} (L₀ : LayerComparison (𝟙 B.space) G)
    (a : (G.step 0).cycles 0)
    (ha : homologyMap (G.inclusion 0) 0 ((G.step 0).homologyπ 0 a) = cupUnit B.space)
    (i : Cell B 0) (g : HR F₂ (disk 0) 0) (hg : g ≠ 0) :
    layerEval (layer (𝟙 B.space) 0) 0
      (homologyMap (G.projection 0 ≫ (L₀.iso 0).hom) 0 ((G.step 0).homologyπ 0 a))
      ((relativeHomologyFunctor F₂ 0).map (characteristic B 0 i) g) = 1 := by
  let U := (disk.{u} 0).space
  let P := layer (𝟙 B.space) 0
  let f := characteristic B 0 i
  let β := relativeToAbsolute F₂ F₂ P
  let r := stageToTotal (𝟙 B.space) 1
  let v := absoluteCycleClass U 0 (pointCycle zeroDiskSimplex)
  let y := homologyMap (G.projection 0 ≫ (L₀.iso 0).hom) 0 ((G.step 0).homologyπ 0 a)
  have hy : homologyMap β 0 y = (cohomologyFunctor F₂ 0).map r.op (cupUnit B.space) := by
    have h := congrArg (fun f : G.step 0 ⟶ Cochains P.space =>
      homologyMap f 0 ((G.step 0).homologyπ 0 a)) (L₀.restriction 0)
    let u := G.projection 0 ≫ (L₀.iso 0).hom
    let v := (cochains F₂).map r.op
    change homologyMap (u ≫ β) 0 ((G.step 0).homologyπ 0 a) =
      homologyMap (G.inclusion 0 ≫ v) 0 ((G.step 0).homologyπ 0 a) at h
    rw [homologyMap_comp u β, homologyMap_comp (G.inclusion 0) v] at h
    exact h.trans (congrArg ((cohomologyFunctor F₂ 0).map r.op) ha)
  have hg' : g = Top03Specs.HomologyCrossProduct.absoluteToRelative F₂ (disk 0) 0 v :=
    zeroDisk_generator_eq g hg
  rw [hg']
  change layerEval P 0 y ((relativeHomologyFunctor F₂ 0).map f _) = 1
  refine (congrArg (layerEval P 0 y) (absoluteToRelative_natural f 0 v)).trans ?_
  refine (evaluate_absoluteToRelative P 0 y _).trans ?_
  let ev (a : HC F₂ P.space 0) :=
    kronecker F₂ P.space 0 a ((JointGeometry.Homology.Specs.homologyFunctor F₂ 0).map f.map v)
  refine (congrArg ev (hy.trans (pullback_cupUnit r))).trans ?_
  have hnat := (JointGeometry.CohomologyRing.evaluationNaturality.{u}).1 f.map 0 (cupUnit P.space) v
  refine hnat.symm.trans ?_
  rw [pullback_cupUnit f.map]
  exact cupUnit_evaluate_point U zeroDiskSimplex

private theorem reindex_page_comp {R : Type} [CommRing R]
    {U : CochainComplex (ModuleCat.{u} R) ℤ} {F : Filtration U}
    (D : F03Specs.PageData F) (r : ℤ) {p k s j t l : ℤ}
    (h₁ : p = s) (h₂ : k = j) (h₃ : s = t) (h₄ : j = l)
    (x : object D r p k) :
    reindex (object D r) h₃ h₄ (reindex (object D r) h₁ h₂ x) =
      reindex (object D r) (h₁.trans h₃) (h₂.trans h₄) x := by
  subst s; subst j; subst t; subst l
  rw [reindex_self_page, reindex_self_page]

private theorem firstLayer_eval_transport {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    {D : F03Specs.PageData F} (C : PageCohomology.Data F D)
    (L : LayerComparison (endpoint B) F) (n m : ℕ) (h : n = m)
    (x : object D 1 0 (n : ℤ)) (v : HR F₂ (layer (endpoint B) 0) (m : ℤ)) :
    let I (k : ℤ) := C.firstIso 0 k ≪≫ (HomologicalComplex.homologyFunctor _ _ k).mapIso (L.iso 0)
    layerEval (layer (endpoint B) 0) (m : ℤ)
      ((I m).hom (reindex (object D 1) rfl (by rw [h]) x)) v =
    layerEval (layer (endpoint B) 0) (n : ℤ) ((I n).hom x)
      (Eq.mp (congrArg (fun k : ℕ => ↥(HR F₂ (layer (endpoint B) 0) (k : ℤ))) h.symm) v) := by
  subst m
  dsimp only
  rw [reindex_self_page]
  rfl

set_option maxHeartbeats 3500000 in
/-- The corrected cochain extension represents the specified normalized
fiber tensor on the second page. -/
theorem fiberColumn_of_restriction (B : BasedCW.{u}) [SimplyConnectedSpace B.toBasedSpace]
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (C : PageCohomology.Data F D) (L : LayerComparison (endpoint B) F)
    {P : FilteredPairing F F F} {M : PagePairing P D D D} (E : SecondPage D P M)
    (N : SecondPageNormalized D C L P M E) (Q : FirstQuadrant D)
    (q : ℕ) (c : (pathCochains B).X (q : ℤ))
    (hc₁ : c ∈ carrier (almost F 1 0 q)) (hc₂ : c ∈ carrier (almost F 2 0 q))
    (x : Cohomology (fiber B) q)
    (z : (cochainSequence F₂ F₂ (pathPair B)).X₃.cycles q)
    (hz : (cochainSequence F₂ F₂ (pathPair B)).X₃.homologyπ q z =
      (cohomologyFunctor F₂ q).map (toLoop B).op x)
    (hres : (cochainSequence F₂ F₂ (pathPair B)).g.f q c =
      (cochainSequence F₂ F₂ (pathPair B)).X₃.iCycles q z) :
    classOfCochain D 2 0 q c hc₂ =
      reindex (object D 2) rfl (by simp) (E.iso 0 q (cupUnit B.space ⊗ₜ[F₂] x)) := by
  obtain ⟨G, L₀, g, l, hG, hg, hl, hN⟩ := N
  let a₀ := P202.CupProduct.unitCycle F₂ B.space
  obtain ⟨a, ha⟩ := lift_skeletalCycle G 0 0 ((Cochains B.space).iCycles 0 a₀)
    (skeletal_piece_zero (𝟙 B.space) hG 0 _) (congrArg (fun m => m a₀)
      ((Cochains B.space).iCycles_d 0 1))
  have hca : cyclesMap (G.inclusion 0) 0 a = a₀ := by
    apply (ModuleCat.mono_iff_injective ((Cochains B.space).iCycles 0)).mp inferInstance
    exact (congrArg (fun f => f a) (cyclesMap_i (G.inclusion 0) 0)).trans ha
  have hau : homologyMap (G.inclusion 0) 0 ((G.step 0).homologyπ 0 a) = cupUnit B.space := by
    exact (congrArg (fun f => f a) (homologyπ_naturality (G.inclusion 0) 0)).trans
      ((congrArg ((Cochains B.space).homologyπ 0) hca).trans (cupUnit_class B.space).symm)
  let v₂ := reindex (object D 2) (rfl : (0 : ℤ) = 0)
    (by simp : (q : ℤ) = ((0+q : ℕ) : ℤ)) (classOfCochain D 2 0 q c hc₂)
  let t := (E.iso 0 q).symm v₂
  obtain ⟨x', hx'⟩ := tensor_cupUnit_left B.space B.point t
  have h₂ : E.iso 0 q (cupUnit B.space ⊗ₜ[F₂] x') = v₂ :=
    (congrArg (E.iso 0 q) hx').symm.trans ((E.iso 0 q).apply_symm_apply v₂)
  let k := ((0+q : ℕ) : ℤ)
  let p₀ := ((0 : ℕ) : ℤ)
  let S := PageCohomology.shortComplex F D 1 (by omega) (p₀-1) (k-1)
  obtain ⟨b, hb, hEval⟩ := hN 0 q a x'
  obtain ⟨b', hb₁', hb₂'⟩ := cochain_successor_at C 1 (p₀-1) (k-1) 0 q
    (by omega) (by omega) (by dsimp [k]; omega) c hc₂ hc₁
  have hπ : IsIso S.homologyπ := S.isIso_homologyπ
    ((Q 1 (p₀-1) (k-1) (by omega) (Or.inl (by omega))).eq_of_src _ _)
  have hbEq : b = b' := by
    apply (ModuleCat.mono_iff_injective S.homologyπ).mp inferInstance
    apply (ModuleCat.mono_iff_injective (C.nextIso 1 (by omega) (p₀-1) (k-1)).inv).mp inferInstance
    let e := reindex (object D 2) (by omega : (0 : ℤ) = p₀-1+1)
      (by omega : k = k-1+1)
    have h₁ : e (E.iso 0 q
        (homologyMap (G.inclusion 0) 0 ((G.step 0).homologyπ 0 a) ⊗ₜ[F₂] x')) =
          e (E.iso 0 q (cupUnit B.space ⊗ₜ[F₂] x')) :=
      congrArg (fun t : HC F₂ B.space 0 => e (E.iso 0 q (t ⊗ₜ[F₂] x'))) hau
    have h₂' : e v₂ = reindex (object D 2) (by omega : (0 : ℤ) = p₀-1+1)
        (by dsimp [k]; omega : (q : ℤ) = k-1+1) (classOfCochain D 2 0 q c hc₂) :=
      reindex_page_comp D 2 rfl (by simp [k] : (q : ℤ) = k) (by omega) (by omega) _
    let γ := (C.nextIso 1 (by omega) (p₀-1) (k-1)).inv
    have hb₀ : γ (S.homologyπ b) =
        e (E.iso 0 q (homologyMap (G.inclusion p₀) p₀ ((G.step p₀).homologyπ p₀ a) ⊗ₜ[F₂] x')) := hb
    have hb₀' : γ (S.homologyπ b') = reindex (object D 2) (by omega : (0 : ℤ) = p₀-1+1)
        (by dsimp [k]; omega : (q : ℤ) = k-1+1) (classOfCochain D 2 0 q c hc₂) := hb₂'
    change γ (S.homologyπ b) = γ (S.homologyπ b')
    refine hb₀.trans (h₁.trans ?_)
    exact (congrArg e h₂).trans (h₂'.trans hb₀'.symm)
  obtain ⟨i, hi⟩ := exists_basepoint_characteristic B
  have hxx : x' = x := by
    apply (P202.UniversalCoefficients.evaluation_bijective F₂ ((chains F₂).obj (fiber B)) q).injective
    apply LinearMap.ext
    intro w
    have hn := hEval i w
    dsimp only at hn
    change _ = layerEval (layer (𝟙 B.space) 0) 0
      (homologyMap (G.projection 0 ≫ (L₀.iso 0).hom) 0 ((G.step 0).homologyπ 0 a))
      ((relativeHomologyFunctor F₂ 0).map (characteristic B 0 i) (g 0)) *
        fiberEval B q x' w at hn
    rw [baseLayer_unit_evaluation B L₀ a hau i (g 0) (hg 0), one_mul] at hn
    refine hn.symm.trans ?_
    let I := C.firstIso 0 k ≪≫ (HomologicalComplex.homologyFunctor _ _ k).mapIso (L.iso 0)
    let eval (b₀ : S.cycles) := layerEval (layer (endpoint B) 0) k
      (I.hom (reindex (object D 1) (by omega : p₀-1+1 = 0)
        (by omega : k-1+1 = k) (S.iCycles b₀))) (cellProbe B 0 q (g 0) (l 0 i) w)
    change eval b = fiberEval B q x w
    refine (congrArg eval hbEq).trans ?_
    unfold eval
    rw [hb₁', reindex_page_comp]
    refine (firstLayer_eval_transport C L q (0+q) (Nat.zero_add q).symm _ _).trans ?_
    exact firstLayer_vertexEval B C L i hi (g 0) (hg 0) (l 0 i) (hl 0 i)
      q c hc₁ x z hz hres w
  rw [hxx] at h₂
  have h := congrArg (reindex (object D 2) (rfl : (0 : ℤ) = 0)
    (by simp : ((0+q : ℕ) : ℤ) = (q : ℤ))) h₂.symm
  unfold v₂ at h
  rw [reindex_page_comp, reindex_self_page] at h
  exact h

end NormalizedFiber


section NormalizedTransgression

open CategoryTheory HomologicalComplex Opposite
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.FilteredPage (almost)
open AdvancedHomologicalAlgebra.MultiplicativePages (carrier mem_carrier_kernel)
open JointGeometry.EMSpaces.Specs (HasHomotopyGroups)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs (endpoint fiber)
open JointGeometry.PathSerre.Specs
open JointGeometry.TransgressiveBasis.Specs (pathPair toLoop)
open JointGeometry.TransgressiveSkeletalCochains.Specs (baseSkeletonPair)
open P202Specs.CohomologyPairs (cochainSequence relativeToAbsolute)

theorem normalizedTransgression_conditional : Expected.normalizedTransgression.{u} := by
  intro n hn B hB F D C L P M E hF Q N d hd x y hxy
  let := JointGeometry.PathLayers.transportCore n hn B hB
  obtain ⟨b, z, c, hb, hz, hc, hdc, hvanish⟩ :=
    JointGeometry.TransgressiveSkeletalCochains.skeletalPairCochainRepresentative hd hxy
  let k : ℤ := d
  let p : ℤ := ((d+1 : ℕ) : ℤ)
  let v := (pathCochains B).d k p c
  have hc₀ : c ∈ carrier (F.piece 0 k) := skeletal_piece_zero (endpoint B) hF k c
  have hv : v ∈ carrier (F.piece p p) := by
    rw [hF, mem_carrier_kernel]
    exact hvanish
  have hk : 1 ≤ k := by omega
  obtain ⟨a, b', ha, hb', hDiff, hNext, hTop⟩ :=
    transgressionTrajectory C k hk c hc₀ hv
  have ht : 2 ≤ k+1 := by omega
  obtain ⟨hc₂, ha₂⟩ := ha 2 ht
  obtain ⟨hc₁, _⟩ := ha 1 (by omega)
  obtain ⟨hv₂, hb₂⟩ := hb' 2
  obtain ⟨hv₁, _⟩ := hb' 1
  refine ⟨b, z, c, hb, hz, hc, hdc, hvanish, a, b', ?_, ?_, ?_, ?_, ?_, ?_, hTop⟩
  · exact ha₂.trans (fiberColumn_of_restriction B C L E N Q d c hc₁ hc₂ x z hz hc)
  · refine hb₂.trans ((baseRow_of_skeletal_relative C L E N (d+1) b v hdc hv₁ hv₂).trans ?_)
    rw [hb]
  · exact fun r _ hr => ha r hr
  · exact fun r _ => hb' r
  · exact fun r hr hr' => hDiff r (by omega) hr'
  · exact fun r hr => hNext r (by omega)

end NormalizedTransgression

end JointGeometry.TransgressivePageIdentification

universe v8_closure_633a322887c784ae_u0
theorem _root_.«JointGeometry».«TransgressivePageIdentification».«normalizedTransgression» : _root_.«JointGeometry».«TransgressivePageIdentification».«Specs».«Expected».«normalizedTransgression».{v8_closure_633a322887c784ae_u0} :=
  @_root_.«JointGeometry».«TransgressivePageIdentification».«normalizedTransgression_conditional».{v8_closure_633a322887c784ae_u0}
theorem _root_.«JointGeometry».«TransgressivePageIdentification».«persistentOrigin» : _root_.«JointGeometry».«TransgressivePageIdentification».«Specs».«Expected».«persistentOrigin».{v8_closure_633a322887c784ae_u0} :=
  @_root_.«JointGeometry».«TransgressivePageIdentification».«persistentOrigin_conditional».{v8_closure_633a322887c784ae_u0}
