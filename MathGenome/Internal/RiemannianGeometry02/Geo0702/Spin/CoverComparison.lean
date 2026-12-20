import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CoverComparison
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Augmentation
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Cohomology
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Category.ModuleCat.Colimits

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex HomologicalComplex₂ ComplexShape
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.SmallChainHomology
open P202Specs.CohomologyPairs
open Geo0702.CoverComplex.Spec Geo0702.Augmentation.Spec

namespace Geo0702.CoverComparison

universe u v w
open Spec

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private def nextHom {M : Type*} [Category M] [HasZeroMorphisms M]
    {K L : CochainComplex M ℕ} (f : ∀ n, K.X n ⟶ L.X n)
    (comm : ∀ n, f n ≫ L.d n (n+1) = K.d n (n+1) ≫ f (n+1)) : K ⟶ L where
  f := f
  comm' i j h := by
    obtain rfl : j = i+1 := h.symm
    exact comm i

variable {R : Type u} [CommRing R] {ι κ : Type v} [LinearOrder ι] [LinearOrder κ]
variable {P Q : Pair.{w}} {U : OpenCover P.space ι} {V : OpenCover Q.space κ}

private lemma coordinateComm {M : Type*} [Category M]
    {A B C D A' B' C' D' : M} (a : A ≅ A') (b : B ≅ B')
    (c : C ≅ C') (d : D ≅ D') (k : A ⟶ B) (l : C ⟶ D)
    (k' : A' ⟶ B') (l' : C' ⟶ D') (f : A' ⟶ C') (g : B' ⟶ D')
    (hk : a.hom ≫ k' = k ≫ b.hom) (hl : c.hom ≫ l' = l ≫ d.hom)
    (h : f ≫ l' = k' ≫ g) :
    (a.hom ≫ f ≫ c.inv) ≫ l = k ≫ b.hom ≫ g ≫ d.inv := by
  apply (cancel_mono d.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← hl, Iso.inv_hom_id_assoc, h,
    ← Category.assoc a.hom, hk, Category.assoc]

private def gridMap (K : CoverGrid U R) (L : CoverGrid V R)
    (f : ∀ p q, C R P U p q →ₗ[R] C R Q V p q)
    (hv : ∀ p q, (vertical R V p q).comp (f p q) = (f p (q+1)).comp (vertical R U p q))
    (hh : ∀ p q, (horizontal R V p q).comp (f p q) = (f (p+1) q).comp (horizontal R U p q)) :
    K.grid ⟶ L.grid :=
  nextHom (fun p => nextHom (fun q => (K.coords p q).hom ≫ ModuleCat.ofHom (f p q) ≫
      (L.coords p q).inv) (by
    intro q
    exact coordinateComm _ _ _ _ _ _ _ _ _ _ (K.vertical_eq p q) (L.vertical_eq p q)
      (congrArg ModuleCat.ofHom (hv p q))))
    (by
      intro p
      ext q : 1
      exact coordinateComm _ _ _ _ _ _ _ _ _ _ (K.horizontal_eq p q) (L.horizontal_eq p q)
        (congrArg ModuleCat.ofHom (hh p q)))

private def gridIso (K L : CoverGrid U R) : K.grid ≅ L.grid where
  hom := gridMap K L (fun _ _ => LinearMap.id) (by simp) (by simp)
  inv := gridMap L K (fun _ _ => LinearMap.id) (by simp) (by simp)
  hom_inv_id := by
    ext p q : 2
    simp [gridMap, nextHom]
  inv_hom_id := by
    ext p q : 2
    simp [gridMap, nextHom]

private def totalIso (K L : CoverGrid U R) : Tot K ≅ Tot L :=
  HomologicalComplex₂.total.mapIso (gridIso K L) (up ℕ)

private lemma totalIso_on (K L : CoverGrid U R) (p q n : ℕ) (h : p+q = n) :
    (K.coords p q).inv ≫ K.grid.ιTotal (up ℕ) p q n h ≫ (totalIso K L).hom.f n =
      (L.coords p q).inv ≫ L.grid.ιTotal (up ℕ) p q n h := by
  rw [show (totalIso K L).hom = HomologicalComplex₂.total.map (gridIso K L).hom (up ℕ) from rfl,
    ιTotal_map]
  simp [gridIso, gridMap, nextHom]

theorem relativeComparison : Spec.relativeComparison_type.{u,v,w} := by
  intro R _ P ι _ U K
  obtain ⟨L, A, e, a, r, _, ha, hr, hq⟩ := Augmentation.relativeComparison R U
  let m := r ≫ (embeddingUpNat.extendFunctor _).map a
  let j := (embeddingUpNat.extendFunctor _).mapIso (totalIso L K)
  refine ⟨⟨m ≫ j.hom, ?_, ?_⟩⟩
  · letI : QuasiIso m := hq
    exact (quasiIso_iff_comp_right m j.hom).2 hq
  · intro n x
    have h :
        (m ≫ j.hom).f (n : ℤ) ≫ (extendComponent.{u,v,w} (Tot K) n).hom =
          r.f (n : ℤ) ≫ (extendComponent.{u,v,w} A n).hom ≫ a.f n ≫ (totalIso L K).hom.f n := by
      change (r.f (n : ℤ) ≫ (extendMap a embeddingUpNat).f (n : ℤ)) ≫
          (extendMap (totalIso L K).hom embeddingUpNat).f (n : ℤ) ≫ _ = _
      rw [extendMap_f _ _ (show embeddingUpNat.f n = (n : ℤ) from rfl), extendMap_f _ _ (show embeddingUpNat.f n = (n : ℤ) from rfl)]
      simp [extendComponent]
    let y := e n ((extendComponent.{u,v,w} A n).hom (r.f (n : ℤ) x))
    refine ⟨smallAugmentation R U n y, ?_, ?_⟩
    · intro t s
      exact hr n x ⟨s.1, t 0, fun _ hx => Set.mem_iInter.mp (s.2 hx) 0⟩
    · have hh := congrArg (fun f => f x) h
      simp only [ha, Category.assoc, totalIso_on] at hh
      exact hh

theorem nerveComparison : Spec.nerveComparison_type.{u,v,w} := by
  intro R _ X ι _ U K hgood
  obtain ⟨L, A, e, a, he, ha, hq⟩ := Augmentation.nerveComparison R U hgood
  refine ⟨⟨A, e, he, a ≫ (totalIso L K).hom, ?_, ?_⟩⟩
  · letI := hq
    infer_instance
  · intro n x
    change (a.f n ≫ (totalIso L K).hom.f n) x = _
    rw [ha]
    simp only [Category.assoc, totalIso_on]
    rfl


open private pullback_apply_of_injective from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex
open private relativeValue_pullback from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SmallCochains

private lemma map_summand (K : CoverGrid U R) (L : CoverGrid V R)
    (f : Subordinate U V) (F : L.grid ⟶ K.grid) (hF : pullbackModel f F)
    (p q n : ℕ) (h : p+q=n) (x : C R Q V p q) :
    (HomologicalComplex₂.total.map F (up ℕ)).f n
      (((L.coords p q).inv ≫ L.grid.ιTotal (up ℕ) p q n h) x) =
    ((K.coords p q).inv ≫ K.grid.ιTotal (up ℕ) p q n h) (CoverComplex.Spec.pullback R f p q x) := by
  have hmap := congrArg (fun a => a ((L.coords p q).inv x)) (ιTotal_map L.grid K.grid F (up ℕ) p q n h)
  simp only [ModuleCat.comp_apply] at hmap
  change (HomologicalComplex₂.total.map F (up ℕ)).f n
    (L.grid.ιTotal (up ℕ) p q n h ((L.coords p q).inv x)) =
    K.grid.ιTotal (up ℕ) p q n h ((K.coords p q).inv (CoverComplex.Spec.pullback R f p q x))
  rw [hmap]
  apply congrArg (K.grid.ιTotal (up ℕ) p q n h).hom
  have hc := hF p q ((L.coords p q).inv x)
  rw [Iso.inv_hom_id_apply] at hc
  rw [← hc, Iso.hom_inv_id_apply]

private lemma pullbackSquare (K : CoverGrid U R) (L : CoverGrid V R)
    (B : Relative K) (E : Relative L)
    (f : Subordinate U V) (F : L.grid ⟶ K.grid) (hF : pullbackModel f F) :
    (liftCochain.{u,v,w} R).map ((relativeCochainFunctor R R).map f.map.op) ≫ B.comparison =
      E.comparison ≫ (embeddingUpNat.extendFunctor _).map (HomologicalComplex₂.total.map F (up ℕ)) := by
  apply HomologicalComplex.Hom.ext
  funext i
  cases i with
  | negSucc i =>
      exact ((Tot K).isZero_extend_X embeddingUpNat (Int.negSucc i) (by
        intro j hj
        change (j : ℤ) = Int.negSucc i at hj
        omega)).eq_of_tgt _ _
  | ofNat n =>
      apply (cancel_mono (extendComponent.{u,v,w} (Tot K) n).hom).mp
      apply ModuleCat.hom_ext
      ext x : 1
      let y := ((liftCochain.{u,v,w} R).map ((relativeCochainFunctor R R).map f.map.op)).f (n : ℤ) x
      obtain ⟨a, ha, hxa⟩ := E.values n x
      obtain ⟨b, hb, hyb⟩ := B.values n y
      have hmap :
          (extendMap (HomologicalComplex₂.total.map F (up ℕ)) embeddingUpNat).f (n : ℤ) ≫
            (extendComponent.{u,v,w} (Tot K) n).hom =
          (extendComponent.{u,v,w} (Tot L) n).hom ≫ (HomologicalComplex₂.total.map F (up ℕ)).f n := by
        change (extendMap (HomologicalComplex₂.total.map F (up ℕ)) embeddingUpNat).f (n : ℤ) ≫
          ((K.grid.total (up ℕ)).extendXIso embeddingUpNat (i := n) rfl).hom = _
        rw [extendMap_f _ _ (show embeddingUpNat.f n = (n : ℤ) from rfl)]
        simp [extendComponent, Tot, CoverComplex.Spec.total]
      change (extendComponent.{u,v,w} (Tot K) n).hom (B.comparison.f (n : ℤ) y) =
        ((extendMap (HomologicalComplex₂.total.map F (up ℕ)) embeddingUpNat).f (n : ℤ) ≫
          (extendComponent.{u,v,w} (Tot K) n).hom) (E.comparison.f (n : ℤ) x)
      rw [hyb, hmap]
      change _ = (HomologicalComplex₂.total.map F (up ℕ)).f n
        ((extendComponent.{u,v,w} (Tot L) n).hom (E.comparison.f (n : ℤ) x))
      rw [hxa, map_summand K L f F hF]
      congr 1
      funext t
      apply Subtype.ext
      funext s
      letI : Subsingleton (Fin (0+1)) := ⟨fun a b => Fin.ext (by omega)⟩
      have ht : Function.Injective (f.index ∘ t) := fun _ _ _ => Subsingleton.elim _ _
      have hsign : sortingPerm (f.index ∘ t) ht = 1 := Subsingleton.elim _ _
      rw [pullback_apply_of_injective f _ t ht, hsign, map_one, Units.val_one, one_smul, ha, hb]
      exact relativeValue_pullback R f.map n x.down s.1

theorem pullbackComparison : Spec.pullbackComparison_type.{u,v,w} := by
  intro R _ P Q ι κ _ _ U V K L B E f
  let F := gridMap L K (CoverComplex.Spec.pullback R f)
    (CoverComplex.verticalPullback R f) (CoverComplex.horizontalPullback R f)
  have hF : pullbackModel f F := by
    intro p q x
    change (K.coords p q).hom
      (((L.coords p q).hom ≫ ModuleCat.ofHom (CoverComplex.Spec.pullback R f p q) ≫
        (K.coords p q).inv) x) = _
    change (K.coords p q).hom ((K.coords p q).inv
      (CoverComplex.Spec.pullback R f p q ((L.coords p q).hom x))) = _
    exact Iso.inv_hom_id_apply (K.coords p q) _
  exact ⟨F, hF, pullbackSquare K L B E f F hF⟩

theorem refinementIndependence : Spec.refinementIndependence_type.{u,v,w} := by
  intro R _ P Q ι κ _ _ U V K L f g h F G hF hG n
  obtain ⟨B⟩ := relativeComparison R U K
  obtain ⟨E⟩ := relativeComparison R V L
  have heq := (pullbackSquare K L B E f F hF).symm.trans
    (show _ = E.comparison ≫ (embeddingUpNat.extendFunctor _).map
        (HomologicalComplex₂.total.map G (up ℕ)) by
      rw [h]
      exact pullbackSquare K L B E g G hG)
  have hmap := congrArg (fun m => homologyMap m (n : ℤ)) heq
  simp only [homologyMap_comp] at hmap
  haveI : IsIso (homologyMap E.comparison (n : ℤ)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (E.quasiIso.quasiIsoAt _)
  have hext := (cancel_epi (homologyMap E.comparison (n : ℤ))).mp hmap
  have vF := extendHomologyIso_hom_naturality
    (HomologicalComplex₂.total.map F (up ℕ)) embeddingUpNat (j := n) (j' := (n : ℤ)) rfl
  have vG := extendHomologyIso_hom_naturality
    (HomologicalComplex₂.total.map G (up ℕ)) embeddingUpNat (j := n) (j' := (n : ℤ)) rfl
  exact (cancel_epi _).mp (vF.symm.trans ((congrArg (fun m => m ≫ _) hext).trans vG))

theorem nerveNaturality : Spec.nerveNaturality_type.{u,v,w} := by
  intro R _ X Y ι κ _ _ U V K L A B f F hF
  let g : B.complex ⟶ A.complex := nextHom
    (fun p => ModuleCat.ofHom ((A.coords p).symm.toLinearMap ∘ₗ
      nervePullback R f p ∘ₗ (B.coords p).toLinearMap)) (by
        intro p
        apply ModuleCat.hom_ext
        ext x : 1
        apply (A.coords (p+1)).injective
        change A.coords (p+1) (A.complex.d p (p+1)
          ((A.coords p).symm (nervePullback R f p (B.coords p x)))) =
          A.coords (p+1) ((A.coords (p+1)).symm
            (nervePullback R f (p+1) (B.coords (p+1) (B.complex.d p (p+1) x))))
        rw [A.differential, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply, B.differential]
        exact congrFun (congrArg DFunLike.coe (CoverComplex.nervePullbackLaws R f p))
          (B.coords p x))
  have hg p x : A.coords p (g.f p x) = nervePullback R f p (B.coords p x) :=
    (A.coords p).apply_symm_apply _
  refine ⟨g, hg, ?_⟩
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  ext x : 1
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply, A.values, B.values, hg]
  change ((K.coords p 0).inv ≫ K.grid.ιTotal (up ℕ) p 0 p rfl) _ =
    (HomologicalComplex₂.total.map F (up ℕ)).f p
      (((L.coords p 0).inv ≫ L.grid.ιTotal (up ℕ) p 0 p rfl) _)
  rw [map_summand K L f F hF p 0 p rfl (nerveAugmentation R V p (B.coords p x))]
  congr 1
  exact congrFun (congrArg DFunLike.coe (CoverComplex.nerveAugmentationPullback R f p))
    (B.coords p x)


private lemma emptyOrdinaryChains (R : Type u) [CommRing R] (X : TopCat.{w}) (n : ℤ) :
    IsZero ((ordinaryComplex R R (AbsolutePair X).sub).X n) := by
  cases n with
  | negSucc n =>
    exact P202.SingularChains.ordinary_negative_chains R R _ _ (by omega)
  | ofNat n =>
    apply (ordinaryNonnegativeIso R R (AbsolutePair X).sub n).isZero_iff.mpr
    haveI : IsEmpty (Simplex (AbsolutePair X).sub n) :=
      ⟨fun s => (simplexEquiv _ n s default).2⟩
    exact ModuleCat.isZero_iff_subsingleton.mpr
      ⟨fun x y => Finsupp.ext fun s => isEmptyElim s⟩

theorem absoluteBridge : Spec.absoluteBridge_type.{u,w} := by
  intro R _ X
  let P := AbsolutePair X
  let π := projection (ordinaryFunctor R R) P
  have hπ (n : ℤ) : IsIso (π.f n) := by
    have h := P202.RelativeSingularChains.ordinary_short_exact R R P n
    exact h.isIso_g_iff.mpr (emptyOrdinaryChains R X n)
  letI : ∀ n, IsIso (π.f n) := hπ
  letI : IsIso π := HomologicalComplex.Hom.isIso_of_components π
  change IsIso ((dualComplexFunctor R R (down ℤ)).map π.op)
  infer_instance

theorem forgetComparison : Spec.forgetComparison_type.{u,v,w} := by
  intro R _ P ι _ U K L B E
  letI : IsIso (emptyToAbsolute R P.space) := absoluteBridge R P.space
  obtain ⟨F, hF, hcomm⟩ := pullbackComparison R L K E B (forgetSubordinate U)
  refine ⟨F, asIso (emptyToAbsolute R P.space), rfl, hF, hcomm.symm.trans ?_⟩
  have hf :
      (relativeCochainFunctor R R).map (forgotten P).op =
        relativeToAbsolute R R P ≫ inv (emptyToAbsolute R P.space) := by
    apply (cancel_mono (emptyToAbsolute R P.space)).mp
    have h := (cochainSequenceMap R R (forgotten P )).comm₁₂
    change (relativeCochainFunctor R R).map (forgotten P).op ≫ emptyToAbsolute R P.space =
      relativeToAbsolute R R P ≫ (ordinaryCochainFunctor R R).map (𝟙 (op P.space)) at h
    simpa using h
  change (liftCochain.{u,v,w} R).map ((relativeCochainFunctor R R).map (forgotten P).op) ≫
    E.comparison = _
  rw [hf]
  rfl


section TupleFaces

open P202.AlexanderWhitney

private def tupleCast {m n : ℕ} (h : m=n) (t : Tuple ι m) : Tuple ι n := h ▸ t

private lemma tupleCast_apply {m n : ℕ} (h : m=n) (t : Tuple ι m) (i : Fin (n+1)) :
    tupleCast h t i = t (Fin.cast (by omega) i) := by
  subst n
  rfl

private lemma tuple_front_left (p r : ℕ) (t : Tuple ι (p+r+1)) (j : Fin (p+1)) :
    front (p := p) (r := r) (delete t ⟨j.val, by omega⟩) =
      delete (front (p := p+1) (r := r) (tupleCast (by omega) t)) j.castSucc := by
  ext k
  change t _ = tupleCast _ t _
  rw [tupleCast_apply]
  apply congrArg t
  apply Fin.ext
  change ((⟨j.val, _⟩ : Fin (p+r+2)).succAbove ⟨k.val, _⟩).val =
    (j.castSucc.succAbove k).val
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split <;> simp_all

private lemma tuple_back_left (p r : ℕ) (t : Tuple ι (p+r+1)) (j : Fin (p+1)) :
    back (p := p) (r := r) (delete t ⟨j.val, by omega⟩) =
      back (p := p+1) (r := r) (tupleCast (by omega) t) := by
  ext k
  change t _ = tupleCast _ t _
  rw [tupleCast_apply]
  apply congrArg t
  apply Fin.ext
  exact congrArg (fun f => (f.toOrderHom k).val) (back_face_left p r j)

private lemma tuple_front_right (p r : ℕ) (t : Tuple ι (p+r+1)) (j : Fin (r+1)) :
    front (p := p) (r := r) (delete t ⟨p+1+j.val, by omega⟩) =
      front (p := p) (r := r+1) (tupleCast (by omega) t) := by
  ext k
  change t _ = tupleCast _ t _
  rw [tupleCast_apply]
  apply congrArg t
  apply Fin.ext
  change ((⟨p+1+j.val, _⟩ : Fin (p+r+2)).succAbove ⟨k.val, _⟩).val = k.val
  rw [Fin.succAbove_of_castSucc_lt _ _ (by change k.val < p+1+j.val; omega)]
  rfl

private lemma tuple_back_right (p r : ℕ) (t : Tuple ι (p+r+1)) (j : Fin (r+1)) :
    back (p := p) (r := r) (delete t ⟨p+1+j.val, by omega⟩) =
      delete (back (p := p) (r := r+1) (tupleCast (by omega) t)) j.succ := by
  ext k
  change t _ = tupleCast _ t _
  rw [tupleCast_apply]
  apply congrArg t
  apply Fin.ext
  exact congrArg (fun f => (f.toOrderHom k).val) (back_face_right p r j)

private lemma tuple_front_last (p r : ℕ) (t : Tuple ι (p+r+1)) :
    delete (front (p := p+1) (r := r) (tupleCast (by omega) t)) (Fin.last (p+1)) =
      front (p := p) (r := r+1) (tupleCast (by omega) t) := by
  ext k
  change tupleCast _ t _ = tupleCast _ t _
  rw [tupleCast_apply, tupleCast_apply]
  apply congrArg t
  apply Fin.ext
  change ((Fin.last (p+1)).succAbove k).val = k.val
  rw [Fin.succAbove_of_castSucc_lt _ _ (by change k.val < p+1; omega)]
  rfl

private lemma tuple_back_zero (p r : ℕ) (t : Tuple ι (p+r+1)) :
    delete (back (p := p) (r := r+1) (tupleCast (by omega) t)) (0 : Fin (r+2)) =
      back (p := p+1) (r := r) (tupleCast (by omega) t) := by
  ext k
  change tupleCast _ t _ = tupleCast _ t _
  rw [tupleCast_apply, tupleCast_apply]
  apply congrArg t
  apply Fin.ext
  exact congrArg (fun f => (f.toOrderHom k).val) (back_zero p r)

private lemma tuple_cup_leibniz (p r : ℕ) (t : Tuple ι (p+r+1))
    (a : Tuple ι p → R) (b : Tuple ι r → R) :
    (∑ j : Fin (p+r+2), (-1 : R)^j.val *
      (a (front (p := p) (r := r) (delete t j)) * b (back (p := p) (r := r) (delete t j)))) =
      (∑ i : Fin (p+2), (-1 : R)^i.val *
        a (delete (front (p := p+1) (r := r) (tupleCast (by omega) t)) i)) *
        b (back (p := p+1) (r := r) (tupleCast (by omega) t)) +
      (-1 : R)^p * (a (front (p := p) (r := r+1) (tupleCast (by omega) t)) *
        (∑ i : Fin (r+2), (-1 : R)^i.val *
          b (delete (back (p := p) (r := r+1) (tupleCast (by omega) t)) i))) := by
  rw [sum_split p r, Fin.sum_univ_castSucc (n := p+1), Fin.sum_univ_succ (n := r+1)]
  simp only [tuple_front_left, tuple_back_left, tuple_front_right, tuple_back_right,
    tuple_front_last, tuple_back_zero, Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ,
    pow_zero, one_mul, pow_add, pow_one, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, mul_assoc,
    mul_neg, neg_mul]
  abel_nf
  simp only [mul_left_comm, mul_comm, mul_assoc]

end TupleFaces

section SingularFaces

open private zsign_mul from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex

open P202Specs.AlexanderWhitney P202Specs.CupProduct
open P202.AlexanderWhitney
open scoped TensorProduct

private lemma simplex_cup_leibniz {X : TopCat.{w}} (q s : ℕ)
    (a : Simplex X q → R) (b : Simplex X s → R) (σ : Simplex X (q+s+1)) :
    (∑ j : Fin (q+s+2), (-1 : R)^j.val * SimplexValueProduct a b (face j σ)) =
      (∑ j : Fin (q+2), (-1 : R)^j.val * a (face j (interval σ 0 (q+1) (by omega)))) *
        b (interval σ (q+1) s (by omega)) +
      (-1 : R)^q * (a (interval σ 0 q (by omega)) *
        (∑ j : Fin (s+2), (-1 : R)^j.val * b (face j (interval σ q (s+1) (by omega))))) := by
  let A : Cochain R X q := Finsupp.llift R R R _ a
  let B : Cochain R X s := Finsupp.llift R R R _ b
  have h := congrArg (tensorPairing R A B) (component_identity R X X q s σ σ)
  rw [leftBoundary_basis, rightBoundary_basis] at h
  simp only [map_add, map_sum, map_zsmul, P202.CupProduct.tensorPairing_tmul] at h
  have ha (τ : Simplex X q) : A (Finsupp.single τ 1) = a τ := by simp [A]
  have hb (τ : Simplex X s) : B (Finsupp.single τ 1) = b τ := by simp [B]
  simpa only [ha, hb, ← zsign_mul, Finset.sum_mul, Finset.mul_sum, SimplexValueProduct,
    mul_assoc, mul_left_comm, mul_comm] using h.symm

end SingularFaces

section Products

open P202Specs.AlexanderWhitney
variable {X : TopCat.{w}} {W : OpenCover X ι} {A B D : Set X}

/-- Taking an interval face does not enlarge the image of a singular simplex. -/
private lemma interval_supported {n : ℕ} {s : Simplex X n} {S : Set X}
    (hs : supported S s) (a k : ℕ) (h : a+k ≤ n) :
    supported S (interval s a k h) := by
  rintro _ ⟨x, rfl⟩
  exact hs ⟨(SimplexCategory.toTop₀.map (intervalInclusion a k n h)) x, rfl⟩

private lemma front_intersection (p r : ℕ) (t : Tuple ι (p+r)) :
    intersection (P := ⟨X,D⟩) W t ⊆ intersection (P := ⟨X,A⟩) W (front (p := p) (r := r) t) := by
  intro x hx
  exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mp hx (Fin.castLE (by omega) i)

private lemma back_intersection (p r : ℕ) (t : Tuple ι (p+r)) :
    intersection (P := ⟨X,D⟩) W t ⊆ intersection (P := ⟨X,B⟩) W (back (p := p) (r := r) t) := by
  intro x hx
  exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mp hx (Fin.natAdd p i)

private def frontLocal (p q r s : ℕ) (t : Tuple ι (p+r))
    (σ : LocalSimplex ⟨X,D⟩ (intersection W t) (q+s)) :
    LocalSimplex ⟨X,A⟩ (intersection W (front (p := p) (r := r) t)) q :=
  ⟨interval σ.1 0 q (by omega),
    interval_supported ((front_intersection (A := A) (D := D) p r t).trans' σ.2) 0 q _⟩

private def backLocal (p q r s : ℕ) (t : Tuple ι (p+r))
    (σ : LocalSimplex ⟨X,D⟩ (intersection W t) (q+s)) :
    LocalSimplex ⟨X,B⟩ (intersection W (back (p := p) (r := r) t)) s :=
  ⟨interval σ.1 q s (by omega),
    interval_supported ((back_intersection (B := B) (D := D) p r t).trans' σ.2) q s _⟩

private def bidegreeValue (p q r s : ℕ) (x : C R ⟨X,A⟩ W p q) (y : C R ⟨X,B⟩ W r s)
    (t : Tuple ι (p+r)) (σ : LocalSimplex ⟨X,D⟩ (intersection W t) (q+s)) : R :=
  (-1 : R)^(q*r) *
    (x (front (p := p) (r := r) t)).1 (frontLocal p q r s t σ) *
    (y (back (p := p) (r := r) t)).1 (backLocal p q r s t σ)

set_option maxHeartbeats 450000 in
private def bidegreeCup (h : D ⊆ A ∨ D ⊆ B) (p q r s : ℕ) :
    C R ⟨X,A⟩ W p q →ₗ[R] C R ⟨X,B⟩ W r s →ₗ[R] C R ⟨X,D⟩ W (p+r) (q+s) where
  toFun x :=
    { toFun := fun y t => ⟨bidegreeValue p q r s x y t, by
        intro σ hσ
        unfold bidegreeValue
        rcases h with h | h
        · have hv : supported A ((frontLocal (A := A) p q r s t σ).1) := by
            change supported A (interval σ.1 0 q (by omega))
            apply interval_supported
            exact fun _ hx => h (hσ hx)
          rw [(x (front (p := p) (r := r) t)).property (frontLocal p q r s t σ) hv, mul_zero, zero_mul]
        · have hv : supported B ((backLocal (B := B) p q r s t σ).1) := by
            change supported B (interval σ.1 q s (by omega))
            apply interval_supported
            exact fun _ hx => h (hσ hx)
          rw [(y (back (p := p) (r := r) t)).property (backLocal p q r s t σ) hv, mul_zero]⟩
      map_add' := by
        intro y z
        funext t
        apply Subtype.ext
        funext σ
        change _ * ((y _).1 _ + (z _).1 _) = _
        exact mul_add _ _ _
      map_smul' := by
        intro c y
        funext t
        apply Subtype.ext
        funext σ
        change _ * (c * (y _).1 _) = c * (_ * (y _).1 _)
        exact mul_left_comm _ _ _ }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    funext t
    apply Subtype.ext
    funext σ
    change (-1 : R)^(q*r) * ((x _).1 _ + (y _).1 _) * (z _).1 _ = _
    rw [mul_add, add_mul]
    rfl
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    funext t
    apply Subtype.ext
    funext σ
    change (-1 : R)^(q*r) * (c * (x _).1 _) * (y _).1 _ =
      c * ((-1 : R)^(q*r) * (x _).1 _ * (y _).1 _)
    rw [mul_left_comm ((-1 : R)^_) c, mul_assoc]

open private horizontal_apply vertical_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex

private def evalTuple {P : Pair.{w}} {U : OpenCover P.space ι} {p q : ℕ}
    (a : C R P U p q) (t : Tuple ι p) (σ : Simplex P.space q) : R := by
  classical
  exact if h : supported (intersection U t) σ then (a t).1 ⟨σ,h⟩ else 0

private lemma evalTuple_supported {P : Pair.{w}} {U : OpenCover P.space ι} {p q : ℕ}
    (a : C R P U p q) (t : Tuple ι p) (σ : Simplex P.space q)
    (h : supported (intersection U t) σ) : evalTuple a t σ = (a t).1 ⟨σ,h⟩ := by
  simp [evalTuple, h]

private lemma tupleCast_intersection {P : Pair.{w}} {U : OpenCover P.space ι}
    {p p' : ℕ} (h : p=p') (t : Tuple ι p) :
    intersection U (tupleCast h t) = intersection U t := by subst p'; rfl

private lemma eval_horizontal {P : Pair.{w}} {U : OpenCover P.space ι} {p q : ℕ}
    (a : C R P U p q) (t : Tuple ι (p+1)) (σ : Simplex P.space q)
    (h : supported (intersection U t) σ) :
    evalTuple (horizontal R U p q a) t σ =
      ∑ j : Fin (p+2), (-1 : R)^j.val * evalTuple a (delete t j) σ := by
  rw [evalTuple_supported _ _ _ h, horizontal_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [evalTuple_supported _ _ _ (show supported (intersection U (delete t j)) σ from
    fun _ hx => Set.mem_iInter.mpr fun k => Set.mem_iInter.mp (h hx) (j.succAbove k))]

private lemma eval_vertical {P : Pair.{w}} {U : OpenCover P.space ι} {p q : ℕ}
    (a : C R P U p q) (t : Tuple ι p) (σ : Simplex P.space (q+1))
    (h : supported (intersection U t) σ) :
    evalTuple (vertical R U p q a) t σ =
      ∑ j : Fin (q+2), (-1 : R)^j.val * evalTuple a t (face j σ) := by
  rw [evalTuple_supported _ _ _ h, vertical_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [evalTuple_supported _ _ _ (face_supported h j)]

private lemma eval_bidegree (h : D ⊆ A ∨ D ⊆ B) (p q r s : ℕ)
    (x : C R ⟨X,A⟩ W p q) (y : C R ⟨X,B⟩ W r s)
    (t : Tuple ι (p+r)) (σ : Simplex X (q+s))
    (hσ : supported (intersection (P := ⟨X,D⟩) W t) σ) :
    evalTuple (bidegreeCup h p q r s x y) t σ =
      (-1 : R)^(q*r) * (evalTuple x (front (p := p) (r := r) t)
        (interval σ 0 q (by omega)) * evalTuple y (back (p := p) (r := r) t)
        (interval σ q s (by omega))) := by
  have hx : supported (intersection (P := ⟨X,A⟩) W (front (p := p) (r := r) t))
      (interval σ 0 q (by omega)) := (frontLocal (A := A) p q r s t ⟨σ,hσ⟩).2
  have hy : supported (intersection (P := ⟨X,B⟩) W (back (p := p) (r := r) t))
      (interval σ q s (by omega)) := (backLocal (B := B) p q r s t ⟨σ,hσ⟩).2
  rw [evalTuple_supported _ _ _ hσ, evalTuple_supported x _ _ hx, evalTuple_supported y _ _ hy]
  change (_ * _ * _) = (_ * (_ * _))
  exact mul_assoc _ _ _

set_option maxHeartbeats 500000 in
private lemma horizontal_bidegree_rule (h : D ⊆ A ∨ D ⊆ B) (p q r s : ℕ)
    (x : C R ⟨X,A⟩ W p q) (y : C R ⟨X,B⟩ W r s)
    (t : Tuple ι (p+r+1)) (σ : Simplex X (q+s))
    (hσ : supported (intersection (P := ⟨X,D⟩) W t) σ) :
    evalTuple (horizontal (P := ⟨X,D⟩) R W (p+r) (q+s) (bidegreeCup h p q r s x y)) t σ =
      evalTuple (bidegreeCup h (p+1) q r s (horizontal (P := ⟨X,A⟩) R W p q x) y) (tupleCast (by omega) t) σ +
        (-1 : R)^(p+q) * evalTuple (bidegreeCup h p q (r+1) s x (horizontal (P := ⟨X,B⟩) R W r s y))
          (tupleCast (by omega) t) σ := by
  have ht₁ : supported (intersection (P := ⟨X,D⟩) W
      (tupleCast (show p+r+1 = (p+1)+r by omega) t)) σ := by
    rwa [tupleCast_intersection]
  have ht₂ : supported (intersection (P := ⟨X,D⟩) W
      (tupleCast (show p+r+1 = p+(r+1) by omega) t)) σ := by
    rwa [tupleCast_intersection]
  have hx : supported (intersection (P := ⟨X,A⟩) W (front (p := p+1) (r := r)
      (tupleCast (by omega) t))) (interval σ 0 q (by omega)) :=
    (frontLocal (A := A) (p+1) q r s _ ⟨σ,ht₁⟩).2
  have hy : supported (intersection (P := ⟨X,B⟩) W (back (p := p) (r := r+1)
      (tupleCast (by omega) t))) (interval σ q s (by omega)) :=
    (backLocal (B := B) p q (r+1) s _ ⟨σ,ht₂⟩).2
  rw [eval_horizontal _ _ _ hσ, eval_bidegree _ _ _ _ _ _ _ _ _ ht₁,
    eval_bidegree _ _ _ _ _ _ _ _ _ ht₂, eval_horizontal _ _ _ hx, eval_horizontal _ _ _ hy]
  have help (j : Fin (p+r+2)) : supported (intersection (P := ⟨X,D⟩) W (delete t j)) σ :=
    fun _ hx => Set.mem_iInter.mpr fun k => Set.mem_iInter.mp (hσ hx) (j.succAbove k)
  have he (j : Fin (p+r+2)) := eval_bidegree h p q r s x y (delete t j) σ (help j)
  simp only [he]
  have hc := congrArg (fun z => (-1 : R)^(q*r) * z)
    (tuple_cup_leibniz p r t (fun u => evalTuple (P := ⟨X,A⟩) x u (interval σ 0 q (by omega)))
      (fun u => evalTuple (P := ⟨X,B⟩) y u (interval σ q s (by omega))))
  have hsign : (-1 : R)^(p+q) * (-1 : R)^(q*(r+1)) = (-1 : R)^(q*r) * (-1 : R)^p := by
    rw [← pow_add, ← pow_add, show p+q+q*(r+1) = q*r+p+2*q by
      rw [Nat.mul_add, Nat.mul_one]; omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [← mul_assoc ((-1 : R)^(p+q)), hsign]
  simpa only [Finset.mul_sum, mul_add, pow_add, Nat.mul_add, Nat.mul_one, mul_assoc,
    mul_left_comm, mul_comm] using hc

private def simplexCast {i j : ℕ} (h : i=j) (σ : Simplex X i) : Simplex X j := h ▸ σ

private lemma supported_simplexCast {i j : ℕ} (h : i=j) (σ : Simplex X i) (S : Set X) :
    supported S (simplexCast h σ) ↔ supported S σ := by subst j; rfl

private lemma interval_simplexCast {i j : ℕ} (h : i=j) (σ : Simplex X i)
    (a k : ℕ) (hk : a+k≤j) :
    interval (simplexCast h σ) a k hk = interval σ a k (by omega) := by subst j; rfl

set_option maxHeartbeats 500000 in
private lemma vertical_bidegree_rule (h : D ⊆ A ∨ D ⊆ B) (p q r s : ℕ)
    (x : C R ⟨X,A⟩ W p q) (y : C R ⟨X,B⟩ W r s)
    (t : Tuple ι (p+r)) (σ : Simplex X (q+s+1))
    (hσ : supported (intersection (P := ⟨X,D⟩) W t) σ) :
    (-1 : R)^(p+r) *
      evalTuple (vertical (P := ⟨X,D⟩) R W (p+r) (q+s) (bidegreeCup h p q r s x y)) t σ =
      (-1 : R)^p *
        evalTuple (bidegreeCup h p (q+1) r s (vertical (P := ⟨X,A⟩) R W p q x) y) t
          (simplexCast (by omega) σ) +
      (-1 : R)^(p+q+r) * evalTuple (bidegreeCup h p q r (s+1) x (vertical (P := ⟨X,B⟩) R W r s y)) t σ := by
  have hσ₁ : supported (intersection (P := ⟨X,D⟩) W t)
      (simplexCast (show q+s+1 = (q+1)+s by omega) σ) :=
    (supported_simplexCast _ _ _).mpr hσ
  rw [eval_vertical _ _ _ hσ, eval_bidegree h p (q+1) r s (vertical (P := ⟨X,A⟩) R W p q x) y t _ hσ₁,
    eval_bidegree h p q r (s+1) x (vertical (P := ⟨X,B⟩) R W r s y) t σ hσ, interval_simplexCast, interval_simplexCast]
  have hx : supported (intersection (P := ⟨X,A⟩) W (front (p := p) (r := r) t))
      (interval σ 0 (q+1) (by omega)) :=
    interval_supported ((front_intersection (A := A) (D := D) p r t).trans' hσ) 0 (q+1) _
  have hy : supported (intersection (P := ⟨X,B⟩) W (back (p := p) (r := r) t))
      (interval σ q (s+1) (by omega)) :=
    interval_supported ((back_intersection (B := B) (D := D) p r t).trans' hσ) q (s+1) _
  rw [eval_vertical _ _ _ hx, eval_vertical _ _ _ hy]
  have he (j : Fin (q+s+2)) := eval_bidegree h p q r s x y t (face j σ) (face_supported hσ j)
  simp only [he]
  have hc := congrArg (fun z => (-1 : R)^(p+r) * (-1 : R)^(q*r) * z)
    (simplex_cup_leibniz (R := R) q s (evalTuple (P := ⟨X,A⟩) x (front (p := p) (r := r) t))
      (evalTuple (P := ⟨X,B⟩) y (back (p := p) (r := r) t)) σ)
  simpa only [Finset.mul_sum, Finset.sum_mul, mul_add, pow_add, Nat.add_mul, Nat.mul_one, one_mul, SimplexValueProduct,
    mul_assoc, mul_left_comm, mul_comm] using hc

private lemma relativeValue_lift (P : Pair.{w}) (n : ℕ)
    (f : Simplex P.space n → R) (hf : ∀ s, supported P.subspace s → f s = 0) :
    ∃ x : (liftedRelative.{u,v,w} R P).X (n : ℤ),
      ∀ s, relativeValue.{u,v,w} (P := P) (n := n) x s = f s := by
  let g : Chains R P.space n →ₗ[R] R := Finsupp.llift R R R _ f
  have hg (s : Simplex P.space n) : g (Finsupp.single s 1) = f s := by simp [g]
  have hvan : g ∈ vanishingCochains R R P n := by
    apply (P202.CohomologyPairs.vanishing_on_simplices R R P n g).mpr
    intro s hs
    exact (hg s).trans (hf s (by rintro _ ⟨x,rfl⟩; exact hs x))
  obtain ⟨e, he⟩ := P202.CohomologyPairs.quotient_vanishing R R P n
  let z := e.symm ⟨g,hvan⟩
  refine ⟨ULift.up ((quotientCochainsEquiv R R P n).symm z), fun s => ?_⟩
  change ((quotientCochainsEquiv R R P n) ((quotientCochainsEquiv R R P n).symm z))
    (Submodule.Quotient.mk (Finsupp.single s 1)) = _
  rw [LinearEquiv.apply_symm_apply]
  have hz := (he z (Finsupp.single s 1)).symm
  rw [show e z = ⟨g,hvan⟩ from e.apply_symm_apply _] at hz
  exact hz.trans (hg s)

private lemma relativeValue_vanishes (P : Pair.{w}) (n : ℕ)
    (a : (liftedRelative.{u,v,w} R P).X (n : ℤ)) (s : Simplex P.space n)
    (hs : supported P.subspace s) :
    relativeValue.{u,v,w} (P := P) (n := n) a s = 0 := by
  obtain ⟨e, he⟩ := P202.CohomologyPairs.quotient_vanishing R R P n
  let z := quotientCochainsEquiv R R P n a.down
  change z (Submodule.Quotient.mk (Finsupp.single s 1)) = 0
  rw [← he]
  exact (P202.CohomologyPairs.vanishing_on_simplices R R P n (e z).1).mp (e z).2 s
    (fun x => hs ⟨x,rfl⟩)

private def diagonalDesc {Z : Type (max u v w)} [AddCommGroup Z] [Module R Z]
    (K : CoverGrid U R) (n : ℕ)
    (f : ∀ p q : ℕ, p+q=n → C R P U p q →ₗ[R] Z) : (Tot K).X n →ₗ[R] Z :=
  (K.grid.totalDesc (c₁₂ := up ℕ) (fun p q h =>
    (K.coords p q).hom ≫ ModuleCat.ofHom (f p q h))).hom

private lemma diagonalDesc_apply {Z : Type (max u v w)} [AddCommGroup Z] [Module R Z]
    (K : CoverGrid U R) (p q n : ℕ) (h : p+q=n)
    (f : ∀ p q : ℕ, p+q=n → C R P U p q →ₗ[R] Z) (a : C R P U p q) :
    diagonalDesc K n f (((K.coords p q).inv ≫ K.grid.ιTotal (up ℕ) p q n h) a) = f p q h a := by
  have hh :
      ((K.coords p q).inv ≫ K.grid.ιTotal (up ℕ) p q n h) ≫
        ModuleCat.ofHom (diagonalDesc K n f) = ModuleCat.ofHom (f p q h) := by
    change ((K.coords p q).inv ≫ K.grid.ιTotal (up ℕ) p q n h) ≫
       K.grid.totalDesc (c₁₂ := up ℕ) (fun p q h => (K.coords p q).hom ≫
         ModuleCat.ofHom (f p q h)) = _
    simp
  exact congrArg (fun a' => a' a) hh

private lemma diagonalDesc_ext {Z : Type (max u v w)} [AddCommGroup Z] [Module R Z]
    (K : CoverGrid U R) (n : ℕ) {f g : (Tot K).X n →ₗ[R] Z}
    (hfg : ∀ (p q : ℕ) (h : p+q=n) (a : C R P U p q),
      f (((K.coords p q).inv ≫ K.grid.ιTotal (up ℕ) p q n h) a) =
      g (((K.coords p q).inv ≫ K.grid.ιTotal (up ℕ) p q n h) a)) : f = g := by
  have h : ModuleCat.ofHom f = ModuleCat.ofHom g := by
    apply HomologicalComplex₂.total.hom_ext (K := K.grid) (c₁₂ := up ℕ)
    intro p q h
    apply (cancel_epi (K.coords p q).inv).mp
    apply ModuleCat.hom_ext
    ext x : 1
    exact hfg p q h x
  exact congrArg ModuleCat.Hom.hom h

private def cupOnRight
    (L : CoverGrid (P := ⟨X,B⟩) W R) (M : CoverGrid (P := ⟨X,D⟩) W R)
    (h : D ⊆ A ∨ D ⊆ B) (p q n : ℕ) (x : C R ⟨X,A⟩ W p q) :
    (Tot L).X n →ₗ[R] (Tot M).X ((p+q)+n) :=
  diagonalDesc L n fun r s hrs =>
    ((Tot M).XIsoOfEq (show (p+r)+(q+s) = (p+q)+n by omega)).hom.hom.comp
      ((summand M (p+r) (q+s)).hom.comp (bidegreeCup h p q r s x))

private def diagonalCup
    (K : CoverGrid (P := ⟨X,A⟩) W R) (L : CoverGrid (P := ⟨X,B⟩) W R)
    (M : CoverGrid (P := ⟨X,D⟩) W R) (h : D ⊆ A ∨ D ⊆ B) (m n : ℕ) :
    (Tot K).X m →ₗ[R] (Tot L).X n →ₗ[R] (Tot M).X (m+n) :=
  diagonalDesc K m fun p q hpq => by
    subst m
    refine { toFun := cupOnRight L M h p q n, map_add' := ?_, map_smul' := ?_ }
    · intro x y
      apply diagonalDesc_ext L n
      intro r s hrs z
      simp only [cupOnRight, LinearMap.add_apply]
      erw [diagonalDesc_apply, diagonalDesc_apply, diagonalDesc_apply]
      simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
    · intro c x
      apply diagonalDesc_ext L n
      intro r s hrs z
      simp only [cupOnRight, LinearMap.smul_apply]
      erw [diagonalDesc_apply, diagonalDesc_apply]
      simp only [LinearMap.comp_apply, RingHom.id_apply, map_smul, LinearMap.smul_apply]

private lemma diagonalCup_summands
    (K : CoverGrid (P := ⟨X,A⟩) W R) (L : CoverGrid (P := ⟨X,B⟩) W R)
    (M : CoverGrid (P := ⟨X,D⟩) W R) (h : D ⊆ A ∨ D ⊆ B)
    (p q r s : ℕ) (x : C R ⟨X,A⟩ W p q) (y : C R ⟨X,B⟩ W r s) :
    diagonalCup K L M h (p+q) (r+s) (summand K p q x) (summand L r s y) =
      ((Tot M).XIsoOfEq (show (p+r)+(q+s) = (p+q)+(r+s) by omega)).hom
        (summand M (p+r) (q+s) (bidegreeCup h p q r s x y)) := by
  unfold diagonalCup summand
  erw [diagonalDesc_apply]
  change cupOnRight L M h p q (r+s) x _ = _
  unfold cupOnRight
  erw [diagonalDesc_apply]
  rfl

private def castBidegree {P : Pair.{w}} {U : OpenCover P.space ι}
    {p q p' q' : ℕ} (h : p=p') (k : q=q') (a : C R P U p q) : C R P U p' q' :=
  h ▸ k ▸ a

private lemma eval_castBidegree {P : Pair.{w}} {U : OpenCover P.space ι}
    {p q p' q' : ℕ} (h : p=p') (k : q=q') (a : C R P U p q)
    (t : Tuple ι p') (σ : Simplex P.space q') :
    evalTuple (castBidegree h k a) t σ = evalTuple a (tupleCast h.symm t) (simplexCast k.symm σ) := by
  subst p' q'
  rfl

private lemma eval_add_tuple {P : Pair.{w}} {U : OpenCover P.space ι} {p q : ℕ}
    (a b : C R P U p q) (t : Tuple ι p) (σ : Simplex P.space q)
    (h : supported (intersection U t) σ) :
    evalTuple (a+b) t σ = evalTuple a t σ + evalTuple b t σ := by
  rw [evalTuple_supported _ _ _ h, evalTuple_supported _ _ _ h, evalTuple_supported _ _ _ h]
  rfl

private lemma eval_smul_tuple {P : Pair.{w}} {U : OpenCover P.space ι} {p q : ℕ}
    (c : R) (a : C R P U p q) (t : Tuple ι p) (σ : Simplex P.space q)
    (h : supported (intersection U t) σ) :
    evalTuple (c • a) t σ = c * evalTuple a t σ := by
  rw [evalTuple_supported _ _ _ h, evalTuple_supported _ _ _ h]
  rfl

private lemma tupleExt {P : Pair.{w}} {U : OpenCover P.space ι} {p q : ℕ}
    {a b : C R P U p q} (h : ∀ t σ, supported (intersection U t) σ →
      evalTuple a t σ = evalTuple b t σ) : a=b := by
  funext t
  apply Subtype.ext
  funext σ
  simpa only [evalTuple_supported _ _ _ σ.2] using h t σ.1 σ.2

private lemma horizontal_bidegree (h : D ⊆ A ∨ D ⊆ B) (p q r s : ℕ)
    (x : C R ⟨X,A⟩ W p q) (y : C R ⟨X,B⟩ W r s) :
    horizontal (P := ⟨X,D⟩) R W (p+r) (q+s) (bidegreeCup h p q r s x y) =
      castBidegree (show (p+1)+r = p+r+1 by omega) rfl
        (bidegreeCup h (p+1) q r s (horizontal (P := ⟨X,A⟩) R W p q x) y) +
      (-1 : R)^(p+q) • castBidegree (show p+(r+1) = p+r+1 by omega) rfl
        (bidegreeCup h p q (r+1) s x (horizontal (P := ⟨X,B⟩) R W r s y)) := by
  apply tupleExt
  intro t σ hσ
  rw [eval_add_tuple _ _ _ _ hσ, eval_smul_tuple _ _ _ _ hσ, eval_castBidegree, eval_castBidegree]
  exact horizontal_bidegree_rule h p q r s x y t σ hσ

private lemma vertical_bidegree (h : D ⊆ A ∨ D ⊆ B) (p q r s : ℕ)
    (x : C R ⟨X,A⟩ W p q) (y : C R ⟨X,B⟩ W r s) :
    (-1 : R)^(p+r) • vertical (P := ⟨X,D⟩) R W (p+r) (q+s) (bidegreeCup h p q r s x y) =
      (-1 : R)^p • castBidegree rfl (show (q+1)+s=q+s+1 by omega)
        (bidegreeCup h p (q+1) r s (vertical (P := ⟨X,A⟩) R W p q x) y) +
      (-1 : R)^(p+q+r) • (bidegreeCup h p q r (s+1) x (vertical (P := ⟨X,B⟩) R W r s y)) := by
  apply tupleExt
  intro t σ hσ
  rw [eval_add_tuple _ _ _ _ hσ, eval_smul_tuple _ _ _ _ hσ,
    eval_smul_tuple _ _ _ _ hσ, eval_smul_tuple _ _ _ _ hσ, eval_castBidegree]
  exact vertical_bidegree_rule h p q r s x y t σ hσ

private def put (K : CoverGrid U R) (p q n : ℕ) (h : p+q=n) :
    C R P U p q →ₗ[R] (Tot K).X n :=
  ((K.coords p q).inv ≫ K.grid.ιTotal (up ℕ) p q n h).hom

private lemma put_castBidegree (K : CoverGrid U R) {p q p' q' n : ℕ}
    (h : p=p') (k : q=q') (e : p+q=n) (e' : p'+q'=n) (x : C R P U p q) :
    put K p' q' n e' (castBidegree h k x) = put K p q n e x := by
  subst p' q'
  rfl

private lemma put_castDegree (K : CoverGrid U R) {p q n n' : ℕ}
    (h : p+q=n) (e : n=n') (x : C R P U p q) :
    ((Tot K).XIsoOfEq e).hom (put K p q n h x) = put K p q n' (h.trans e) x := by
  subst n'
  rfl

private lemma diagonalCup_put
    (K : CoverGrid (P := ⟨X,A⟩) W R) (L : CoverGrid (P := ⟨X,B⟩) W R)
    (M : CoverGrid (P := ⟨X,D⟩) W R) (h : D ⊆ A ∨ D ⊆ B)
    (p q r s m n : ℕ) (hm : p+q=m) (hn : r+s=n)
    (x : C R ⟨X,A⟩ W p q) (y : C R ⟨X,B⟩ W r s) :
    diagonalCup K L M h m n (put K p q m hm x) (put L r s n hn y) =
      put M (p+r) (q+s) (m+n) (by omega) (bidegreeCup h p q r s x y) := by
  subst m n
  exact (diagonalCup_summands K L M h p q r s x y).trans (put_castDegree M rfl _ _)

private lemma d_on_coordinates (K : CoverGrid U R) (p q n : ℕ) (h : p+q=n)
    (x : C R P U p q) :
    (Tot K).d n (n+1) (((K.coords p q).inv ≫ K.grid.ιTotal (up ℕ) p q n h) x) =
      ((K.coords (p+1) q).inv ≫ K.grid.ιTotal (up ℕ) (p+1) q (n+1)
        (show p+1+q = n+1 by omega)) (horizontal R U p q x) +
      (-1 : ℤ)^p •
        ((K.coords p (q+1)).inv ≫ K.grid.ιTotal (up ℕ) p (q+1) (n+1)
          (show p+(q+1) = n+1 by omega)) (vertical R U p q x) := by
  have h₁ : (K.coords p q).inv ≫ (K.grid.d p (p+1)).f q =
      ModuleCat.ofHom (horizontal R U p q) ≫ (K.coords (p+1) q).inv := by
    apply (cancel_mono (K.coords (p+1) q).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← K.horizontal_eq, Iso.inv_hom_id_assoc]
  have h₂ : (K.coords p q).inv ≫ (K.grid.X p).d q (q+1) =
      ModuleCat.ofHom (vertical R U p q) ≫ (K.coords p (q+1)).inv := by
    apply (cancel_mono (K.coords p (q+1)).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← K.vertical_eq, Iso.inv_hom_id_assoc]
  have hd := CoverComplex.total_d_on_summand (K := K.grid) p q n h
  have hc := congrArg (fun f => (K.coords p q).inv ≫ f) hd
  rw [Preadditive.comp_add, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, Preadditive.comp_zsmul, reassoc_of% h₁, reassoc_of% h₂] at hc
  exact congrArg (fun f => f x) hc

private lemma d_put (K : CoverGrid U R) (p q n : ℕ) (h : p+q=n) (x : C R P U p q) :
    (Tot K).d n (n+1) (put K p q n h x) =
      put K (p+1) q (n+1) (by omega) (horizontal R U p q x) +
      (-1 : R)^p • put K p (q+1) (n+1) (by omega) (vertical R U p q x) := by
  rw [← Int.cast_one, ← Int.cast_neg, ← Int.cast_pow, Int.cast_smul_eq_zsmul]
  exact d_on_coordinates K p q n h x

private lemma diagonalCup_leibniz_put
    (K : CoverGrid (P := ⟨X,A⟩) W R) (L : CoverGrid (P := ⟨X,B⟩) W R)
    (M : CoverGrid (P := ⟨X,D⟩) W R) (h : D ⊆ A ∨ D ⊆ B)
    (p q r s m n : ℕ) (hm : p+q=m) (hn : r+s=n)
    (x : C R ⟨X,A⟩ W p q) (y : C R ⟨X,B⟩ W r s) :
    (Tot M).d (m+n) (m+n+1) (diagonalCup K L M h m n (put K p q m hm x) (put L r s n hn y)) =
      ((Tot M).XIsoOfEq (show (m+1)+n = m+n+1 by omega)).hom
        (diagonalCup K L M h (m+1) n ((Tot K).d m (m+1) (put K p q m hm x)) (put L r s n hn y)) +
      (-1 : R)^m • diagonalCup K L M h m (n+1) (put K p q m hm x) ((Tot L).d n (n+1) (put L r s n hn y)) := by
  subst m n
  rw [diagonalCup_put, d_put M, d_put K, d_put L, horizontal_bidegree]
  rw [← map_smul (put M (p+r) (q+s+1) _ _), vertical_bidegree]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, RingHom.id_apply,
    diagonalCup_put, put_castDegree, put_castBidegree, pow_add, mul_smul]
  erw [put_castBidegree M, put_castBidegree M, put_castBidegree M]
  simp only [smul_add]
  all_goals first | omega | rfl | (abel_nf; rfl)

private lemma diagonalCup_leibniz
    (K : CoverGrid (P := ⟨X,A⟩) W R) (L : CoverGrid (P := ⟨X,B⟩) W R)
    (M : CoverGrid (P := ⟨X,D⟩) W R) (h : D ⊆ A ∨ D ⊆ B)
    (m n : ℕ) (x : (Tot K).X m) (y : (Tot L).X n) :
    (Tot M).d (m+n) (m+n+1) (diagonalCup K L M h m n x y) =
      ((Tot M).XIsoOfEq (show (m+1)+n = m+n+1 by omega)).hom
        (diagonalCup K L M h (m+1) n ((Tot K).d m (m+1) x) y) +
      (-1 : R)^m • diagonalCup K L M h m (n+1) x ((Tot L).d n (n+1) y) := by
  let f : (Tot K).X m →ₗ[R] (Tot L).X n →ₗ[R] (Tot M).X (m+n+1) :=
    LinearMap.mk₂ R (fun x y => (Tot M).d (m+n) (m+n+1) (diagonalCup K L M h m n x y))
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  let g₁ := ((diagonalCup K L M h (m+1) n).comp ((Tot K).d m (m+1)).hom).compr₂
    ((Tot M).XIsoOfEq (show (m+1)+n = m+n+1 by omega)).hom.hom
  let g₂ := (diagonalCup K L M h m (n+1)).compl₂ ((Tot L).d n (n+1)).hom
  let g : (Tot K).X m →ₗ[R] (Tot L).X n →ₗ[R] (Tot M).X (m+n+1) := g₁ + (-1 : R)^m • g₂
  have hfg : f=g := by
    apply diagonalDesc_ext K m
    intro p q hm a
    apply diagonalDesc_ext L n
    intro r s hn b
    exact diagonalCup_leibniz_put K L M h p q r s m n hm hn a b
  exact congrArg (fun F : (Tot K).X m →ₗ[R] (Tot L).X n →ₗ[R] (Tot M).X (m+n+1) => F x y) hfg

private lemma cup_summands_at
    {K : CoverGrid (P := ⟨X,A⟩) W R} {L : CoverGrid (P := ⟨X,B⟩) W R}
    {M : CoverGrid (P := ⟨X,D⟩) W R} (T : TotalProduct K L M)
    (p q r s m n : ℕ) (hm : p+q=m) (hn : r+s=n)
    (x : C R ⟨X,A⟩ W p q) (y : C R ⟨X,B⟩ W r s) :
    ∃ z : C R ⟨X,D⟩ W (p+r) (q+s),
      (∀ t σ, (z t).1 σ = bidegreeValue p q r s x y t σ) ∧
      T.product m n (((K.coords p q).inv ≫ K.grid.ιTotal (up ℕ) p q m hm) x)
          (((L.coords r s).inv ≫ L.grid.ιTotal (up ℕ) r s n hn) y) =
        ((M.coords (p+r) (q+s)).inv ≫
          M.grid.ιTotal (up ℕ) (p+r) (q+s) (m+n) (by change (p+r)+(q+s)=m+n; omega)) z := by
  subst m n
  obtain ⟨z, hz, he⟩ := T.summands p q r s x y
  refine ⟨z, fun t σ => ?_, he.trans ?_⟩
  · obtain ⟨hx, hy, hval⟩ := hz t σ
    exact hval
  · simp only [summand, ModuleCat.comp_apply]
    have hcast (a b : ℕ) (e : a=b) (h : (p+r)+(q+s)=a) :
        M.grid.ιTotal (up ℕ) (p+r) (q+s) a h ≫ ((Tot M).XIsoOfEq e).hom =
          M.grid.ιTotal (up ℕ) (p+r) (q+s) b (h.trans e) := by
      subst b
      exact Category.comp_id _
    exact congrArg (fun f => f ((M.coords (p+r) (q+s)).inv z))
      (hcast ((p+r)+(q+s)) ((p+q)+(r+s)) (by omega) rfl)

theorem relativeProduct : Spec.relativeProduct_type.{u,v,w} := by
  intro R _ X ι _ W A B D K L M a b c h T m n x y
  let xv := relativeValue.{u,v,w} (P := ⟨X,A⟩) (n := m) x
  let yv := relativeValue.{u,v,w} (P := ⟨X,B⟩) (n := n) y
  obtain ⟨z, hz⟩ := relativeValue_lift  (⟨X,D⟩ : Pair) (m+n)
    (SimplexValueProduct xv yv) (by
      intro σ hσ
      unfold SimplexValueProduct
      rcases h with h | h
      · have hvan := relativeValue_vanishes ⟨X,A⟩ m x (interval σ 0 m (by omega))
          (interval_supported (fun _ hmem => h (hσ hmem)) 0 m _)
        exact (congrArg (fun z : R => z * _) hvan).trans (zero_mul _)
      · have hvan := relativeValue_vanishes ⟨X,B⟩ n y (interval σ m n (by omega))
          (interval_supported (fun _ hmem => h (hσ hmem)) m n _)
        exact (congrArg (fun z : R => _ * z) hvan).trans (mul_zero _))
  obtain ⟨α, hα, ha⟩ := a.values m x
  obtain ⟨β, hβ, hb⟩ := b.values n y
  obtain ⟨γ, hγ, hc⟩ := c.values (m+n) z
  obtain ⟨δ, hδ, hd⟩ := cup_summands_at T 0 m 0 n m n (Nat.zero_add _) (Nat.zero_add _) α β
  refine ⟨z, hz, ?_⟩
  rw [hc, ha, hb, hd]
  congr 1
  funext t
  apply Subtype.ext
  funext σ
  rw [hγ, hδ]
  change relativeValue.{u,v,w} (P := ⟨X,D⟩) (n := m+n) z σ.1 = _
  rw [hz]
  unfold SimplexValueProduct bidegreeValue
  rw [hα, hβ]
  simp [xv,yv,relativeValue,frontLocal,backLocal]

theorem nerveProduct : Spec.nerveProduct_type.{u,v,w} := by
  classical
  intro R _ X ι _ W K N T p r x y
  let a := N.coords p x
  let b := N.coords r y
  let z : Nerve R (AbsolutePair X) W (p+r) :=
    ⟨fun t => if (intersection (P := AbsolutePair X) W t).Nonempty then
        a.1 (front (p := p) (r := r) t) * b.1 (back (p := p) (r := r) t) else 0,
      fun t ht => if_neg ht⟩
  refine ⟨(N.coords (p+r)).symm z, fun t => ?_, ?_⟩
  · rw [LinearEquiv.apply_symm_apply]
  · rw [N.values, N.values, N.values, LinearEquiv.apply_symm_apply]
    obtain ⟨c, hc, hprod⟩ := cup_summands_at T p 0 r 0 p r rfl rfl
      (nerveAugmentation R W p a) (nerveAugmentation R W r b)
    change ((K.coords (p+r) 0).inv ≫ K.grid.ιTotal (up ℕ) (p+r) 0 (p+r) rfl)
      (nerveAugmentation R W (p+r) z) =
      T.product p r (((K.coords p 0).inv ≫ K.grid.ιTotal (up ℕ) p 0 p rfl)
        (nerveAugmentation R W p a)) (((K.coords r 0).inv ≫ K.grid.ιTotal (up ℕ) r 0 r rfl)
        (nerveAugmentation R W r b))
    rw [hprod]
    congr 1
    funext t
    apply Subtype.ext
    funext σ
    change z.1 t = (c t).1 σ
    rw [hc]
    have ht : (intersection (P := AbsolutePair X) W t).Nonempty := ⟨_, σ.2 ⟨default,rfl⟩⟩
    change (if (intersection (P := AbsolutePair X) W t).Nonempty then _ else _) =
      (-1 : R)^(0*r) * a.1 _ * b.1 _
    simp [ht]

end Products


section Coefficients

variable {S : Type u} [CommRing S]

private abbrev forgetModule (R : Type u) [CommRing R] :=
  forget₂ (ModuleCat.{max u v w} R) Ab.{max u v w}

private abbrev bidegreeSum (j : ℕ × ℕ) := j.1 + j.2

private def coefficientValues (g : R →+ S) (p q : ℕ) :
    C R P U p q →+ C S P U p q where
  toFun a t := ⟨fun s => g ((a t).1 s), fun s hs => by
    change g ((a t).1 s) = 0
    rw [(a t).property s hs, map_zero]⟩
  map_zero' := by
    funext t
    apply Subtype.ext
    funext s
    exact map_zero g
  map_add' x y := by
    funext t
    apply Subtype.ext
    funext s
    exact map_add g _ _

private def coefficientCocone (g : R →+ S) (K : CoverGrid U R) (L : CoverGrid U S) (n : ℕ) :
    Cocone (Discrete.functor (K.grid.toGradedObject.mapObjFun bidegreeSum n) ⋙
      forgetModule.{u,v,w} R) := by
  refine ⟨(NatAb.{u,v,w} (Tot L)).X n, { app := ?_, naturality := ?_ }⟩
  · rintro ⟨⟨⟨p,q⟩, h⟩⟩
    exact (forgetModule.{u,v,w} R).map (K.coords p q).hom ≫
      AddCommGrpCat.ofHom (coefficientValues g (U := U) p q) ≫
        (forgetModule.{u,v,w} S).map ((L.coords p q).inv ≫ L.grid.ιTotal (up ℕ) p q n h)
  · intro i j f
    have hj : i = j := Discrete.ext (Discrete.eq_of_hom f)
    subst j
    have hf : f = 𝟙 i := Subsingleton.elim _ _
    rw [hf]
    simp

private def coefficientAt (g : R →+ S) (K : CoverGrid U R) (L : CoverGrid U S) (n : ℕ) :
    (NatAb.{u,v,w} (Tot K)).X n ⟶ (NatAb.{u,v,w} (Tot L)).X n :=
  (isColimitOfPreserves (forgetModule.{u,v,w} R)
    (K.grid.toGradedObject.isColimitCofanMapObj bidegreeSum n)).desc (coefficientCocone g K L n)

private lemma coefficientAt_summand (g : R →+ S) (K : CoverGrid U R)
    (L : CoverGrid U S) (p q n : ℕ) (h : p+q=n) (a : C R P U p q) :
    coefficientAt g K L n (((K.coords p q).inv ≫ K.grid.ιTotal (up ℕ) p q n h) a) =
      ((L.coords p q).inv ≫ L.grid.ιTotal (up ℕ) p q n h) (coefficientValues g p q a) := by
  have fac := (isColimitOfPreserves (forgetModule.{u,v,w} R)
    (K.grid.toGradedObject.isColimitCofanMapObj bidegreeSum n)).fac (coefficientCocone g K L n) ⟨⟨(p,q),h⟩⟩
  change (forgetModule.{u,v,w} R).map (K.grid.ιTotal (up ℕ) p q n h) ≫
    coefficientAt g K L n =
    (forgetModule.{u,v,w} R).map (K.coords p q).hom ≫
      AddCommGrpCat.ofHom (coefficientValues g (U := U) p q) ≫
        (forgetModule.{u,v,w} S).map ((L.coords p q).inv ≫ L.grid.ιTotal (up ℕ) p q n h) at fac
  have hv := congrArg (fun f => f ((K.coords p q).inv a)) fac
  change coefficientAt g K L n (K.grid.ιTotal (up ℕ) p q n h ((K.coords p q).inv a)) =
    ((L.coords p q).inv ≫ L.grid.ιTotal (up ℕ) p q n h)
      (coefficientValues g p q ((K.coords p q).hom ((K.coords p q).inv a))) at hv
  rw [Iso.inv_hom_id_apply] at hv
  exact hv

open private horizontal_apply vertical_apply zsign_mul from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex

private lemma coefficient_horizontal (g : R →+ S) (p q : ℕ) (x : C R P U p q) :
    coefficientValues g (p+1) q (horizontal R U p q x) =
      horizontal S U p q (coefficientValues g p q x) := by
  funext t
  apply Subtype.ext
  funext s
  change g ((horizontal R U p q x t).1 s) = _
  simp only [horizontal_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [zsign_mul, map_zsmul]
  rfl

private lemma coefficient_vertical (g : R →+ S) (p q : ℕ) (x : C R P U p q) :
    coefficientValues g p (q+1) (vertical R U p q x) =
      vertical S U p q (coefficientValues g p q x) := by
  funext t
  apply Subtype.ext
  funext s
  change g ((vertical R U p q x t).1 s) = _
  simp only [vertical_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [zsign_mul, map_zsmul]
  rfl


private def coefficientTotal (g : R →+ S) (K : CoverGrid U R) (L : CoverGrid U S) :
    NatAb.{u,v,w} (Tot K) ⟶ NatAb.{u,v,w} (Tot L) :=
  nextHom (coefficientAt g K L) (by
    intro n
    apply (isColimitOfPreserves (forgetModule.{u,v,w} R)
      (K.grid.toGradedObject.isColimitCofanMapObj bidegreeSum n)).hom_ext
    intro j
    obtain ⟨⟨⟨p,q⟩, h⟩⟩ := j
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    let a := (K.coords p q).hom x
    have hx : (K.coords p q).inv a = x := Iso.hom_inv_id_apply (K.coords p q) x
    change (Tot L).d n (n+1) (coefficientAt g K L n
      (K.grid.ιTotal (up ℕ) p q n h x)) =
      coefficientAt g K L (n+1) ((Tot K).d n (n+1) (K.grid.ιTotal (up ℕ) p q n h x))
    rw [← hx]
    change (Tot L).d n (n+1) (coefficientAt g K L n
      (((K.coords p q).inv ≫ K.grid.ιTotal (up ℕ) p q n h) a)) =
      coefficientAt g K L (n+1) ((Tot K).d n (n+1)
        (((K.coords p q).inv ≫ K.grid.ιTotal (up ℕ) p q n h) a))
    rw [coefficientAt_summand, d_on_coordinates, d_on_coordinates]
    simp only [map_add, map_zsmul]
    change p+q=n at h
    erw [coefficientAt_summand g K L (p+1) q (n+1) (by omega),
      coefficientAt_summand g K L p (q+1) (n+1) (by omega)]
    rw [coefficient_horizontal, coefficient_vertical])

private def coefficientLift (M : Geo0702.Cohomology.Spec.CoefficientMaps.{u,w}
    (R := R) (S := S) g) (P : Pair.{w}) :
    IntAb.{u,v,w} (liftedRelative.{u,v,w} R P) ⟶ IntAb.{u,v,w} (liftedRelative.{u,v,w} S P) where
  f n := AddCommGrpCat.ofHom
    { toFun := fun x => ULift.up ((M.relative P).f n x.down)
      map_zero' := congrArg ULift.up (map_zero ((M.relative P).f n).hom)
      map_add' x y := congrArg ULift.up (map_add ((M.relative P).f n).hom x.down y.down) }
  comm' i j _ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    exact congrArg ULift.up (congrArg (fun f => f x.down) ((M.relative P).comm i j))

private def extendAddMap {K : CC.{u,v,w} R} {L : CC.{u,v,w} S}
    (F : NatAb.{u,v,w} K ⟶ NatAb.{u,v,w} L) :
    IntAb.{u,v,w} (Extend.{u,v,w} K) ⟶ IntAb.{u,v,w} (Extend.{u,v,w} L) where
  f n := match n with
    | .ofNat k => (forgetModule.{u,v,w} R).map (extendComponent.{u,v,w} K k).hom ≫ F.f k ≫
        (forgetModule.{u,v,w} S).map (extendComponent.{u,v,w} L k).inv
    | .negSucc _ => 0
  comm' i j hij := by
    cases i with
    | negSucc i =>
      exact ((forgetModule.{u,v,w} R).map_isZero
        (K.isZero_extend_X embeddingUpNat (Int.negSucc i) (by
          intro n hn
          change (n : ℤ) = Int.negSucc i at hn
          omega))).eq_of_src _ _
    | ofNat i =>
      have hj : j = ((i+1 : ℕ) : ℤ) := by
        change (i : ℤ) + 1 = j at hij
        omega
      subst j
      have hK := extend_d_eq K embeddingUpNat
        (show embeddingUpNat.f i = (i : ℤ) from rfl)
        (show embeddingUpNat.f (i+1) = ((i+1 : ℕ) : ℤ) from rfl)
      have hL := extend_d_eq L embeddingUpNat
        (show embeddingUpNat.f i = (i : ℤ) from rfl)
        (show embeddingUpNat.f (i+1) = ((i+1 : ℕ) : ℤ) from rfl)
      change ((forgetModule.{u,v,w} R).map (extendComponent.{u,v,w} K i).hom ≫ F.f i ≫
        (forgetModule.{u,v,w} S).map (extendComponent.{u,v,w} L i).inv) ≫
        (forgetModule.{u,v,w} S).map ((Extend.{u,v,w} L).d (i : ℤ) ((i+1 : ℕ) : ℤ)) =
        (forgetModule.{u,v,w} R).map ((Extend.{u,v,w} K).d (i : ℤ) ((i+1 : ℕ) : ℤ)) ≫
          (forgetModule.{u,v,w} R).map (extendComponent.{u,v,w} K (i+1)).hom ≫ F.f (i+1) ≫
            (forgetModule.{u,v,w} S).map (extendComponent.{u,v,w} L (i+1)).inv
      rw [hK, hL]
      simp only [extendComponent, Functor.map_comp, Category.assoc, Functor.mapIso_inv,
        Functor.mapIso_hom, Iso.inv_hom_id_assoc]
      have h : F.f i ≫ (forgetModule.{u,v,w} S).map (L.d i (i+1)) =
        (forgetModule.{u,v,w} R).map (K.d i (i+1)) ≫ F.f (i+1) := F.comm i (i+1)
      have cancel {T : Type u} [CommRing T] {A B : ModuleCat.{max u v w} T}
          (e : A ≅ B) :
          (forgetModule.{u,v,w} T).map e.inv ≫ (forgetModule.{u,v,w} T).map e.hom =
            𝟙 _ := (Functor.mapIso (forgetModule.{u,v,w} T) e).inv_hom_id
      rw [reassoc_of% (cancel ((L.extendXIso embeddingUpNat
        (show embeddingUpNat.f i = (i : ℤ) from rfl)))),
        reassoc_of% (cancel ((K.extendXIso embeddingUpNat
          (show embeddingUpNat.f (i+1) = ((i+1 : ℕ) : ℤ) from rfl))))]
      simp only [Category.id_comp, reassoc_of% h]

theorem coefficientComparison : Spec.coefficientComparison_type.{u,v,w} := by
  intro R S _ _ g M P ι _ U K L B E
  let F := coefficientTotal g K L
  let H := coefficientLift.{u,v,w} M P
  let J := extendAddMap F
  refine ⟨F,H,J,?_,fun _ _ => rfl,?_,?_⟩
  · intro p q x
    exact coefficientAt_summand g K L p q (p+q) rfl x
  · intro n x
    change (extendComponent.{u,v,w} (Tot L) n).hom
      ((extendComponent.{u,v,w} (Tot L) n).inv
        (F.f n ((extendComponent.{u,v,w} (Tot K) n).hom x))) = _
    exact Iso.inv_hom_id_apply _ _
  · apply HomologicalComplex.Hom.ext
    funext n
    cases n with
    | negSucc n =>
      exact ((forgetModule.{u,v,w} S).map_isZero
        ((Tot L).isZero_extend_X embeddingUpNat (Int.negSucc n) (by
          intro j hj
          change (j : ℤ) = Int.negSucc n at hj
          omega))).eq_of_tgt _ _
    | ofNat n =>
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      let y := H.f (n : ℤ) x
      apply ((extendComponent.{u,v,w} (Tot L) n).toLinearEquiv).injective
      obtain ⟨a, ha, hxa⟩ := B.values n x
      obtain ⟨b, hb, hyb⟩ := E.values n y
      change (extendComponent.{u,v,w} (Tot L) n).hom
        ((extendComponent.{u,v,w} (Tot L) n).inv (F.f n
          ((extendComponent.{u,v,w} (Tot K) n).hom (B.comparison.f (n : ℤ) x)))) =
        (extendComponent.{u,v,w} (Tot L) n).hom (E.comparison.f (n : ℤ) y)
      rw [Iso.inv_hom_id_apply, hxa, hyb]
      change coefficientAt g K L n _ = _
      rw [coefficientAt_summand g K L 0 n n (Nat.zero_add n)]
      congr 1
      funext t
      apply Subtype.ext
      funext σ
      change g ((a t).1 σ) = (b t).1 σ
      rw [ha, hb]
      exact (M.relative_value P n x.down σ.1).symm

open private nerveD_apply nerveAug_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex

private def nerveCoefficientValues (g : R →+ S) (p : ℕ) : Nerve R P U p →+ Nerve S P U p where
  toFun a := ⟨fun t => g (a.1 t), fun t ht => by
    change g (a.1 t) = 0
    rw [a.2 t ht, map_zero]⟩
  map_zero' := by
    apply Subtype.ext
    funext t
    exact map_zero g
  map_add' a b := by
    apply Subtype.ext
    funext t
    exact map_add g _ _

private lemma nerveCoefficientD (g : R →+ S) (p : ℕ) (a : Nerve R P U p) :
    nerveCoefficientValues g (p+1) (nerveD R U p a) =
      nerveD S U p (nerveCoefficientValues g p a) := by
  apply Subtype.ext
  funext t
  by_cases ht : (intersection U t).Nonempty
  · change g ((nerveD R U p a).1 t) = _
    rw [nerveD_apply _ _ ht, nerveD_apply _ _ ht, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [zsign_mul, map_zsmul]
    rfl
  · exact ((nerveCoefficientValues g (p+1) (nerveD R U p a)).2 t ht).trans
      ((nerveD S U p (nerveCoefficientValues g p a)).2 t ht).symm

theorem nerveCoefficientComparison : Spec.nerveCoefficientComparison_type.{u,v,w} := by
  intro R S _ _ g X ι _ U K L B E
  let F := coefficientTotal g K L
  let G : NatAb.{u,v,w} B.complex ⟶ NatAb.{u,v,w} E.complex :=
    nextHom (fun n => AddCommGrpCat.ofHom ((E.coords n).symm.toLinearMap.toAddMonoidHom.comp
      ((nerveCoefficientValues g n).comp (B.coords n).toLinearMap.toAddMonoidHom))) (by
        intro n
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro x
        apply (E.coords (n+1)).injective
        change E.coords (n+1) (E.complex.d n (n+1)
          ((E.coords n).symm (nerveCoefficientValues g n (B.coords n x)))) =
          E.coords (n+1) ((E.coords (n+1)).symm
            (nerveCoefficientValues g (n+1) (B.coords (n+1) (B.complex.d n (n+1) x))))
        rw [E.differential, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
          B.differential, nerveCoefficientD])
  have hg n x : E.coords n (G.f n x) = nerveCoefficientValues g n (B.coords n x) :=
    (E.coords n).apply_symm_apply _
  refine ⟨F,G,?_,fun n x t => congrArg (fun a => a.1 t) (hg n x),?_⟩
  · intro p q x
    exact coefficientAt_summand g K L p q (p+q) rfl x
  · apply HomologicalComplex.Hom.ext
    funext n
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change coefficientAt g K L n (B.comparison.f n x) = E.comparison.f n (G.f n x)
    rw [B.values, E.values, hg]
    change coefficientAt g K L n (((K.coords n 0).inv ≫ K.grid.ιTotal (up ℕ) n 0 n rfl) _) =
      ((L.coords n 0).inv ≫ L.grid.ιTotal (up ℕ) n 0 n rfl) _
    rw [coefficientAt_summand g K L n 0 n rfl]
    congr 1

end Coefficients


section ProductDescent

variable {A₁ A₂ A₃ : Type*} [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
variable [Module R A₁] [Module R A₂] [Module R A₃]

/-- A bilinear map factors through two quotients if it kills each relation
submodule when either argument belongs to that submodule. -/
private def descendBilinear (P₁ : Submodule R A₁) (P₂ : Submodule R A₂)
    (f : A₁ →ₗ[R] A₂ →ₗ[R] A₃)
    (h₁ : ∀ a ∈ P₁, ∀ b, f a b = 0) (h₂ : ∀ a b, b ∈ P₂ → f a b = 0) :
    (A₁ ⧸ P₁) →ₗ[R] (A₂ ⧸ P₂) →ₗ[R] A₃ :=
  P₁.liftQ
    { toFun := fun a => P₂.liftQ (f a) (fun b hb => h₂ a b hb)
      map_add' a b := by
        apply LinearMap.ext
        intro x
        obtain ⟨x, rfl⟩ := P₂.mkQ_surjective x
        change f (a+b) x = f a x + f b x
        simp
      map_smul' c a := by
        apply LinearMap.ext
        intro x
        obtain ⟨x, rfl⟩ := P₂.mkQ_surjective x
        change f (c • a) x = c • f a x
        simp }
    (by
      intro a ha
      apply LinearMap.ext
      intro x
      obtain ⟨x, rfl⟩ := P₂.mkQ_surjective x
      exact h₁ a ha x)

private lemma descendBilinear_mk (P₁ : Submodule R A₁) (P₂ : Submodule R A₂)
    (f : A₁ →ₗ[R] A₂ →ₗ[R] A₃)
    (h₁ : ∀ a ∈ P₁, ∀ b, f a b = 0) (h₂ : ∀ a b, b ∈ P₂ → f a b = 0)
    (a : A₁) (b : A₂) :
    descendBilinear P₁ P₂ f h₁ h₂ (P₁.mkQ a) (P₂.mkQ b) = f a b := rfl

variable {X : TopCat.{w}} {W : OpenCover X ι} {A B D : Set X}

private lemma class_of_boundary {K : CC.{u,v,w} R} (i j : ℕ)
    (a : K.X i) (c : K.cycles j) (h : K.iCycles j c = K.d i j a) :
    K.homologyπ j c = 0 := by
  have hi := congrArg (fun f => f a) (K.toCycles_i (i := i) (j := j))
  have hc := (ModuleCat.mono_iff_injective (K.iCycles j)).mp inferInstance (h.trans hi.symm)
  rw [hc]
  exact congrArg (fun f => f a) (K.toCycles_comp_homologyπ (i := i) (j := j))

private def cycleCup
    (K : CoverGrid (P := ⟨X,A⟩) W R) (L : CoverGrid (P := ⟨X,B⟩) W R)
    (M : CoverGrid (P := ⟨X,D⟩) W R) (h : D ⊆ A ∨ D ⊆ B)
    (m n : ℕ) : (Tot K).cycles m →ₗ[R] (Tot L).cycles n →ₗ[R] (Tot M).cycles (m+n) := by
  let a := (Tot K).iCycles m
  let b := (Tot L).iCycles n
  let p := diagonalCup K L M h m n
  have ha x : (Tot K).d m (m+1) (a x) = 0 :=
    congrArg (fun f => f x) ((Tot K).iCycles_d m (m+1))
  have hb y : (Tot L).d n (n+1) (b y) = 0 :=
    congrArg (fun f => f y) ((Tot L).iCycles_d n (n+1))
  let e := ((Tot M).sc (m+n)).moduleCatCyclesIso
  let c (x : (Tot K).cycles m) (y : (Tot L).cycles n) :
      ((Tot M).sc (m+n)).moduleCatLeftHomologyData.K :=
    ⟨p (a x) (b y), by
      change (Tot M).d (m+n) ((up ℕ).next (m+n)) (p (a x) (b y)) = 0
      rw [(up ℕ).next_eq' (show (up ℕ).Rel (m+n) (m+n+1) from rfl)]
      unfold p
      rw [diagonalCup_leibniz, ha, hb]
      simp⟩
  let c' : (Tot K).cycles m →ₗ[R] (Tot L).cycles n →ₗ[R]
      ((Tot M).sc (m+n)).moduleCatLeftHomologyData.K := by
    refine LinearMap.mk₂ R c ?_ ?_ ?_ ?_
    · intro x z y
      apply Subtype.ext
      change p (a (x+z)) (b y) = p (a x) (b y) + p (a z) (b y)
      simp
    · intro k x y
      apply Subtype.ext
      change p (a (k • x)) (b y) = k • p (a x) (b y)
      simp
    · intro x y z
      apply Subtype.ext
      change p (a x) (b (y+z)) = p (a x) (b y) + p (a x) (b z)
      simp
    · intro k x y
      apply Subtype.ext
      change p (a x) (b (k • y)) = k • p (a x) (b y)
      simp
  exact c'.compr₂ e.inv.hom

private lemma cycleCup_value
    (K : CoverGrid (P := ⟨X,A⟩) W R) (L : CoverGrid (P := ⟨X,B⟩) W R)
    (M : CoverGrid (P := ⟨X,D⟩) W R) (h : D ⊆ A ∨ D ⊆ B)
    (m n : ℕ) (x : (Tot K).cycles m) (y : (Tot L).cycles n) :
    (Tot M).iCycles (m+n) (cycleCup K L M h m n x y) =
      diagonalCup K L M h m n ((Tot K).iCycles m x) ((Tot L).iCycles n y) := by
  change (((Tot M).sc (m+n)).moduleCatCyclesIso.inv ≫ ((Tot M).sc (m+n)).iCycles) _ = _
  rw [ShortComplex.moduleCatCyclesIso_inv_iCycles]
  rfl

private lemma cycleCup_left_boundary
    (K : CoverGrid (P := ⟨X,A⟩) W R) (L : CoverGrid (P := ⟨X,B⟩) W R)
    (M : CoverGrid (P := ⟨X,D⟩) W R) (h : D ⊆ A ∨ D ⊆ B)
    (m n : ℕ) (a : (Tot K).X ((up ℕ).prev m)) (y : (Tot L).cycles n) :
    (Tot M).homologyπ (m+n)
      (cycleCup K L M h m n (((Tot K).sc m).moduleCatCyclesIso.inv
        (((Tot K).sc m).moduleCatToCycles a)) y) = 0 := by
  let x := ((Tot K).sc m).moduleCatCyclesIso.inv (((Tot K).sc m).moduleCatToCycles a)
  have hx : (Tot K).iCycles m x = (Tot K).d ((up ℕ).prev m) m a :=
    congrArg (fun f => f (((Tot K).sc m).moduleCatToCycles a))
      (((Tot K).sc m).moduleCatCyclesIso_inv_iCycles)
  cases m with
  | zero =>
    have hx' : x = 0 := by
      apply (ModuleCat.mono_iff_injective ((Tot K).iCycles 0)).mp inferInstance
      rw [hx, map_zero]
      rw [(Tot K).shape _ _ (by simp [ComplexShape.up_Rel])]
      rfl
    change (Tot M).homologyπ (0+n) (cycleCup K L M h 0 n x y) = _
    rw [hx', map_zero, LinearMap.zero_apply, map_zero]
  | succ m =>
    have hi : (up ℕ).prev (m+1) = m := (up ℕ).prev_eq' (show (up ℕ).Rel m (m+1) from rfl)
    let a' := ((Tot K).XIsoOfEq hi).hom a
    let b := (Tot L).iCycles n y
    have hb : (Tot L).d n (n+1) b = 0 :=
      congrArg (fun f => f y) ((Tot L).iCycles_d n (n+1))
    have hd := diagonalCup_leibniz K L M h m n a' b
    rw [hb, map_zero, smul_zero, add_zero] at hd
    have hn : m+n+1 = (m+1)+n := by omega
    apply class_of_boundary.{u,v,w} (K := Tot M) (m+n) ((m+1)+n) (diagonalCup K L M h m n a' b)
    rw [cycleCup_value, hx]
    have hda : (Tot K).d ((up ℕ).prev (m+1)) (m+1) a = (Tot K).d m (m+1) a' :=
      congrArg (fun g => g a) ((Tot K).XIsoOfEq_hom_comp_d hi (m+1)).symm
    rw [hda]
    change diagonalCup K L M h (m+1) n ((Tot K).d m (m+1) a') b =
      (Tot M).d (m+n) ((m+1)+n) (diagonalCup K L M h m n a' b)
    have hk : (Tot M).d (m+n) ((m+1)+n) = (Tot M).d (m+n) (m+n+1) ≫
        ((Tot M).XIsoOfEq hn).hom := by
      exact (d_comp_XIsoOfEq_hom (Tot M) hn _).symm
    rw [hk]
    change _ = ((Tot M).XIsoOfEq hn).hom ((Tot M).d (m+n) (m+n+1) (diagonalCup K L M h m n a' b))
    rw [hd]
    symm
    change (((Tot M).XIsoOfEq hn.symm).hom ≫ ((Tot M).XIsoOfEq hn).hom) _ = _
    rw [XIsoOfEq_hom_comp_XIsoOfEq_hom]
    rfl

private lemma cycleCup_right_boundary
    (K : CoverGrid (P := ⟨X,A⟩) W R) (L : CoverGrid (P := ⟨X,B⟩) W R)
    (M : CoverGrid (P := ⟨X,D⟩) W R) (h : D ⊆ A ∨ D ⊆ B)
    (m n : ℕ) (x : (Tot K).cycles m) (b : (Tot L).X ((up ℕ).prev n)) :
    (Tot M).homologyπ (m+n)
      (cycleCup K L M h m n x (((Tot L).sc n).moduleCatCyclesIso.inv
        (((Tot L).sc n).moduleCatToCycles b))) = 0 := by
  let y := ((Tot L).sc n).moduleCatCyclesIso.inv (((Tot L).sc n).moduleCatToCycles b)
  have hy : (Tot L).iCycles n y = (Tot L).d ((up ℕ).prev n) n b :=
    congrArg (fun f => f (((Tot L).sc n).moduleCatToCycles b))
      (((Tot L).sc n).moduleCatCyclesIso_inv_iCycles)
  cases n with
  | zero =>
    have hy' : y = 0 := by
      apply (ModuleCat.mono_iff_injective ((Tot L).iCycles 0)).mp inferInstance
      rw [hy, map_zero]
      rw [(Tot L).shape _ _ (by simp [ComplexShape.up_Rel])]
      rfl
    change (Tot M).homologyπ m (cycleCup K L M h m 0 x y) = _
    rw [hy', map_zero, map_zero]
  | succ n =>
    have hi : (up ℕ).prev (n+1) = n := (up ℕ).prev_eq' (show (up ℕ).Rel n (n+1) from rfl)
    let b' := ((Tot L).XIsoOfEq hi).hom b
    let a := (Tot K).iCycles m x
    have ha : (Tot K).d m (m+1) a = 0 :=
      congrArg (fun f => f x) ((Tot K).iCycles_d m (m+1))
    have hd := diagonalCup_leibniz K L M h m n a b'
    rw [ha, map_zero, LinearMap.zero_apply, map_zero, zero_add] at hd
    apply class_of_boundary.{u,v,w} (K := Tot M) (m+n) (m+(n+1)) ((-1 : R)^m • diagonalCup K L M h m n a b')
    rw [cycleCup_value, hy]
    have hdb : (Tot L).d ((up ℕ).prev (n+1)) (n+1) b = (Tot L).d n (n+1) b' :=
      congrArg (fun g => g b) ((Tot L).XIsoOfEq_hom_comp_d hi (n+1)).symm
    rw [hdb]
    change diagonalCup K L M h m (n+1) a ((Tot L).d n (n+1) b') =
      (Tot M).d (m+n) (m+n+1) ((-1 : R)^m • diagonalCup K L M h m n a b')
    rw [map_smul, hd, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

private def cycleCupToClass
    (K : CoverGrid (P := ⟨X,A⟩) W R) (L : CoverGrid (P := ⟨X,B⟩) W R)
    (M : CoverGrid (P := ⟨X,D⟩) W R) (h : D ⊆ A ∨ D ⊆ B) (m n : ℕ) :
    ((Tot K).sc m).moduleCatLeftHomologyData.K →ₗ[R]
      ((Tot L).sc n).moduleCatLeftHomologyData.K →ₗ[R] (Tot M).homology (m+n) :=
  ((((cycleCup K L M h m n).comp ((Tot K).sc m).moduleCatCyclesIso.inv.hom).compl₂
    ((Tot L).sc n).moduleCatCyclesIso.inv.hom).compr₂ ((Tot M).homologyπ (m+n)).hom)

private def quotientCup
    (K : CoverGrid (P := ⟨X,A⟩) W R) (L : CoverGrid (P := ⟨X,B⟩) W R)
    (M : CoverGrid (P := ⟨X,D⟩) W R) (h : D ⊆ A ∨ D ⊆ B) (m n : ℕ) :
    ((Tot K).sc m).moduleCatLeftHomologyData.H →ₗ[R]
      ((Tot L).sc n).moduleCatLeftHomologyData.H →ₗ[R] (Tot M).homology (m+n) :=
  descendBilinear ((Tot K).sc m).moduleCatToCycles.range ((Tot L).sc n).moduleCatToCycles.range
    (cycleCupToClass K L M h m n)
    (fun _ ⟨a, ha⟩ y => by
      subst_vars
      exact cycleCup_left_boundary K L M h m n a (((Tot L).sc n).moduleCatCyclesIso.inv y))
    (fun x _ ⟨b, hb⟩ => by
      subst_vars
      exact cycleCup_right_boundary K L M h m n (((Tot K).sc m).moduleCatCyclesIso.inv x) b)

private def homologyCup
    (K : CoverGrid (P := ⟨X,A⟩) W R) (L : CoverGrid (P := ⟨X,B⟩) W R)
    (M : CoverGrid (P := ⟨X,D⟩) W R) (h : D ⊆ A ∨ D ⊆ B) (m n : ℕ) :
    (Tot K).homology m →ₗ[R] (Tot L).homology n →ₗ[R] (Tot M).homology (m+n) :=
  ((quotientCup K L M h m n).comp ((Tot K).sc m).moduleCatHomologyIso.hom.hom).compl₂
    ((Tot L).sc n).moduleCatHomologyIso.hom.hom

private lemma homologyCup_represents
    (K : CoverGrid (P := ⟨X,A⟩) W R) (L : CoverGrid (P := ⟨X,B⟩) W R)
    (M : CoverGrid (P := ⟨X,D⟩) W R) (h : D ⊆ A ∨ D ⊆ B) (m n : ℕ)
    (x : (Tot K).cycles m) (y : (Tot L).cycles n) :
    homologyCup K L M h m n ((Tot K).homologyπ m x) ((Tot L).homologyπ n y) =
      (Tot M).homologyπ (m+n) (cycleCup K L M h m n x y) := by
  have hK := congrArg (fun f => f x) (((Tot K).sc m).π_moduleCatCyclesIso_hom)
  have hL := congrArg (fun f => f y) (((Tot L).sc n).π_moduleCatCyclesIso_hom)
  change quotientCup K L M h m n
    ((((Tot K).sc m).homologyπ ≫ ((Tot K).sc m).moduleCatHomologyIso.hom) x)
    ((((Tot L).sc n).homologyπ ≫ ((Tot L).sc n).moduleCatHomologyIso.hom) y) = _
  rw [hK, hL]
  change cycleCupToClass K L M h m n (((Tot K).sc m).moduleCatCyclesIso.hom x)
    (((Tot L).sc n).moduleCatCyclesIso.hom y) = _
  change (Tot M).homologyπ (m+n) (cycleCup K L M h m n
    (((Tot K).sc m).moduleCatCyclesIso.inv (((Tot K).sc m).moduleCatCyclesIso.hom x))
    (((Tot L).sc n).moduleCatCyclesIso.inv (((Tot L).sc n).moduleCatCyclesIso.hom y))) = _
  rw [Iso.hom_inv_id_apply, Iso.hom_inv_id_apply]

theorem totalCup : Spec.totalCup_type.{u,v,w} := by
  intro R _ X ι _ U A B D K L M h
  refine ⟨⟨diagonalCup K L M h, ?_, diagonalCup_leibniz K L M h, homologyCup K L M h, ?_⟩⟩
  · intro p q r s x y
    refine ⟨bidegreeCup h p q r s x y, ?_, diagonalCup_summands K L M h p q r s x y⟩
    intro t σ
    exact ⟨(frontLocal (A := A) p q r s t σ).2, (backLocal (B := B) p q r s t σ).2, rfl⟩
  · intro m n x y
    exact ⟨cycleCup K L M h m n x y, cycleCup_value K L M h m n x y,
      homologyCup_represents K L M h m n x y⟩

end ProductDescent

section OrdinaryProduct

open P202Specs.CupProduct P202Specs.AlexanderWhitney
variable {X : TopCat.{w}} {W : OpenCover X ι}

private abbrev Ordinary (X : TopCat.{w}) := ordinaryCochains R R X

private def ordinaryClassIso (K : CoverGrid (P := AbsolutePair X) W R) (B : Relative K)
    (e : relativeCochains R R (AbsolutePair X) ≅ ordinaryCochains R R X) (n : ℕ) :
    (lift.{u,v,w} R).obj (Geo0702.Cohomology.Spec.Absolute R X n) ≅ (Tot K).homology n :=
  (lift.{u,v,w} R).mapIso (HomologicalComplex.homologyMapIso e.symm (n : ℤ)) ≪≫
    singularIso B (n : ℤ) ≪≫ (Tot K).extendHomologyIso embeddingUpNat (j := n)
      (show embeddingUpNat.f n = (n : ℤ) from rfl)

private def compareCycles (K : CoverGrid U R) (B : Relative K) (n : ℕ) :
    (lift.{u,v,w} R).obj ((relativeCochains R R P).cycles (n : ℤ)) ⟶ (Tot K).cycles n :=
  let D := relativeCochains R R P
  ((D.sc (n : ℤ)).mapCyclesIso (lift.{u,v,w} R)).inv ≫
    cyclesMap B.comparison (n : ℤ) ≫
      ((Tot K).extendCyclesIso embeddingUpNat (j := n)
        (show embeddingUpNat.f n = (n : ℤ) from rfl)).hom

private lemma compareCycles_value (K : CoverGrid U R) (B : Relative K) (n : ℕ)
    (x : (relativeCochains R R P).cycles (n : ℤ)) :
    (Tot K).iCycles n (compareCycles K B n (ULift.up x)) =
      (extendComponent.{u,v,w} (Tot K) n).hom (B.comparison.f (n : ℤ)
        (ULift.up ((relativeCochains R R P).iCycles (n : ℤ) x))) := by
  have h : compareCycles K B n ≫ (Tot K).iCycles n =
      (lift.{u,v,w} R).map ((relativeCochains R R P).iCycles (n : ℤ)) ≫
        B.comparison.f (n : ℤ) ≫ (extendComponent.{u,v,w} (Tot K) n).hom := by
    unfold compareCycles
    simp only [Category.assoc, extendCyclesIso_hom_iCycles, cyclesMap_i_assoc]
    have hh := ((relativeCochains R R P).sc (n : ℤ)).mapCyclesIso_hom_iCycles (lift.{u,v,w} R)
    change _ ≫ (((relativeCochains R R P).sc (n : ℤ)).map
      (lift.{u,v,w} R)).iCycles ≫ _ = _
    have hh' := (Iso.inv_comp_eq (((relativeCochains R R P).sc (n : ℤ)).mapCyclesIso
      (lift.{u,v,w} R))).2 hh.symm
    exact (reassoc_of% hh') _
  exact congrArg (fun f => f (ULift.up x)) h

private lemma compareCycles_class (K : CoverGrid U R) (B : Relative K) (n : ℕ)
    (x : (relativeCochains R R P).cycles (n : ℤ)) :
    (Tot K).homologyπ n (compareCycles K B n (ULift.up x)) =
      ((singularIso B (n : ℤ)).hom ≫
        ((Tot K).extendHomologyIso embeddingUpNat (j := n)
          (show embeddingUpNat.f n = (n : ℤ) from rfl)).hom)
        (ULift.up ((relativeCochains R R P).homologyπ (n : ℤ) x)) := by
  have h : compareCycles K B n ≫ (Tot K).homologyπ n =
      (lift.{u,v,w} R).map ((relativeCochains R R P).homologyπ (n : ℤ)) ≫
        (singularIso B (n : ℤ)).hom ≫ ((Tot K).extendHomologyIso embeddingUpNat (j := n)
          (show embeddingUpNat.f n = (n : ℤ) from rfl)).hom := by
    let W := (relativeCochains R R P).sc (n : ℤ)
    let F := lift.{u,v,w} R
    have hπ : (W.mapCyclesIso F).inv ≫ (W.map F).homologyπ =
        F.map W.homologyπ ≫ (W.mapHomologyIso F).inv := by
      apply (cancel_mono (W.mapHomologyIso F).hom).mp
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [ShortComplex.LeftHomologyData.mapHomologyIso_eq W.leftHomologyData F,
        ShortComplex.LeftHomologyData.mapCyclesIso_eq W.leftHomologyData F]
      simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc, Functor.mapIso_hom,
        Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv]
      rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc, Iso.inv_hom_id_assoc]
      change F.map W.leftHomologyData.cyclesIso.hom ≫ F.map W.leftHomologyData.π ≫
        F.map W.leftHomologyData.homologyIso.inv = _
      rw [← F.map_comp_assoc, ← F.map_comp, Category.assoc,
        ← ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc,
        Iso.hom_inv_id, Category.comp_id]
    unfold compareCycles singularIso
    simp only [Category.assoc, Iso.trans_hom, Iso.symm_hom, asIso_hom]
    rw [← homologyπ_extendHomologyIso_hom, ← homologyπ_naturality_assoc
      (φ := B.comparison) (i := (n : ℤ))]
    change (W.mapCyclesIso F).inv ≫ (W.map F).homologyπ ≫ _ = _
    rw [reassoc_of% hπ]
    rfl
  exact congrArg (fun f => f (ULift.up x)) h

private lemma absoluteCycle_value (e : relativeCochains R R (AbsolutePair X) ≅
    ordinaryCochains R R X) (he : e.hom = emptyToAbsolute R X) (n : ℕ)
    (x : (ordinaryCochains R R X).cycles (n : ℤ)) (s : Simplex X n) :
    relativeValue.{u,v,w} (P := AbsolutePair X) (n := n)
      (ULift.up ((relativeCochains R R (AbsolutePair X)).iCycles (n : ℤ)
        (cyclesMap e.inv (n : ℤ) x))) s = cocycleValue R X n x (Finsupp.single s 1) := by
  unfold relativeValue Geo0702.Cohomology.Spec.relativeSimplexValue
  rw [P202.CohomologyPairs.quotient_identification R R]
  have hf := (cyclesMap_i e.inv (n : ℤ)).symm
  have hi : e.inv.f (n : ℤ) ≫ (emptyToAbsolute R X).f (n : ℤ) = 𝟙 _ := by
    rw [← he, ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
  rw [show (relativeToAbsolute R R (AbsolutePair X)).f (n : ℤ)
        ((relativeCochains R R (AbsolutePair X)).iCycles (n : ℤ) (cyclesMap e.inv (n : ℤ) x)) =
      (ordinaryCochains R R X).iCycles (n : ℤ) x from
    congrArg (fun f : (ordinaryCochains R R X).cycles (n : ℤ) ⟶
        (ordinaryCochains R R X).X (n : ℤ) => f x)
      (show cyclesMap e.inv (n : ℤ) ≫ (relativeCochains R R (AbsolutePair X)).iCycles (n : ℤ) ≫
        (emptyToAbsolute R X).f (n : ℤ) = _ by
          rw [← Category.assoc, ← hf, Category.assoc, hi, Category.comp_id])]
  rfl

private lemma relativeValue_ext (P : Pair.{w}) (n : ℕ)
    (a b : (liftedRelative.{u,v,w} R P).X (n : ℤ))
    (h : ∀ s, relativeValue.{u,v,w} (P := P) (n := n) a s =
      relativeValue.{u,v,w} (P := P) (n := n) b s) : a = b := by
  apply ULift.down_injective
  apply (quotientCochainsEquiv R R P n).injective
  apply LinearMap.ext
  intro z
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  let q := (((chainMap R R P.inclusion).f n).hom.range).mkQ
  let f : chainQuotient R R P n →ₗ[R] R := quotientCochainsEquiv R R P n a.down
  let g : chainQuotient R R P n →ₗ[R] R := quotientCochainsEquiv R R P n b.down
  have h' : f.comp q = g.comp q :=
    (Finsupp.basisSingleOne : Module.Basis _ R (Chains R P.space n)).ext h
  exact congrFun (congrArg DFunLike.coe h') c

theorem ordinaryCup : Spec.ordinaryCup_type.{u,v,w} := by
  intro R _ X ι _ U K B T G e he m n x y
  obtain ⟨x', rfl⟩ := (ModuleCat.epi_iff_surjective ((ordinaryCochains R R X).homologyπ (m : ℤ))).mp
    (inferInstance : Epi ((ordinaryCochains R R X).homologyπ (m : ℤ))) x
  obtain ⟨y', rfl⟩ := (ModuleCat.epi_iff_surjective ((ordinaryCochains R R X).homologyπ (n : ℤ))).mp
    (inferInstance : Epi ((ordinaryCochains R R X).homologyπ (n : ℤ))) y
  obtain ⟨z', hz, hc⟩ := (G.ring X).represents m n x' y'
  let cyc (k : ℕ) (t : (ordinaryCochains R R X).cycles (k : ℤ)) :=
    compareCycles K B k (ULift.up (cyclesMap e.inv (k : ℤ) t))
  have cyc_class (k : ℕ) (t : (ordinaryCochains R R X).cycles (k : ℤ)) :
      (Tot K).homologyπ k (cyc k t) = (ordinaryClassIso K B e k).hom
        (ULift.up ((ordinaryCochains R R X).homologyπ (k : ℤ) t)) := by
    unfold cyc ordinaryClassIso
    rw [compareCycles_class]
    have hh := congrArg (fun f => f t) (homologyπ_naturality (i := (k : ℤ)) e.inv)
    change _ = ((singularIso B (k : ℤ)).hom ≫
      ((Tot K).extendHomologyIso embeddingUpNat (j := k) (j' := (k : ℤ)) rfl).hom)
      (ULift.up (homologyMap e.inv (k : ℤ) ((ordinaryCochains R R X).homologyπ (k : ℤ) t)))
    exact congrArg (fun z => ((singularIso B (k : ℤ)).hom ≫
      ((Tot K).extendHomologyIso embeddingUpNat (j := k) (j' := (k : ℤ)) rfl).hom) (ULift.up z)) hh.symm
  obtain ⟨s, hs, hs'⟩ := T.represents m n (cyc m x') (cyc n y')
  let val (k : ℕ) (t : (ordinaryCochains R R X).cycles (k : ℤ)) :
      (liftedRelative.{u,v,w} R (AbsolutePair X)).X (k : ℤ) :=
    ULift.up ((relativeCochains R R (AbsolutePair X)).iCycles (k : ℤ)
      (cyclesMap e.inv (k : ℤ) t))
  obtain ⟨c, hcv, hprod⟩ := relativeProduct R K K K B B B (Or.inl (fun _ h => h))
    T m n (val m x') (val n y')
  have hc' : c = val (m+n) z' := by
    apply relativeValue_ext (AbsolutePair X) (m+n)
    intro σ
    rw [hcv]
    unfold SimplexValueProduct val
    rw [absoluteCycle_value e he m, absoluteCycle_value e he n,
      absoluteCycle_value e he (m+n), hz, P202.CupProduct.cup_single, one_mul]
  have hsEq : s = cyc (m+n) z' := by
    apply (ModuleCat.mono_iff_injective ((Tot K).iCycles (m+n))).mp inferInstance
    rw [hs]
    unfold cyc
    rw [compareCycles_value, compareCycles_value, compareCycles_value, ← hprod, hc']
  rw [hsEq, cyc_class, cyc_class, cyc_class] at hs'
  change (ordinaryClassIso K B e (m+n)).hom (ULift.up _) =
    T.onHomology m n ((ordinaryClassIso K B e m).hom (ULift.up _))
      ((ordinaryClassIso K B e n).hom (ULift.up _))
  rw [hc]
  exact hs'.symm

private lemma ordinaryClassIso_natural {Y : TopCat.{w}} {Z : OpenCover Y κ}
    (K : CoverGrid (P := AbsolutePair X) W R) (L : CoverGrid (P := AbsolutePair Y) Z R)
    (B : Relative K) (E : Relative L)
    (eX : relativeCochains R R (AbsolutePair X) ≅ ordinaryCochains R R X)
    (eY : relativeCochains R R (AbsolutePair Y) ≅ ordinaryCochains R R Y)
    (hX : eX.hom = emptyToAbsolute R X) (hY : eY.hom = emptyToAbsolute R Y)
    (f : Subordinate (P := AbsolutePair X) (Q := AbsolutePair Y) W Z)
    (F : L.grid ⟶ K.grid) (hF : pullbackModel f F) (n : ℕ) :
    (ordinaryClassIso L E eY n).hom ≫ homologyMap (HomologicalComplex₂.total.map F (up ℕ)) n =
    (lift.{u,v,w} R).map (homologyMap ((ordinaryCochainFunctor R R).map f.map.map.op) (n : ℤ)) ≫
      (ordinaryClassIso K B eX n).hom := by
  let C := (relativeCochainFunctor R R).map f.map.op
  let D := (ordinaryCochainFunctor R R).map f.map.map.op
  let G := HomologicalComplex₂.total.map F (up ℕ)
  have hs : C ≫ eX.hom = eY.hom ≫ D := by
    rw [hX, hY]
    exact (cochainSequenceMap R R f.map).comm₁₂
  have he : eY.inv ≫ C = D ≫ eX.inv := by
    apply (cancel_mono eX.hom).mp
    simp only [Category.assoc, hs, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have ht := extendHomologyIso_hom_naturality G embeddingUpNat
    (j := n) (j' := (n : ℤ)) (show embeddingUpNat.f n = (n : ℤ) from rfl)
  have hp := congrArg (fun g => homologyMap g (n : ℤ)) (pullbackSquare K L B E f F hF)
  simp only [homologyMap_comp] at hp
  have hm := ShortComplex.mapHomologyIso_inv_naturality
    ((shortComplexFunctor _ _ (n : ℤ)).map C) (lift.{u,v,w} R)
  unfold ordinaryClassIso singularIso
  simp only [Iso.trans_hom, Functor.mapIso_hom, HomologicalComplex.homologyMapIso_hom,
    Iso.symm_hom, asIso_hom, Category.assoc]
  change _ = (lift.{u,v,w} R).map (homologyMap D (n : ℤ)) ≫ _
  change homologyMap (extendMap G embeddingUpNat) (n : ℤ) ≫
      ((Tot K).extendHomologyIso embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom =
    ((Tot L).extendHomologyIso embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom ≫ homologyMap G n at ht
  change homologyMap ((liftCochain.{u,v,w} R).map C) (n : ℤ) ≫ homologyMap B.comparison (n : ℤ) =
    homologyMap E.comparison (n : ℤ) ≫ homologyMap (extendMap G embeddingUpNat) (n : ℤ) at hp
  erw [← ht, ← reassoc_of% hp]
  have hm' :
      (((relativeCochains R R (AbsolutePair Y)).sc (n : ℤ)).mapHomologyIso (lift.{u,v,w} R)).inv ≫
        homologyMap ((liftCochain.{u,v,w} R).map C) (n : ℤ) =
      (lift.{u,v,w} R).map (homologyMap C (n : ℤ)) ≫
        (((relativeCochains R R (AbsolutePair X)).sc (n : ℤ)).mapHomologyIso (lift.{u,v,w} R)).inv :=
    hm.symm
  erw [reassoc_of% hm', ← (lift.{u,v,w} R).map_comp_assoc, ← homologyMap_comp,
    he, homologyMap_comp, (lift.{u,v,w} R).map_comp, Category.assoc]

private lemma singularProduct_natural (G : NaturalCohomologyRing.{u,w} R)
    {Y : TopCat.{w}} (f : X ⟶ Y) (m n : ℕ) (x : H R Y m) (y : H R Y n) :
    hPullback R f (m+n) ((G.ring Y).product m n x y) =
      (G.ring X).product m n (hPullback R f m x) (hPullback R f n y) := by
  classical
  letI := (G.ring X).gradedRing
  letI := (G.ring X).algebra
  letI := (G.ring Y).gradedRing
  letI := (G.ring Y).algebra
  have h := map_mul (G.pullback f) (DirectSum.of (H R Y) m x) (DirectSum.of (H R Y) n y)
  rw [DirectSum.of_mul_of, (G.ring Y).product_eq, G.pullback_homogeneous,
    G.pullback_homogeneous, G.pullback_homogeneous, DirectSum.of_mul_of, (G.ring X).product_eq] at h
  exact DirectSum.of_injective _ h

theorem cohomologyPullbackCup : Spec.cohomologyPullbackCup_type.{u,v,w} := by
  intro R _ X Y ι κ _ _ U V K L TK TL f F hF m n x y
  obtain ⟨B⟩ := relativeComparison R (P := AbsolutePair X) U K
  obtain ⟨E⟩ := relativeComparison R (P := AbsolutePair Y) V L
  letI := absoluteBridge R X
  letI := absoluteBridge R Y
  let eX := asIso (emptyToAbsolute R X)
  let eY := asIso (emptyToAbsolute R Y)
  let G := Geo0702.Cohomology.ring.{u,w} R
  obtain ⟨x', rfl⟩ := (ordinaryClassIso L E eY m).toLinearEquiv.surjective x
  obtain ⟨y', rfl⟩ := (ordinaryClassIso L E eY n).toLinearEquiv.surjective y
  change _ = _
  have natural (k : ℕ) (z : H R Y k) :
      homologyMap (HomologicalComplex₂.total.map F (up ℕ)) k
        ((ordinaryClassIso L E eY k).hom (ULift.up z)) =
      (ordinaryClassIso K B eX k).hom (ULift.up (hPullback R f.map.map k z)) :=
    congrArg (fun g => g (ULift.up z))
      (ordinaryClassIso_natural K L B E eX eY rfl rfl f F hF k)
  have cupL := ordinaryCup R L E TL G eY rfl m n x'.down y'.down
  change (ordinaryClassIso L E eY (m+n)).hom
        (ULift.up ((G.ring Y).product m n x'.down y'.down)) =
      TL.onHomology m n ((ordinaryClassIso L E eY m).hom (ULift.up x'.down))
        ((ordinaryClassIso L E eY n).hom (ULift.up y'.down)) at cupL
  have cupK := ordinaryCup R K B TK G eX rfl m n
    (hPullback R f.map.map m x'.down) (hPullback R f.map.map n y'.down)
  change (ordinaryClassIso K B eX (m+n)).hom (ULift.up _) =
    TK.onHomology m n ((ordinaryClassIso K B eX m).hom (ULift.up _))
      ((ordinaryClassIso K B eX n).hom (ULift.up _)) at cupK
  change homologyMap (HomologicalComplex₂.total.map F (up ℕ)) (m+n)
    (TL.onHomology m n ((ordinaryClassIso L E eY m).hom (ULift.up x'.down))
      ((ordinaryClassIso L E eY n).hom (ULift.up y'.down))) = _
  change _ = TK.onHomology m n
    (homologyMap (HomologicalComplex₂.total.map F (up ℕ)) m
      ((ordinaryClassIso L E eY m).hom (ULift.up x'.down)))
    (homologyMap (HomologicalComplex₂.total.map F (up ℕ)) n
      ((ordinaryClassIso L E eY n).hom (ULift.up y'.down)))
  rw [← cupL, natural, natural, natural, ← cupK, singularProduct_natural]

private def underlyingAbsolute (P : Pair.{w}) (n : ℕ)
    (x : (liftedRelative.{u,v,w} R P).X (n : ℤ)) : Cochain R P.space n :=
  ordinaryCochainsEquiv R R P.space n ((relativeToAbsolute R R P).f (n : ℤ) x.down)

private lemma underlyingAbsolute_eval (P : Pair.{w}) (n : ℕ)
    (x : (liftedRelative.{u,v,w} R P).X (n : ℤ)) (s : Simplex P.space n) :
    underlyingAbsolute P n x (Finsupp.single s 1) =
      relativeValue.{u,v,w} (P := P) (n := n) x s :=
  (P202.CohomologyPairs.quotient_identification R R P n x.down (Finsupp.single s 1)).symm

private lemma underlyingAbsolute_d (P : Pair.{w}) (n : ℕ)
    (x : (liftedRelative.{u,v,w} R P).X (n : ℤ)) :
    underlyingAbsolute P (n+1) ((liftedRelative.{u,v,w} R P).d (n : ℤ) ((n+1 : ℕ) : ℤ) x) =
      delta R P.space n (underlyingAbsolute P n x) := by
  apply LinearMap.ext
  intro c
  have hc := congrArg (fun f => f x.down)
    ((relativeToAbsolute R R P).comm (n : ℤ) ((n+1 : ℕ) : ℤ))
  change ordinaryCochainsEquiv R R P.space (n+1)
      ((relativeToAbsolute R R P).f ((n+1 : ℕ) : ℤ)
        ((relativeCochains R R P).d (n : ℤ) ((n+1 : ℕ) : ℤ) x.down)) c = _
  change (ordinaryCochains R R P.space).d (n : ℤ) ((n+1 : ℕ) : ℤ)
      ((relativeToAbsolute R R P).f (n : ℤ) x.down) =
    (relativeToAbsolute R R P).f ((n+1 : ℕ) : ℤ)
      ((relativeCochains R R P).d (n : ℤ) ((n+1 : ℕ) : ℤ) x.down) at hc
  rw [← hc]
  have hd := P202.CohomologyPairs.natural_coboundary R R P.space n (underlyingAbsolute P n x) c
  change _ = underlyingAbsolute P n x (boundary R R P.space n c)
  simpa only [underlyingAbsolute, LinearEquiv.symm_apply_apply] using hd

private lemma relativeCup_isCycle {A B D : Set X} {m n : ℕ}
    (x : (liftedRelative.{u,v,w} R (⟨X,A⟩ : Pair)).X (m : ℤ))
    (y : (liftedRelative.{u,v,w} R (⟨X,B⟩ : Pair)).X (n : ℤ))
    (z : (liftedRelative.{u,v,w} R (⟨X,D⟩ : Pair)).X ((m+n : ℕ) : ℤ))
    (hx : (liftedRelative.{u,v,w} R (⟨X,A⟩ : Pair)).d (m : ℤ) ((m+1 : ℕ) : ℤ) x = 0)
    (hy : (liftedRelative.{u,v,w} R (⟨X,B⟩ : Pair)).d (n : ℤ) ((n+1 : ℕ) : ℤ) y = 0)
    (hz : ∀ σ, relativeValue.{u,v,w} (P := ⟨X,D⟩) (n := m+n) z σ =
      SimplexValueProduct (relativeValue.{u,v,w} (P := ⟨X,A⟩) (n := m) x)
        (relativeValue.{u,v,w} (P := ⟨X,B⟩) (n := n) y) σ) :
    (liftedRelative.{u,v,w} R (⟨X,D⟩ : Pair)).d ((m+n : ℕ) : ℤ) ((m+n+1 : ℕ) : ℤ) z = 0 := by
  have hdz :
      underlyingAbsolute ⟨X,D⟩ (m+n) z =
        cup R X m n (underlyingAbsolute ⟨X,A⟩ m x) (underlyingAbsolute ⟨X,B⟩ n y) := by
    apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R X (m+n))).ext
    intro σ
    change underlyingAbsolute ⟨X,D⟩ (m+n) z (Finsupp.single σ 1) =
      cup R X m n (underlyingAbsolute ⟨X,A⟩ m x) (underlyingAbsolute ⟨X,B⟩ n y) (Finsupp.single σ 1)
    rw [underlyingAbsolute_eval, hz, P202.CupProduct.cup_single, one_mul]
    unfold SimplexValueProduct
    rw [underlyingAbsolute_eval, underlyingAbsolute_eval]
  have hdx := underlyingAbsolute_d ⟨X,A⟩ m x
  have hdy := underlyingAbsolute_d ⟨X,B⟩ n y
  rw [hx] at hdx
  rw [hy] at hdy
  have hz0 (P : Pair.{w}) (k : ℕ) :
      underlyingAbsolute P k (0 : (liftedRelative.{u,v,w} R P).X (k : ℤ)) = 0 := by
    unfold underlyingAbsolute
    rw [show (0 : (liftedRelative.{u,v,w} R P).X (k : ℤ)).down = 0 from rfl, map_zero, map_zero]
  apply relativeValue_ext ⟨X,D⟩ (m+n+1)
  intro σ
  rw [← underlyingAbsolute_eval, underlyingAbsolute_d, hdz, ← underlyingAbsolute_eval,
    P202.CupProduct.cup_leibniz, ← hdx, ← hdy, hz0, hz0, hz0]
  have cast_zero {i j : ℕ} (h : i=j) :
      castCochain R h (0 : Cochain R X i) = 0 := by subst j; rfl
  simp only [map_zero, LinearMap.zero_apply, cast_zero, smul_zero, add_zero]

theorem mixedCup : Spec.mixedCup_type.{u,v,w} := by
  intro R _ P ι _ U K L B E T e he
  let C (m : ℕ) := ULift.moduleEquiv.symm.trans (relativeClassIso B m).toLinearEquiv
  let D (n : ℕ) := ULift.moduleEquiv.symm.trans (ordinaryClassIso L E e n).toLinearEquiv
  let product (m n : ℕ) :=
    ((T.onHomology m n).compl₁₂ (C m).toLinearMap (D n).toLinearMap).compr₂
      (C (m+n)).symm.toLinearMap
  refine ⟨product, ?_, ?_⟩
  · intro m n x y
    change C (m+n) ((C (m+n)).symm _) = T.onHomology m n (C m x) (D n y)
    exact (C (m+n)).apply_symm_apply _
  · intro m n x y
    let xval : (liftedRelative.{u,v,w} R P).X (m : ℤ) :=
      ULift.up ((relativeCochains R R P).iCycles (m : ℤ) x)
    let y' := cyclesMap e.inv (n : ℤ) y
    let yval : (liftedRelative.{u,v,w} R (AbsolutePair P.space)).X (n : ℤ) :=
      ULift.up ((relativeCochains R R (AbsolutePair P.space)).iCycles (n : ℤ) y')
    obtain ⟨c, hc, hp⟩ := relativeProduct R K L K B E B
      (Or.inl (fun _ hz => hz)) T m n xval yval
    have hx0 : (liftedRelative.{u,v,w} R P).d (m : ℤ) ((m+1 : ℕ) : ℤ) xval = 0 :=
      congrArg ULift.up (congrArg (fun f => f x)
        ((relativeCochains R R P).iCycles_d (m : ℤ) ((m+1 : ℕ) : ℤ)))
    have hy0 : (liftedRelative.{u,v,w} R (AbsolutePair P.space)).d (n : ℤ) ((n+1 : ℕ) : ℤ) yval = 0 :=
      congrArg ULift.up (congrArg (fun f => f y')
        ((relativeCochains R R (AbsolutePair P.space)).iCycles_d (n : ℤ) ((n+1 : ℕ) : ℤ)))
    have hdc := relativeCup_isCycle (X := P.space) (A := P.subspace) (B := ∅) (D := P.subspace)
      xval yval c hx0 hy0 hc
    let r := relativeCochains R R P
    let k : ℤ := ((m+n : ℕ) : ℤ)
    let cker : (r.sc k).moduleCatLeftHomologyData.K :=
      ⟨c.down, by
        change r.d k ((up ℤ).next k) c.down = 0
        rw [(up ℤ).next_eq' (show (up ℤ).Rel k ((m+n+1 : ℕ) : ℤ) from by
          change k+1 = _
          simp [k])]
        exact congrArg ULift.down hdc⟩
    let z : r.cycles k := (r.sc k).moduleCatCyclesIso.inv cker
    have hz : r.iCycles k z = c.down :=
      congrArg (fun f => f cker) (r.sc k).moduleCatCyclesIso_inv_iCycles
    refine ⟨z, ?_, ?_⟩
    · dsimp only
      intro σ
      rw [hz]
      have hv := hc σ
      unfold SimplexValueProduct at hv ⊢
      rw [show relativeValue.{u,v,w} (P := P) (n := m+n) c σ =
        Geo0702.Cohomology.Spec.relativeSimplexValue P (m+n) c.down σ from rfl] at hv
      rw [show relativeValue.{u,v,w} (P := AbsolutePair P.space) (n := n) yval
        (interval σ m n (by omega)) = _ from absoluteCycle_value e he n y _] at hv
      exact hv
    · apply (C (m+n)).injective
      simp only [product, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      change T.onHomology m n (C m (r.homologyπ (m : ℤ) x))
        (D n ((ordinaryCochains R R P.space).homologyπ (n : ℤ) y)) =
        C (m+n) (r.homologyπ k z)
      have lhs : (Tot K).homologyπ m (compareCycles K B m (ULift.up x)) =
          C m (r.homologyπ (m : ℤ) x) := compareCycles_class K B m x
      have rhs : (Tot L).homologyπ n (compareCycles L E n (ULift.up y')) =
          D n ((ordinaryCochains R R P.space).homologyπ (n : ℤ) y) := by
        rw [compareCycles_class]
        have hπ := congrArg (fun f => f y) (homologyπ_naturality (i := (n : ℤ)) e.inv)
        exact congrArg (fun a => ((relativeClassIso E n).hom) (ULift.up a)) hπ.symm
      have hzclass : (Tot K).homologyπ (m+n) (compareCycles K B (m+n) (ULift.up z)) =
          C (m+n) (r.homologyπ k z) := compareCycles_class K B (m+n) z
      obtain ⟨w, hw, hwclass⟩ := T.represents m n (compareCycles K B m (ULift.up x))
        (compareCycles L E n (ULift.up y'))
      have heq : w = compareCycles K B (m+n) (ULift.up z) := by
        apply (ModuleCat.mono_iff_injective ((Tot K).iCycles (m+n))).mp inferInstance
        rw [hw, compareCycles_value, compareCycles_value, compareCycles_value]
        change T.product m n ((extendComponent.{u,v,w} (Tot K) m).hom (B.comparison.f _ xval))
          ((extendComponent.{u,v,w} (Tot L) n).hom (E.comparison.f _ yval)) = _
        rw [← hp, hz]
        rfl
      rw [← lhs, ← rhs, hwclass, heq, hzclass]

private lemma relativeClassIso_natural (K : CoverGrid U R) (L : CoverGrid V R)
    (B : Relative K) (E : Relative L) (f : Subordinate U V)
    (F : L.grid ⟶ K.grid) (hF : pullbackModel f F) (n : ℕ) :
    (relativeClassIso E n).hom ≫ homologyMap (HomologicalComplex₂.total.map F (up ℕ)) n =
      (lift.{u,v,w} R).map (homologyMap ((relativeCochainFunctor R R).map f.map.op) (n : ℤ)) ≫
        (relativeClassIso B n).hom := by
  let C := (relativeCochainFunctor R R).map f.map.op
  let G : Tot L ⟶ Tot K := HomologicalComplex₂.total.map F (up ℕ)
  have ht := extendHomologyIso_hom_naturality G embeddingUpNat
    (j := n) (j' := (n : ℤ)) (show embeddingUpNat.f n = (n : ℤ) from rfl)
  have hp := congrArg (fun g => homologyMap g (n : ℤ)) (pullbackSquare K L B E f F hF)
  simp only [homologyMap_comp] at hp
  change homologyMap ((liftCochain.{u,v,w} R).map C) (n : ℤ) ≫ homologyMap B.comparison (n : ℤ) =
    homologyMap E.comparison (n : ℤ) ≫ homologyMap (extendMap G embeddingUpNat) (n : ℤ) at hp
  have hm :
      (((relativeCochains R R Q).sc (n : ℤ)).mapHomologyIso (lift.{u,v,w} R)).inv ≫
        homologyMap ((liftCochain.{u,v,w} R).map C) (n : ℤ) =
      (lift.{u,v,w} R).map (homologyMap C (n : ℤ)) ≫
        (((relativeCochains R R P).sc (n : ℤ)).mapHomologyIso (lift.{u,v,w} R)).inv :=
    (ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor _ _ (n : ℤ)).map C)
      (lift.{u,v,w} R)).symm
  unfold relativeClassIso singularIso
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]
  erw [← ht, ← reassoc_of% hp, reassoc_of% hm]
  rfl

open private pullback_simplexValue from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Cohomology

theorem mixedPullbackCup : Spec.mixedPullbackCup_type.{u,v,w} := by
  intro R _ P Q ι κ _ _ U V K K₀ L L₀ TK TL f F G hF hG m n x y
  obtain ⟨B⟩ := relativeComparison R U K
  obtain ⟨E⟩ := relativeComparison R V L
  obtain ⟨B₀⟩ := relativeComparison R (P := AbsolutePair P.space) U K₀
  obtain ⟨E₀⟩ := relativeComparison R (P := AbsolutePair Q.space) V L₀
  letI := absoluteBridge R P.space
  letI := absoluteBridge R Q.space
  let eP := asIso (emptyToAbsolute R P.space)
  let eQ := asIso (emptyToAbsolute R Q.space)
  obtain ⟨mulP, hP, hPcyc⟩ := mixedCup R K K₀ B B₀ TK eP rfl
  obtain ⟨mulQ, hQ, hQcyc⟩ := mixedCup R L L₀ E E₀ TL eQ rfl
  let ψ := (relativeCochainFunctor R R).map f.map.op
  let φ := (ordinaryCochainFunctor R R).map f.map.map.op
  let F' := HomologicalComplex₂.total.map F (up ℕ)
  let G' := HomologicalComplex₂.total.map G (up ℕ)
  let cP (k : ℕ) (a : Geo0702.Cohomology.Spec.Relative R P k) :=
    (relativeClassIso B k).hom (ULift.up a)
  let cQ (k : ℕ) (a : Geo0702.Cohomology.Spec.Relative R Q k) :=
    (relativeClassIso E k).hom (ULift.up a)
  let aP (k : ℕ) (a : Geo0702.Cohomology.Spec.Absolute R P.space k) :=
    (ordinaryClassIso K₀ B₀ eP k).hom (ULift.up a)
  let aQ (k : ℕ) (a : Geo0702.Cohomology.Spec.Absolute R Q.space k) :=
    (ordinaryClassIso L₀ E₀ eQ k).hom (ULift.up a)
  have hF' (k : ℕ) (a : Geo0702.Cohomology.Spec.Relative R Q k) :
      homologyMap F' k (cQ k a) = cP k (homologyMap ψ (k : ℤ) a) :=
    congrArg (fun g => g (ULift.up a)) (relativeClassIso_natural K L B E f F hF k)
  have hG' (k : ℕ) (a : Geo0702.Cohomology.Spec.Absolute R Q.space k) :
      homologyMap G' k (aQ k a) = aP k (homologyMap φ (k : ℤ) a) :=
    congrArg (fun g => g (ULift.up a))
      (ordinaryClassIso_natural K₀ L₀ B₀ E₀ eP eQ rfl rfl (absoluteSubordinate f) G hG k)
  have cQsurj (k : ℕ) : Function.Surjective (cQ k) := by
    intro b
    obtain ⟨a, ha⟩ := (relativeClassIso E k).toLinearEquiv.surjective b
    exact ⟨a.down, ha⟩
  have aQsurj (k : ℕ) : Function.Surjective (aQ k) := by
    intro b
    obtain ⟨a, ha⟩ := (ordinaryClassIso L₀ E₀ eQ k).toLinearEquiv.surjective b
    exact ⟨a.down, ha⟩
  obtain ⟨x, rfl⟩ := cQsurj m x
  obtain ⟨y, rfl⟩ := aQsurj n y
  let Qr := relativeCochains R R Q
  let Pr := relativeCochains R R P
  let Qa := ordinaryCochains R R Q.space
  let Pa := ordinaryCochains R R P.space
  obtain ⟨x', rfl⟩ := (ModuleCat.epi_iff_surjective (Qr.homologyπ (m : ℤ))).mp inferInstance x
  obtain ⟨y', rfl⟩ := (ModuleCat.epi_iff_surjective (Qa.homologyπ (n : ℤ))).mp inferInstance y
  let xp := cyclesMap ψ (m : ℤ) x'
  let yp := cyclesMap φ (n : ℤ) y'
  obtain ⟨w, hwval, hwclass⟩ := hQcyc m n x' y'
  obtain ⟨z, hzval, hzclass⟩ := hPcyc m n xp yp
  have relCycleValue {k : ℕ} (a : Qr.cycles (k : ℤ)) (σ : Simplex P.space k) :
      Geo0702.Cohomology.Spec.relativeSimplexValue P k
        (Pr.iCycles (k : ℤ) (cyclesMap ψ (k : ℤ) a)) σ =
      Geo0702.Cohomology.Spec.relativeSimplexValue Q k (Qr.iCycles (k : ℤ) a)
        (P202Specs.AlexanderWhitney.postSimplex f.map.map k σ) := by
    have hh := congrArg (fun g => g a) (cyclesMap_i ψ (k : ℤ))
    change Pr.iCycles (k : ℤ) (cyclesMap ψ (k : ℤ) a) =
      ψ.f (k : ℤ) (Qr.iCycles (k : ℤ) a) at hh
    rw [hh]
    exact relativeValue_pullback R f.map k (Qr.iCycles (k : ℤ) a) σ
  have absCycleValue {k : ℕ} (a : Qa.cycles (k : ℤ)) (σ : Simplex P.space k) :
      Geo0702.Cohomology.Spec.simplexValue P.space k
        (Pa.iCycles (k : ℤ) (cyclesMap φ (k : ℤ) a)) σ =
      Geo0702.Cohomology.Spec.simplexValue Q.space k (Qa.iCycles (k : ℤ) a)
        (P202Specs.AlexanderWhitney.postSimplex f.map.map k σ) := by
    have hh := congrArg (fun g => g a) (cyclesMap_i φ (k : ℤ))
    change Pa.iCycles (k : ℤ) (cyclesMap φ (k : ℤ) a) =
      φ.f (k : ℤ) (Qa.iCycles (k : ℤ) a) at hh
    rw [hh]
    exact pullback_simplexValue f.map.map k (Qa.iCycles (k : ℤ) a) σ
  have hz : z = cyclesMap ψ ((m+n : ℕ) : ℤ) w := by
    apply (ModuleCat.mono_iff_injective (Pr.iCycles ((m+n : ℕ) : ℤ))).mp inferInstance
    suffices h : (ULift.up (Pr.iCycles ((m+n : ℕ) : ℤ) z) :
        (liftedRelative.{u,v,w} R P).X ((m+n : ℕ) : ℤ)) =
        ULift.up (Pr.iCycles ((m+n : ℕ) : ℤ) (cyclesMap ψ ((m+n : ℕ) : ℤ) w)) from
      congrArg ULift.down h
    apply relativeValue_ext P (m+n)
    intro σ
    change Geo0702.Cohomology.Spec.relativeSimplexValue P (m+n)
      (Pr.iCycles ((m+n : ℕ) : ℤ) z) σ =
      Geo0702.Cohomology.Spec.relativeSimplexValue P (m+n)
        (Pr.iCycles ((m+n : ℕ) : ℤ) (cyclesMap ψ ((m+n : ℕ) : ℤ) w)) σ
    rw [hzval, relCycleValue, hwval]
    unfold SimplexValueProduct xp yp
    rw [relCycleValue, absCycleValue, P202.AlexanderWhitney.post_interval,
      P202.AlexanderWhitney.post_interval]
  have hrx := congrArg (fun g => g x') (homologyπ_naturality (i := (m : ℤ)) ψ)
  have hay := congrArg (fun g => g y') (homologyπ_naturality (i := (n : ℤ)) φ)
  have hrw := congrArg (fun g => g w) (homologyπ_naturality (i := ((m+n : ℕ) : ℤ)) ψ)
  change homologyMap ψ (m : ℤ) (Qr.homologyπ (m : ℤ) x') = Pr.homologyπ (m : ℤ) xp at hrx
  change homologyMap φ (n : ℤ) (Qa.homologyπ (n : ℤ) y') = Pa.homologyπ (n : ℤ) yp at hay
  change homologyMap ψ ((m+n : ℕ) : ℤ) (Qr.homologyπ ((m+n : ℕ) : ℤ) w) =
    Pr.homologyπ ((m+n : ℕ) : ℤ) (cyclesMap ψ ((m+n : ℕ) : ℤ) w) at hrw
  have hp (x : Geo0702.Cohomology.Spec.Relative R P m) (y : Geo0702.Cohomology.Spec.Absolute R P.space n) :
      cP (m+n) (mulP m n x y) = TK.onHomology m n (cP m x) (aP n y) := hP m n x y
  have hq (x : Geo0702.Cohomology.Spec.Relative R Q m) (y : Geo0702.Cohomology.Spec.Absolute R Q.space n) :
      cQ (m+n) (mulQ m n x y) = TL.onHomology m n (cQ m x) (aQ n y) := hQ m n x y
  change homologyMap F' (m+n)
      (TL.onHomology m n (cQ m (Qr.homologyπ (m : ℤ) x')) (aQ n (Qa.homologyπ (n : ℤ) y'))) =
    TK.onHomology m n (homologyMap F' m (cQ m (Qr.homologyπ (m : ℤ) x')))
      (homologyMap G' n (aQ n (Qa.homologyπ (n : ℤ) y')))
  rw [← hq, hF', hF', hG', hrx, hay, ← hp, hwclass, hzclass, hrw, hz]

end OrdinaryProduct

end Geo0702.CoverComparison
