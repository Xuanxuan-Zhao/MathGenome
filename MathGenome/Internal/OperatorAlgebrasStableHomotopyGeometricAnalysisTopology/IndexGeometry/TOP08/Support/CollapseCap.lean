import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseCapEvaluation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseCapProductCells
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseCapDiagonal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreCellularPages
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ExactCouple

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseCapEvaluation
/-!
# Cap coordinates for the geometric comparison

Work on cycle representatives throughout. A cochain is pulled back by
the inverse cellular comparison and a chain is pushed forward by the
forward comparison. On the product skeleton the section is evaluated
on the first factor of (d₂,d₁). The signs of stable evaluation, product
orientations and the pushed fundamental class combine into one unit
in each bidegree, absorbed in the chain relation.
-/

noncomputable section
namespace IndexGeometry.TOP08.CollapseCap
open CategoryTheory P202.Cellular TOP05.Couples CellPages JointTopology.CellComparison
open P202Specs.SingularChains P202Specs.AlexanderWhitney
open ThomFamily FibreEvaluationSpec SectionModel CollapseComparison
open CollapseDualitySpec CollapseOrientationSpec CellPages.SectionIncidence
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace CapAssembly

variable {X U V : TopCat.{u}} [CWStructure X] {p : C(U,X)} {q : C(V,X)}
    {k l j d n : ℕ} {a : classes (bare p l) (n+k+l)}

private lemma composeSigns {D : Type u} [AddCommGroup D] (B : AddSubgroup D)
    {x y z : D} (s t : ℤˣ) (h : x - s • y ∈ B) (g : y - t • z ∈ B) :
    x - (s*t) • z ∈ B := by
  have e := B.add_mem h (B.zsmul_mem g (s : ℤ))
  rw [← Units.smul_def, smul_sub, sub_add_sub_cancel, ← mul_smul] at e
  exact e

private lemma forwardBoundary {A : Ab.{u}}
    {y z : A ⊗[ℤ] (CCell (emptyPair X)).X d} (s : ℤˣ)
    (h : y - s • z ∈ (chD (CCell (emptyPair X)) A (d+1) d).range) :
    let F := tens A ((CellPages.comparison (emptyPair X)).hom.f d)
    F y - s • F z ∈ (chD (Sing (emptyPair X)) A (d+1) d).range := by
  intro F
  rw [Units.smul_def, ← map_zsmul, ← map_sub]
  obtain ⟨w,hw⟩ := h
  rw [← show chD _ _ _ _ w = y - (s : ℤ) • z from hw]
  exact (pushComplex A d (CellPages.comparison (emptyPair X)).hom).boundaries w

private def contractFaces {A : Ab.{u}} (e : j+d=n) (w : Chains ℤ X n) :
    ((Sing (emptyPair X)).X j →+ A) →+ (A ⊗[ℤ] (Sing (emptyPair X)).X d) :=
  AddMonoidHom.mk' (fun v => ∑ t ∈ w.support, w t •
    (v (capProjection X j (Finsupp.single (interval t 0 j (by omega)) 1))
      ⊗ₜ[ℤ] capProjection X d (Finsupp.single (interval t j d e.le) 1))) (by
        intro f g
        simp only [AddMonoidHom.add_apply, TensorProduct.add_tmul, smul_add,
          Finset.sum_add_distrib])

/-- A single product orientation works for all section cycles in this
bidegree. The two homotopies start at the skeleton inclusion. -/
private lemma compareProduct [Finite (Σ t, Cell X t)] (G : Geometric p q k l n a)
    (ω : ∀ t, DiskOrientation.{u} t) (e : j+d=n) (A : Ab.{u})
    (w : PDSpec.cycles (X := X) ∅ n) (s ε : ℤˣ) :
    let E := CellPages.comparison (emptyPair X)
    ∃ τ : ℤˣ, ∀ (v : (CCell (emptyPair X)).X j →+ A)
      (y : A ⊗[ℤ] (CCell (emptyPair X)).X d),
      coD (CCell (emptyPair X)) A j (j+1) v = 0 →
      ∀ (c : PDSpec.cycles (X := sk X n) ∅ n) (u : PDSpec.cycles (X := X) ∅ n),
      u.val = ((chainMap ℤ ℤ (TopCat.ofHom (CollapseComparison.inclusion X n))).f n).hom c.val →
      PDSpec.cls u = ε • PDSpec.cls w →
      y - s • EvaluationSpec.contraction G e ω A v c ∈
        (chD (CCell (emptyPair X)) A (d+1) d).range →
      tens A (E.hom.f d) y - τ • contractFaces e w.val (pre A (E.inv.f j) v) ∈
        (chD (Sing (emptyPair X)) A (d+1) d).range := by
  intro E
  obtain ⟨δ,hδ⟩ := productCells (X := X) ω e
  refine ⟨s * (δ * ε), ?_⟩
  intro v y hv c u hu hw hy
  have hc := capPush_cycle (CollapseComparison.inclusion X n) c
  have he : PDSpec.cls ⟨_,hc⟩ = (ε : ℤ) • PDSpec.cls w :=
    (congrArg PDSpec.cls (Subtype.ext hu.symm)).trans hw
  have hd := productCap_diagonal e (pre A (E.inv.f j) v)
    ((pullComplex A j E.inv).cycles v hv) _ G.model.d₂ G.model.d₁
    G.model.K G.model.H c w ε hc he
  have hm := hδ E (comparison_filtered _) G.model.d₁ G.model.d₂ G.model.cellular c A v hv
  have hf := forwardBoundary s hy
  refine composeSigns _ s (δ*ε) hf (composeSigns _ δ ε ?_ hd)
  unfold EvaluationSpec.contraction
  simp only [map_sum, map_zsmul]
  exact hm

section Local
open PDSpec LocalSpec Top03Specs.LocalSingular
open scoped Simplicial
variable {A : X → Ab.{u}} (M : CellPages.Coordinates A)

/- Use the inverse comparison on cochains and the forward one on chains.
Their values in the common frame are converted to the original fibres
via the two degree isomorphisms of the local singular complexes. -/
private def coSection (j : ℕ) :
    ((Sing (emptyPair X)).X j →+ M.constant) ≃+ Co M.sys j :=
  (LocalComparison.coRead M j).symm.trans
    (cochainDegree (LocalComparison.system M.sys) j).toLinearEquiv.toAddEquiv

private def chainSection (d : ℕ) :
    (M.constant ⊗[ℤ] (Sing (emptyPair X)).X d) ≃+ Cn M.sys d :=
  (LocalComparison.chRead M d).symm.trans
    (chainDegree (LocalComparison.system M.sys) d).toLinearEquiv.toAddEquiv

/- Straight edges in the local complex and the paths used in PD give
the same transport since both preserve the given frames. -/
omit [CWStructure X] in
private lemma face_agrees (s : Simplex X (j+1)) (i : Fin (j+2)) :
    (faceTransport (LocalComparison.system M.sys) i s).toAddEquiv =
      M.sys.transport (intoFace s (SimplexCategory.δ i)) := by
  apply AddEquiv.ext
  intro z
  apply (M.frame (PDSpec.point (face i s))).injective
  exact (LocalComparison.frame_face M s i z).trans (LocalComparison.parallel M _ z).symm

private lemma delta_in_fibres (v : (Sing (emptyPair X)).X j →+ M.constant) :
    coSection M (j+1) (coD (Sing (emptyPair X)) M.constant j (j+1) v) =
      delta M.sys j (coSection M j v) := by
  let L := LocalComparison.system M.sys
  obtain ⟨x,rfl⟩ := (LocalComparison.coRead M j).surjective v
  rw [← LocalComparison.co_diff]
  funext s
  change (cochainDegree L (j+1)).hom ((LocalComparison.coRead M (j+1)).symm
    (LocalComparison.coRead M (j+1) _)) s =
      delta M.sys j ((cochainDegree L j).hom ((LocalComparison.coRead M j).symm
        (LocalComparison.coRead M j x))) s
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  have h := (Top03.LocalSingular.differential X L j s 0 ((cochainDegree L j).hom x)).2
  rw [Iso.hom_inv_id_apply] at h
  rw [h, delta]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← face_agrees M s i]
  rfl

private lemma boundary_in_fibres (y : M.constant ⊗[ℤ] (Sing (emptyPair X)).X (d+1)) :
    chainSection M d (chD (Sing (emptyPair X)) M.constant (d+1) d y) =
      PDSpec.d M.sys d (chainSection M (d+1) y) := by
  let L := LocalComparison.system M.sys
  obtain ⟨x,rfl⟩ := (LocalComparison.chRead M (d+1)).surjective y
  rw [← LocalComparison.ch_diff]
  change (chainDegree L d).hom ((LocalComparison.chRead M d).symm
    (LocalComparison.chRead M d _)) =
      PDSpec.d M.sys d ((chainDegree L (d+1)).hom ((LocalComparison.chRead M (d+1)).symm
        (LocalComparison.chRead M (d+1) x)))
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  obtain ⟨c,rfl⟩ := (chainDegree L (d+1)).symm.toLinearEquiv.surjective x
  change (chainDegree L d).hom ((chains L).d (↑(d+1 : ℕ)) d ((chainDegree L (d+1)).inv c)) =
    PDSpec.d M.sys d ((chainDegree L (d+1)).hom ((chainDegree L (d+1)).inv c))
  rw [Iso.inv_hom_id_apply]
  induction c using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | of s z =>
    have h := (Top03.LocalSingular.differential X L d s z 0).1
    refine h.trans ?_
    change _ = PDSpec.d M.sys d (insertCoeff M.sys (@PDSpec.point X (d+1)) s z)
    rw [PDSpec.d,insertCoeff,DirectSum.toModule_lof,LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply,LinearMap.comp_apply,← face_agrees M s i]
    rfl

private lemma co_fibres (v : (Sing (emptyPair X)).X j →+ M.constant) :
    (cocycle M.sys ∅ (coSection M j v) ↔ coD (Sing (emptyPair X)) M.constant j (j+1) v = 0) ∧
    (cobounds M.sys ∅ j (coSection M j v) ↔
      v ∈ (coD (Sing (emptyPair X)) M.constant (j-1) j).range) := by
  have empty {t : ℕ} (x : Co M.sys t) : vanishes M.sys ∅ x :=
    fun _ h => (h (.single 0)).elim
  constructor
  · rw [cocycle, and_iff_right (empty _), ← delta_in_fibres,
      map_eq_zero_iff _ (coSection M _).injective]
  cases j with
  | zero =>
    change coSection M 0 v = 0 ↔ _
    rw [map_eq_zero_iff _ (coSection M _).injective, Nat.zero_sub, CellPages.coZero]
    simp
  | succ t =>
    constructor
    · rintro ⟨x,_,hx⟩
      obtain ⟨b,rfl⟩ := (coSection M t).surjective x
      exact ⟨b,(coSection M _).injective ((delta_in_fibres M b).trans hx)⟩
    · rintro ⟨b,rfl⟩
      exact ⟨_,empty _,(delta_in_fibres M b).symm⟩

private lemma chain_fibres (y : M.constant ⊗[ℤ] (Sing (emptyPair X)).X d) :
    (cycle M.sys ∅ d (chainSection M d y) ↔ chD (Sing (emptyPair X)) M.constant d (d-1) y = 0) ∧
    (PDSpec.bounds M.sys ∅ (chainSection M d y) ↔
      y ∈ (chD (Sing (emptyPair X)) M.constant (d+1) d).range) := by
  have empty {t : ℕ} (x : Cn M.sys t) : supported M.sys ∅ x ↔ x = 0 :=
    ⟨fun h => DFinsupp.ext fun s => h s (fun hs => hs (.single 0)), by rintro rfl _ _; rfl⟩
  constructor
  · cases d with
    | zero => simp [cycle,CellPages.chZero]
    | succ t =>
      change supported M.sys ∅ (PDSpec.d M.sys t (chainSection M (t+1) y)) ↔ _
      rw [empty, ← boundary_in_fibres, map_eq_zero_iff _ (chainSection M _).injective]
      rfl
  simp only [PDSpec.bounds,empty,sub_eq_zero]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨b,rfl⟩ := (chainSection M (d+1)).surjective x
    exact ⟨b,(chainSection M d).injective ((boundary_in_fibres M b).trans hx.symm)⟩
  · rintro ⟨b,rfl⟩
    exact ⟨_,boundary_in_fibres M b⟩

/-- With these degree isomorphisms, the explicit front/back sum in
the diagonal comparison is the PD cap, including both transports. -/
private lemma sum_in_fibres (e : j+d=n) (v : (Sing (emptyPair X)).X j →+ M.constant)
    (w : Chains ℤ X n) :
    chainSection M d (contractFaces e w v) =
      cap M.sys e (coSection M j v) w := by
  simp only [contractFaces, AddMonoidHom.mk'_apply]
  rw [map_sum,cap,Finsupp.llift_apply,Finsupp.lift_apply,Finsupp.sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_zsmul]
  apply congrArg (fun x : Cn M.sys d => w t • x)
  let l := intoFace t (intervalInclusion 0 j n (by omega))
  let r := intoFace t (intervalInclusion j d n e.le)
  let z := (M.sys.transport l).symm (coSection M j v (interval t 0 j (by omega)))
  have h := LocalComparison.co_eval M j ((LocalComparison.coRead M j).symm v)
    (interval t 0 j (by omega))
  rw [AddEquiv.apply_symm_apply] at h
  have hz : v (LocalComparison.basis X j (interval t 0 j (by omega))) =
      M.frame _ (M.sys.transport r z) := by
    rw [LocalComparison.parallel M r, ← LocalComparison.parallel M l]
    unfold z
    rw [AddEquiv.apply_symm_apply]
    exact h
  have hv := LocalComparison.ch_gen M (interval t j d e.le) (M.sys.transport r z)
  change _ = M.frame _ (M.sys.transport r z) ⊗ₜ[ℤ] _ at hv
  rw [← hz, LocalComparison.basis_eq, LocalComparison.basis_eq] at hv
  let L := LocalComparison.system M.sys
  exact (congrArg (chainSection M d) hv.symm).trans (by
    change (chainDegree L d).hom ((LocalComparison.chRead M d).symm
      (LocalComparison.chRead M d ((chainDegree L d).inv _))) = _
    rw [AddEquiv.symm_apply_apply,Iso.inv_hom_id_apply]
    rfl)

/-- Use duality only for a difference of cohomologous cocycles, so the
chain computation on the chosen representative works for every one. -/
private lemma replaceInput (e : j+d=n) (w : cycles (X := X) ∅ n)
    (pd : orientedSpace.{u,u} X n (PDSpec.cls w))
    (v v' : (Sing (emptyPair X)).X j →+ M.constant)
    (hv : coD (Sing (emptyPair X)) M.constant j (j+1) v = 0)
    (hv' : cocycle M.sys ∅ (coSection M j v'))
    (h : v - v' ∈ (coD (Sing (emptyPair X)) M.constant (j-1) j).range)
    (y : M.constant ⊗[ℤ] (Sing (emptyPair X)).X d) (τ : ℤˣ)
    (hy : y - τ • contractFaces e w.val v ∈
      (chD (Sing (emptyPair X)) M.constant (d+1) d).range) :
    y - τ • (chainSection M d).symm (cap M.sys e (coSection M j v') w.val) ∈
      (chD (Sing (emptyPair X)) M.constant (d+1) d).range := by
  have hd := co_fibres M (v-v')
  have hz := hd.1.mpr (by rw [map_sub, hv, (co_fibres M v').1.mp hv', sub_self])
  have hb := ((((pd w rfl M.sys).1.1 _ _ e).1 _ hz).2).mpr (hd.2.mpr h)
  rw [← sum_in_fibres M e (v-v'), (chain_fibres M _).2, map_sub] at hb
  rw [← sum_in_fibres, AddEquiv.symm_apply_apply]
  let R := (chD (Sing (emptyPair X)) M.constant (d+1) d).range
  have k := R.add_mem hy (R.zsmul_mem hb (τ : ℤ))
  rwa [← Units.smul_def, smul_sub, sub_add_sub_cancel] at k

end Local

section Quotients
variable {D V W D' V' W' : Type u} [AddCommGroup D] [AddCommGroup V] [AddCommGroup W]
  [AddCommGroup D'] [AddCommGroup V'] [AddCommGroup W']
  {f : D →+ V} {g : V →+ W} {f' : D' →+ V'} {g' : V' →+ W'}

/-- An injective homology map reflects boundaries on representatives. -/
private lemma reflect (F : CellPages.Morphism f g f' g')
    (hinj : Function.Injective F.induced) (x : V) (hx : g x = 0) :
    F.m x ∈ f'.range ↔ x ∈ f.range := by
  let a : g.ker := ⟨x,hx⟩
  let b : g'.ker := ⟨F.m x,F.cycles x hx⟩
  change b ∈ f'.range.comap g'.ker.subtype ↔ a ∈ f.range.comap g.ker.subtype
  rw [← QuotientAddGroup.eq_zero_iff, ← QuotientAddGroup.eq_zero_iff]
  change F.induced (QuotientAddGroup.mk a) = 0 ↔ _
  exact map_eq_zero_iff F.induced hinj

private lemma liftBack (F : CellPages.Morphism f g f' g')
    (G : CellPages.Morphism f' g' f g)
    (h : Function.LeftInverse G.induced F.induced) (x : V) (hx : g x = 0) :
    G.m (F.m x) - x ∈ f.range := by
  let a : g.ker := ⟨x,hx⟩
  let b : g.ker := ⟨G.m (F.m x), G.cycles _ (F.cycles x hx)⟩
  change b - a ∈ f.range.comap g.ker.subtype
  rw [← QuotientAddGroup.eq_iff_sub_mem]
  exact h (QuotientAddGroup.mk a)

private lemma commonZero (R : AddSubgroup V) {x y : V} (h : x - y ∈ R) :
    x ∈ R ↔ y ∈ R := by
  constructor
  · intro hx
    simpa using R.sub_mem hx h
  · intro hy
    simpa using R.add_mem h hy

private lemma signedZero (R : AddSubgroup V) (s : ℤˣ) (y : V) :
    s • y ∈ R ↔ y ∈ R := by
  refine ⟨fun h => ?_,fun h => R.zsmul_mem h (s : ℤ)⟩
  have k := R.zsmul_mem h (↑s⁻¹ : ℤ)
  rwa [← Units.smul_def, inv_smul_smul] at k

end Quotients

section Pages
variable {O : Operations.{u}} {P : Precomposition O} {L : Cancellation O}
    {b : ℤ} {ω : ∀ t, DiskOrientation.{u} t}
    {S : SectionTower O P L p q k l unitParam}
    {T : FibreThomTower.ThomTower O L q l}
    {M : CellPages.Coordinates (mapsAt O p q k l b)}
    {N : CellPages.Coordinates (thomAt O q l b)}
    {r i : ℤ}

/-- Pull the actual cell functional to singular chains. -/
private def input (co : CoLayers O P p q k l b L S M ω) (hr : r = ↑j) (hi : i = ↑j-b) :
    S.C.E r i →+ ((Sing (emptyPair X)).X j →+ M.constant) :=
  (pre M.constant ((CellPages.comparison (emptyPair X)).inv.f j)).comp
    ((reindexE S.C hr hi).trans (co.coords j)).toAddMonoidHom

private lemma inputLaws (co : CoLayers O P p q k l b L S M ω) (hr : r = ↑j) (hi : i = ↑j-b) :
    let K := Sing (emptyPair X)
    let v := input co hr hi
    (∀ x, Z S.C 1 r i x → coD K M.constant j (j+1) (v x) = 0) ∧
    (∀ x, Z S.C 1 r i x → v x ∈ (coD K M.constant (j-1) j).range → B S.C 1 r i x) ∧
    ∀ z, coD K M.constant j (j+1) z = 0 →
      ∃ x, Z S.C 1 r i x ∧ v x - z ∈ (coD K M.constant (j-1) j).range := by
  subst r i
  intro K v
  let E := CellPages.comparison (emptyPair X)
  let F := pullComplex M.constant j E.inv
  have cycle (x : coIndex S.C b j) : Z S.C 1 j (j-b) x ↔
      coD (CCell (emptyPair X)) M.constant j (j+1) (co.coords j x) = 0 := by
    rw [← co.differential, map_eq_zero_iff _ (co.coords _).injective]
    exact cyclesFirst S.C S.S _ _ _ _ _ _ _
  refine ⟨fun x hx => F.cycles _ ((cycle x).mp hx), ?_, ?_⟩
  · intro x hx hb
    have bd := (reflect F (pullInverse _ _ E.hom E.inv E.homotopyHomInvId).injective
      _ ((cycle x).mp hx)).mp hb
    clear hb hx cycle v F
    cases j with
    | zero =>
      rw [Nat.zero_sub,CellPages.coZero] at bd
      obtain ⟨y,hy⟩ := bd
      have he : 0 = co.coords 0 x := hy
      rw [← map_zero (co.coords 0)] at he
      rw [← (co.coords 0).injective he]
      exact Bzero
    | succ m =>
      rw [boundariesFirst _ S.S (↑m) (↑m-b) _ _ (by omega) (by omega)]
      exact (rangeChange _ _ _ _ (co.differential m) x).mpr bd
  · intro z hz
    let R := pullComplex M.constant j E.hom
    obtain ⟨x,hx⟩ := (co.coords j).surjective (R.m z)
    refine ⟨x,(cycle x).mpr (hx.symm ▸ R.cycles z hz),?_⟩
    change F.m (co.coords j x) - z ∈ _
    rw [hx]
    exact liftBack R F (pullInverse _ _ E.inv E.hom E.homotopyInvHomId) z hz

/-- Reindex the adjacent groups at both ends of the first differential
while removing the translation of the Thom couple. -/
private lemma shiftedArrow (C : Couple.{u}) (t : ℤ) {r i s m r' i' s' m' : ℤ}
    (a : r+1=s) (b : i+1=m) (ar : r-t=r') (ai : i-t=i') (as' : s-t=s') (am : m-t=m')
    (x : (translate C t).E r i) :
    reindexE C as' am (dOne (translate C t) r i s m a b x) =
      dOne C r' i' s' m' (by omega) (by omega) (reindexE C ar ai x) := by
  have eval (D : Couple.{u}) {p q h k : ℤ} (u : p+1=q) (v : h+1=k) (y : D.E p h) :
      dOne D p h q k u v y = TOP05.Couples.j D q k ((D.k p q h k u.symm v.symm).hom y) := by
    subst q k
    rfl
  subst r' i' s' m'
  rw [eval,eval]
  rfl

/-- Carry a Thom representative forward along the filtered comparison. -/
private def output (ch : ChLayers O q l b L T N ω)
    (hr : r-n = -↑d) (hi : i-n = -↑d-b) :
    (translate T.couple n).E r i →+ (N.constant ⊗[ℤ] (Sing (emptyPair X)).X d) :=
  (tens N.constant ((CellPages.comparison (emptyPair X)).hom.f d)).comp
    ((reindexE T.couple hr hi).trans (ch.coords d)).toAddMonoidHom

private lemma outputLaws (ch : ChLayers O q l b L T N ω)
    (hr : r-n = -↑d) (hi : i-n = -↑d-b) :
    let C := translate T.couple n
    let K := Sing (emptyPair X)
    ∀ y, Z C 1 r i y →
      chD K N.constant d (d-1) (output ch hr hi y) = 0 ∧
      (output ch hr hi y ∈ (chD K N.constant (d+1) d).range ↔ B C 1 r i y) := by
  intro C K y hy
  obtain ⟨_,_,⟨R⟩⟩ := prove_construction C
  let E := CellPages.comparison (emptyPair X)
  let F := pushComplex N.constant d E.hom
  let e := (reindexE T.couple hr hi).trans (ch.coords d)
  have z : chD (CCell (emptyPair X)) N.constant d (d-1) (e y) = 0 := by
    cases d with
    | zero => rw [Nat.zero_sub, CellPages.chZero]; rfl
    | succ m =>
      have h := (cyclesFirst C R r i (r+1) (i+1) rfl rfl y).mp hy
      have h' := shiftedArrow T.couple n rfl rfl hr hi
        (show r+1-n = -(m : ℤ) by omega) (show i+1-n = -(m : ℤ)-b by omega) y
      rw [h,map_zero] at h'
      change chD _ _ (m+1) m (ch.coords (m+1) (reindexE T.couple hr hi y)) = 0
      rw [← ch.differential, show chFirst T.couple b m _ = 0 from h'.symm, map_zero]
  refine ⟨F.cycles _ z, (reflect F (pushInverse _ _ E.hom E.inv E.homotopyHomInvId).injective
    _ z).trans ?_⟩
  rw [boundariesFirst C R (r-1) (i-1) r i (by omega) (by omega)]
  have hs : r-1-n = -↑(d+1 : ℕ) := by omega
  have ht : i-1-n = -↑(d+1 : ℕ)-b := by omega
  refine (rangeChange _ _ ((reindexE T.couple hs ht).trans (ch.coords (d+1))) e ?_ y).symm
  intro x
  exact (congrArg (ch.coords d) (shiftedArrow T.couple n (by omega) (by omega)
    hs ht hr hi x)).trans (ch.differential d _)

end Pages

section Assembly
open PDSpec

/-- Relate the actual representatives by congruences modulo the singular
differentials. The sign is fixed before either representative is chosen.
The two degree bounds are independent, so the surviving side still has
its full representative and boundary laws outside the interval. -/
private lemma coordinatesAt (G : Geometric p q k l n a)
    (w : cycles (X := X) ∅ n) (pd : orientedSpace.{u,u} X n (PDSpec.cls w))
    (r i : ℤ) (op : Orientation p k) {b : ℤ} (hb : b = r-i)
    (M : CellPages.Coordinates (mapsAt G.O p q k l b))
    (A : Coefficients p q k l G.O G.P op b M.sys)
    (sites : ∀ x, thomAt G.O q l b x ≃+ M.sys.F x)
    (ω : ∀ t, DiskOrientation.{u} t)
    (co : CoLayers G.O G.P p q k l b G.L G.S M ω)
    (ch : ChLayers G.O q l b G.L G.T (withThomSites G.O M sites) ω) (τ : ℤˣ)
    (heval : ∀ (hr : 0 ≤ r) (hs : r ≤ n) (e : r.toNat + ((n : ℤ)-r).toNat = n)
      x, Z G.S.C 1 r i x →
      output ch (show r-n = -↑((n : ℤ)-r).toNat by omega)
        (show i-n = -↑((n : ℤ)-r).toNat-b by omega) (G.M.g r i x) -
      τ • contractFaces e w.val (input co (Int.toNat_of_nonneg hr).symm
        (show i = ↑r.toNat-b by omega) x) ∈
      (chD (Sing (emptyPair X)) M.constant (((n : ℤ)-r).toNat+1) ((n : ℤ)-r).toNat).range) :
    ∃ c : Coordinates G.M w r i,
      Nonempty (Coefficients p q k l G.O G.P op (r-i) c.L) := by
  subst b
  let j := r.toNat
  let d := ((n : ℤ)-r).toNat
  let K := Sing (emptyPair X)
  let P := (coD K M.constant (j-1) j).range
  let Q := (chD K M.constant (d+1) d).range
  let v := fun hr : 0 ≤ r => input co (show r = ↑j by unfold j; omega)
    (show i = ↑j-(r-i) by unfold j; omega)
  let y := fun hs : r ≤ n => output ch (show r-n = -↑d by unfold d; omega)
    (show i-n = -↑d-(r-i) by unfold d; omega)
  have vin := fun hr : 0 ≤ r => inputLaws co (show r = ↑j by unfold j; omega)
    (show i = ↑j-(r-i) by unfold j; omega)
  have yout := fun hs : r ≤ n => outputLaws ch (show r-n = -↑d by unfold d; omega)
    (show i-n = -↑d-(r-i) by unfold d; omega)
  let coRel := fun x u => ∃ hr : 0 ≤ r, Z G.S.C 1 r i x ∧
    v hr x - (coSection M j).symm u ∈ P
  let chRel := fun z c => ∃ hs : r ≤ n, Z (translate G.T.couple n) 1 r i z ∧
    y hs z - τ • (chainSection M d).symm c ∈ Q
  have null (z c) (h : chRel z c) :
      PDSpec.bounds M.sys ∅ c ↔ B (translate G.T.couple n) 1 r i z := by
    obtain ⟨hs,hz,he⟩ := h
    obtain ⟨t,rfl⟩ := (chainSection M d).surjective c
    rw [AddEquiv.symm_apply_apply] at he
    exact (chain_fibres M t).2.trans (((signedZero Q τ t).symm.trans
      (commonZero Q he).symm).trans (yout hs z hz).2)
  refine ⟨⟨M.sys,coRel,chRel,?_,?_,?_,?_,?_,?_,null,?_,?_⟩,⟨A⟩⟩
  · intro hr x _
    rw [(coEmpty G.S r i hr).elim x 0]
    exact Bzero
  · intro hs z _
    have empty : Subsingleton ((translate G.T.couple n).E r i) :=
      chEmpty G.T (r-n) (i-n) (by omega)
    rw [empty.elim z 0]
    exact Bzero
  · intro hr x hx
    refine ⟨coSection M j (v hr x), (co_fibres M _).1.mpr ((vin hr).1 x hx),
      hr,hx,?_⟩
    rw [AddEquiv.symm_apply_apply,sub_self]
    exact P.zero_mem
  · intro hs z hz
    refine ⟨chainSection M d (τ⁻¹ • y hs z), (chain_fibres M _).1.mpr ?_,hs,hz,?_⟩
    · rw [Units.smul_def,map_zsmul]
      have h : chD K M.constant d (d-1) (y hs z) = 0 := (yout hs z hz).1
      rw [h,smul_zero]
    · rw [AddEquiv.symm_apply_apply,smul_inv_smul,sub_self]
      exact Q.zero_mem
  · intro hr u hu
    obtain ⟨t,rfl⟩ := (coSection M j).surjective u
    obtain ⟨x,hx,h⟩ := (vin hr).2.2 t ((co_fibres M t).1.mp hu)
    refine ⟨x,hx,hr,hx,?_⟩
    rwa [AddEquiv.symm_apply_apply]
  · rintro x u ⟨hr,hx,h⟩ hu
    obtain ⟨t,rfl⟩ := (coSection M j).surjective u
    rw [AddEquiv.symm_apply_apply] at h
    exact (vin hr).2.1 x hx ((commonZero P h).mpr ((co_fibres M t).2.mp hu))
  · rintro z z' c c' ⟨hs,hz,h⟩ ⟨_,hz',h'⟩ hc
    apply (null (z-z') (c-c') ⟨hs,Zsub hz hz',?_⟩).mp hc
    rw [map_sub,map_sub,smul_sub,sub_sub_sub_comm]
    exact Q.sub_mem h h'
  · rintro e x u hx hu ⟨hr,_,h⟩
    have hs : r ≤ n := by omega
    obtain ⟨t,rfl⟩ := (coSection M j).surjective u
    rw [AddEquiv.symm_apply_apply] at h
    exact ⟨hs,G.M.cycles hx,replaceInput M e w pd (v hr x) t ((vin hr).1 x hx)
      hu h _ τ (heval hr hs e x hx)⟩

end Assembly

end CapAssembly

open CapAssembly in
/-- The comparison is the one supplied with the geometric model. Only
its product evaluation on the actual layers is a parameter. -/
theorem capCoordinates_conditional (evaluate : EvaluationSpec.calculation.{u}) :
    identification.{u} := by
  intro X U V cw conn n z h p q k l hp hq op oq D C hc a w hw pd ha G
  let _ : Finite (Σ t, Cell X t) := h.1
  constructor
  · intro m v hv
    obtain ⟨g,hg,hrep⟩ := G.model.lift.supported m v hv
    obtain ⟨m',v',hv',hw'⟩ := ha
    refine ⟨g,hg,hrep,?_⟩
    exact (hc l m m' (FibreStableCone.comp g v) v' (hrep.symm.trans hv')).trans hw'
  · have rows := evaluate n z h p q k l hp hq op oq C hc a w hw pd ha G
    intro r i
    by_cases active : 0 ≤ r ∧ r ≤ n
    · obtain ⟨M,A,sites,ω,co,ch,s,ε,_,_,_,_,_,ev⟩ := rows r i active.1 active.2
      have e : r.toNat + ((n : ℤ)-r).toNat = n := by omega
      obtain ⟨τ,hτ⟩ := compareProduct G ω e M.constant w s ε
      refine coordinatesAt G w pd r i op rfl M A sites ω co ch τ ?_
      intro _ _ _ x hx
      obtain ⟨hv,c,u,_,hu,he,hy⟩ := ev x hx
      exact hτ _ _ hv c u hu he hy
    · -- Column zero supplies both full rows with fibre degree r-i.
      obtain ⟨M,A,sites,ω,co,ch,_⟩ := rows 0 (i-r) le_rfl (by omega)
      refine coordinatesAt G w pd r i op (b := 0-(i-r)) (by omega) M A sites ω co ch 1 ?_
      intro hr hs
      exact (active ⟨hr,hs⟩).elim

end IndexGeometry.TOP08.CollapseCap

universe v8_closure_4ec065cddde8330e_u0
theorem _root_.«IndexGeometry».«TOP08».«CollapseCap».«capCoordinates» : _root_.«IndexGeometry».«TOP08».«CollapseCap».«identification».{v8_closure_4ec065cddde8330e_u0} :=
  @_root_.«IndexGeometry».«TOP08».«CollapseCap».«capCoordinates_conditional».{v8_closure_4ec065cddde8330e_u0} (@_root_.«IndexGeometry».«TOP08».«CollapseCap».«productEvaluation».{v8_closure_4ec065cddde8330e_u0})
