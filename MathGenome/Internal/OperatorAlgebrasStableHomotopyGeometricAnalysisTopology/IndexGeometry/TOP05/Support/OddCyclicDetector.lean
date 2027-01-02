import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddCyclicDetector
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddBarCocycles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentLetters
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPower
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.FiniteSupport

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
open HomologicalComplex hiding d
open P202Specs.RelativeSingularChains (Pair projection relativeMap)
open P202Specs.SingularChains P202Specs.AlexanderWhitney
open scoped Simplicial
namespace IndexGeometry.TOP05.OddCyclicDetector
open OrdinarySpec ProductSpec OddPowerSpec SmashSpec BocksteinSpec OddBarCocyclesSpec
open EMLetters (raw)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

variable {U : SSet.{0}} {n p : ℕ}
abbrev X (U : SSet.{0}) := SSet.toTop.obj U
abbrev unitS (s : U _⦋n⦌) : Simplex (X U) n := (sSetTopAdj.unit.app U).app _ s

lemma unit_inj (U : SSet.{0}) (n : ℕ) :
    Function.Injective (unitS (U := U) (n := n)) := by
  have := JointFoundations.FND08.unitMono U
  exact (mono_iff_injective ((sSetTopAdj.unit.app U).app _)).mp inferInstance

lemma emb (n : ℕ) : (degreeEmbedding 0).f n = (n : ℤ) := by
  change (0 : ℤ) + n = n
  omega

abbrev isoR (U : SSet.{0}) (n : ℕ) := (Ordinary.R.obj U).extendXIso _ (emb n)
def gen (s : U _⦋n⦌) : (raw.obj U).X (n : ℤ) :=
  (isoR U n).inv (Finsupp.single s 1)

lemma cmp_gen (s : U _⦋n⦌) :
    (EMLetters.cmp U).f (n : ℤ) (gen s) = OddBoundary.coord (X U) n (Finsupp.single (unitS s) 1) := by
  unfold EMLetters.cmp gen
  erw [extendMap_f _ _ (emb n), ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  change (isoR (TopCat.toSSet.obj (X U)) n).inv
    (Finsupp.mapDomain (unitS (U := U) (n := n)) (Finsupp.single s 1)) = _
  rw [Finsupp.mapDomain_single]
  rfl

lemma raw_boundary (s : U _⦋n+1⦌) :
    (raw.obj U).d ((n+1 : ℕ) : ℤ) n (gen s) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • gen (U.δ i s) := by
  have hb : (Ordinary.R.obj U).d (n+1) n (Finsupp.single s 1) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • Finsupp.single (U.δ i s) (1 : ℤ) := by
    change ((AlgebraicTopology.AlternatingFaceMapComplex.obj
      (U ⋙ finsuppFunctor ℤ ℤ)).d (n+1) n).hom (Finsupp.single s 1) = _
    rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
    simp [finsuppFunctor, LinearMap.sum_apply, LinearMap.smul_apply]
  change ((Ordinary.R.obj U).extend (degreeEmbedding 0)).d _ _ _ = _
  unfold gen
  rw [extend_d_eq _ _ (emb (n+1)) (emb n), ConcreteCategory.comp_apply,
    Iso.inv_hom_id_apply, ConcreteCategory.comp_apply, hb, map_sum]
  simp only [map_zsmul]

lemma gen_ext {A : Type} [AddCommGroup A] {a b : (raw.obj U).X (n : ℤ) →ₗ[ℤ] A}
    (h : ∀ s : U _⦋n⦌, a (gen s) = b (gen s)) : a = b := by
  have e : a.comp (isoR U n).inv.hom = b.comp (isoR U n).inv.hom :=
    (Finsupp.basisSingleOne : Module.Basis _ ℤ (U _⦋n⦌ →₀ ℤ)).ext h
  ext z
  exact (congrArg a (Iso.hom_inv_id_apply (isoR U n) z)).symm.trans
    ((DFunLike.congr_fun e ((isoR U n).hom z)).trans
      (congrArg b (Iso.hom_inv_id_apply (isoR U n) z)))

lemma eval_d {R : Type} [CommRing R] (a : (raw.obj U).X (n : ℤ) →ₗ[ℤ] R)
    (s : U _⦋n+1⦌) :
    a ((raw.obj U).d ((n+1 : ℕ) : ℤ) n (gen s)) =
      delta (fun t : U _⦋n⦌ => a (gen t)) s := by
  rw [raw_boundary, map_sum]
  unfold delta
  apply Finset.sum_congr rfl
  intro i _
  erw [map_zsmul a, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

def res {A : Type} [AddCommGroup A] (a : Co (X U) n A) (s : U _⦋n⦌) :=
  a (Finsupp.single (unitS s) 1)

lemma natural_simplex {V : SSet.{0}} (f : U ⟶ V) {m n : ℕ}
    (g : ⦋m⦌ ⟶ ⦋n⦌) (s : U _⦋n⦌) :
    V.map g.op (f.app _ s) = f.app _ (U.map g.op s) :=
  (ConcreteCategory.congr_hom (f.naturality g.op) s).symm

lemma res_d {R : Type} [CommRing R] (a : Co (X U) n R) :
    res (d a) = delta (res a) := by
  funext s
  have e (i : Fin (n+2)) : face i (unitS s) = unitS (U.δ i s) :=
    natural_simplex (sSetTopAdj.unit.app U) (SimplexCategory.δ i) s
  unfold res d delta
  erw [LinearMap.comp_apply, P202.SingularChains.boundary_single ℤ ℤ (X U) n (unitS s) 1, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  erw [a.map_smul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, e]

def extendCo {A : Type} [AddCommGroup A] (a : U _⦋n⦌ → A)
    (b : Simplex (X U) n → A) : Co (X U) n A :=
  Finsupp.linearCombination ℤ (Function.extend (unitS (U := U) (n := n)) a b)

lemma res_extend {A : Type} [AddCommGroup A] (a : U _⦋n⦌ → A)
    (b : Simplex (X U) n → A) : res (extendCo a b) = a := by
  funext s
  simp [res, extendCo, (unit_inj U n).extend_apply]

/-- Lift the class by the comparison isomorphism. Extend the primitive of the
difference along the injective unit and subtract its coboundary, so the
restriction agrees on every simplex. -/
lemma lift_one (x : U _⦋1⦌ → ZMod p) (hx : delta x = 0) :
    ∃ a : Co (X U) 1 (ZMod p), d a = 0 ∧ res a = x := by
  let R := raw.obj U
  let f : R.X 1 →ₗ[ℤ] ZMod p :=
    (Finsupp.linearCombination ℤ x).comp (isoR U 1).hom.hom
  have hf (s : U _⦋1⦌) : f (gen s) = x s := by
    change Finsupp.linearCombination ℤ x ((isoR U 1).hom ((isoR U 1).inv _)) = _
    rw [Iso.inv_hom_id_apply, Finsupp.linearCombination_single, one_smul]
  have hclosed : f.comp (R.d (1+1) 1).hom = 0 := by
    apply gen_ext (U := U) (n := 2)
    intro s
    change f ((raw.obj U).d _ _ (gen s)) = 0
    erw [eval_d (n := 1) f s, show (fun t : U _⦋1⦌ => f (gen t)) = x from funext hf, hx]
    rfl
  obtain ⟨z,hz⟩ := Bockstein.makeZ (K := R) (j := 1) f hclosed
  have := EMLetters.cmp_iso U (ZMod p)
  let g := BocksteinSpec.back (EMLetters.cmp U) (ZMod p) 1
  have : IsIso g := by unfold g BocksteinSpec.back; infer_instance
  obtain ⟨u,hu⟩ := (ModuleCat.epi_iff_surjective g).mp inferInstance (Bockstein.cl R _ 1 z)
  obtain ⟨v,rfl⟩ := Bockstein.reps (sing.obj (X U)) (ZMod p) 1 u
  let w : (C R (ZMod p)).cycles 1 := Bockstein.pullZ (EMLetters.cmp U) (ZMod p) 1 v
  have hw : Bockstein.cl R _ 1 (w-z) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact (Bockstein.pull_cl (EMLetters.cmp U) v).symm.trans hu
  obtain ⟨q,hq⟩ := (Bockstein.zero_iff (K := R) (A := ZMod p) (i := 0) (j := 1) (by decide) _).mp hw
  let b : Co (X U) 1 (ZMod p) := (valZ _ _ _ v).comp (OddBoundary.coord (X U) 1)
  let c := extendCo (fun s : U _⦋0⦌ => q (gen s)) 0
  refine ⟨b - d c, ?_, ?_⟩
  · have hb : d b = 0 := by
      unfold b d
      erw [LinearMap.comp_assoc, OddBoundary.coord_diff, ← LinearMap.comp_assoc,
        Bockstein.closed v _, LinearMap.zero_comp]
    unfold d at hb ⊢
    erw [LinearMap.sub_comp, hb, LinearMap.comp_assoc,
      P202.SingularChains.boundary_squared, LinearMap.comp_zero, sub_zero]
  · funext s
    change res b s - res (d c) s = x s
    erw [res_d, show res c = _ from res_extend _ _, ← eval_d (n := 0) q s]
    have he := DFunLike.congr_fun hq (gen s)
    change q _ = _ at he
    unfold valZ at he
    rw [map_sub] at he
    change q _ = (valZ R _ 1 w - valZ R _ 1 z) (gen s) at he
    rw [LinearMap.sub_apply,hz,hf,show valZ R _ 1 w = _ from Bockstein.pull_val (EMLetters.cmp U) v,
      LinearMap.comp_apply] at he
    change q ((raw.obj U).d ((0+1 : ℕ) : ℤ) (0 : ℕ) (gen s)) =
      valZ _ _ _ v ((EMLetters.cmp U).f (1 : ℕ) (gen s)) - x s at he
    rw [cmp_gen] at he
    exact (congrArg (fun z => res b s - z) he).trans (sub_sub_cancel (res b s) (x s))

/-- The three faces of a constant two-simplex coincide. The cocycle
equation therefore kills the constant edge. -/
lemma point_vanish (L : BasedSpace.{0}) (a : Co L.space 1 (ZMod p)) (ha : d a = 0) :
    pull (pt L).inclusion a = 0 := by
  let P := pt L
  have : Subsingleton P.sub := ⟨fun x y => Subtype.ext
    ((show x.val = L.point from x.property).trans (show y.val = L.point from y.property).symm)⟩
  have : Subsingleton (Simplex P.sub 1) :=
    (simplexEquiv P.sub 1).injective.subsingleton
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (P202Specs.SingularChains.Chains ℤ P.sub 1)).ext
  intro s
  let t := (TopCat.toSSet.obj P.sub).σ 0 s
  have h := DFunLike.congr_fun ha (Finsupp.single (postSimplex P.inclusion 2 t) 1)
  have e (i : Fin 3) : face i (postSimplex P.inclusion 2 t) = postSimplex P.inclusion 1 s := by
    exact (natural_simplex (TopCat.toSSet.map P.inclusion) (SimplexCategory.δ i) t).trans
        (congrArg (postSimplex P.inclusion 1) (Subsingleton.elim _ _))
  rw [Finsupp.coe_basisSingleOne,RelativeLaws.pull_single, LinearMap.zero_apply]
  unfold d at h
  erw [LinearMap.zero_apply, LinearMap.comp_apply,
    P202.SingularChains.boundary_single ℤ ℤ P.space 1 (postSimplex P.inclusion 2 t) 1] at h
  simpa [e,Fin.sum_univ_succ] using h

lemma lift_coeff (s : Sequence (ZMod p) (ZMod (p^2)) (ZMod p))
    (a : Co (X U) 1 (ZMod p)) (l : U _⦋1⦌ → ZMod (p^2))
    (hl : ∀ t, s.proj (l t) = res a t) :
    ∃ b : Co (X U) 1 (ZMod (p^2)), s.proj.comp b = a ∧ res b = l := by
  classical
  choose g hg using s.surj
  let b := fun t : Simplex (X U) 1 => g (a (Finsupp.single t 1))
  refine ⟨extendCo l b,?_,res_extend l b⟩
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (P202Specs.SingularChains.Chains ℤ (X U) 1)).ext
  intro t
  rw [Finsupp.coe_basisSingleOne,LinearMap.comp_apply]
  by_cases h : ∃ u : U _⦋1⦌, unitS u = t
  · obtain ⟨u,rfl⟩ := h
    change s.proj (res (extendCo l b) u) = _
    rw [res_extend]
    exact hl u
  · unfold extendCo
    rw [Finsupp.linearCombination_single, one_smul, Function.extend_apply' _ _ _ h]
    exact hg _

abbrev A (U : SSet.{0}) := absPair (X U)

lemma abs_co (a : Co (X U) n (ZMod p)) :
    ∃ l : (Chains.integralChains (A U)).X (n : ℤ) →ₗ[ℤ] ZMod p,
      l.comp (relCoord (A U) n) = a := by
  let π := projection sing (A U)
  have : IsIso π := OddBoundary.absIso (X U)
  refine ⟨(a.comp (ordinaryNonnegativeIso ℤ ℤ (X U) n).hom.hom).comp
    ((inv π).f (n : ℤ)).hom, ?_⟩
  apply LinearMap.ext
  intro t
  change a ((ordinaryNonnegativeIso ℤ ℤ (X U) n).hom
    ((π ≫ inv π).f (n : ℤ) ((ordinaryNonnegativeIso ℤ ℤ (X U) n).inv t))) = _
  rw [IsIso.hom_inv_id]
  exact congrArg a (Iso.inv_hom_id_apply (ordinaryNonnegativeIso ℤ ℤ (X U) n) t)

/-- Choose the coefficient lift on singular edges to agree with the given
bar lift. The connecting formula then recovers the carry cocycle exactly. -/
lemma beta_rep [NeZero p] (B : Beta.{0} p) (hB : UniversalHomologySpec.IsBeta B)
    (a : OddEvaluation.Z (A U) p 1)
    (l : U _⦋1⦌ → ZMod (p^2)) (y : U _⦋2⦌ → ZMod p)
    (hl : ∀ t, (l t).val.cast = res (rVal (A U) _ 1 a) t)
    (hy : ∀ t, delta l t = ↑(p * (y t).val)) :
    ∃ b : OddEvaluation.Z (A U) p 2, rClass (A U) _ 2 b =
      B (A U) 1 (rClass (A U) _ 1 a) ∧ res (rVal (A U) _ 2 b) = y := by
  obtain ⟨s,hi,hp,hf⟩ := hB
  obtain ⟨m,hm,em⟩ := lift_coeff s (rVal (A U) _ 1 a) l (fun t => by
    have e := hp (l t).val
    rw [ZMod.natCast_zmod_val] at e
    exact e.trans (hl t))
  obtain ⟨q,hq⟩ := abs_co m
  have he : s.proj.comp q = valZ _ _ _ a := by
    apply LinearMap.ext
    intro z
    obtain ⟨u,rfl⟩ := (RelativeLaws.coordinates (A U) 1).1 z
    exact DFunLike.congr_fun (show (s.proj.comp q).comp (relCoord (A U) 1) =
      rVal (A U) _ 1 a by rw [LinearMap.comp_assoc,hq,hm]) u
  obtain ⟨b,⟨hb,eb⟩,_⟩ := (hf (A U) 1 a).2 q he
  refine ⟨b,eb.symm,?_⟩
  funext t
  apply s.inj
  have e := DFunLike.congr_fun hb (relCoord (A U) 2 (Finsupp.single (unitS t) 1))
  rw [LinearMap.comp_apply,LinearMap.comp_apply,RelativeLaws.coordinate_d (A U) 1] at e
  refine e.trans ?_
  change d (q.comp (relCoord (A U) 1)) (Finsupp.single (unitS t) 1) = _
  rw [hq]
  change res (d m) t = _
  have h := hi (y t).val
  rw [ZMod.natCast_zmod_val] at h
  rw [res_d,em,hy,h]

lemma cup_res (a : Co (X U) n (ZMod p)) (b : Co (X U) 2 (ZMod p))
    (s : U _⦋n+2⦌) :
    res (cup (LinearMap.mul ℤ (ZMod p)) rfl a b) s =
      res a (U.map (front n).op s) * res b (U.map (OddBarCocyclesSpec.back n).op s) := by
  have ef : intervalInclusion 0 n (n+2) (by omega) = front n := by
    ext i
    simp [intervalInclusion,front]
  have e₁ : interval (unitS s) 0 n (by omega) = unitS (U.map (front n).op s) := by
    unfold interval
    rw [ef]
    exact natural_simplex (sSetTopAdj.unit.app U) (front n) s
  have e₂ : interval (unitS s) n 2 (by omega) = unitS (U.map (OddBarCocyclesSpec.back n).op s) :=
    natural_simplex (sSetTopAdj.unit.app U) (OddBarCocyclesSpec.back n) s
  unfold res
  rw [RelativeLaws.cup_single,e₁,e₂]
  rfl

lemma detect {a : Co (X U) (n+1) (ZMod p)}
    (h : ∀ q : U _⦋n⦌ → ZMod p, delta q ≠ res a)
    (z : OddEvaluation.Z (A U) p (n+1)) (hz : rVal _ _ (n+1) z = a) :
    rClass (A U) _ (n+1) z ≠ 0 := by
  intro e
  obtain ⟨q,_,hq⟩ := OrdinaryProducts.zero_primitive (A U) z e
  apply h (res q)
  rw [← res_d, ← hq,hz]

/-- A zero class would restrict to a simplicial coboundary. The two interval
faces identify the restriction of each representative with the given cup power. -/
lemma powers_ne (c : Cups p (A U)) (hc : IsCup c)
    (b : OddEvaluation.Z (A U) p 2) (y : U _⦋2⦌ → ZMod p)
    (hb : res (rVal (A U) _ 2 b) = y)
    (hy : ∀ k (a : U _⦋2*(k+1)-1⦌ → ZMod p), delta a ≠ cupPow y k) (k : ℕ) :
    iterateCup c (rClass (A U) _ 2 b) k ≠ 0 := by
  let v := rClass (A U) _ 2 b
  have aux (j : ℕ) : ∃ z : OddEvaluation.Z (A U) p (2*(j+1)),
      res (rVal (A U) _ (2*(j+1)) z) = cupPow y j ∧
      regrade (Nat.mul_comm _ _) (iterateCup c v j) = rClass (A U) _ (2*(j+1)) z := by
    induction j with
    | zero => exact ⟨b,hb,rfl⟩
    | succ j ih =>
      obtain ⟨z,hz,ez⟩ := ih
      obtain ⟨w,hw,ew⟩ := hc (2*(j+1)) 2 z b
      refine ⟨w,?_,?_⟩
      · funext s
        change res (rVal (A U) _ (2*(j+1)+2) w) s = _
        rw [hw,cup_res,hz,hb]
        rfl
      · have step {m l r : ℕ} (h : m=l) (e : m+2=r) (e' : r=l+2)
            (x : Coh p (A U) m) :
            regrade e' (regrade e (c m 2 x v)) = c l 2 (regrade h x) v := by
          subst l r
          rfl
        rw [iterateCup]
        exact (step (Nat.mul_comm (j+1) 2) (by rw [Nat.succ_mul (j+1)])
          (Nat.mul_comm (j+2) 2) _).trans (by rw [ez]; exact ew.symm)
  obtain ⟨z,hz,ez⟩ := aux k
  have ne : rClass (A U) _ (2*(k+1)) z ≠ 0 := by
    apply detect (n := 2*k+1) (a := rVal (A U) _ (2*(k+1)) z) _ z rfl
    rw [hz]
    exact hy k
  intro h
  change iterateCup c v k = 0 at h
  rw [h,OddPower.regrade_zero] at ez
  exact ne ez.symm

lemma cup_pull {P Q : Pair.{0}} (f : P ⟶ Q) {c : Cups p Q} {c' : Cups p P}
    (hc : IsCup c) (hc' : IsCup c') (m n : ℕ) (x : Coh p Q m) (y : Coh p Q n) :
    hPull f (ZMod p) (m+n) (c m n x y) =
      c' m n (hPull f (ZMod p) m x) (hPull f (ZMod p) n y) := by
  obtain ⟨a,rfl⟩ := RelativeLaws.reps Q _ m x
  obtain ⟨b,rfl⟩ := RelativeLaws.reps Q _ n y
  obtain ⟨z,hz,ez⟩ := hc m n a b
  rw [← ez,RelativeLaws.rClass_pull,RelativeLaws.rClass_pull,RelativeLaws.rClass_pull]
  obtain ⟨w,hw,ew⟩ := hc' m n (cyclesMap (relPull f _) _ a) (cyclesMap (relPull f _) _ b)
  rw [← ew]
  apply congrArg (rClass P _ (m+n))
  apply OddEvaluation.val_inj
  rw [hw,RelativeLaws.rVal_pull,RelativeLaws.rVal_pull,RelativeLaws.rVal_pull,hz,
    RelativeLaws.cup_pull]

lemma iterate_pull {P Q : Pair.{0}} (f : P ⟶ Q) {c : Cups p Q} {c' : Cups p P}
    (hc : IsCup c) (hc' : IsCup c') (x : Coh p Q 2) (k : ℕ) :
    hPull f (ZMod p) _ (iterateCup c x k) =
      iterateCup c' (hPull f (ZMod p) 2 x) k := by
  induction k with
  | zero => rw [iterateCup,iterateCup,OddPower.pull_grade]
  | succ k ih => rw [iterateCup,iterateCup,OddPower.pull_grade,cup_pull f hc hc',ih]

theorem detector : OddCyclicDetectorSpec.detector := by
  intro p hp hodd B hB
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨U,u,x,l,y,hx,_,hl,hy,nx,ny⟩ := OddBarCocycles.exists_model p hp hodd
  let L : BasedSpace.{0} := ⟨X U, simplexEquiv (X U) 0 (unitS u) default⟩
  obtain ⟨a,ha,ea⟩ := lift_one x hx
  obtain ⟨z,hz⟩ := OddEvaluation.make_cycle (Q := pt L) a (point_vanish L a ha) ha
  let f : A U ⟶ pt L := ⟨𝟙 _, by intro t ht; exact False.elim ht⟩
  let w := cyclesMap (relPull f (ZMod p)) (1 : ℤ) z
  have hw : rVal (A U) _ 1 w = a := by
    unfold w
    erw [RelativeLaws.rVal_pull (n := 1) f z,hz]
    change pull (𝟙 (X U)) a = a
    unfold pull chainMap
    rw [CategoryTheory.Functor.map_id]
    rfl
  let v := rClass (pt L) _ 1 z
  have ev : hPull f (ZMod p) 1 v = rClass (A U) _ 1 w := RelativeLaws.rClass_pull f z
  refine ⟨L,v,?_,?_⟩
  · have hn := detect (n := 0) (a := a) (by rw [ea]; exact nx) w hw
    intro e
    rw [e,map_zero] at ev
    exact hn ev.symm
  obtain ⟨b,eb,hb⟩ := beta_rep B hB w l y (by rw [hw,ea]; exact hl) hy
  have eB : hPull f (ZMod p) 2 (B (pt L) 1 v) = rClass (A U) _ 2 b := by
    rw [eb,← ev]
    obtain ⟨s,_,_,hf⟩ := hB
    exact (Bockstein.natural (s := s) (relativeMap sing f) (hf _ 1) (hf _ 1) v).symm
  intro c hc k he
  have h := iterate_pull f hc (OddPower.cups_spec p (A U)) (B (pt L) 1 v) k
  rw [he,map_zero,eB] at h
  exact powers_ne _ (OddPower.cups_spec p (A U)) b y hb ny k h.symm

end IndexGeometry.TOP05.OddCyclicDetector
