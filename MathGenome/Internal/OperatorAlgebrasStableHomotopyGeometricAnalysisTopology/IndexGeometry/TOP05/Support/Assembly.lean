import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Assembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PowerAssembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Configuration
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
set_option linter.style.haveILetI false

noncomputable section
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open JointTopology.Homotopy.HPi.Spec
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.Assembly
open OrthogonalSpec ConfigurationSpec AssemblySpec
universe u

theorem completion : AssemblySpec.completion.{u} := PowerAssembly.completion

open KTheoryFoundations
open private loopMap_weakEquivalence from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBarRealizationComparison

theorem positive_of_comparison (hc : comparison) : AssemblySpec.positive := by
  intro a h ha n hn
  obtain ⟨_,_,_,f,g,_,_,_,_,wf,wg,sq⟩ := hc a h ha n hn
  obtain ⟨b,hb,wb⟩ := PowerAssembly.positive n hn
  let G : TopologyModelSpec.BasedMap (level (n+1)).point (Fixed (n+1)).point :=
    ⟨g.hom,g.point_eq⟩
  have w := (KTheoryFoundations.Topology.whiteheadCompatibility _).mp
    (loopMap_weakEquivalence (A := TopCat.of (level (n+1))) (B := TopCat.of (Fixed (n+1)))
      G ((KTheoryFoundations.Topology.whiteheadCompatibility _).mpr wg))
  let d := adjoint ((restrict ⟨diagram a,h⟩).obj.structureMap n)
  apply P202.Topology.weakHomotopyEquivalence_of_comp d.hom _ w
  have e : (TopologyModelSpec.loopMap G).map.comp d.hom = b.hom.comp f.hom :=
    ContinuousMap.ext fun x => loop_ext fun t => sq b hb x t
  erw [e]
  exact P202.Topology.weakHomotopyEquivalence_comp _ _ wf wb

open JointGeometry.StableModels CategoryTheory CategoryTheory.Limits
open private basedPiMap_bijective_of_weakEquivalence from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

theorem vanish (E : Spectrum.{0})
    (hw : ∀ n, 0 < n → weakEquivalence (adjoint (E.structureMap n)).hom)
    (hc : ∀ n, 0 < n → Subsingleton (ZerothHomotopy (E.stage n)))
    (d n : ℕ) (h : d < n) :
    Subsingleton (HomotopyGroup.Pi d (E.stage n) (E.stage n).point) := by
  induction d generalizing n with
  | zero =>
    letI := hc n h
    exact HomotopyGroup.pi0EquivZerothHomotopy.injective.subsingleton
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      letI := ih n (by omega)
      let e := (Equiv.ofBijective (basedPiMap (adjoint (E.structureMap n)) d)
        (basedPiMap_bijective_of_weakEquivalence _ (hw n (by omega)) d)).trans
          (JointGeometry.CWReplacement.loopPiEquiv _ d)
      exact e.symm.injective.subsingleton

theorem stable_vanish (E : Spectrum.{0})
    (hw : ∀ n, 0 < n → weakEquivalence (adjoint (E.structureMap n)).hom)
    (hc : ∀ n, 0 < n → Subsingleton (ZerothHomotopy (E.stage n)))
    (j : ℤ) (hj : j < 0) : Subsingleton (stablePi E j) := by
  let D := stablePiDiagram E j
  have hs (n : ℕ) : Subsingleton (D.obj n) := by
    letI := vanish E hw hc (excessDegree j + n + 2) (tailStart j + n)
      (by unfold excessDegree tailStart; omega)
    change Subsingleton (Additive (HomotopyGroup.Pi (excessDegree j + n + 2)
      (E.stage (tailStart j + n)) (E.stage (tailStart j + n)).point))
    infer_instance
  have e : 𝟙 (colimit D) = (0 : colimit D ⟶ colimit D) := by
    apply colimit.hom_ext
    intro n
    rw [Category.comp_id, Limits.comp_zero]
    ext x
    rw [Subsingleton.elim x 0]
    simp
  have z (x : ↥(colimit D)) : x = 0 := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e) x
  exact ⟨fun x y => (z x).trans (z y).symm⟩

theorem connective_of_comparison (hc : comparison) : AssemblySpec.connective := by
  intro a h ha j hj
  refine stable_vanish _ (positive_of_comparison hc a h ha) ?_ j hj
  intro n hn
  obtain ⟨_,_,_,f,_,_,_,_,_,wf,_⟩ := hc a h ha n hn
  cases n with
  | zero => omega
  | succ n =>
    letI : PathConnectedSpace (Fixed (n+1)) := PowerAssembly.connected_positive n
    exact wf.1.injective.subsingleton

open PowerSpec (sphere)
variable {n : ℕ}

def timeOf (r : ℝ) : I :=
  let y := orderIsoIooNegOneOne ℝ r
  ⟨(y.val+1)/2, by constructor <;> linarith [y.property.1,y.property.2]⟩

theorem circle_time (r : ℝ) : circle n (timeOf r) = OnePoint.some (standard n r) := by
  have e : 2 * (timeOf r).val - 1 = (orderIsoIooNegOneOne ℝ r).val := by
    simp only [timeOf]; ring
  unfold circle
  simp only [e, dite_eq_left (orderIsoIooNegOneOne ℝ r).property]
  simp

def tailV (v : V (n+1)) : V n := WithLp.toLp 2 (fun i => v i.succ)

theorem firstV (r : ℝ) (x : V n) : ((standard n r).vec + inclusion n x) 0 = r := by
  simp [standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner,EuclideanSpace.single]

theorem tail_add (r : ℝ) (x : V n) : tailV ((standard n r).vec + inclusion n x) = x := by
  ext i
  simp [tailV,standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner,EuclideanSpace.single]

theorem cons_tail (v : V (n+1)) : (standard n (v 0)).vec + inclusion n (tailV v) = v := by
  ext i
  cases i using Fin.cases
  · exact firstV _ _
  · simp [tailV,standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner,EuclideanSpace.single]

def chart (s : OnePoint (V n) ≃ₜ sphere n) : OnePoint (V (n+1)) → sphere (n+1)
  | .infty => (sphere (n+1)).point
  | .some y => suspMk (sphere n) (timeOf (y 0)) (s (OnePoint.some (tailV y)))

theorem chart_act (s : OnePoint (V n) ≃ₜ sphere n) (hs : s ∞ = (sphere n).point)
    (r : I) (x : OnePoint (V n)) :
    chart s (Configuration.sphereAct (circle n r) x) = suspMk (sphere n) r (s x) := by
  unfold circle
  split
  next h =>
    rw [Configuration.sphereAct_some]
    cases x using OnePoint.rec with
    | infty => exact (suspMk_eq_point (Or.inr (Or.inr hs))).symm
    | coe x =>
      let u := (orderIsoIooNegOneOne ℝ).symm ⟨2 * r.val - 1,h⟩
      have e : timeOf u = r := by
        apply Subtype.ext
        simp only [timeOf,u,OrderIso.apply_symm_apply]
        ring
      change suspMk _ (timeOf (((standard n u).vec + inclusion n x) 0))
        (s (OnePoint.some (tailV ((standard n u).vec + inclusion n x)))) = _
      rw [firstV, tail_add,e]
  next h =>
    have he : r = 0 ∨ r = 1 := by
      by_cases hz : r.val = 0
      · exact .inl (Subtype.ext hz)
      right
      apply Subtype.ext
      change r.val = 1
      by_contra h1
      exact h ⟨by linarith [lt_of_le_of_ne r.property.1 (Ne.symm hz)],
        by linarith [lt_of_le_of_ne r.property.2 h1]⟩
    exact (suspMk_eq_point (he.imp_right Or.inl)).symm

theorem chart_homeo (s : OnePoint (V n) ≃ₜ sphere n) (hs : s ∞ = (sphere n).point) :
    ∃ t : OnePoint (V (n+1)) ≃ₜ sphere (n+1), ∀ y, t y = chart s y := by
  let f : BasedMap (suspension (sphere n)) (based (OnePoint (V (n+1))) ∞) :=
    suspDesc ⟨fun p => Configuration.sphereAct (circle n p.1) (s.symm p.2),
      Configuration.sphereAct_cont.comp (((continuous_circle n).comp continuous_fst).prodMk
        (s.symm.continuous.comp continuous_snd))⟩ (by
          rintro ⟨r,x⟩ (hr|hr|hx)
          · change r = 0 at hr
            subst r
            change Configuration.sphereAct (circle n 0) (s.symm x) = ∞
            rw [show circle n 0 = ∞ by simp [circle]]
            rfl
          · change r = 1 at hr
            subst r
            change Configuration.sphereAct (circle n 1) (s.symm x) = ∞
            rw [show circle n 1 = ∞ by norm_num [circle]]
            rfl
          · change x = _ at hx
            subst x
            change Configuration.sphereAct (circle n r) (s.symm (sphere n).point) = ∞
            rw [← hs, s.symm_apply_apply]
            cases circle n r <;> rfl)
  let e : sphere (n+1) ≃ OnePoint (V (n+1)) := {
    toFun := f
    invFun := chart s
    left_inv := by
      intro y
      obtain ⟨⟨r,x⟩,rfl⟩ := Quot.exists_rep
        (show Quot (collapseRel fun p : I × sphere n =>
          p.1 = 0 ∨ p.1 = 1 ∨ p.2 = (sphere n).point) from y)
      exact (chart_act s hs r (s.symm x)).trans (congrArg (suspMk _ r) (s.apply_symm_apply x))
    right_inv := by
      intro y
      cases y using OnePoint.rec with
      | infty => exact f.point_eq
      | coe y =>
        change Configuration.sphereAct (circle n (timeOf (y 0)))
          (s.symm (s (OnePoint.some (tailV y)))) = OnePoint.some y
        rw [circle_time,s.symm_apply_apply,Configuration.sphereAct_some]
        exact congrArg OnePoint.some (cons_tail y) }
  letI : CompactSpace (sphere (n+1)) := (PowerSlot.spheres (n+1)).1
  exact ⟨(@Continuous.homeoOfEquivCompactToT2 _ _ _ _ (PowerSlot.spheres (n+1)).1 (inferInstanceAs (T2Space (OnePoint (V (n+1))))) e f.hom.continuous).symm,fun _ => rfl⟩

theorem sphere_chart (n : ℕ) : ∃ s : OnePoint (V n) ≃ₜ sphere n, s ∞ = (sphere n).point := by
  induction n with
  | zero =>
    let e : Bool ≃ OnePoint (V 0) := {
      toFun := fun b => if b then OnePoint.some 0 else ∞
      invFun := fun x => x.isSome
      left_inv := by intro b; cases b <;> rfl
      right_inv := by
        intro x
        cases x using OnePoint.rec with
        | infty => rfl
        | coe x => rw [Subsingleton.elim x 0]; rfl }
    exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := e) continuous_of_discreteTopology).symm,rfl⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := chart_homeo s hs
    exact ⟨t,ht ∞⟩

open scoped ComplexConjugate
open PowerAssembly (Bdd dot)
open MvPolynomial

def factor (d : Exps n) : ℂ := (Real.sqrt (∏ j, (Nat.factorial (d j) : ℝ)) : ℂ)

theorem factor_sq (d : Exps n) : factor d * factor d = ConfigurationSpec.weight d := by
  unfold factor ConfigurationSpec.weight
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  simp

theorem factor_ne (d : Exps n) : factor d ≠ 0 := by
  intro h
  have he := factor_sq d
  rw [h,zero_mul] at he
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d i)))) he.symm

variable (e : ℕ ≃ Exps n)

theorem coord (p : Sym n) (i : ℕ) : coords e p i = p.coeff (e i) * factor (e i) := rfl

theorem inj_coord : Function.Injective (coords e) := by
  intro p q h
  apply MvPolynomial.ext
  intro d
  obtain ⟨i,rfl⟩ := e.surjective d
  exact mul_right_cancel₀ (factor_ne (e i)) (congrFun h i)

theorem dot_coord (p q : Sym n) (N : ℕ) (h : Bdd N (coords e p)) :
    dot N (coords e p) (coords e q) = herm p q := by
  rw [Configuration.herm_extend p q ((Finset.range N).image e) (by
    intro d hd
    obtain ⟨i,rfl⟩ := e.surjective d
    apply Finset.mem_image.mpr
    refine ⟨i,Finset.mem_range.mpr ?_,rfl⟩
    by_contra! hh
    exact mul_ne_zero (mem_support_iff.mp hd) (factor_ne _) (h i hh)),
    Finset.sum_image e.injective.injOn]
  apply Finset.sum_congr rfl
  intro i _
  rw [coord,coord,map_mul,← factor_sq]
  have hc : conj (factor (e i)) = factor (e i) := Complex.conj_ofReal _
  rw [hc]
  ring

def decode (N : ℕ) (v : PowerSpec.Vec) : Sym n :=
  ∑ i ∈ Finset.range N, monomial (e i) (v i / factor (e i))

theorem decode_coord {N : ℕ} {v : PowerSpec.Vec} (hv : Bdd N v) :
    coords e (decode e N v) = v := by
  funext i
  rw [coord,decode,coeff_sum,Finset.sum_eq_single i]
  · simp [coeff_monomial,factor_ne]
  · intro j _ h
    simp [coeff_monomial,h]
  · intro hi
    simp [hv i (by simpa using hi)]

variable (s : OnePoint (V n) ≃ₜ sphere n) (hs : s ∞ = (sphere n).point)
open PowerSpec (Stage)
open private stageTop intoStage from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PowerAssembly

def size (S : Finset (Exps n)) := S.sup e.symm + 1

theorem bounded {p : Sym n} {S : Finset (Exps n)} (h : p.support ⊆ S) :
    Bdd (size e S) (coords e p) := by
  intro i hi
  rw [coord,notMem_support_iff.mp ?_,zero_mul]
  intro hm
  have hl := Finset.le_sup (f := e.symm) (h hm)
  rw [e.symm_apply_apply] at hl
  exact Nat.not_lt_of_ge hi (Nat.lt_succ_of_le hl)

def encodeStage {k S} (a : Frame n k S) : Stage (sphere n) k (size e S) :=
  ⟨s ∘ a.label,fun i => coords e (a.vec i),fun i => bounded e (a.bound i),
    fun i j => (dot_coord e _ _ _ (bounded e (a.bound i))).trans (a.orth i j)⟩

set_option synthInstance.maxHeartbeats 200000 in
theorem encodeStage_cont (k S) : Continuous (@encodeStage n e s k S) := by
  let H : OnePoint (V n) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [V])
  have : FirstCountableTopology (OnePoint (V n)) := H.isInducing.firstCountableTopology
  have : FirstCountableTopology (Frame n k S) :=
    (show Topology.IsInducing (fun a : Frame n k S =>
      (a.label, fun j (d : S) => (a.vec j).coeff d.val)) from ⟨rfl⟩).firstCountableTopology
  apply @intoStage _ _ _ (stageTop (sphere n) k (size e S)) _
  apply continuous_induced_rng.mpr
  refine (continuous_pi fun i => s.continuous.comp (Configuration.frame_label i)).prodMk ?_
  apply continuous_induced_rng.mpr
  exact continuous_pi fun i => continuous_pi fun j =>
    (Configuration.frame_coeff i (e j)).mul continuous_const

def encodeRaw (a : Raw n) : PowerSpec.Raw (sphere n) :=
  ⟨a.1,_,encodeStage e s a.2.2⟩

include hs in
theorem power_ext {c d : PowerSpec.Config (sphere n)}
    (h : ∀ x : V n, PowerSpec.atLabel c (s (OnePoint.some x)) =
      PowerSpec.atLabel d (s (OnePoint.some x))) : c = d := by
  apply PowerAssembly.at_injective
  funext y
  obtain ⟨v,rfl⟩ := s.surjective y
  cases v using OnePoint.rec with
  | infty => rw [hs,PowerAssembly.at_point,PowerAssembly.at_point]
  | coe x => exact h x

include hs in
theorem fiber_encode (a : Raw n) (x : V n) :
    PowerSpec.fiber (encodeRaw e s a) (s (OnePoint.some x)) =
      (fiber a x).map (coords e) := by
  unfold PowerSpec.fiber fiber
  rw [Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨i,_,hi,rfl⟩
    exact ⟨_,⟨i,s.injective hi,rfl⟩,rfl⟩
  · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i,by rw [← hs]; exact s.injective.ne (by simp),congrArg s hi,rfl⟩

def encode (hs : s ∞ = (sphere n).point) : Config n → PowerSpec.Config (sphere n) :=
  Quotient.lift (fun a => PowerSpec.proj _ (encodeRaw e s a)) (by
    intro a b h
    apply power_ext s hs
    intro x
    change PowerSpec.fiber (encodeRaw e s a) _ = PowerSpec.fiber (encodeRaw e s b) _
    rw [fiber_encode e s hs,fiber_encode e s hs,show fiber a = fiber b from h])

theorem at_encode (c : Config n) (x : V n) :
    PowerSpec.atLabel (encode e s hs c) (s (OnePoint.some x)) =
      (atLabel c x).map (coords e) := by
  induction c using Quotient.inductionOn with
  | _ a => exact fiber_encode e s hs a x

theorem encode_cont : Continuous (encode e s hs) := by
  apply (isQuotientMap_quotient_mk' (s := rel n)).continuous_iff.mpr
  change Continuous (fun a => PowerSpec.proj _ (encodeRaw e s a))
  apply continuous_quotient_mk'.comp
  apply continuous_sigma
  intro k
  apply continuous_sigma
  intro S
  exact continuous_sigmaMk.comp (continuous_sigmaMk.comp (encodeStage_cont e s k S))

theorem encode_inj : Function.Injective (encode e s hs) := by
  intro c d h
  apply Configuration.config_ext
  funext x
  apply Submodule.map_injective_of_injective (inj_coord e)
  rw [← at_encode e s hs,h,at_encode]

theorem dec_orth {k N} (a : Stage (sphere n) k N) (i j : Fin k) :
    herm (decode e N (a.frame.vec i)) (decode e N (a.frame.vec j)) =
      if i = j then 1 else 0 := by
  rw [← dot_coord e _ _ N (by rw [decode_coord e (a.frame.bound i)]; exact a.frame.bound i),
    decode_coord e (a.frame.bound i), decode_coord e (a.frame.bound j)]
  exact a.frame.orth i j

def backward (a : PowerSpec.Raw (sphere n)) : Raw n :=
  Configuration.assemble (s.symm ∘ a.2.2.label)
    (fun i => decode e a.2.1 (a.2.2.frame.vec i)) (dec_orth e a.2.2)

theorem encode_backward (a : PowerSpec.Raw (sphere n)) :
    encode e s hs (project (backward e s a)) = PowerSpec.proj _ a := by
  change PowerSpec.proj _ (encodeRaw e s (backward e s a)) = _
  apply Quotient.sound
  change PowerSpec.fiber _ = PowerSpec.fiber _
  funext x
  unfold PowerSpec.fiber
  congr 1
  ext v
  simp only [encodeRaw,encodeStage,backward,Configuration.assemble,Function.comp_apply,
    Homeomorph.apply_symm_apply,decode_coord e (a.2.2.frame.bound _)]

theorem backward_cont : Continuous (fun a => project (backward e s a)) := by
  apply continuous_sigma
  intro k
  apply continuous_sigma
  intro N
  refine Configuration.continuous_raw k (fun a : Stage (sphere n) k N => s.symm ∘ a.label)
    (fun a i => decode e N (a.frame.vec i))
    (fun i => s.symm.continuous.comp ((continuous_apply i).comp PowerAssembly.label_cont))
    ?_ (dec_orth e) (fun _ => rfl)
  intro i
  constructor
  · refine ⟨(Finset.range N).image e,fun a d hd => ?_⟩
    by_contra h
    apply mem_support_iff.mp hd
    rw [decode,coeff_sum]
    exact Finset.sum_eq_zero fun j hj => by
      rw [coeff_monomial,ite_eq_right (fun he => h (Finset.mem_image.mpr ⟨j,hj,he⟩))]
  · intro d
    simp only [decode,coeff_sum,coeff_monomial]
    apply continuous_finsetSum
    intro j _
    split
    · exact ((continuous_apply j).comp (PowerAssembly.frame_vec_cont i)).div_const _
    · exact continuous_const

def homeo (hs : s ∞ = (sphere n).point) : Config n ≃ₜ PowerSpec.Config (sphere n) where
  toFun := encode e s hs
  invFun := Quotient.lift (fun a => project (backward e s a)) (by
    intro a b h
    apply encode_inj e s hs
    rw [encode_backward,encode_backward]
    exact Quotient.sound h)
  left_inv := by
    intro c
    induction c using Quotient.inductionOn with
    | _ a => exact encode_inj e s hs (encode_backward e s hs (encodeRaw e s a))
  right_inv := by
    intro c
    induction c using Quotient.inductionOn with
    | _ a => exact encode_backward e s hs a
  continuous_toFun := encode_cont e s hs
  continuous_invFun := (isQuotientMap_quotient_mk'
    (s := Setoid.ker (@PowerSpec.fiber (sphere n)))).continuous_iff.mpr (backward_cont e s)

def raiseExp (d : Exps n) : Exps (n+1) := d.mapDomain Fin.succ

theorem raise_zero (d : Exps n) : raiseExp d 0 = 0 :=
  Finsupp.mapDomain_of_notMem_image_support (by simp)

theorem factor_raise (d : Exps n) : factor (raiseExp d) = factor d := by
  simp [factor,Fin.prod_univ_succ,raise_zero,show ∀ i, raiseExp d (Fin.succ i) = d i from
    Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n) d]

theorem push_raise (p : Sym n) :
    push (OrthogonalSpec.inclusion n) p = rename Fin.succ p := by
  suffices push (OrthogonalSpec.inclusion n) = (rename Fin.succ : Sym n →ₐ[ℂ] Sym (n+1)) by
    rw [this]
  ext i : 1
  rw [Configuration.push_var,rename_X,← Configuration.form_single]
  apply congrArg Configuration.linearForm
  ext j
  cases j using Fin.cases <;>
    simp [OrthogonalSpec.inclusion,LinearMap.isometryOfInner,EuclideanSpace.single,PiLp.single_apply,Pi.single_apply]

theorem enumerate (hn : 0 < n) : Nonempty (ℕ ≃ Exps n) := by
  let i : Fin n := ⟨0,hn⟩
  have : Infinite (Exps n) := Infinite.of_injective (fun k : ℕ => Finsupp.single i k)
    (by intro k l h; simpa using congrArg (fun d : Exps n => d i) h)
  exact nonempty_equiv_of_countable

theorem larger : ∃ E : ℕ ≃ Exps (n+1),
    (coords E).comp (push (OrthogonalSpec.inclusion n)).toLinearMap =
      (PowerSpec.block 0).comp (coords e) := by
  classical
  let U := Set.range (@raiseExp n)
  let g : ℕ → (Uᶜ : Set (Exps (n+1))) := fun k =>
    ⟨Finsupp.single 0 (k+1),by
      rintro ⟨d,hd⟩
      have he := raise_zero d
      rw [hd,Finsupp.single_eq_same] at he
      omega⟩
  have : Infinite (Uᶜ : Set (Exps (n+1))) := Infinite.of_injective g (by
    intro i j h
    simpa [g] using congrArg (fun x => x.val 0) h)
  obtain ⟨o⟩ : Nonempty (ℕ ≃ (Uᶜ : Set (Exps (n+1)))) := nonempty_equiv_of_countable
  let r : Exps n ≃ U := Equiv.ofInjective raiseExp
    (Finsupp.mapDomain_injective (Fin.succ_injective n))
  let E := Equiv.natSumNatEquivNat.symm.trans
    ((Equiv.sumCongr (e.trans r) o).trans (Equiv.Set.sumCompl U))
  refine ⟨E,?_⟩
  apply LinearMap.ext
  intro p
  funext i
  change coords E (push (OrthogonalSpec.inclusion n) p) i =
    if i % 2 = 0 then coords e p (i / 2) else 0
  rw [coord,push_raise]
  obtain ⟨j,rfl⟩ := Equiv.natSumNatEquivNat.surjective i
  have he : E (Equiv.natSumNatEquivNat j) =
      (Equiv.Set.sumCompl U) ((Equiv.sumCongr (e.trans r) o) j) := by
    unfold E
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  rw [he]
  cases j with
  | inl i =>
    change (rename Fin.succ p).coeff (raiseExp (e i)) * factor (raiseExp (e i)) =
      if 2*i % 2 = 0 then coords e p (2*i/2) else 0
    rw [factor_raise,raiseExp,coeff_rename_mapDomain _ (Fin.succ_injective n)]
    simp [coord]
  | inr i =>
    change (rename Fin.succ p).coeff (o i).val * factor (o i).val =
      if (2*i+1) % 2 = 0 then coords e p ((2*i+1)/2) else 0
    rw [coeff_rename_eq_zero _ _ _ (fun d h => ((o i).property ⟨d,h⟩).elim),
      zero_mul,ite_eq_right (by omega)]

def identify (hs : s ∞ = (sphere n).point) : BasedMap (level n) (Fixed n) where
  hom := ⟨encode e s hs,encode_cont e s hs⟩
  point_eq := by
    apply power_ext s hs
    intro x
    change PowerSpec.atLabel (encode e s hs (empty n)) _ =
      PowerSpec.atLabel (PowerSpec.empty (sphere n)) _
    rw [at_encode,PowerAssembly.at_empty]
    have h : atLabel (empty n) x = ⊥ := by
      change fiber _ x = ⊥
      simp [fiber]
    rw [h,Submodule.map_bot]

def smaller (hs : s ∞ = (sphere n).point) : BasedMap (level n) (Fixed n) where
  hom := PowerAssembly.evenMap (X := sphere n) (identify e s hs).hom
  point_eq := by
    change PowerAssembly.turn.run 0 ((identify e s hs) (level n).point) = _
    rw [(identify e s hs).point_eq]
    apply PowerAssembly.at_injective (X := sphere n)
    funext x
    change PowerSpec.atLabel (PowerAssembly.turn.run 0 (PowerSpec.empty (sphere n))) x =
      PowerSpec.atLabel (PowerSpec.empty (sphere n)) x
    rw [PowerAssembly.turn_zero,PowerAssembly.at_empty,Submodule.map_bot]

theorem at_smaller (c : Config n) (x : V n) :
    PowerSpec.atLabel (X := sphere n) (smaller e s hs c) (s (OnePoint.some x)) =
      (atLabel c x).map ((PowerSpec.block 0).comp (coords e)) := by
  change PowerSpec.atLabel (PowerAssembly.turn.run 0 (encode e s hs c)) _ = _
  rw [PowerAssembly.turn_zero,at_encode,Submodule.map_comp]

theorem natural (E : ℕ ≃ Exps (n+1))
    (hE : (coords E).comp (push (OrthogonalSpec.inclusion n)).toLinearMap =
      (PowerSpec.block 0).comp (coords e))
    (t : OnePoint (V (n+1)) ≃ₜ sphere (n+1)) (ht : ∀ y, t y = chart s y)
    (a : ConfigurationSpec.Action) (h : IsSpectrum (diagram a)) (ha : Models a)
    (b : PowerSpec.Assembly (sphere n)) (hb : PowerSpec.IsAssembly b)
    (c : Config n) (r : I) :
    identify E t (ht ∞) (a (circle n r) c) = asPath (b (smaller e s hs c)) r := by
  have H (x : OnePoint (V n)) :
      t (Configuration.sphereAct (circle n r) x) = suspMk (sphere n) r (s x) :=
    (ht _).trans (chart_act s hs r x)
  induction c using Quotient.inductionOn with
  | _ u =>
    let A := PowerAssembly.turn.raw 0 (encodeRaw e s u)
    change identify E t (ht ∞) (a (circle n r) (project u)) =
      asPath (b (PowerSpec.proj _ A)) r
    rw [hb]
    cases hj : circle n r using OnePoint.rec with
    | infty =>
      have he : a (∞ : J n (n+1)) (project u) = (level (n+1)).point :=
        h.infinity _ _ _
      rw [he,(identify E t (ht ∞)).point_eq]
      have hy (i : Fin u.1) : suspMk (sphere n) r (s (u.2.2.label i)) =
          (sphere (n+1)).point := by
        rw [← H,hj,ht]; rfl
      apply PowerAssembly.at_injective (X := sphere (n+1))
      funext y
      rw [show (Fixed (n+1)).point = PowerSpec.empty (sphere (n+1)) from rfl,
        PowerAssembly.at_empty]
      symm
      change PowerSpec.fiber (PowerSpec.relabel (Y := suspension (sphere n))
        (suspMk (sphere n) r) A) y = ⊥
      apply bot_unique
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hn,hi,_⟩
      exact (hn (hi.symm.trans (hy i))).elim
    | coe p =>
      have he : a (OnePoint.some p) (project u) = project (Configuration.move p u) :=
        Configuration.config_ext ((ha _ _ p _).trans (Configuration.move_fiber p u).symm)
      rw [he]
      have hl (x : OnePoint (V n)) :
          t (translate p x) = suspMk (sphere n) r (s x) := by
        rw [← H,hj,Configuration.sphereAct_some]
      have hp : p.emb = OrthogonalSpec.inclusion n := by
        unfold circle at hj
        split at hj
        · cases hj; rfl
        · contradiction
      have hv (x : Sym n) : coords E (push p.emb x) =
          PowerAssembly.mix 0 (coords e x) := by
        rw [hp]
        exact (DFunLike.congr_fun hE x).trans (by simp [PowerAssembly.mix])
      change PowerSpec.proj _ (encodeRaw E t (Configuration.move p u)) = _
      apply Quotient.sound
      change PowerSpec.fiber _ = PowerSpec.fiber _
      funext y
      unfold PowerSpec.fiber
      congr 1
      ext v
      simp only [encodeRaw,encodeStage,Configuration.move,Configuration.assemble,
        PowerSpec.relabel,A,PowerAssembly.Motion.raw,PowerAssembly.turn,Function.comp_apply,hl,hv]

theorem comparison : AssemblySpec.comparison := by
  intro a h ha n hn
  obtain ⟨e⟩ := enumerate hn
  obtain ⟨E,hE⟩ := larger e
  obtain ⟨s,hs⟩ := sphere_chart n
  obtain ⟨t,ht⟩ := chart_homeo s hs
  have w : weakEquivalence (identify e s hs).hom :=
    P202.Topology.homeomorph_weakHomotopyEquivalence (homeo e s hs)
  refine ⟨E,s,t,smaller e s hs,identify E t (ht ∞),hs,ht ∞,?_,at_encode E t (ht ∞),
    ?_,P202.Topology.homeomorph_weakHomotopyEquivalence (homeo E t (ht ∞)),
    natural e s hs E hE t ht a h ha⟩
  · intro c x
    rw [hE]
    exact at_smaller e s hs c x
  · exact (P202.Topology.weakHomotopyEquivalence_homotopic_iff
      (PowerAssembly.even_hom (X := sphere n) (identify e s hs).hom)).mp w

theorem positive : AssemblySpec.positive := positive_of_comparison comparison

theorem connective : AssemblySpec.connective := connective_of_comparison comparison

theorem ku_positive (n : ℕ) (hn : 0 < n) :
    weakEquivalence (adjoint ((restrict Configuration.ku).obj.structureMap n)).hom :=
  positive Configuration.act Configuration.valid (fun _ _ => Configuration.act_formula) n hn

theorem ku_connective (j : ℤ) (hj : j < 0) :
    Subsingleton (Sequential.stableGroup (restrict Configuration.ku) j) :=
  connective Configuration.act Configuration.valid (fun _ _ => Configuration.act_formula) j hj

end IndexGeometry.TOP05.Assembly
