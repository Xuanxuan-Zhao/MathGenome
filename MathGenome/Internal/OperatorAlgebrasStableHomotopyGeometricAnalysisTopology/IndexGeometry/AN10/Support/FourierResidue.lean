import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FourierResidue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.DiagonalResidue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TorusFourier
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.FourierResidue
open Torus StarRegion DiagonalResidue LogIdeal.Spec MeasureTheory UnitAddTorus Filter Topology
open private shift from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TorusFourier
set_option maxHeartbeats 800000
variable {d : ℕ} {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [Nontrivial V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def perm (e : Equiv.Perm (Freq d)) : Seq d V →ₗᵢ[ℂ] Seq d V where
  toFun x := ⟨fun j => x (e j), (memℓp_gen_iff (by norm_num)).2
    (e.summable_iff.mpr ((memℓp_gen_iff (by norm_num)).1 x.property))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by norm_num),lp.norm_eq_tsum_rpow (by norm_num) x]
    exact congrArg (fun t : ℝ => t ^ (1 / (2 : ENNReal).toReal))
      (e.tsum_eq (fun j => ‖x j‖ ^ (2 : ENNReal).toReal))

variable [NeZero d] (U : H ≃ₗᵢ[ℂ] Seq d V)

lemma makeMode (l : Freq d) (b : C(S d,V →L[ℂ] V)) :
    ∃ B : H →L[ℂ] H, ‖B‖ ≤ ‖b‖ ∧
      ∀ x j, U (B x) j = angular b (j-l) (U x (j-l)) := by
  have bound (k) : ‖angular b k‖ ≤ ‖b‖ := by
    unfold angular
    split
    · rw [norm_zero]; exact norm_nonneg b
    · exact b.norm_coe_le_norm _
  let A := liftBlocks U (angular b) (norm_nonneg b) bound
  have n : ‖A‖ ≤ ‖b‖ := coord_bound U _ (norm_nonneg b) fun x k => by
    unfold A
    rw [lift_apply]
    exact (angular b k).le_of_opNorm_le (bound k) _
  let P := U.symm.toLinearIsometry.comp ((perm (Equiv.subRight l)).comp U.toLinearIsometry)
  refine ⟨P.toContinuousLinearMap.comp A, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b)
    intro x
    change ‖P (A x)‖ ≤ _
    rw [P.norm_map]
    exact A.le_of_opNorm_le n _
  intro x j
  change U (U.symm (perm (Equiv.subRight l) (U (A x)))) j = _
  rw [U.apply_symm_apply]
  exact lift_apply U _ _ bound x (j-l)

lemma kill (l : Freq d) (hl : l ≠ 0) (b : C(S d,V →L[ℂ] V))
    (A : H →L[ℂ] H) (m : MemLogIdeal A)
    (act : ∀ x j, U (A x) j = block b (j-l) (U x (j-l)))
    {om F} (w : TraceLaws om F) : F A = 0 := by
  obtain ⟨h,_,hh⟩ := shift l hl
  let z := project h
  have hz : mFourier (-l) z = -1 := by
    simpa [z,mFourier,fourier_eval_zero] using hh 0
  have ex (g : Freq d → Freq d) :
      ∃ P : H →L[ℂ] H, ∀ x j, U (P x) j = mFourier (g j) z • U x j := by
    let C := fun j => mFourier (g j) z • ContinuousLinearMap.id ℂ V
    have bd (j) : ‖C j‖ ≤ 1 := by
      simp only [C,norm_smul,ContinuousLinearMap.norm_id, mul_one]
      exact ((mFourier (g j)).norm_coe_le_norm z).trans mFourier_norm.le
    exact ⟨liftBlocks U C zero_le_one bd, fun x j => lift_apply U C _ bd x j⟩
  obtain ⟨P,p⟩ := ex (fun j => j)
  obtain ⟨R,r⟩ := ex (fun j => -j)
  have idp : P * R = 1 := by
    apply extU U
    intro x j
    change U (P (R x)) j = U x j
    rw [p,r,smul_smul,← mFourier_add,add_neg_cancel,mFourier_zero,ContinuousMap.one_apply,one_smul]
  have eq : R * (A * P) = (-1 : ℂ) • A := by
    apply extU U
    intro x j
    change U (R (A (P x))) j = U ((-1 : ℂ) • A x) j
    rw [r,act,p,map_smul,smul_smul,← mFourier_add, show -j + (j-l) = -l by abel,hz,
      map_smul,lp.coeFn_smul,Pi.smul_apply,act]
  have e := w.2.2.2.1 (A*P) R (Dixmier.mulMem m P).1
  rw [mul_assoc,idp,mul_one,eq,w.2.2.1 _ _ m] at e
  linear_combination (norm := ring) (1/2 : ℂ) * e

lemma seriesTrace [Nontrivial H] {ι : Type} (i : ι) (D : H →L[ℂ] H) (m : MemLogIdeal D)
    (B : ι → H →L[ℂ] H) (L : H →L[ℂ] H) (h : HasSum B L)
    {om F} (w : TraceLaws om F) (bd : ∀ A, MemLogIdeal A → ‖F A‖ ≤ 4 * logNorm A)
    (hz : ∀ j, j ≠ i → F (B j * D) = 0) :
    F (L * D) = F (B i * D) := by
  classical
  let R := fun s : Finset ι => L - ∑ j ∈ s, B j
  have ht : Tendsto R atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := L)).sub
      (show Tendsto (fun s : Finset ι => ∑ j ∈ s, B j) atTop (𝓝 L) from h)
  -- The common radial factor controls the supremum over all Ky Fan sums.
  have idealLimit : Tendsto (fun s => logNorm (R s * D)) atTop (𝓝 0) := by
    apply squeeze_zero _ (fun s => normProduct D (R s) m)
    · simpa using ht.norm.mul_const (logNorm D)
    · intro s
      have hn := (norm_nonneg _).trans (bd _ (Dixmier.mulMem m (R s)).2)
      exact nonneg_of_mul_nonneg_right hn (by norm_num : (0:ℝ) < 4)
  have lim : Tendsto (fun s => ‖F (R s * D)‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) (fun s => bd _ (Dixmier.mulMem m (R s)).2)
    simpa using idealLimit.const_mul 4
  have ev : (fun s => ‖F (R s * D)‖) =ᶠ[atTop] fun _ => ‖F (L*D) - F (B i * D)‖ := by
    filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hi
    have hi : i ∈ s := hi (Finset.mem_singleton_self _)
    have e := w.2.1 _ _ (Dixmier.mulMem m (R s)).2 (Dixmier.mulMem m (∑ j ∈ s, B j)).2
    rw [← add_mul, show R s + ∑ j ∈ s, B j = L from sub_add_cancel ..,
      Finset.sum_mul,sumTrace w (fun j => B j * D) (fun j => (Dixmier.mulMem m (B j)).2),
      Finset.sum_eq_single_of_mem i hi (fun j _ hj => hz j hj)] at e
    rw [e,add_sub_cancel_right]
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds (lim.congr' ev)))

def traceMap (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] : (V →L[ℂ] V) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun A : V →L[ℂ] V => LinearMap.trace ℂ V A.toLinearMap
       map_add' := fun A B => map_add (LinearMap.trace ℂ V) A.toLinearMap B.toLinearMap
       map_smul' := fun c A => map_smul (LinearMap.trace ℂ V) c A.toLinearMap } :
      (V →L[ℂ] V) →ₗ[ℂ] ℂ)

lemma average (a : C(T d × S d,V →L[ℂ] V))
    (e : ∀ p, mFourierCoeff a.curry 0 p = mFourierCoeff (fun x => a (x,p)) 0) :
    (∫ θ, traceMap V (mFourierCoeff a.curry 0 θ) ∂area d) =
      ∫ x, ∫ θ, traceMap V (a (x,θ)) ∂area d ∂haar d := by
  have h : Integrable (Function.uncurry fun (x : T d) (θ : S d) => traceMap V (a (x,θ)))
      ((haar d).prod (area d)) :=
    ((traceMap V).continuous.comp a.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap h]
  apply integral_congr_ae
  filter_upwards with θ
  rw [e]
  simp only [mFourierCoeff,neg_zero,mFourier_zero,ContinuousMap.one_apply,one_smul]
  exact ((traceMap V).integral_comp_comm
    (show Integrable (fun x => a (x,θ)) (haar d) from
      (show Continuous (fun x => a (x,θ)) by fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).symm

lemma outputCoeff (a : C(T d × S d,V →L[ℂ] V))
    (e : ∀ l p, mFourierCoeff a.curry l p = mFourierCoeff (fun x => a (x,p)) l)
    (k j : Freq d) (v : V) :
    mFourierCoeff (output a k v) j = block (mFourierCoeff a.curry (j-k)) k v := by
  rw [block_apply]
  unfold angular
  split
  · rename_i h
    simp [mFourierCoeff,output,block,h]
  rename_i h
  let θ := ((homeomorphUnitSphereProd (E d)) ⟨point k,h⟩).1
  rw [e]
  let u := fun x => mFourier (-(j-k)) x • a (x,θ)
  have hi : Integrable u (haar d) :=
    (show Continuous u by unfold u; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change _ = weight k • (ContinuousLinearMap.apply ℂ V v) (∫ x, u x ∂haar d)
  rw [← ContinuousLinearMap.integral_comp_comm _ hi,← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change mFourier (-j) x • mFourier k x • block (a.curry x) k v =
    weight k • (u x) v
  rw [block_apply,smul_smul,← mFourier_add,show -j + k = -(j-k) by abel,smul_comm]
  simp [angular,h,u,θ]

variable (W : Lp V 2 (haar d) ≃ₗᵢ[ℂ] Seq d V)
    (hw : ∀ f j, W f j = mFourierCoeff f j)
include hw in
lemma coord (f : C(T d,V)) (j : Freq d) :
    W (f.toLp 2 (haar d) ℂ) j = mFourierCoeff f j := by
  rw [hw]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haar d) f] with x hx
  rw [hx]

include hw in
lemma waveCoord (k : Freq d) (v : V) :
    W ((wave k v).toLp 2 (haar d) ℂ) = lp.single 2 k v := by
  apply lp.ext
  funext j
  rw [coord W hw]
  have hc : mFourierCoeff (wave k v) j = mFourierCoeff (mFourier k) j • v := by
    unfold mFourierCoeff
    rw [← integral_smul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (smul_assoc _ _ _).symm)
  rw [hc,← mFourierCoeff_toLp,← mFourierBasis_repr]
  have he := mFourierBasis.repr_self k
  rw [coe_mFourierBasis] at he
  change mFourierBasis.repr (mFourierLp 2 k) j • v = _
  rw [he,lp.single_apply,lp.single_apply]
  by_cases h : j = k <;> simp [h]

include hw in
lemma action (a : C(T d × S d,V →L[ℂ] V))
    (e : ∀ l p, mFourierCoeff a.curry l p = mFourierCoeff (fun x => a (x,p)) l)
    (A : Freq d → Lp V 2 (haar d) →L[ℂ] Lp V 2 (haar d))
    (Q : Lp V 2 (haar d) →L[ℂ] Lp V 2 (haar d)) (s : HasSum A Q)
    (act : ∀ l x j, W (A l x) j = block (mFourierCoeff a.curry l) (j-l) (W x (j-l)))
    (k : Freq d) (v : V) :
    Q ((wave k v).toLp 2 (haar d) ℂ) = (output a k v).toLp 2 (haar d) ℂ := by
  apply W.injective
  apply lp.ext
  funext j
  rw [coord W hw, outputCoeff a e]
  let x := (wave k v).toLp 2 (haar d) ℂ
  let L := (lp.evalCLM (𝕜 := ℂ) (fun _ : Freq d => V) 2 j).comp
    (W.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.apply ℂ (Lp V 2 (haar d)) x))
  have hs : HasSum (fun l => W (A l x) j) (W (Q x) j) := L.hasSum s
  apply hs.unique
  have he : W x = lp.single 2 k v := waveCoord W hw k v
  have single : HasSum (fun l => W (A l x) j) (W (A (j-k) x) j) := by
    apply hasSum_single (j-k)
    intro l hl
    have hn : j-l ≠ k := fun hk => hl (by rw [← hk]; abel)
    rw [act,he,lp.single_apply_ne _ _ _ hn,map_zero]
  rwa [act,he,sub_sub_cancel,lp.single_apply_self] at single

theorem residue : FourierResidue.Specs.residue := by
  intro d _ V _ _ _ _ a hs hc
  classical
  let H := Lp V 2 (haar d)
  obtain ⟨W,hw⟩ := Torus.unitary d V
  haveI : Nontrivial H := by
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    refine ⟨W.symm (lp.single 2 0 v),0,?_⟩
    apply norm_pos_iff.mp
    rw [W.symm.norm_map,lp.norm_single (by norm_num)]
    exact norm_pos_iff.mpr hv
  obtain ⟨e,summ,_⟩ := Torus.parameters d (S d) (V →L[ℂ] V) a hs hc
  let b := fun l => mFourierCoeff a.curry l
  have sb : Summable (fun l => ‖b l‖) := by simpa [b] using summ 0
  obtain ⟨_,_,diag⟩ := DiagonalResidue.matrix V H W
  obtain ⟨_,D,hd,m,_,_⟩ := diag (ContinuousMap.const _ (ContinuousLinearMap.id ℂ V))
  have radial (x k) : W (D x) k = weight k • W x k := by
    rw [hd,block_apply]
    unfold angular
    split
    · rename_i h
      simp [weight,diagonal,symbol,h]
    · rfl
  choose B bd hb using fun l => makeMode W l (b l)
  have sum : Summable B := Summable.of_norm_bounded sb bd
  have act (l x j) : W ((B l * D) x) j = block (b l) (j-l) (W x (j-l)) := by
    change W (B l (D x)) j = _
    rw [hb,radial,map_smul,block_apply]
  let L := ∑' l, B l
  refine ⟨L * D,action W hw a e _ _ (sum.hasSum.mul_right D) act,(Dixmier.mulMem m L).2,?_⟩
  intro om F w bound
  have vanish (j) (hj : j ≠ 0) : F (B j * D) = 0 :=
    kill W j hj (b j) _ (Dixmier.mulMem m (B j)).2 (act j) w
  obtain ⟨_,A,ha,_,_,tr⟩ := diag (b 0)
  have eq : B 0 * D = A := by
    apply extU W
    intro x k
    rw [act,sub_zero,ha]
  rw [seriesTrace 0 D m B L sum.hasSum w bound vanish,eq,tr om F w]
  exact congrArg (fun z : ℂ => z / den d) (average a (e 0))

end IndexGeometry.AN10.FourierResidue
