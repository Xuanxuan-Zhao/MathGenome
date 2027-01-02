import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.LayerFibers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LayerEvaluation

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
open scoped OnePoint RealInnerProductSpace
namespace IndexGeometry.TOP05.StrictBordismLocalization.Extension
open OrthogonalSpec ConvolutionSpec StructuredBordismSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Layer
open IndexGeometry.TOP05.Convolution (decomp innerJoin fstV sndV fstJoin sndJoin jext sSome sUnit)
variable {k m n : ℕ}

abbrev perpSpace (f : V k →ₗᵢ[ℝ] V n) := (LinearMap.range f.toLinearMap)ᗮ

def complementBasis (f : V k →ₗᵢ[ℝ] V n) : V (n-k) ≃ₗᵢ[ℝ] perpSpace f := by
  have h : Module.finrank ℝ (perpSpace f) = n-k := by
    have h := (LinearMap.range f.toLinearMap).finrank_add_finrank_orthogonal
    rw [LinearMap.finrank_range_of_inj f.injective] at h
    simp only [V,finrank_euclideanSpace, Fintype.card_fin] at h
    exact Nat.eq_sub_of_add_eq (by rw [add_comm]; exact h)
  exact ((stdOrthonormalBasis ℝ (perpSpace f)).reindex (finCongr h)).repr.symm

def completion (f : V k →ₗᵢ[ℝ] V n) : Total (k+(n-k)) n := by
  let F := fun x : V (k+(n-k)) =>
    f (fstV k (n-k) x) + (complementBasis f (sndV k (n-k) x) : V n)
  have h : ∀ x y, ⟪F x,F y⟫ = ⟪x,y⟫ := by
    intro x y
    obtain ⟨a,b,rfl⟩ := decomp x
    obtain ⟨c,d,rfl⟩ := decomp y
    have cross (u : V k) (v : V (n-k)) :
        ⟪f u,(complementBasis f v : V n)⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (LinearMap.mem_range_self f.toLinearMap u) (complementBasis f v).property
    simp only [F,fstJoin,sndJoin,inner_add_left,inner_add_right,cross,
      real_inner_comm (f c) (complementBasis f b : V n),f.inner_map_map,
      innerJoin,add_zero,zero_add]
    exact congrArg (_ + ·) ((complementBasis f).inner_map_map b d)
  let L : V (k+(n-k)) →ₗ[ℝ] V n :=
    { toFun := F
      map_add' := by
        intro x y
        apply sub_eq_zero.mp
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,h]
        ring
      map_smul' := by
        intro r x
        change F (r • x) = r • F x
        apply sub_eq_zero.mp
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,h]
        ring }
  exact ⟨L.isometryOfInner h,0,by simp⟩

lemma completion_join (f : V k →ₗᵢ[ℝ] V n) (x : V k) (y : V (n-k)) :
    (completion f).emb (joinV x y) = f x + (complementBasis f y : V n) := by
  change f (fstV _ _ _) + (complementBasis f (sndV _ _ _) : V n) = _
  rw [fstJoin,sndJoin]

lemma join_add (x : V k) (y : V m) :
    joinV x y = joinV x (0 : V m) + joinV (0 : V k) y := by
  unfold joinV
  rw [← map_add]
  congr 1
  apply WithLp.ofLp_injective
  simp

def second (k m : ℕ) : V m →ₗᵢ[ℝ] V (k+m) :=
  LinearMap.isometryOfInner
    { toFun := fun x => joinV (0 : V k) x
      map_add' := by
        intro x y
        unfold joinV
        rw [← map_add]
        congr 1
        apply WithLp.ofLp_injective
        simp
      map_smul' := by
        intro a x
        change joinV (0 : V k) (a • x) = a • joinV (0 : V k) x
        unfold joinV
        rw [← map_smul]
        congr 1
        apply WithLp.ofLp_injective
        simp } (by intros; simp [innerJoin])

variable (i : Total (k+m) n)
abbrev prefixFrame := i.emb.comp (first k m)

def tailEmbedding : V m →ₗᵢ[ℝ] perpSpace (prefixFrame i) :=
  { toLinearMap := (i.emb.comp (second k m)).toLinearMap.codRestrict (perpSpace (prefixFrame i)) (by
    intro x
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨y,rfl⟩
    change ⟪i.emb (joinV y (0 : V m)),i.emb (joinV (0 : V k) x)⟫ = 0
    simp [innerJoin])
    norm_map' := fun x => (i.emb.comp (second k m)).norm_map x }

def tailVector : perpSpace (prefixFrame i) :=
  ⟨i.vec,by
    apply (Submodule.mem_orthogonal' _ _).mpr
    rintro _ ⟨y,rfl⟩
    exact i.perp _⟩

def residual : Total m (n-k) :=
  ⟨(complementBasis (prefixFrame i)).symm.toLinearIsometry.comp (tailEmbedding i),
    (complementBasis (prefixFrame i)).symm (tailVector i), by
      intro x
      change ⟪_,(complementBasis (prefixFrame i)).symm (tailEmbedding i x)⟫ = _
      rw [LinearIsometryEquiv.inner_map_map]
      exact i.perp _⟩

lemma factor_completion :
    OnePoint.some i = compose (.some (completion (prefixFrame i)))
      (directSum (unit k) (.some (residual i))) := by
  apply jext
  intro w
  obtain ⟨x,y,rfl⟩ := decomp w
  refine ⟨_,sSome i _,((sUnit x).ds (sSome (residual i) y)).comp ?_⟩
  refine ⟨_,rfl,?_⟩
  rw [completion_join]
  change 0 + (i.emb (joinV x (0 : V m)) + ((complementBasis (prefixFrame i))
    ((complementBasis (prefixFrame i)).symm (tailVector i) +
     (complementBasis (prefixFrame i)).symm (tailEmbedding i y)) : V n)) = _
  rw [zero_add,map_add,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply,join_add x y,map_add]
  change _ + (i.vec + i.emb (joinV (0 : V k) y)) = _
  ac_rfl

lemma factor_permuted (g : Equiv.Perm (Fin k)) :
    compose (.some i) (directSum (Coefficient.perm g) (unit m)) =
      compose (.some (completion ((prefixFrame i).comp (Coefficient.axes g).toLinearIsometry)))
        (directSum (unit k) (.some (residual i))) := by
  let f := prefixFrame i
  let f' := f.comp (Coefficient.axes g).toLinearIsometry
  have he : perpSpace f' = perpSpace f := by
    unfold perpSpace
    congr 1
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨Coefficient.axes g y,rfl⟩
    · rintro ⟨y,rfl⟩
      refine ⟨(Coefficient.axes g).symm y,?_⟩
      change f (Coefficient.axes g _) = f y
      rw [LinearIsometryEquiv.apply_symm_apply]
  have hb (y : V (n-k)) : (complementBasis f' y : V n) = (complementBasis f y : V n) := by
    let B (U : Submodule ℝ (V n)) (h : Module.finrank ℝ U = n-k) :=
      ((stdOrthonormalBasis ℝ U).reindex (finCongr h)).repr.symm
    have dim (u : V k →ₗᵢ[ℝ] V n) : Module.finrank ℝ (perpSpace u) = n-k := by
      have e := (LinearMap.range u.toLinearMap).finrank_add_finrank_orthogonal
      rw [LinearMap.finrank_range_of_inj u.injective] at e
      simp only [V,finrank_euclideanSpace,Fintype.card_fin] at e
      exact Nat.eq_sub_of_add_eq (by rw [add_comm]; exact e)
    have aux (U W : Submodule ℝ (V n)) (hu : Module.finrank ℝ U = n-k)
        (hw : Module.finrank ℝ W = n-k) (e : U = W) :
        (B U hu y : V n) = (B W hw y : V n) := by subst W; rfl
    exact aux _ _ (dim f') (dim f) he
  apply jext
  intro w
  obtain ⟨x,y,rfl⟩ := decomp w
  refine ⟨_,((Coefficient.perm_sends g x).ds (sUnit y)).comp (sSome i _),
    ((sUnit x).ds (sSome (residual i) y)).comp ?_⟩
  refine ⟨_,rfl,?_⟩
  rw [completion_join,hb]
  change 0 + (i.emb (joinV (Coefficient.axes g x) (0 : V m)) + ((complementBasis (prefixFrame i))
    ((complementBasis (prefixFrame i)).symm (tailVector i) +
     (complementBasis (prefixFrame i)).symm (tailEmbedding i y)) : V n)) = _
  rw [zero_add,map_add,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply,join_add (Coefficient.axes g x) y,map_add]
  change _ + (i.vec + i.emb (joinV (0 : V k) y)) = _
  ac_rfl

variable {A : Sp.{0}} {S : Submonoid ℤ} {r : ℕ}
def coefficient (b : D A S r n) : A.val.level (n-(r+1)) :=
  A.val.act (.some (residual b.2.2.1)) b.2.2.2.2

lemma columns_perm (b b' : D A S r n) (g : Equiv.Perm (Fin (r+1)))
    (h : (frame b').emb = (frame b).emb.comp (Coefficient.axes g).toLinearIsometry) :
    c b' = c b ∘ g.symm := by
  funext j
  change (frame b').emb (EuclideanSpace.single j 1) =
    (frame b).emb (EuclideanSpace.single (g.symm j) 1)
  rw [h]
  apply congrArg (frame b).emb
  ext l
  change EuclideanSpace.single j (1 : ℝ) (g l) = _
  simp [EuclideanSpace.single,PiLp.single_apply,← Equiv.eq_symm_apply]

open StableConesSpec Attachment Factor
open scoped unitInterval
open Spaces SpaceBridge
variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
    {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
    [MonObj A] (h : Coherent d s) (G : FilteredFree d s A S)

def expression (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n)
    (b : D A S r n) : Word A S n :=
  .move (u b) (.mul (Normal.word s A _ (v b)) (.old b.2.2.2.2))

def imageOf (b : D A S r n) := interpret d G.model (expression s b)

lemma image_mem (b : D A S r n) : imageOf G b ∈ Set.range (embed G (r+1) n) :=
  Normal.eval_mem G b.2.1 b.1 n (u b,b.2.2.2)

omit [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}] in
lemma collapse_cases {X : Type} {P : X → Prop} {x y : X}
    (e : Quot.mk (collapseRel P) x = Quot.mk _ y) : x = y ∨ P x ∧ P y := by
  classical
  let f (z : X) : Option X := if P z then none else some z
  let g := Quot.lift (r := collapseRel P) f (by
    intro a b hab
    simp [f,hab.1,hab.2])
  have eq : f x = f y := congrArg g e
  by_cases hx : P x <;> by_cases hy : P y <;> simp_all [f]

lemma eval_base_iff (b : D A S r n) :
    eval G r n b = (layer G r n).point ↔ imageOf G b ∈ Set.range (embed G r n) := by
  refine ⟨fun e => ?_,project_old G r⟩
  have hx : retract G (r+1) n (imageOf G b) ∈ Set.range (up G r n).hom := by
    rcases collapse_cases (P := Set.range (up G r n).hom)
      (x := retract G (r+1) n (imageOf G b)) (y := (stageAt G (r+1) n).point) e with he|he
    · exact ⟨_,(up G r n).point_eq.trans he.symm⟩
    · exact he.1
  obtain ⟨y,hy⟩ := hx
  exact ⟨y,(embed_up G r y).symm.trans ((congrArg (embed G (r+1) n) hy).trans
    (embed_retract G _ (image_mem G b)))⟩

lemma eval_equal {b b' : D A S r n} (e : eval G r n b = eval G r n b')
    (ne : eval G r n b ≠ (layer G r n).point) : imageOf G b = imageOf G b' := by
  rcases collapse_cases (P := Set.range (up G r n).hom)
      (x := retract G (r+1) n (imageOf G b)) (y := retract G (r+1) n (imageOf G b')) e with he|he
  · exact (embed_retract G _ (image_mem G b)).symm.trans
      ((congrArg (embed G (r+1) n) he).trans (embed_retract G _ (image_mem G b')))
  · exact False.elim (ne (Quot.sound ⟨he.1,⟨_,(up G r n).point_eq⟩⟩))

include h
lemma positive_block (M : Model s A S) (q : Fin k → Ordered.Den S) (y : Ordered.Labels q)
    (hy : ¬ Ordered.edge q y) :
    ∃ z : Profile.T, Normal.block d (Profile.model M h) q y =
      smashPoint Profile.L _ z (Normal.block d M q y) ∧ 0 < z k := by
  induction k with
  | zero => exact ⟨Profile.e,rfl,zero_lt_one⟩
  | succ k ih =>
    obtain ⟨z,hz,hp⟩ := ih (fun i => q i.castSucc) (fun i => y i.castSucc)
      (fun ⟨i,hi⟩ => hy ⟨i.castSucc,hi⟩)
    let l := Fin.last k
    have atom (w : Y (q l).val) (hw : w ∉ Set.range (track (q l).val 1).hom) :
        ∃ t : Profile.T, (Profile.model M h).attach _ (q l).property w =
          smashPoint Profile.L _ t (M.attach _ (q l).property w) ∧ 0 < t 1 := by
      obtain ⟨⟨a,x⟩|x⟩ := w
      · refine ⟨Profile.atom a,rfl,?_⟩
        have ha : a ≠ 1 := fun e => hw ⟨x,by subst a; rfl⟩
        change 0 < σ a
        rw [← unitInterval.symm_one]
        exact unitInterval.symm_lt_symm.mpr (lt_of_le_of_ne le_top ha)
      · exact ⟨Profile.atom 0,rfl,by simp [Profile.atom]⟩
    obtain ⟨t,ht,htp⟩ := atom (y l) (fun hh => hy ⟨l,hh⟩)
    refine ⟨Profile.join z t,?_,(lt_min hp htp).trans_le (Profile.lower z t _ _)⟩
    rw [Normal.block_step,Normal.block_step d M,hz,ht]
    change (Convolution.liftPair (d _ _) (Profile.pairs (products d M))).level _
        ((d _ _).p _ _ _ _) = _
    rw [Convolution.liftP]
    rfl

lemma edge_or_zero (b : D A S r n) (e : eval G r n b = (layer G r n).point) :
    Ordered.edge b.2.1 b.2.2.2.1 ∨ imageOf G b = (G.model.X.val.level n).point := by
  by_cases he : Ordered.edge b.2.1 b.2.2.2.1
  · exact .inl he
  right
  by_contra hn
  obtain ⟨x,hx⟩ := (eval_base_iff G b).mp e
  obtain ⟨t,ht,hb,_⟩ := dataAt h G r x
  rw [hx] at ht
  obtain ⟨z,hz,hp⟩ := positive_block h G.model b.2.1 b.2.2.2.1 he
  have hv : Valid h G (imageOf G b) (Profile.join z Profile.e) := by
    unfold Valid label imageOf
    rw [Extension.lift_eval h G]
    unfold expression
    rw [interpret,interpret]
    unfold Normal.block at hz
    unfold v
    rw [interpret,hz]
    change (Profile.model G.model h).X.val.act _ ((Convolution.liftPair (d _ _)
      (Profile.pairs (products d G.model))).level _ ((d _ _).p _ _ _ _)) = _
    rw [Convolution.liftP]
    rfl
  rw [Profile.right] at hv
  have eq := mark_inj hn (hv.symm.trans ht)
  exact hp.ne' ((congrFun eq _).trans (hb _ (Nat.lt_succ_self _)))

omit h in
def fullValue (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)) (M : Model s A S)
    (f : V k →ₗᵢ[ℝ] V n) (w : Fin k → Normal.Label S) (x : A.val.level (n-k)) :=
  M.X.val.act (.some (completion f)) (Normal.value d M w x)

omit h in
lemma interpret_full (M : Model s A S) (b : D A S r n) :
    interpret d M (expression s b) = fullValue d M (frame b).emb (v b) (coefficient b) := by
  change M.X.val.act (.some b.2.2.1) (Normal.value d M (v b) b.2.2.2.2) = _
  rw [factor_completion,M.X.property.composition]
  unfold Normal.value
  rw [← (prod d M.X).nat,M.X.property.identity,← (show Map _ _ from M.k).natural]
  rfl

lemma transport_full (M : Model s A S) (b : D A S r n) :
    (liftModel G M).level n (imageOf G b) =
      fullValue d M (frame b).emb (v b) (coefficient b) :=
  (Extension.lift_eval h G M (expression s b)).trans (interpret_full M b)

omit h in
lemma nonzero_data (b : D A S r n) (ne : eval G r n b ≠ (layer G r n).point) :
    ¬ Ordered.edge b.2.1 b.2.2.2.1 ∧ coefficient b ≠ (A.val.level (n-(r+1))).point := by
  refine ⟨fun he => ne (Normal.raw_edge G r b.2.1 (u b) b.2.2.2.1 b.2.2.2.2 he),fun hx => ?_⟩
  apply ne
  apply (eval_base_iff G b).mpr
  unfold imageOf
  rw [interpret_full,hx]
  unfold fullValue Normal.value
  rw [BasedMap.point_eq,Pairing.right,G.model.X.property.based]
  exact ⟨_,(embed G r n).point_eq⟩

/-- It suffices to distinguish full frames in test algebras. The test algebra
may depend on the inputs and need not itself satisfy a universal property. -/
theorem fibers_of_tests
    (detect : ∀ (q : Fin (r+1) → Ordered.Den S) (y : Ordered.Labels q),
      ¬ Ordered.edge q y → ∀ (f : V (r+1) →ₗᵢ[ℝ] V n) (x : A.val.level (n-(r+1))),
      x ≠ (A.val.level (n-(r+1))).point →
      ∃ M : Model s A S, fullValue d M f (Normal.assemble q y) x ≠ (M.X.val.level n).point)
    (distinguish : ∀ (q q' : Fin (r+1) → Ordered.Den S)
      (y : Ordered.Labels q) (y' : Ordered.Labels q'),
      ¬ Ordered.edge q y → ¬ Ordered.edge q' y' →
      ∀ (f f' : V (r+1) →ₗᵢ[ℝ] V n) (x x' : A.val.level (n-(r+1))),
      x ≠ (A.val.level (n-(r+1))).point → x' ≠ (A.val.level (n-(r+1))).point →
      (∀ M : Model s A S, fullValue d M f (Normal.assemble q y) x =
        fullValue d M f' (Normal.assemble q' y') x') →
      ∃ g : Equiv.Perm (Fin (r+1)), Normal.assemble q' y' = Normal.assemble q y ∘ g.symm ∧
        f' = f.comp (Coefficient.axes g).toLinearIsometry ∧ x = x') :
    Fibers G r n := by
  constructor
  · intro b e
    by_cases he : Ordered.edge b.2.1 b.2.2.2.1
    · exact Or.inl he
    have hz := (edge_or_zero h G b e).resolve_left he
    right
    refine ⟨_,_,_,factor_completion b.2.2.1,?_⟩
    change coefficient b = _
    by_contra hx
    obtain ⟨M,hM⟩ := detect _ _ he (frame b).emb _ hx
    apply hM
    exact (transport_full h G M b).symm.trans
      ((congrArg ((liftModel G M).level n) hz).trans (BasedMap.point_eq _))
  · intro b b' e ne
    have he := eval_equal G e ne
    obtain ⟨hy,hx⟩ := nonzero_data G b ne
    obtain ⟨hy',hx'⟩ := nonzero_data G b' (e ▸ ne)
    obtain ⟨g,hv,hf,hc⟩ := distinguish _ _ _ _ hy hy' (frame b).emb (frame b').emb _ _
      hx hx' (fun M => (transport_full h G M b).symm.trans
        ((congrArg ((liftModel G M).level n) he).trans (transport_full h G M b')))
    refine ⟨g,_,completion (frame b').emb,.some (residual b.2.2.1),
      .some (residual b'.2.2.1),hv,columns_perm b b' g hf,?_,factor_completion b'.2.2.1,hc⟩
    rw [hf]
    exact factor_permuted b.2.2.1 g

omit h [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}] in
lemma prescribe {B Z : Type} [TopologicalSpace B] [NormalSpace B] [T1Space B]
    [TopologicalSpace Z] {z : Z}
    (H : (ContinuousMap.const Z z).Homotopy (ContinuousMap.id Z))
    (E : Set B) (hE : IsClosed E) (f : C(B,Z)) (v : B → Z)
    (L : Set B) (hL : L.Finite) :
    ∃ g : C(B,Z), Set.EqOn g f E ∧ ∀ b ∈ L, b ∉ E → g b = v b := by
  classical
  induction L, hL using Set.Finite.induction_on with
  | empty => exact ⟨f,fun _ _ => rfl,by simp⟩
  | @insert b L hb hL ih =>
    obtain ⟨g,hg,hv⟩ := ih
    by_cases he : b ∈ E
    · refine ⟨g,hg,?_⟩
      rintro a (rfl|ha) hn
      · contradiction
      · exact hv a ha hn
    obtain ⟨u,hu,hb',hr⟩ := exists_continuous_zero_one_of_isClosed
      (hE.union hL.isClosed) (isClosed_singleton (x := b))
      (Set.disjoint_singleton_right.mpr (show b ∉ E ∪ L from fun h => h.elim he hb))
    let w : C(B,I) := ⟨fun a => ⟨u a,hr a⟩,u.continuous.subtype_mk _⟩
    let P : g.Homotopy (ContinuousMap.const B (v b)) :=
      (H.compContinuousMap g).symm.trans (H.compContinuousMap (ContinuousMap.const B (v b)))
    let g' : C(B,Z) := ⟨fun a => P (w a,a),P.continuous.comp (w.continuous.prodMk continuous_id)⟩
    have keep {a : B} (ha : a ∈ E ∪ L) : g' a = g a := by
      have hw : w a = 0 := Subtype.ext (hu ha)
      change P (w a,a) = _
      rw [hw]
      exact P.map_zero_left a
    refine ⟨g',fun a ha => (keep (.inl ha)).trans (hg ha),?_⟩
    rintro a (rfl|ha) hn
    · have hw : w a = 1 := Subtype.ext (hb' rfl)
      change P (w a,a) = _
      rw [hw]
      exact P.map_one_left a
    · exact (keep (.inr ha)).trans (hv a ha hn)

open private smashQ smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
omit h [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}] in
lemma prescribe_attach (X : Sp.{0}) (q : ℕ) (a : BasedMap K (X.val.level 1))
    (v : Y q → X.val.level 1) (L : Set (Y q)) (hl : L.Finite) :
    ∃ g : BasedMap (Y q) ((Cone.obj X).val.level 1),
      (∀ x, g (track q 1 x) = smashPoint Cone.L _ ⟨(1:I)⟩ (a x)) ∧
      ∀ y ∈ L, y ∉ Set.range (track q 1).hom →
        g y = smashPoint Cone.L _ ⟨(1:I)⟩ (v y) := by
  let : CompactSpace (Y q) := (cylinderTopology q).1
  let : T2Space (Y q) := (cylinderTopology q).2.1
  let B := based (ULift.{0} Bool) (ULift.up false)
  let : CompactSpace B := inferInstanceAs (CompactSpace (ULift.{0} Bool))
  let : T2Space B := inferInstanceAs (T2Space (ULift.{0} Bool))
  let : T2Space K := JointGeometry.RelativeExcision.SuspensionPairs.suspension_t2 B
  let : CompactSpace K := by
    change CompactSpace (suspension B)
    exact isQuotientMap_quot_mk.surjective.compactSpace continuous_quot_mk
  let Z := (Cone.obj X).val.level 1
  let F : C(I × K,Z) := ⟨fun p => smashPoint Cone.L _ ⟨p.1⟩ (a p.2),
    (smashQ Cone.L _).continuous.comp (LevelModel.mkPair
      (continuous_uliftUp.comp continuous_fst) (a.hom.continuous.comp continuous_snd))⟩
  obtain ⟨H,_,e⟩ := track_hep q Z ((Cone.obj X).property.convenient 1)
    (BasedMap.const _ _) F (fun x => smashBase (.inl rfl))
    (fun t => smashBase (.inr a.point_eq))
  let f : C(Y q,Z) := ⟨fun y => H (1,y),H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨g,hg,hv⟩ := prescribe (LevelModel.contract (X.val.level 1)) _
    (track_closed q).isClosed_range f (fun y => smashPoint Cone.L _ ⟨(1:I)⟩ (v y)) L hl
  have edge (x : K) : g (track q 1 x) = F (1,x) := (hg ⟨x,rfl⟩).trans (e 1 x)
  refine ⟨⟨g,?_⟩,edge,hv⟩
  rw [← (track q 1).point_eq]
  exact (edge _).trans (smashBase (.inr a.point_eq))

section
variable {X : Sp.{0}} [MonObj X] [IsCommMonObj X] (j : A ⟶ X) [IsMonHom j]
    (φ : Normal.Label S → X.val.level 1)
def top (X : Sp.{0}) : Map X (Cone.obj X) := Cone.tag X 1

omit [SymmetricCategory Sp.{0}] h [MonObj X] [IsCommMonObj X] [IsMonHom j] in
lemma cone_test (L : Set (Normal.Label S)) (hl : L.Finite) :
    ∃ (a : ∀ q : ℕ, (q : ℤ) ∈ S → BasedMap (Y q) ((Cone.obj X).val.level 1)),
      (∀ q hq, (a q hq).comp (track q 1) =
        ((show Map _ _ from j ≫ Cone.tag X 1).level 1).comp (unitCircle s A)) ∧
      ∀ l ∈ L, l.2 ∉ Set.range (track l.1.val 1).hom →
        a _ l.1.property l.2 = (top X).level 1 (φ l) := by
  let e (q : Ordered.Den S) (y : Y q.val) : Normal.Label S := ⟨q,y⟩
  have hf (q : Ordered.Den S) : (e q ⁻¹' L).Finite :=
    hl.preimage (show Function.Injective (e q) from fun _ _ eq => by
      cases eq; rfl).injOn
  let b := ((show Map _ _ from j).level 1).comp (unitCircle s A)
  choose a ha hv using fun q : Ordered.Den S =>
    prescribe_attach X q.val b (φ ∘ e q) _ (hf q)
  exact ⟨fun q hq => a ⟨q,hq⟩,fun q hq => BasedMap.ext (ha ⟨q,hq⟩),
    fun l hl hn => hv l.1 l.2 hl hn⟩

omit h in
def monomial (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n)
    (j : A ⟶ X) (φ : Normal.Label S → X.val.level 1) :
    (k : ℕ) → (Fin k → Normal.Label S) → X.val.level k
  | 0,_ => (show Map _ _ from j).level 0 (generator s A)
  | k+1,v => (prod d X).pair k 1 (monomial d s j φ k (Fin.init v)) (φ (v (Fin.last k)))

def testValue (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n)
    (j : A ⟶ X) (φ : Normal.Label S → X.val.level 1)
    (f : V k →ₗᵢ[ℝ] V n) (w : Fin k → Normal.Label S) (x : A.val.level (n-k)) :=
  X.val.act (.some (completion f))
    ((prod d X).pair k _ (monomial d s j φ k w) ((show Map _ _ from j).level _ x))

omit [IsCommMonObj X] [IsMonHom j] in
lemma test_transfer (M : Model s A S) (i : X ⟶ M.X) [IsMonHom i]
    (hi : j ≫ i = M.k)
    (f : V k →ₗᵢ[ℝ] V n) (w : Fin k → Normal.Label S) (x : A.val.level (n-k))
    (hw : ∀ l ∈ Set.range w, M.attach _ l.1.property l.2 =
      (show Map _ _ from i).level 1 (φ l)) :
    (show Map _ _ from i).level n (testValue d s j φ f w x) = fullValue d M f w x := by
  have old {a : ℕ} (u : A.val.level a) :
      (show Map _ _ from i).level a ((show Map _ _ from j).level a u) =
        (show Map _ _ from M.k).level a u :=
    congrArg (fun k : A ⟶ M.X => (show Map _ _ from k).level a u) hi
  have word {a : ℕ} (v : Fin a → Normal.Label S)
      (hv : ∀ l ∈ Set.range v, M.attach _ l.1.property l.2 =
        (show Map _ _ from i).level 1 (φ l)) :
      (show Map _ _ from i).level a (monomial d s j φ a v) =
        interpret d M (Normal.word s A a v) := by
    induction a with
    | zero => exact old _
    | succ a ih =>
      rw [monomial,Normal.word,interpret]
      refine (preservePair h i a 1 _ _).trans ?_
      exact congrArg₂ ((prod d M.X).pair a 1)
        (ih _ (fun l ⟨u,hu⟩ => hv l ⟨u.castSucc,hu⟩))
        (hv _ ⟨Fin.last a,rfl⟩).symm
  unfold testValue fullValue Normal.value
  rw [(show Map _ _ from i).natural]
  apply congrArg
  exact (preservePair h i _ _ _ _).trans
    (congrArg₂ ((prod d M.X).pair _ _) (word w hw) (old x))

lemma realize_tests (L : Set (Normal.Label S)) (hl : L.Finite) :
    ∃ (M : Model s A S) (i : X ⟶ M.X),
      (∀ a, Function.Injective ((show Map _ _ from i).level a)) ∧
      ∀ {k n : ℕ} (q : Fin k → Ordered.Den S) (y : Ordered.Labels q),
      Set.range (Normal.assemble q y) ⊆ L → ¬ Ordered.edge q y →
      ∀ (f : V k →ₗᵢ[ℝ] V n) (x : A.val.level (n-k)),
      (show Map _ _ from i).level n (testValue d s j φ f (Normal.assemble q y) x) =
        fullValue d M f (Normal.assemble q y) x := by
  let := Cone.ring X h
  let := Cone.comm X h
  have := Cone.strict X h
  obtain ⟨a,ha,hv⟩ := cone_test (s := s) j φ L hl
  let M : Model s A S := { X := Cone.obj X, k := j ≫ Cone.tag X 1, attach := a, edge := ha }
  refine ⟨M,Cone.tag X 1,fun m => (LevelModel.coneEmbed _ (X.property.convenient m)).injective,?_⟩
  intro k n q y hL he f x
  apply test_transfer h j φ M (Cone.tag X 1) rfl
  rintro l ⟨u,rfl⟩
  exact hv _ (hL ⟨u,rfl⟩) (fun hh => he ⟨u,hh⟩)
end

theorem fibers_of_algebra {X : Sp.{0}} [MonObj X] [IsCommMonObj X]
    (j : A ⟶ X) [IsMonHom j] (φ : Normal.Label S → X.val.level 1)
    (detect : ∀ (f : V (r+1) →ₗᵢ[ℝ] V n) (w : Fin (r+1) → Normal.Label S)
      (x : A.val.level (n-(r+1))), x ≠ (A.val.level (n-(r+1))).point →
      testValue d s j φ f w x ≠ (X.val.level n).point)
    (separate : ∀ (f f' : V (r+1) →ₗᵢ[ℝ] V n) (w w' : Fin (r+1) → Normal.Label S)
      (x x' : A.val.level (n-(r+1))),
      x ≠ (A.val.level (n-(r+1))).point → x' ≠ (A.val.level (n-(r+1))).point →
      testValue d s j φ f w x = testValue d s j φ f' w' x' →
      ∃ g : Equiv.Perm (Fin (r+1)), w' = w ∘ g.symm ∧
        f' = f.comp (Coefficient.axes g).toLinearIsometry ∧ x = x') :
    Fibers G r n := by
  apply fibers_of_tests h G
  · intro q y he f x hx
    obtain ⟨M,i,inj,eq⟩ := realize_tests h j φ _ (Set.finite_range (Normal.assemble q y))
    refine ⟨M,fun hz => detect f (Normal.assemble q y) x hx (inj n ?_)⟩
    exact (eq q y (Set.Subset.refl _) he f x).trans
      (hz.trans ((show Map _ _ from i).level n).point_eq.symm)
  · intro q q' y y' he he' f f' x x' hx hx' e
    obtain ⟨M,i,inj,eq⟩ := realize_tests h j φ _
      ((Set.finite_range (Normal.assemble q y)).union (Set.finite_range (Normal.assemble q' y')))
    apply separate f f' _ _ x x' hx hx'
    apply inj n
    rw [eq q y Set.subset_union_left he,eq q' y' Set.subset_union_right he',e M]

open scoped MonObj
namespace TensorTest
variable (B : Sp.{0}) [MonObj B] (A : Sp.{0}) [MonObj A]
abbrev left : B ⟶ B ⊗ A := (ρ_ B).inv ≫ (𝟙 B ⊗ₘ η[A])
abbrev right : A ⟶ B ⊗ A := (λ_ A).inv ≫ (η[B] ⊗ₘ 𝟙 A)

omit h [SymmetricCategory Sp.{0}] in
lemma unit_hom : IsMonHom η[B] := by
  constructor
  · exact Category.id_comp _
  · change (λ_ (𝟙_ Sp.{0})).hom ≫ η[B] = _
    simp [unitors_equal]

omit h in
lemma left_hom : IsMonHom (left B A) := by
  have := unit_hom A
  unfold left
  infer_instance

omit h in
lemma right_hom : IsMonHom (right B A) := by
  have := unit_hom B
  unfold right
  infer_instance

omit h in
lemma mixed : (left B A ⊗ₘ right B A) ≫ μ[B ⊗ A] = 𝟙 (B ⊗ A) := by
  unfold left right
  rw [MonObj.tensorObj.mul_def,← tensorHom_comp_tensorHom,Category.assoc,
    tensorμ_natural_assoc,tensorHom_comp_tensorHom,id_tensorHom,tensorHom_id,
    MonObj.mul_one,MonObj.one_mul]
  simp only [tensorμ,braiding_tensorUnit_right]
  monoidal

variable {B A} (ψ : Normal.Label S → B.val.level 1)

def generators (A : Sp.{0}) [MonObj A] (ψ : Normal.Label S → B.val.level 1) :=
  fun l => (show Map _ _ from left B A).level 1 (ψ l)

lemma monomial_left (w : Fin k → Normal.Label S) :
    monomial d s (right B A) (generators A ψ) k w =
      (show Map _ _ from left B A).level k (monomial d s (𝟙 B) ψ k w) := by
  have := left_hom B A
  have := right_hom B A
  induction k with
  | zero =>
    have e : η[A] ≫ right B A = η[B] ≫ left B A := by
      rw [IsMonHom.one_hom,IsMonHom.one_hom]
    exact congrArg (fun u : 𝟙_ Sp.{0} ⟶ B ⊗ A =>
      (show Map _ _ from u).level 0 (s 0 ⟨unit 0⟩)) e
  | succ k ih =>
    rw [monomial,monomial,ih]
    exact (preservePair h (left B A) k 1 _ _).symm

def cell (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n)
    (ψ : Normal.Label S → B.val.level 1)
    (f : V k →ₗᵢ[ℝ] V n) (w : Fin k → Normal.Label S) (x : A.val.level (n-k)) :=
  (B ⊗ A).val.act (.some (completion f)) ((d B A).p k _ (monomial d s (𝟙 B) ψ k w) x)

lemma test_cell (f : V k →ₗᵢ[ℝ] V n) (w : Fin k → Normal.Label S) (x : A.val.level (n-k)) :
    testValue d s (right B A) (generators A ψ) f w x = cell d s ψ f w x := by
  unfold testValue cell
  rw [monomial_left h]
  apply congrArg
  have e := congrArg (fun u : B ⊗ A ⟶ B ⊗ A =>
    (show Map _ _ from u).level _ ((d B A).p k _ (monomial d s (𝟙 B) ψ k w) x)) (mixed B A)
  change (show Map _ _ from μ[B ⊗ A]).level _
    ((show Map _ _ from (left B A ⊗ₘ right B A)).level _ _) = _ at e
  rw [h.2.2.1 _ _ _ _ (show Map _ _ from left B A) (show Map _ _ from right B A)] at e
  exact e

variable [IsCommMonObj B] [IsCommMonObj A]
theorem fibers (G : FilteredFree d s A S)
    (detect : ∀ (f : V (r+1) →ₗᵢ[ℝ] V n) (w : Fin (r+1) → Normal.Label S)
      (x : A.val.level (n-(r+1))), x ≠ (A.val.level (n-(r+1))).point →
      cell d s ψ f w x ≠ ((B ⊗ A).val.level n).point)
    (separate : ∀ (f f' : V (r+1) →ₗᵢ[ℝ] V n) (w w' : Fin (r+1) → Normal.Label S)
      (x x' : A.val.level (n-(r+1))),
      x ≠ (A.val.level (n-(r+1))).point → x' ≠ (A.val.level (n-(r+1))).point →
      cell d s ψ f w x = cell d s ψ f' w' x' →
      ∃ g : Equiv.Perm (Fin (r+1)), w' = w ∘ g.symm ∧
        f' = f.comp (Coefficient.axes g).toLinearIsometry ∧ x = x') :
    Fibers G r n := by
  have := right_hom B A
  apply fibers_of_algebra h G (right B A) (generators A ψ)
  · simpa only [test_cell h] using detect
  · simpa only [test_cell h] using separate
end TensorTest
end Layer
end IndexGeometry.TOP05.StrictBordismLocalization.Extension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace IndexGeometry.TOP05.StrictBordismLocalization.Extension.Layer.Polynomial
open OrthogonalSpec ConvolutionSpec StructuredBordismSpec Topology
open IndexGeometry.TOP05.Convolution (decomp innerJoin fstV sndV fstJoin sndJoin jext sSome sUnit)
open private weakHausdorff_quotient continuous_from_kification_id continuous_kprod_lift_left continuous_kprod_lift_right from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
variable {L : Type} {a b c k m n : ℕ}

/- The free commutative test spectrum has discrete generators in degree one.
A finite point records the translation and a set of labelled columns.
The columns are distinct even when some of their labels agree. -/
abbrev Mark (L : Type) (n : ℕ) := V n × L
abbrev Data (L : Type) (n : ℕ) := Option (ℕ × V n × Set (Mark L n))
def col (w : Fin k → L) (t : Total k n) (i : Fin k) : Mark L n :=
  (t.emb (EuclideanSpace.single i 1),w i)
def encode (w : Fin k → L) : J k n → Data L n
  | .some t => some (k,t.vec,Set.range (col w t))
  | .none => none

lemma col_inj (w : Fin k → L) (t : Total k n) : Function.Injective (col w t) := by
  intro i j eq
  have e : EuclideanSpace.single i (1:ℝ) = EuclideanSpace.single j (1:ℝ) :=
    t.emb.injective (congrArg Prod.fst eq)
  by_contra ne
  have := congrArg (fun x : V k => x i) e
  simp [EuclideanSpace.single,ne] at this

lemma compare {f g : Fin k → Mark L n} (_hf : Function.Injective f)
    (hg : Function.Injective g) (e : Set.range f = Set.range g) :
    ∃ p : Equiv.Perm (Fin k), g = f ∘ p.symm := by
  have h (i : Fin k) : ∃ j, f j = g i := by
    change g i ∈ Set.range f
    rw [e]
    exact Set.mem_range_self i
  choose u hu using h
  have inj : Function.Injective u := fun i j eq => hg ((hu i).symm.trans
    ((congrArg f eq).trans (hu j)))
  exact ⟨(Equiv.ofBijective u (Finite.injective_iff_bijective.mp inj)).symm,
    funext fun i => (hu i).symm⟩

lemma axes_single (p : Equiv.Perm (Fin k)) (i : Fin k) :
    Coefficient.axes p (EuclideanSpace.single i 1) = EuclideanSpace.single (p.symm i) 1 := by
  ext l
  change EuclideanSpace.single i (1:ℝ) (p l) = _
  simp [EuclideanSpace.single,PiLp.single_apply,← Equiv.eq_symm_apply]

lemma frame_ext {f g : V k →ₗᵢ[ℝ] V n}
    (e : ∀ i, f (EuclideanSpace.single i 1) = g (EuclideanSpace.single i 1)) : f = g := by
  have h : f.toLinearMap = g.toLinearMap :=
    (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.ext fun i => by
      simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]; exact e i
  exact LinearIsometry.ext fun x => LinearMap.congr_fun h x


/-- Equality in a fixed arity is precisely simultaneous permutation away from infinity. -/
lemma same (w w' : Fin k → L) (i i' : J k n) :
    encode w i = encode w' i' ↔ i = ∞ ∧ i' = ∞ ∨
      ∃ p : Equiv.Perm (Fin k), w' = w ∘ p.symm ∧ i' = compose i (Coefficient.perm p) := by
  constructor
  · intro e
    cases i with
    | none => cases i' <;> first | exact Or.inl ⟨rfl,rfl⟩ | cases e
    | some t =>
      cases i' with
      | none => cases e
      | some u =>
        have ev : t.vec = u.vec := congrArg (fun z => z.2.1) (Option.some.inj e)
        have er : Set.range (col w t) = Set.range (col w' u) :=
          congrArg (fun z => z.2.2) (Option.some.inj e)
        obtain ⟨p,hp⟩ := compare (col_inj w t) (col_inj w' u) er
        refine Or.inr ⟨p,funext fun j => congrArg Prod.snd (congrFun hp j),?_⟩
        have h : u.emb = t.emb.comp (Coefficient.axes p).toLinearIsometry := by
          apply frame_ext
          intro j
          change _ = t.emb (Coefficient.axes p _)
          rw [axes_single]
          exact congrArg Prod.fst (congrFun hp j)
        apply congrArg OnePoint.some
        apply closed_coords.injective
        exact Prod.ext (congrArg (fun l : V k →ₗᵢ[ℝ] V n => (l : V k → V n)) h)
          (show u.vec = t.vec + t.emb 0 by simp [ev])
  · rintro (⟨rfl,rfl⟩|⟨p,rfl,rfl⟩)
    · rfl
    cases i with
    | none => rfl
    | some t =>
      let u : Total k n := ⟨t.emb.comp (Coefficient.axes p).toLinearIsometry,t.vec + t.emb 0,
        by intro x; simp; exact t.perp _⟩
      have e : col (w ∘ p.symm) u = col w t ∘ p.symm := by
        funext j
        refine Prod.ext ?_ rfl
        change t.emb (Coefficient.axes p _) = _
        rw [axes_single]
        rfl
      change some (k,t.vec,Set.range (col w t)) = some (k,u.vec,Set.range (col _ u))
      rw [e,Set.range_comp,p.symm.surjective.range_eq,Set.image_univ]
      simp [u]

abbrev Index (L : Type) := Σ k : ℕ, Fin k → L
abbrev Raw (L : Type) (n : ℕ) := Σ w : Index L, J w.1 n
def read (z : Raw L n) : Data L n := encode z.1.2 z.2

def level (L : Type) (n : ℕ) : BasedSpace.{0} :=
  letI := TopologicalSpace.coinduced (Set.rangeFactorization (read (L := L) (n := n))) inferInstance
  based (Set.range (read (L := L) (n := n)))
    (Set.rangeFactorization read ⟨⟨0,Fin.elim0⟩,∞⟩)
def pack (z : Raw L n) : level L n := Set.rangeFactorization read z
def mk (w : Fin k → L) (i : J k n) : level L n := pack ⟨⟨k,w⟩,i⟩
def val (x : level L n) : Data L n := (show Set.range read from x).val
lemma ext {x y : level L n} (h : val x = val y) : x = y := Subtype.ext h
lemma val_mk (w : Fin k → L) (i : J k n) : val (mk w i) = encode w i := rfl
lemma mk_inf (w : Fin k → L) : mk w (∞ : J k n) = (level L n).point := ext rfl

lemma quotient (L : Type) (n : ℕ) : IsQuotientMap (pack (L := L) (n := n)) :=
  ⟨⟨rfl⟩,Set.rangeFactorization_surjective⟩
lemma mk_cont (w : Fin k → L) : Continuous (mk w (n := n)) :=
  (quotient L n).continuous.comp continuous_sigmaMk

lemma closed_pair (w : Fin k → L) (w' : Fin m → L) :
    IsClosed {z : J k n × J m n | encode w z.1 = encode w' z.2} := by
  by_cases h : k = m
  · subst m
    simp only [same,Set.ofPred_or,Set.ofPred_and,Set.ofPred_exists]
    refine IsClosed.union (IsClosed.inter (isClosed_eq continuous_fst continuous_const)
      (isClosed_eq continuous_snd continuous_const)) (isClosed_iUnion_of_finite fun p =>
        isClosed_const.inter (isClosed_eq continuous_snd ?_))
    exact Enriched.compC.comp (continuous_fst.prodMk continuous_const)
  · convert (isClosed_singleton (x := ((∞ : J k n),(∞ : J m n)))) using 1
    ext z
    rcases z with ⟨i,j⟩
    cases i using OnePoint.rec <;> cases j using OnePoint.rec <;> simp [encode,h]

lemma good (L : Type) (n : ℕ) : IsCGWH (level L n) := by
  have : UCompactlyGeneratedSpace.{0} (Raw L n) := inferInstance
  refine ⟨uCompactlyGeneratedSpace_of_coinduced (quotient L n).continuous
    (quotient L n).eq_coinduced, weakHausdorff_quotient (quotient L n) ?_⟩
  have cl : IsClosed {p : Raw L n × Raw L n | read p.1 = read p.2} := by
    apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.isClosed_preimage.mp
    apply isClosed_sigma_iff.mpr
    intro i
    apply (Homeomorph.prodComm _ _).isQuotientMap.isClosed_preimage.mp
    apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.isClosed_preimage.mp
    apply isClosed_sigma_iff.mpr
    intro j
    exact (closed_pair i.2 j.2).preimage continuous_swap
  intro K a b
  convert cl.preimage (a.continuous.prodMk b.continuous) using 1
  ext x
  exact ⟨fun e => congrArg val e,fun e => ext e⟩

def mapMarks (f : V m → V n) (s : Set (Mark L m)) : Set (Mark L n) :=
  Prod.map f id '' s

def move : J m n → Data L m → Data L n
  | .some u, some (k,v,s) => some (k,u.vec + u.emb v,mapMarks u.emb s)
  | _,_ => none

lemma move_encode (j : J m n) (w : Fin k → L) (i : J k m) :
    move j (encode w i) = encode w (compose j i) := by
  cases j <;> cases i <;> try rfl
  unfold move encode
  simp only [mapMarks,← Set.range_comp]
  rfl

def act (j : J m n) (x : level L m) : level L n :=
  ⟨move j (val x),by
    obtain ⟨⟨⟨k,w⟩,i⟩,rfl⟩ := (quotient L m).surjective x
    exact ⟨⟨⟨k,w⟩,compose j i⟩,(move_encode j w i).symm⟩⟩

lemma act_mk (j : J m n) (w : Fin k → L) (i : J k m) :
    act j (mk w i) = mk w (compose j i) := ext (move_encode j w i)

def diagram (L : Type) : Diagram.{0} where
  level := level L
  act := act

lemma valid (L : Type) : IsSpectrum (diagram L) where
  convenient := good L
  continuous m n := by
    apply (quotient L m).continuous_lift_prod_right
    let g : (Σ w : Index L, J w.1 m × J m n) → level L n :=
      fun p => act p.2.2 (mk p.1.2 p.2.1)
    have hg : Continuous g := by
      apply continuous_sigma
      intro w
      change Continuous (fun x : J w.1 m × J m n => act x.2 (mk w.2 x.1))
      simp only [act_mk]
      exact (mk_cont w.2).comp (Enriched.compC.comp continuous_swap)
    exact (hg.comp Homeomorph.sigmaProdDistrib.continuous).comp continuous_swap
  infinity m n x := ext rfl
  based j := by cases j <;> exact ext rfl
  identity n x := by
    obtain ⟨⟨⟨k,w⟩,i⟩,rfl⟩ := (quotient L n).surjective x
    change act _ (mk w i) = mk w i
    rw [act_mk,unit_compose]
  composition := by
    intro l m n j i x
    obtain ⟨⟨⟨k,w⟩,t⟩,rfl⟩ := (quotient L l).surjective x
    change act _ (mk w t) = act j (act i (mk w t))
    rw [act_mk,act_mk,act_mk,compose_assoc]

def obj (L : Type) : Sp.{0} := ⟨diagram L,valid L⟩

def combine : Data L m → Data L n → Data L (m+n)
  | some (a,x,s),some (b,y,t) =>
    some (a+b,joinV x y,mapMarks (fun v => joinV v (0 : V n)) s ∪
      mapMarks (fun v => joinV (0 : V m) v) t)
  | _,_ => none

lemma singleL (i : Fin a) (b : ℕ) : EuclideanSpace.single (i.castAdd b) 1 =
    joinV (EuclideanSpace.single i 1) (0 : V b) := by
  apply (OrthogonalSpec.split a b).injective
  unfold joinV
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective
  apply Prod.ext
  · ext j
    change EuclideanSpace.single (i.castAdd b) (1:ℝ) (j.castAdd b) = EuclideanSpace.single i 1 j
    simp [EuclideanSpace.single,PiLp.single_apply]
  · ext j
    change EuclideanSpace.single (i.castAdd b) (1:ℝ) (j.natAdd a) = 0
    have h : j.natAdd a ≠ i.castAdd b := by intro e; have := congrArg Fin.val e; simp at this; omega
    simp [EuclideanSpace.single,h]

lemma singleR (a : ℕ) (j : Fin b) : EuclideanSpace.single (j.natAdd a) 1 =
    joinV (0 : V a) (EuclideanSpace.single j 1) := by
  apply (OrthogonalSpec.split a b).injective
  unfold joinV
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective
  apply Prod.ext
  · ext i
    change EuclideanSpace.single (j.natAdd a) (1:ℝ) (i.castAdd b) = 0
    have h : j.natAdd a ≠ i.castAdd b := by intro e; have := congrArg Fin.val e; simp at this; omega
    simp [EuclideanSpace.single,Ne.symm h]
  · ext i
    change EuclideanSpace.single (j.natAdd a) (1:ℝ) (i.natAdd a) = EuclideanSpace.single j 1 i
    simp [EuclideanSpace.single,PiLp.single_apply]

lemma combine_encode (w : Fin a → L) (v : Fin b → L) (i : J a m) (j : J b n) :
    combine (encode w i) (encode v j) = encode (Fin.append w v) (directSum i j) := by
  cases i with
  | none => cases j <;> rfl
  | some t =>
    cases j with
    | none => rfl
    | some u =>
      let p : Total (a+b) (m+n) :=
        ⟨(OrthogonalSpec.split m n).symm.toLinearIsometry.comp
          ((OrthogonalSpec.block t.emb u.emb).comp (OrthogonalSpec.split a b).toLinearIsometry),
          joinV t.vec u.vec,by
            intro x
            change ⟪(OrthogonalSpec.split m n).symm _,(OrthogonalSpec.split m n).symm _⟫ = _
            rw [LinearIsometryEquiv.inner_map_map,WithLp.prod_inner_apply]
            exact (congrArg₂ (· + ·) (t.perp _) (u.perp _)).trans (add_zero _)⟩
      have emb (x : V a) (y : V b) : p.emb (joinV x y) = joinV (t.emb x) (u.emb y) := by
        change (OrthogonalSpec.split m n).symm (OrthogonalSpec.block _ _
          (OrthogonalSpec.split a b (joinV x y))) = _
        unfold joinV
        rw [LinearIsometryEquiv.apply_symm_apply]
        rfl
      let f := fun x : V m => joinV x (0 : V n)
      let g := fun y : V n => joinV (0 : V m) y
      have hl (l : Fin a) : col (Fin.append w v) p (l.castAdd b) =
          Prod.map f id (col w t l) := by
        unfold col
        rw [singleL,emb,map_zero,Fin.append_left]
        rfl
      have hr (l : Fin b) : col (Fin.append w v) p (l.natAdd a) =
          Prod.map g id (col v u l) := by
        unfold col
        rw [singleR,emb,map_zero,Fin.append_right]
        rfl
      suffices mapMarks f (Set.range (col w t)) ∪ mapMarks g (Set.range (col v u)) =
          Set.range (col (Fin.append w v) p) from
        congrArg (fun s => some (a+b,p.vec,s)) this
      unfold mapMarks
      rw [← Set.range_comp,← Set.range_comp]
      ext x
      constructor
      · rintro (⟨l,rfl⟩|⟨l,rfl⟩)
        · exact ⟨_,hl l⟩
        · exact ⟨_,hr l⟩
      · rintro ⟨l,rfl⟩
        cases l using Fin.addCases with
        | left l => exact .inl ⟨l,(hl l).symm⟩
        | right l => exact .inr ⟨l,(hr l).symm⟩

def mul (x : level L m) (y : level L n) : level L (m+n) :=
  ⟨combine (val x) (val y),by
    obtain ⟨⟨⟨a,w⟩,i⟩,rfl⟩ := (quotient L m).surjective x
    obtain ⟨⟨⟨b,v⟩,j⟩,rfl⟩ := (quotient L n).surjective y
    exact ⟨⟨⟨a+b,Fin.append w v⟩,directSum i j⟩,(combine_encode w v i j).symm⟩⟩

lemma mul_mk (w : Fin a → L) (v : Fin b → L) (i : J a m) (j : J b n) :
    mul (mk w i) (mk v j) = mk (Fin.append w v) (directSum i j) :=
  ext (combine_encode w v i j)

lemma continuous_raw_prod {Z : Type} [TopologicalSpace Z] {f : Raw L m × Raw L n → Z}
    (h : ∀ (i j : Index L), Continuous (fun p : J i.1 m × J j.1 n =>
      f (⟨i,p.1⟩,⟨j,p.2⟩))) : Continuous f := by
  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  intro i
  apply (Homeomorph.prodComm _ _).isQuotientMap.continuous_iff.mpr
  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  intro j
  exact (h i j).comp continuous_swap

def pairs (L : Type) : Pairing (obj L) (obj L) (obj L) where
  pair _ _ := mul
  cont m n := by
    have : UCompactlyGeneratedSpace.{0} (Raw L m) := inferInstance
    have : UCompactlyGeneratedSpace.{0} (Raw L n) := inferInstance
    apply continuous_kprod_lift_left (quotient L m)
    apply continuous_kprod_lift_right (quotient L n)
    have hc : Continuous (fun p : Raw L m × Raw L n => mul (pack p.1) (pack p.2)) := by
      apply continuous_raw_prod
      rintro ⟨a,w⟩ ⟨b,v⟩
      change Continuous (fun p : J a m × J b n => mul (mk w p.1) (mk v p.2))
      simp only [mul_mk]
      exact (mk_cont _).comp Enriched.dsC
    exact @Continuous.comp _ _ _ (TopologicalSpace.compactlyGenerated.{0} (Raw L m × Raw L n)) instTopologicalSpaceProd _ _ _ hc (@continuous_from_kification_id.{0} (Raw L m × Raw L n) instTopologicalSpaceProd)
  left _ _ _ := ext rfl
  right _ _ x := by
    apply ext
    change combine (val x) none = none
    cases val x <;> rfl
  nat := by
    intro a b c d i j x y
    obtain ⟨⟨⟨k,w⟩,t⟩,rfl⟩ := (quotient L a).surjective x
    obtain ⟨⟨⟨l,v⟩,u⟩,rfl⟩ := (quotient L b).surjective y
    change mul (act i (mk w t)) (act j (mk v u)) =
      act (directSum i j) (mul (mk w t) (mk v u))
    rw [act_mk,act_mk,mul_mk,mul_mk,act_mk,Convolution.interchange]

lemma marks_union (f : V a → V b) (s t : Set (Mark L a)) :
    mapMarks f (s ∪ t) = mapMarks f s ∪ mapMarks f t := Set.image_union _ _ _
lemma marks_comp (f : V b → V c) (g : V a → V b) (s : Set (Mark L a)) :
    mapMarks f (mapMarks g s) = mapMarks (fun x => f (g x)) s := Set.image_image _ _ _
lemma join_zero (a b : ℕ) : joinV (0 : V a) (0 : V b) = 0 := by
  change (OrthogonalSpec.split a b).symm 0 = _
  rw [map_zero]
lemma act_real {i : J a b} (t : Total a b) (e : i = OnePoint.some t) (hz : t.vec = 0)
    (x : level L a) : val (act i x) = (val x).map
      (fun p => (p.1,t.emb p.2.1,mapMarks t.emb p.2.2)) := by
  subst i
  change move _ (val x) = _
  cases val x with
  | none => rfl
  | some p => rcases p with ⟨k,v,s⟩; simp [move,hz]

lemma mul_swap (i : J (b+a) (a+b))
    (h : ∀ x : V b, ∀ y : V a, realizes i (joinV x y) (joinV y x))
    (x : level L a) (y : level L b) : act i (mul y x) = mul x y := by
  obtain ⟨t,e,hz,_⟩ := h 0 0
  have E (u : V b) (v : V a) : t.emb (joinV u v) = joinV v u := by
    obtain ⟨p,ep,_,hp⟩ := h u v
    cases e.symm.trans ep
    exact hp
  apply ext
  rw [act_real t e hz]
  change (combine (val y) (val x)).map _ = combine (val x) (val y)
  cases val x <;> cases val y <;> simp [combine,marks_union,marks_comp,E,Nat.add_comm,Set.union_comm]

lemma mul_assoc (i : J (a+(b+c)) (a+b+c))
    (h : ∀ (x : V a) (y : V b) (z : V c),
      realizes i (joinV x (joinV y z)) (joinV (joinV x y) z))
    (x : level L a) (y : level L b) (z : level L c) :
    act i (mul x (mul y z)) = mul (mul x y) z := by
  obtain ⟨t,e,hz,_⟩ := h 0 0 0
  have E (u : V a) (v : V b) (w : V c) :
      t.emb (joinV u (joinV v w)) = joinV (joinV u v) w := by
    obtain ⟨p,ep,_,hp⟩ := h u v w
    cases e.symm.trans ep
    exact hp
  have E₁ (u : V a) : t.emb (joinV u (0 : V (b+c))) =
      joinV (joinV u (0 : V b)) (0 : V c) := by simpa only [join_zero] using E u 0 0
  have E₂ (w : V c) : t.emb (joinV (0 : V a) (joinV (0 : V b) w)) =
      joinV (0 : V (a+b)) w := by simpa only [join_zero] using E 0 0 w
  apply ext
  rw [act_real t e hz]
  change (combine (val x) (combine (val y) (val z))).map _ =
    combine (combine (val x) (val y)) (val z)
  cases val x <;> cases val y <;> cases val z <;>
    simp [combine,marks_union,marks_comp,E₁,E₂,E,Nat.add_assoc,Set.union_assoc]

def empty (L : Type) := mk (Fin.elim0 : Fin 0 → L) (unit 0)
lemma empty_val (L : Type) : val (empty L) = some (0,0,∅) := by
  change some (0,(0 : V 0),Set.range _) = _
  simp

lemma unit_l (i : J a (0+a)) (h : ∀ x, realizes i x (joinV (0 : V 0) x))
    (x : level L a) : mul (empty L) x = act i x := by
  obtain ⟨t,e,hz,_⟩ := h 0
  have E : (t.emb : V a → V (0+a)) = fun u => joinV (0 : V 0) u := by
    funext u
    obtain ⟨p,ep,_,hp⟩ := h u
    cases e.symm.trans ep
    exact hp
  apply ext
  rw [act_real t e hz]
  change combine (val (empty L)) (val x) = _
  rw [empty_val]
  cases val x <;> simp [combine,mapMarks,E]

lemma unit_r (i : J a (a+0)) (h : ∀ x, realizes i x (joinV x (0 : V 0)))
    (x : level L a) : mul x (empty L) = act i x := by
  obtain ⟨t,e,hz,_⟩ := h 0
  have E : (t.emb : V a → V (a+0)) = fun u => joinV u (0 : V 0) := by
    funext u
    obtain ⟨p,ep,_,hp⟩ := h u
    cases e.symm.trans ep
    exact hp
  apply ext
  rw [act_real t e hz]
  change combine (val x) (val (empty L)) = _
  rw [empty_val]
  rw [E]
  cases val x <;> simp [combine,mapMarks]

variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
    {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
    (h : Coherent d s)
open IndexGeometry.TOP05.Convolution (pairing actP onto liftP extP)
def eta (L : Type) (h : Coherent d s) : Map (𝟙_ Sp.{0}) (obj L) where
  level n :=
    ⟨⟨fun x => mk Fin.elim0 ((s n).symm x).down,
      (mk_cont _).comp (continuous_uliftDown.comp (s n).symm.continuous)⟩,by
        change mk _ ((s n).symm _).down = _
        rw [← h.1 n,(s n).symm_apply_apply]; exact mk_inf _⟩
  natural := by
    intro a b j x
    obtain ⟨⟨k⟩,rfl⟩ := (s a).surjective x
    change mk _ ((s b).symm _).down = act j (mk _ ((s a).symm _).down)
    rw [h.2.1,(s b).symm_apply_apply,(s a).symm_apply_apply,act_mk]

abbrev mu (L : Type) (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)) :
    Map (obj L ⊗ obj L) (obj L) := Convolution.liftPair (d _ _) (pairs L)

include h
lemma eta_zero (L : Type) : (eta L h).level 0 (s 0 ⟨unit 0⟩) = empty L := by
  change mk _ ((s 0).symm _).down = _
  rw [(s 0).symm_apply_apply]
  rfl

lemma one_ext_l {X Y : Sp.{0}} {f g : Map (𝟙_ Sp.{0} ⊗ X) Y}
    (e : ∀ a y, f.level _ ((d _ X).p 0 a (s 0 ⟨unit 0⟩) y) =
      g.level _ ((d _ X).p 0 a (s 0 ⟨unit 0⟩) y)) : f = g := by
  apply extP (d _ X)
  intro a b x y
  obtain ⟨⟨j⟩,rfl⟩ := (s a).surjective x
  have E := (pairing (d _ X)).nat j (unit b) (s 0 ⟨unit 0⟩) y
  rw [h.2.1,compose_unit,X.property.identity] at E
  change (d _ X).p _ _ _ _ = _ at E
  rw [E,f.natural,g.natural]
  exact congrArg _ (e b y)

lemma one_ext_r {X Y : Sp.{0}} {f g : Map (X ⊗ 𝟙_ Sp.{0}) Y}
    (e : ∀ a x, f.level _ ((d X _).p a 0 x (s 0 ⟨unit 0⟩)) =
      g.level _ ((d X _).p a 0 x (s 0 ⟨unit 0⟩))) : f = g := by
  apply extP (d X _)
  intro a b x y
  obtain ⟨⟨j⟩,rfl⟩ := (s b).surjective y
  have E := (pairing (d X _)).nat (unit a) j x (s 0 ⟨unit 0⟩)
  rw [h.2.1,compose_unit,X.property.identity] at E
  change (d X _).p _ _ _ _ = _ at E
  rw [E,f.natural,g.natural]
  exact congrArg _ (e a x)

omit h [SymmetricCategory Sp.{0}] in
lemma triple_ext {X Y : Sp.{0}} {f g : Map ((X ⊗ X) ⊗ X) Y}
    (e : ∀ a b c x y z, f.level _ ((d _ X).p _ c ((d X X).p a b x y) z) =
      g.level _ ((d _ X).p _ c ((d X X).p a b x y) z)) : f = g := by
  apply extP (d _ X)
  intro m c u z
  obtain ⟨a,b,j,x,y,rfl⟩ := onto (d X X) u
  have E := (pairing (d _ X)).nat j (unit c) ((d X X).p a b x y) z
  rw [actP,X.property.identity] at E
  change (d _ X).p _ _ _ _ = _ at E
  rw [E,f.natural,g.natural]
  exact congrArg _ (e a b c x y z)

@[instance_reducible] def ring (L : Type) (h : Coherent d s) : MonObj (obj L) where
  one := eta L h
  mul := mu L d
  one_mul := by
    rw [← tensorHom_id]
    apply one_ext_l h
    intro a y
    obtain ⟨l,r,hr,hu⟩ := h.2.2.2.2.2.1 a
    change (mu L d).level _ ((show Map _ _ from
      (show 𝟙_ Sp.{0} ⟶ obj L from eta L h) ⊗ₘ 𝟙 (obj L)).level _
      ((d _ _).p 0 a (s 0 ⟨unit 0⟩) y)) =
      (show Map _ _ from (λ_ (obj L)).hom).level _ _
    rw [h.2.2.1 _ _ _ _ (eta L h) (show Map _ _ from 𝟙 (obj L)),eta_zero,
      (hu _ _).1]
    unfold mu
    rw [liftP]
    exact unit_l l (fun x => (hr x).1) y
  mul_one := by
    rw [← id_tensorHom]
    apply one_ext_r h
    intro a x
    obtain ⟨l,r,hr,hu⟩ := h.2.2.2.2.2.1 a
    change (mu L d).level _ ((show Map _ _ from
      𝟙 (obj L) ⊗ₘ (show 𝟙_ Sp.{0} ⟶ obj L from eta L h)).level _
      ((d _ _).p a 0 x (s 0 ⟨unit 0⟩))) =
      (show Map _ _ from (ρ_ (obj L)).hom).level _ _
    rw [h.2.2.1 _ _ _ _ (show Map _ _ from 𝟙 (obj L)) (eta L h),eta_zero,
      (hu _ _).2]
    unfold mu
    rw [liftP]
    exact unit_r r (fun x => (hr x).2) x
  mul_assoc := by
    rw [← tensorHom_id,← id_tensorHom]
    apply triple_ext (d := d)
    intro a b c x y z
    obtain ⟨i,hr,hi⟩ := h.2.2.2.1 a b c
    let l : Map ((obj L ⊗ obj L) ⊗ obj L) (obj L ⊗ obj L) :=
      (show obj L ⊗ obj L ⟶ obj L from mu L d) ⊗ₘ 𝟙 (obj L)
    let r : Map (obj L ⊗ obj L ⊗ obj L) (obj L ⊗ obj L) :=
      𝟙 (obj L) ⊗ₘ (show obj L ⊗ obj L ⟶ obj L from mu L d)
    change (mu L d).level _ (l.level _ ((d _ _).p _ c ((d _ _).p a b x y) z)) =
      (mu L d).level _ (r.level _ ((show Map _ _ from (α_ (obj L) (obj L) (obj L)).hom).level _
        ((d _ _).p _ c ((d _ _).p a b x y) z)))
    rw [hi,r.natural,(mu L d).natural]
    unfold l r
    rw [h.2.2.1 _ _ _ _ (mu L d) (show Map _ _ from 𝟙 (obj L)),
      h.2.2.1 _ _ _ _ (show Map _ _ from 𝟙 (obj L)) (mu L d)]
    simp only [mu,liftP]
    exact (mul_assoc i hr x y z).symm

omit h in
theorem comm (L : Type) (h : Coherent d s) :
    letI := ring L h
    IsCommMonObj (obj L) := by
  let := ring L h
  constructor
  apply extP (d _ _)
  intro a b x y
  obtain ⟨i,hr,hi⟩ := h.2.2.2.2.1 a b
  change (mu L d).level _ ((show Map _ _ from (β_ (obj L) (obj L)).hom).level _
    ((d _ _).p a b x y)) = (mu L d).level _ ((d _ _).p a b x y)
  rw [hi,(mu L d).natural]
  simp only [mu,liftP]
  exact mul_swap i hr x y

def letter (l : L) : (obj L).val.level 1 := mk (fun _ : Fin 1 => l) (unit 1)

variable {S : Submonoid ℤ}
lemma product_letters (w : Fin k → Normal.Label S) :
    letI := ring (Normal.Label S) h
    monomial d s (𝟙 (obj (Normal.Label S))) letter k w = mk w (unit k) := by
  let := ring (Normal.Label S) h
  induction k with
  | zero =>
    have hw : w = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hw]
    exact eta_zero h _
  | succ k ih =>
    rw [monomial,ih]
    change (mu (Normal.Label S) d).level _
      ((d _ _).p _ 1 (mk (Fin.init w) (unit k)) (letter (w (Fin.last k)))) = _
    unfold mu
    rw [liftP]
    change mul (mk _ _) (mk (fun _ : Fin 1 => w (Fin.last k)) (unit 1)) = _
    rw [mul_mk,Convolution.dsUnit]
    have ew : Fin.append (Fin.init w) (fun _ : Fin 1 => w (Fin.last k)) = w := by
      funext i
      cases i using Fin.addCases with
      | left j => rw [Fin.append_left]; rfl
      | right j =>
        rw [Fin.append_right]
        have : j = 0 := Subsingleton.elim _ _
        subst j
        rfl
    rw [ew]
end IndexGeometry.TOP05.StrictBordismLocalization.Extension.Layer.Polynomial

namespace IndexGeometry.TOP05.StrictBordismLocalization.Extension.Layer.Polynomial
open OrthogonalSpec ConvolutionSpec StructuredBordismSpec Topology
open IndexGeometry.TOP05.Convolution (jext sSome sUnit)
open private isClosed_point weakHausdorff_quotient from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
variable {L : Type} {a b c k m n : ℕ}
open IndexGeometry.TOP05.Convolution (sends interchange dsUnit dsInfL dsInfR)
variable (A : Sp.{0})
abbrev Output (L : Type) (k n : ℕ) := Option (Data L n × A.val.level (n-k))
open Classical in
def key (w : Fin k → L) (f : V k →ₗᵢ[ℝ] V n) (x : A.val.level (n-k)) :
    Output A L k n :=
  if x = (A.val.level (n-k)).point then none else
    some (encode w (.some ⟨f,0,by simp⟩),x)

/-- Move the unused coordinates into the coefficient spectrum. We only use
the resulting function as a quotient map onto its image. The chosen basis
of the orthogonal complement need not vary continuously. -/
def normal (w : Fin k → L) : J (k+m) n → A.val.level m → Output A L k n
  | .none,_ => none
  | .some i,x => key A w (prefixFrame i) (A.val.act (.some (residual i)) x)

abbrev expand (k : ℕ) (u : J (k+a) n) (t : J m a) :=
  compose u (directSum (unit k) t)

lemma full_send (f : V k →ₗᵢ[ℝ] V n) (t : Total m (n-k)) (x : V k) (y : V m) :
    sends (expand k (.some (completion f)) (.some t)) (joinV x y)
      (f x + (complementBasis f (t.vec + t.emb y) : V n)) := by
  refine ((sUnit x).ds (sSome t y)).comp ⟨_,rfl,?_⟩
  rw [completion_join]
  exact zero_add _

lemma sends_unique {i : J a n} {x : V a} {y z : V n} (h : sends i x y)
    (h' : sends i x z) : y = z := by
  obtain ⟨t,rfl,rfl⟩ := h
  obtain ⟨u,e,hu⟩ := h'
  cases e
  exact hu

lemma full_unique (f g : V k →ₗᵢ[ℝ] V n) (t u : Total m (n-k))
    (e : expand k (.some (completion f)) (.some t) =
      expand k (.some (completion g)) (.some u)) : f = g ∧ OnePoint.some t = OnePoint.some u := by
  have H (x : V k) (y : V m) := sends_unique (e ▸ full_send f t x y :
    sends (expand k (.some (completion g)) (.some u)) _ _) (full_send g u x y)
  have h0 (y : V m) := H 0 y
  simp only [map_zero,zero_add] at h0
  have eq : f = g := by
    apply LinearIsometry.ext
    intro x
    have E := H x 0
    rw [h0] at E
    exact add_right_cancel E
  subst g
  refine ⟨rfl,jext fun x => ⟨_,sSome t x,?_⟩⟩
  have ht := (complementBasis f).injective (Subtype.ext (h0 x))
  rw [ht]
  exact sSome _ _

lemma normal_full (w : Fin k → L) (f : V k →ₗᵢ[ℝ] V n) (t : J m (n-k))
    (x : A.val.level m) :
    normal A w (expand k (.some (completion f)) t) x = key A w f (A.val.act t x) := by
  cases t using OnePoint.rec with
  | infty => simp [expand,normal,key,A.property.infinity]
  | coe t =>
    generalize he : expand k (.some (completion f)) (.some t) = j
    cases j with
    | none => cases he
    | some i =>
      obtain ⟨hf,ht⟩ := full_unique f (prefixFrame i) t (residual i)
        (he.trans (factor_completion i))
      rw [normal,← hf,← ht]

lemma normal_completed (w : Fin k → L) (f : V k →ₗᵢ[ℝ] V n)
    (x : A.val.level (n-k)) :
    normal A w (.some (completion f)) x = key A w f x := by
  simpa only [expand,dsUnit,compose_unit,A.property.identity] using
    normal_full A w f (unit (n-k)) x

lemma normal_balance (w : Fin k → L) (u : J (k+a) n) (t : J m a)
    (x : A.val.level m) : normal A w (expand k u t) x = normal A w u (A.val.act t x) := by
  cases u using OnePoint.rec with
  | infty => simp [expand,normal]
  | coe u =>
    have eq : expand k (OnePoint.some u) t = expand k (.some (completion (prefixFrame u)))
        (compose (.some (residual u)) t) := by
      unfold expand
      rw [factor_completion u,← compose_assoc,interchange,unit_compose]
    rw [eq,normal_full,A.property.composition]
    rfl

lemma perm_key (w : Fin k → L) (f : V k →ₗᵢ[ℝ] V n)
    (p : Equiv.Perm (Fin k)) (x : A.val.level (n-k)) :
    key A (w ∘ p.symm) (f.comp (Coefficient.axes p).toLinearIsometry) x = key A w f x := by
  unfold key
  split
  · rfl
  congr 2
  symm
  apply (same _ _ _ _).mpr
  refine Or.inr ⟨p,rfl,?_⟩
  apply congrArg OnePoint.some
  apply closed_coords.injective
  refine Prod.ext rfl ?_
  change (0 : V n) = 0 + f 0
  simp

lemma normal_perm (w : Fin k → L) (u : J (k+m) n) (p : Equiv.Perm (Fin k))
    (x : A.val.level m) :
    normal A (w ∘ p.symm) (compose u (directSum (Coefficient.perm p) (unit m))) x =
      normal A w u x := by
  cases u using OnePoint.rec with
  | infty => simp [normal]
  | coe i =>
    rw [factor_permuted,← show ∀ (j : J (k+(n-k)) n) (t : J m (n-k)),
      expand k j t = compose j (directSum (unit k) t) from fun _ _ => rfl,
      normal_full,perm_key]
    rfl

lemma normal_point (w : Fin k → L) (u : J (k+m) n) :
    normal A w u (A.val.level m).point = none := by
  cases u <;> simp [normal,A.property.based,key]

lemma zero_iff (w : Fin k → L) (u : J (k+m) n) (x : A.val.level m) :
    normal A w u x = none ↔
      ∃ (j : J (k+(n-k)) n) (t : J m (n-k)),
      u = expand k j t ∧ A.val.act t x = (A.val.level (n-k)).point := by
  constructor
  · cases u using OnePoint.rec with
    | infty => exact fun _ => ⟨∞,∞,by simp [expand],A.property.infinity _ _ x⟩
    | coe i =>
      intro e
      refine ⟨_,_,factor_completion i,?_⟩
      simpa [normal,key] using e
  · rintro ⟨j,t,rfl,ht⟩
    rw [normal_balance,ht,normal_point]

lemma key_inj (w w' : Fin k → L) (f g : V k →ₗᵢ[ℝ] V n) (x y : A.val.level (n-k))
    (hx : x ≠ (A.val.level (n-k)).point) (hy : y ≠ (A.val.level (n-k)).point)
    (e : key A w f x = key A w' g y) :
    ∃ p : Equiv.Perm (Fin k), w' = w ∘ p.symm ∧
      g = f.comp (Coefficient.axes p).toLinearIsometry ∧ x = y := by
  simp only [key,ite_eq_right hx,ite_eq_right hy,Option.some.injEq,Prod.mk.injEq] at e
  rcases (same _ _ _ _).mp e.1 with ⟨h,_⟩|⟨p,hp,hi⟩
  · cases h
  · exact ⟨p,hp,congrArg Total.emb (Option.some.inj hi),e.2⟩

def rotated (u : J (k+m) n) (p : Equiv.Perm (Fin k)) :=
  compose u (directSum (Coefficient.perm p) (unit m))


/-- Closed witnesses for equality can be taken in compact Thom spaces.
This description avoids making any topological assumption on A beyond CGWH. -/
lemma normal_iff (w w' : Fin k → L) (u : J (k+m) n) (v : J (k+b) n)
    (x : A.val.level m) (y : A.val.level b) :
    normal A w u x = normal A w' v y ↔
    (normal A w u x = none ∧ normal A w' v y = none) ∨
    ∃ (p : Equiv.Perm (Fin k)), w' = w ∘ p.symm ∧
      ∃ (j : J (k+(n-k)) n) (t : J m (n-k)) (t' : J b (n-k)),
        rotated u p = expand k j t ∧ v = expand k j t' ∧ A.val.act t x = A.val.act t' y := by
  constructor
  · intro e
    by_cases h : normal A w u x = none
    · exact Or.inl ⟨h,e.symm.trans h⟩
    have h' : normal A w' v y ≠ none := e ▸ h
    right
    cases u with
    | none => exact (h rfl).elim
    | some i =>
      cases v with
      | none => exact (h' rfl).elim
      | some l =>
        simp [normal,key,Ne] at h h'
        rw [normal,normal] at e
        obtain ⟨p,hp,hf,he⟩ := key_inj A _ _ _ _ _ _ h h' e
        refine ⟨p,hp,_,_,_,?_,factor_completion l,he⟩
        unfold expand
        rw [hf]
        exact factor_permuted i p
  · rintro (⟨e,f⟩|⟨p,rfl,j,t,t',hu,rfl,he⟩)
    · exact e.trans f.symm
    · unfold rotated at hu
      rw [← normal_perm A w u p,hu,normal_balance,normal_balance,he]

lemma proj_closed {T U : Type} [TopologicalSpace T] [TopologicalSpace U] [CompactSpace U]
    {R : T → U → Prop} (h : IsClosed {z : T × U | R z.1 z.2}) :
    IsClosed {x | ∃ u, R x u} := by
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext
  simp

lemma expand_cont (k : ℕ) {T : Type} [TopologicalSpace T]
    {i : T → J (k+a) n} {t : T → J m a} (hi : Continuous i) (ht : Continuous t) :
    Continuous (fun z => expand k (i z) (t z)) :=
  Enriched.compC.comp (hi.prodMk (Enriched.dsC.comp (continuous_const.prodMk ht)))

lemma closed_zero (w : Fin k → L) {T : Type} [TopologicalSpace T]
    {u : T → J (k+m) n} {x : T → A.val.level m} (hu : Continuous u) (hx : Continuous x) :
    IsClosed {z | normal A w (u z) (x z) = none} := by
  simp only [zero_iff]
  apply proj_closed
  apply proj_closed
  refine (isClosed_eq (hu.comp continuous_fst.fst)
    (expand_cont _ continuous_fst.snd continuous_snd)).inter ?_
  have := (A.property.convenient (n-k)).1
  exact (isClosed_point (A.property.convenient (n-k)).2 _).preimage
    ((A.property.continuous _ _).comp (continuous_snd.prodMk (hx.comp continuous_fst.fst)))

lemma closed_eq (w w' : Fin k → L) {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    {u : T → J (k+m) n} {x : T → A.val.level m}
    {v : T → J (k+b) n} {y : T → A.val.level b}
    (hu : Continuous u) (hx : Continuous x) (hv : Continuous v) (hy : Continuous y) :
    IsClosed {z | normal A w (u z) (x z) = normal A w' (v z) (y z)} := by
  simp only [normal_iff,Set.ofPred_or,Set.ofPred_exists,Set.ofPred_and]
  refine ((closed_zero A w hu hx).inter (closed_zero A w' hv hy)).union ?_
  apply isClosed_iUnion_of_finite
  intro p
  apply IsClosed.inter isClosed_const
  simp only [← Set.ofPred_and,← Set.ofPred_exists]
  apply proj_closed
  apply proj_closed
  apply proj_closed
  have hu' : Continuous (fun z => rotated (u z) p) :=
    Enriched.compC.comp (hu.prodMk continuous_const)
  refine (isClosed_eq (hu'.comp continuous_fst.fst.fst)
    (expand_cont _ continuous_fst.fst.snd continuous_fst.snd)).inter ?_
  refine (isClosed_eq (hv.comp continuous_fst.fst.fst)
    (expand_cont _ continuous_fst.fst.snd continuous_snd)).inter ?_
  exact (A.property.convenient (n-k)).2 (CompHaus.of _)
    ⟨_,(A.property.continuous _ _).comp (continuous_fst.snd.prodMk (hx.comp continuous_fst.fst.fst))⟩
    ⟨_,(A.property.continuous _ _).comp (continuous_snd.prodMk (hy.comp continuous_fst.fst.fst))⟩

lemma closed_sigma_probe {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)]
    {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] (f : T → Σ i, X i)
    (hf : Continuous f) (P : T → Prop)
    (h : ∀ (U : Type) [TopologicalSpace U] [CompactSpace U] [T2Space U]
      (u : U → T), Continuous u → ∀ (i : ι) (v : U → X i), Continuous v →
      (∀ z, f (u z) = ⟨i,v z⟩) → IsClosed {z | P (u z)}) : IsClosed {z | P z} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  let i := (f z).1
  let B := f ⁻¹' Set.range (@Sigma.mk ι X i)
  have hzB : z ∈ B := ⟨(f z).2,rfl⟩
  have hc : IsClosed B := isClosed_range_sigmaMk.preimage hf
  have ho : IsOpen B := isOpen_range_sigmaMk.preimage hf
  have : CompactSpace B := isCompact_iff_compactSpace.mp hc.isCompact
  have ex (x : B) : ∃ v : X i, f x.val = Sigma.mk i v := by
    obtain ⟨v,hv⟩ := x.property
    exact ⟨v,hv.symm⟩
  choose v hv using ex
  have cv : Continuous v := IsEmbedding.sigmaMk.continuous_iff.mpr
    ((hf.comp continuous_subtype_val).congr hv)
  have cl := h B Subtype.val continuous_subtype_val i v cv hv
  refine ⟨_,?_,ho.isOpenEmbedding_subtypeVal.isOpenMap _ cl.isOpen_compl,⟨⟨z,hzB⟩,hz,rfl⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hx

abbrev Charts (L : Type) (k n : ℕ) :=
  Σ p : (Fin k → L) × ℕ, J (k+p.2) n × A.val.level p.2
def chartEval (z : Charts A L k n) : Output A L k n :=
  normal A z.1.1 z.2.1 z.2.2

lemma chart_closed (L : Type) (k n : ℕ) (T : CompHaus.{0})
    (f g : C(T,Charts A L k n)) :
    IsClosed {z | chartEval A (f z) = chartEval A (g z)} := by
  apply closed_sigma_probe f f.continuous
  intro U _ _ _ u hu i v hv e
  apply closed_sigma_probe (g ∘ u) (g.continuous.comp hu)
  intro W _ _ _ r hr j s hs es
  simp only [Function.comp_apply] at es
  simp only [e,es]
  exact closed_eq A i.1 j.1 (hv.fst.comp hr) (hv.snd.comp hr) hs.fst hs.snd

def target (L : Type) (k n : ℕ) [Nonempty L] : BasedSpace.{0} :=
  letI := TopologicalSpace.coinduced (Set.rangeFactorization
    (chartEval A (L := L) (k := k) (n := n))) inferInstance
  based (Set.range (chartEval A (L := L) (k := k) (n := n)))
    ⟨none,⟨⟨(fun _ => Classical.arbitrary L,0),∞,(A.val.level 0).point⟩,rfl⟩⟩

variable [Nonempty L]
def chart (z : Charts A L k n) : target A L k n :=
  Set.rangeFactorization (chartEval A) z

def out (x : target A L k n) : Output A L k n :=
  (show Set.range (chartEval A) from x).val

lemma target_ext {x y : target A L k n} (e : out A x = out A y) : x = y := Subtype.ext e

lemma chart_q (L : Type) [Nonempty L] (k n : ℕ) :
    IsQuotientMap (chart A (L := L) (k := k) (n := n)) :=
  ⟨⟨rfl⟩,Set.rangeFactorization_surjective⟩

lemma target_good (L : Type) [Nonempty L] (k n : ℕ) : IsCGWH (target A L k n) := by
  have cg (p : (Fin k → L) × ℕ) :
      UCompactlyGeneratedSpace.{0} (J (k+p.2) n × A.val.level p.2) := by
    have := (A.property.convenient p.2).1
    exact Convolution.prodCG _
  have : UCompactlyGeneratedSpace.{0} (Charts A L k n) := inferInstance
  refine ⟨uCompactlyGeneratedSpace_of_coinduced (chart_q A L k n).continuous
    (chart_q A L k n).eq_coinduced, weakHausdorff_quotient (chart_q A L k n) ?_⟩
  intro K a b
  convert chart_closed A L k n K a b using 1
  ext x
  exact ⟨fun e => congrArg (out A) e,fun e => target_ext A e⟩


/- Project Day terms to one chosen arity. The remaining arities go to
the basepoint. The output topology was constructed before taking the
weak Hausdorff reflection in the Day product. -/
def select (k : ℕ) (u : J (a+b) n) (w : Fin m → L) (i : J m a) (x : A.val.level b) :
    target A L k n :=
  if h : m = k then chart A ⟨(h ▸ w,b),compose u (directSum (h ▸ i : J k a) (unit b)),x⟩
    else (target A L k n).point

lemma select_eq (u : J (a+b) n) (w : Fin k → L) (i : J k a) (x : A.val.level b) :
    select A k u w i x =
      chart A ⟨(w,b),compose u (directSum i (unit b)),x⟩ := by
  simp [select]

lemma select_read (u : J (a+b) n) (w : Fin k → L) (i : J k a) (x : A.val.level b) :
    out A (select A k u w i x) = normal A w (compose u (directSum i (unit b))) x := by
  rw [select_eq]
  rfl

lemma select_inf (k : ℕ) (u : J (a+b) n) (w : Fin m → L) (x : A.val.level b) :
    select A k u w (∞ : J m a) x = (target A L k n).point := by
  by_cases e : m = k
  · subst m
    apply target_ext
    rw [select_read,dsInfL,compose_infty]
    rfl
  · simp [select,e]

lemma select_eq_of_encode (k : ℕ) (u : J (a+b) n) (w : Fin m → L) (v : Fin c → L)
    (i : J m a) (j : J c a) (x : A.val.level b)
    (e : encode w i = encode v j) :
    select A k u w i x = select A k u v j x := by
  by_cases h : m = c
  · subst c
    by_cases he : m = k
    · subst m
      rcases (same _ _ _ _).mp e with ⟨rfl,rfl⟩|⟨p,rfl,rfl⟩
      · rw [select_inf,select_inf]
      apply target_ext
      rw [select_read,select_read]
      have hp := normal_perm A w (compose u (directSum i (unit b))) p x
      rw [← compose_assoc,interchange,unit_compose] at hp
      exact hp.symm
    · simp [select,he]
  · cases i using OnePoint.rec <;> cases j using OnePoint.rec <;>
      first | rw [select_inf,select_inf] | simp [encode,h] at e

def term (k : ℕ) (u : J (a+b) n) (z : level L a) (x : A.val.level b) : target A L k n :=
  let p := ((quotient L a).surjective z).choose
  select A k u p.1.2 p.2 x

lemma term_mk (k : ℕ) (u : J (a+b) n) (w : Fin m → L) (i : J m a) (x : A.val.level b) :
    term A k u (mk w i) x = select A k u w i x :=
  select_eq_of_encode A k u _ _ _ _ x (congrArg val ((quotient L a).surjective (mk w i)).choose_spec)

lemma term_balance (k : ℕ) {l : ℕ} (i : J a c) (j : J b l) (u : J (c+l) n)
    (z : level L a) (x : A.val.level b) :
    term A k (compose u (directSum i j)) z x = term A k u (act i z) (A.val.act j x) := by
  obtain ⟨⟨⟨m,w⟩,t⟩,rfl⟩ := (quotient L a).surjective z
  change term A k _ (mk w t) _ = term A k _ (act i (mk w t)) _
  rw [act_mk,term_mk,term_mk]
  by_cases e : m = k
  · subst m
    apply target_ext
    rw [select_read,select_read,← normal_balance A w _ j x]
    unfold expand
    rw [← compose_assoc,interchange,compose_unit,← compose_assoc,interchange,compose_unit,unit_compose]
  · simp [select,e]

lemma term_zero (k : ℕ) (u : J (a+b) n) (z : level L a) (x : A.val.level b)
    (h : u = ∞ ∨ z = (level L a).point ∨ x = (A.val.level b).point) :
    term A k u z x = (target A L k n).point := by
  by_cases hz : z = (level L a).point
  · subst z
    change term A k _ (mk (Fin.elim0 : Fin 0 → L) ∞) _ = _
    rw [term_mk,select_inf]
  obtain ⟨⟨⟨m,w⟩,i⟩,rfl⟩ := (quotient L a).surjective z
  change term A k _ (mk w i) _ = _
  rw [term_mk]
  by_cases e : m = k
  · subst m
    apply target_ext
    rw [select_read]
    rcases h with rfl|e|rfl
    · rw [infty_compose]; rfl
    · contradiction
    · rw [normal_point]; rfl
  · simp [select,e]

open TopologicalSpace
private theorem local_compact (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] :
    LocallyCompactSpace T := inferInstance
lemma term_cont (L : Type) [Nonempty L] (k a b n : ℕ) :
    Continuous (fun p : J (a+b) n × Spaces.product (level L a) (A.val.level b) =>
      term A k p.1 p.2.1 p.2.2) := by
  have := LevelModel.prodCG (level L a) (A.val.level b)
  have := Convolution.prodCG (m := a+b) (n := n) (Spaces.product (level L a) (A.val.level b))
  apply continuous_from_uCompactlyGeneratedSpace.{0}
  intro K g
  have : LocallyCompactSpace K := local_compact K
  have hx := (LevelModel.rawPair (level L a) (A.val.level b)).comp g.continuous.snd
  have hc : Continuous (fun p : level L a × K => term A k (g p.2).1 p.1 (g p.2).2.2) := by
    apply (quotient L a).continuous_lift_prod_left
    apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
    apply continuous_sigma
    rintro ⟨m,w⟩
    change Continuous (fun p : J m a × K => term A k (g p.2).1 (mk w p.1) (g p.2).2.2)
    simp only [term_mk]
    by_cases e : m = k
    · subst m
      simp only [select_eq]
      exact (chart_q A L k n).continuous.comp (continuous_sigmaMk.comp
        ((Enriched.compC.comp ((g.continuous.fst.comp continuous_snd).prodMk
          (Enriched.dsC.comp (continuous_fst.prodMk continuous_const)))).prodMk
          (hx.snd.comp continuous_snd)))
    · simp only [select,dite_eq_right e]
      exact continuous_const
  exact hc.comp (hx.fst.prodMk continuous_id)

def project (L : Type) [Nonempty L] (k n : ℕ) :
    BasedMap (Convolution.L (obj L) A n) (target A L k n) :=
  Convolution.descend (obj L) A (target_good A L k n)
    (fun p => term A k p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (continuous_sigma fun a => continuous_sigma fun b => term_cont A L k a b n)
    (fun _ h => term_zero A k _ _ _ h)
    (fun i j u z x => term_balance A k i j u z x)

variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
    {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
    {S : Submonoid ℤ} (h : Coherent d s)

def observe (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)) (L : Type) [Nonempty L] (k n : ℕ)
    (x : (obj L ⊗ A).val.level n) : Output A L k n :=
  out A (project A L k n ((d (obj L) A).equiv n |>.symm <| x))

omit [SymmetricCategory Sp.{0}] in
lemma observe_base (L : Type) [Nonempty L] (k n : ℕ) :
    observe A d L k n ((obj L ⊗ A).val.level n).point = none := by
  unfold observe
  rw [← (d (obj L) A).base n,Homeomorph.symm_apply_apply,BasedMap.point_eq]
  rfl

variable [Nonempty (Normal.Label S)]
include h in
lemma observe_cell (w : Fin k → Normal.Label S) (f : V k →ₗᵢ[ℝ] V n)
    (x : A.val.level (n-k)) :
    letI := ring (Normal.Label S) h
    observe A d (Normal.Label S) k n
      (TensorTest.cell d s (B := obj (Normal.Label S)) letter f w x) = key A w f x := by
  let := ring (Normal.Label S) h
  unfold TensorTest.cell observe
  rw [product_letters h,Convolution.actP,Homeomorph.symm_apply_apply]
  change out A (term A k (.some (completion f)) (mk w (unit k)) x) = _
  rw [term_mk,select_read,dsUnit,compose_unit,normal_completed]

end IndexGeometry.TOP05.StrictBordismLocalization.Extension.Layer.Polynomial

namespace IndexGeometry.TOP05.StrictBordismLocalization.Extension
open OrthogonalSpec ConvolutionSpec StructuredBordismSpec
open Layer.Polynomial

/-- The free commutative test spectrum detects nonzero full frames and
distinguishes their orbits even after tensoring with the original algebra. -/
theorem layerFibers : layerFibersType := by
  intro _ _ d s h A _ _ p hp G r n hn
  let S := LocalizationSpec.away p hp
  let L := Normal.Label S
  have : Nonempty (Normal.Label S) := ⟨⟨⟨1,by simp⟩,(Attachment.Y 1).point⟩⟩
  let := Layer.Polynomial.ring L h
  have := Layer.Polynomial.comm L h
  apply Layer.TensorTest.fibers h (B := Layer.Polynomial.obj L) Layer.Polynomial.letter G
  · intro f w x hx e
    have eq := congrArg (observe A d L (r+1) n) e
    rw [observe_cell A h,observe_base] at eq
    simp [key,hx] at eq
  · intro f g w v x y hx hy e
    have eq := congrArg (observe A d L (r+1) n) e
    rw [observe_cell A h,observe_cell A h] at eq
    exact key_inj A w v f g x y hx hy eq
end IndexGeometry.TOP05.StrictBordismLocalization.Extension
