import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Diagonal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.TwistedTriangle

noncomputable section
open Set Topology
open scoped OnePoint unitInterval
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapClassData
open SmoothManifolds.EuclideanTubularData SmoothManifolds.EmbeddedData
namespace IndexGeometry.TOP05.TwistedTriangle
open CollapseSpec Collapse DiagonalSpec TwistedSpec
set_option maxHeartbeats 1000000

theorem reversedSign : TwistedSpec.reversedSign := by
  intro n q M _ S j D v w z a b V W hv hw hz hk ha hb hV hW
  have h0 : (v 0).val.2 = 0 := congrArg (fun y : NormalTotal S j => y.val.2) hv
  have h := Diagonal.mulAtZero hV h0 (r := fun t => (1 + D.a * ‖(v t).val.2‖)⁻¹)
    (by exact (continuousAt_const.add (continuousAt_const.mul hV.continuousAt.norm)).inv₀ (by simp [h0])) (by simp [h0])
  constructor
  · rw [show a - b + V = a + V - b by abel]
    exact (ha.add h).sub hb
  · rw [neg_sub]
    exact Diagonal.sign D (fun t => (v t).val.1) w z a b W hz hw hk ha hb hW

theorem rotation : TwistedSpec.rotation := by
  intro n q M _ S j
  constructor
  · unfold rot
    fun_prop
  intro x u v w _ hv hw
  refine ⟨by simp [rot],by simp [rot,sub_eq_add_neg,add_comm],?_⟩
  intro θ
  have e : (rot θ u v w).2 + u = -(Real.sin θ • v) + Real.cos θ • w := by
    simp only [rot]
    abel
  rw [e]
  let N := normalFiber S j x
  refine ⟨N.add_mem (N.smul_mem _ hv) (N.smul_mem _ hw),
    N.add_mem (N.neg_mem (N.smul_mem _ hv)) (N.smul_mem _ hw),?_⟩
  have h := Real.sin_sq_add_cos_sq θ
  simp only [rot,Real.cos_neg,Real.sin_neg,neg_zero,zero_sub]
  apply Prod.ext
  · change _ = v
    conv_rhs => rw [← one_smul ℝ v,← h]
    module
  · change _ = w
    conv_rhs => rw [← one_smul ℝ w,← h]
    module

section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def Track (f : I → X → Y) :=
  IsOpenEmbedding (fun p : I × X => (p.1,f p.1 p.2))

lemma Track.comp {f : I → X → Y} {g : I → Y → Z} (hg : Track g) (hf : Track f) :
    Track (fun t => g t ∘ f t) := IsOpenEmbedding.comp hg hf

lemma fixed {f : X → Y} (h : IsOpenEmbedding f) : Track (fun _ => f) :=
  IsOpenEmbedding.id.prodMap h

lemma Track.first {f : I → X → Y} (h : Track f) (Z : Type) [TopologicalSpace Z] :
    Track (fun t => Prod.map (f t) (id : Z → Z)) :=
  (Homeomorph.prodAssoc I Y Z).isOpenEmbedding.comp
    ((IsOpenEmbedding.prodMap h IsOpenEmbedding.id).comp
      (Homeomorph.prodAssoc I X Z).symm.isOpenEmbedding)

lemma Track.second {f : I → X → Y} (h : Track f) (Z : Type) [TopologicalSpace Z] :
    Track (fun t => Prod.map (id : Z → Z) (f t)) :=
  (fixed (Homeomorph.prodComm Y Z).isOpenEmbedding).comp
    ((h.first Z).comp (fixed (Homeomorph.prodComm Z X).isOpenEmbedding))

lemma shear {V : Type} [NormedAddCommGroup V] (g : I × X → V) (cg : Continuous g) :
    Track (fun t (p : X × V) => (p.1,g (t,p.1) + p.2)) :=
  (Homeomorph.prodAssoc I X V).isOpenEmbedding.comp
    ((Diagonal.translate g cg).isOpenEmbedding.comp
      (Homeomorph.prodAssoc I X V).symm.isOpenEmbedding)

def Related (f g : X → Y) : Prop :=
  ∃ F G : C(OnePoint Y,OnePoint X), ⇑F = collapse f ∧ ⇑G = collapse g ∧ F.HomotopicRel G {∞}

lemma Related.symm {f g : X → Y} (h : Related f g) : Related g f := by
  obtain ⟨F,G,hf,hg,h⟩ := h
  exact ⟨G,F,hg,hf,h.symm⟩

lemma Related.trans {f g k : X → Y} (h : Related f g) (e : Related g k) : Related f k := by
  obtain ⟨F,G,hf,hg,h⟩ := h
  obtain ⟨A,B,ha,hb,e⟩ := e
  have : G = A := ContinuousMap.ext fun x => congrFun (hg.trans ha.symm) x
  subst A
  exact ⟨F,B,hf,hb,h.trans e⟩

lemma related [T2Space Y] [LocallyCompactSpace Y] (a : I → X → Y) (ha : Track a)
    {f g : X → Y} (h : a 0 = f) (k : a 1 = g) : Related f g := by
  subst f; subst g
  exact ⟨⟨_,continuous_collapse (openSlice a ha 0)⟩,
    ⟨_,continuous_collapse (openSlice a ha 1)⟩,rfl,rfl,isotopy a ha _ _ rfl rfl⟩

end

variable {n q : ℕ} {M : Type} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {j : M → Euclidean q}
local notation "V" => Euclidean q
local notation "N" => NormalTotal S j
variable (D : Tubes S j)
local notation "A" => addTube S j D.a

/-- Reverse the two successive collapses on their common finite locus.
The first component of the diagonal tube is fixed by its square. -/
def initial (p : N × V) := (A p.1,(D.k (p.1.val.1,p.2)).2)

lemma initial_eq (p : N × V) :
    A (initial D p).2 = j p.1.val.1 + radial D.b p.2 :=
  congrArg Prod.snd (D.square p.1.val.1 p.2)

lemma initial_collapse : composite D = collapse (initial D) := by
  funext p
  cases p with
  | infty => rfl
  | coe p =>
    rcases p with ⟨y,w⟩
    change (OnePoint.map (fun v : N => (v,v.val.1)) (inverse A y)).elim ∞ _ =
      inverse (initial D) (y,w)
    by_cases h : y ∈ range A
    · obtain ⟨v,rfl⟩ := h
      rw [inside D.emb.injective]
      change pair (OnePoint.some v,OnePoint.map Prod.snd (inverse D.k (v.val.1,w))) = _
      by_cases k : (v.val.1,w) ∈ range D.k
      · obtain ⟨⟨x,z⟩,e⟩ := k
        have hx : (D.k (x,z)).1 = x := congrArg Prod.fst (D.square x z)
        have ex : x = v.val.1 := hx.symm.trans (congrArg Prod.fst e)
        subst x
        rw [(finite_iff D.diag.injective _ _).mpr e]
        have hi : Function.Injective (initial D) := by
          rintro ⟨a,b⟩ ⟨c,d⟩ he
          have : a = c := D.emb.injective (congrArg Prod.fst he)
          subst c
          have hs := congrArg Prod.snd he
          have hd := D.diag.injective
            (Prod.ext ((congrArg Prod.fst (D.square a.val.1 b)).trans
              (congrArg Prod.fst (D.square a.val.1 d)).symm) hs)
          have hb := congrArg Prod.snd hd
          exact Prod.ext rfl hb
        have hs := congrArg Prod.snd e
        exact ((finite_iff hi (A v,w) (v,z)).mpr (Prod.ext rfl hs)).symm
      rw [outside k,outside (e := initial D) (y := (A v,w)) ?_]
      · rfl
      rintro ⟨⟨a,z⟩,he⟩
      have : a = v := D.emb.injective (congrArg Prod.fst he)
      subst a
      have hx := congrArg Prod.fst (D.square v.val.1 z)
      have hs := congrArg Prod.snd he
      exact k ⟨(v.val.1,z),Prod.ext hx hs⟩
    rw [outside h,outside (e := initial D) (y := (y,w))
      (fun ⟨z,hz⟩ => h ⟨z.1,congrArg Prod.fst hz⟩)]
    rfl

def radius (q : ℕ) : Radius (Euclidean q) :=
  ⟨norm,continuous_norm,norm_nonneg,fun a ha x => by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]⟩

lemma radTrack {c : ℝ} (hc : 0 ≤ c) : Track (fun t => @radial q (t.val * c)) :=
  shrinking (radius q) hc

lemma radOpen {c : ℝ} (hc : 0 ≤ c) : IsOpenEmbedding (@radial q c) := by
  simpa using openSlice (fun t => @radial q (t.val * c)) (radTrack hc) 1

attribute [local instance] Collapse.normalAction Collapse.normalActionCont

/-- Scaling both coordinates leaves room for two displacements of norm
strictly less than 1/(2b) inside the evaluation tube of radius 1/b. -/
def small (t : I) (p : N × V) : N × V :=
  (shrink (normalRadius S j) (2*D.b) t p.1,radial (t.val * (2*D.b)) p.2)

lemma smallTrack : Track (small D) := by
  have h : 0 ≤ 2*D.b := mul_nonneg (by norm_num) D.hb.le
  have hn : Track (shrink (normalRadius S j) (2*D.b)) := shrinking _ h
  exact ((radTrack (q := q) h).second N).comp (hn.first V)

lemma smallZero : small D 0 = id := by
  funext p
  simp [small,shrink,radial]

def liftPair (p : V × N) := (p.1,A p.2)

lemma liftOpen : IsOpenEmbedding (liftPair D) := IsOpenEmbedding.id.prodMap D.emb

/-- Check openness in ambient coordinates and lift back through the embedding tube. -/
lemma liftRelated [T2Space M] (f g : N × V → V × N)
    (a : I → N × V → V × V) (ha : Track a)
    (h : a 0 = liftPair D ∘ f) (k : a 1 = liftPair D ∘ g)
    (mem : ∀ t p, (a t p).2 ∈ range A) : Related f g := by
  let := D.emb.locallyCompactSpace
  choose w hw using mem
  let b := fun t p => ((a t p).1,w t p)
  have eq (t : I) : liftPair D ∘ b t = a t := funext fun p => Prod.ext rfl (hw t p)
  have hb : Track b := by
    unfold Track
    apply IsOpenEmbedding.of_comp _ (IsOpenEmbedding.id.prodMap (liftOpen D))
    have e : Prod.map (id : I → I) (liftPair D) ∘ (fun p : I × N × V => (p.1,b p.1 p.2)) =
        fun p : I × N × V => (p.1,a p.1 p.2) :=
      funext fun p => Prod.ext rfl (congrFun (eq p.1) p.2)
    rw [e]
    exact ha
  exact related b hb (funext fun p => (liftOpen D).injective (congrFun ((eq 0).trans h) p))
    (funext fun p => (liftOpen D).injective (congrFun ((eq 1).trans k) p))

lemma initOpen (cj : Continuous j) : IsOpenEmbedding (initial D) := by
  apply IsOpenEmbedding.of_comp _ (liftOpen D)
  have e : liftPair D ∘ initial D = Prod.map A id ∘
      (Diagonal.translate (fun v : N => j v.val.1) (cj.comp continuous_subtype_val.fst)) ∘
      Prod.map id (@radial q D.b) := funext fun p => Prod.ext rfl (initial_eq D p)
  rw [e]
  exact (D.emb.prodMap IsOpenEmbedding.id).comp
    ((Homeomorph.isOpenEmbedding _).comp (IsOpenEmbedding.id.prodMap (radOpen D.hb.le)))

def lastTube (t : I) (p : N × V) : V × N :=
  (t.val • A p.1 - radial (t.val * D.b) p.2,p.1)

def negHomeo (q : ℕ) : Euclidean q ≃ₜ Euclidean q where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_id.neg
  continuous_invFun := continuous_id.neg

lemma lastTrack : Track (lastTube D) := by
  have h := shear (fun p : I × N => p.1.val • A p.2)
    ((continuous_subtype_val.comp continuous_fst).smul (D.emb.continuous.comp continuous_snd))
  exact (fixed (Homeomorph.prodComm N V).isOpenEmbedding).comp (h.comp
    ((fixed (IsOpenEmbedding.id.prodMap (negHomeo q).isOpenEmbedding)).comp
      ((radTrack D.hb.le).second N)))

lemma normRad {c : ℝ} (hc : 0 ≤ c) (z : V) : ‖radial c z‖ ≤ ‖z‖ := by
  have h : 0 < 1 + c * ‖z‖ := by positivity
  rw [radial,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_eq_div,div_le_iff₀ h]
  nlinarith [mul_nonneg (norm_nonneg z) (mul_nonneg hc (norm_nonneg z))]

lemma smallBound (z : V) : D.b * ‖radial (2*D.b) z‖ < 1/2 := by
  have hb := D.hb
  have h : 0 < 1 + 2*D.b * ‖z‖ := by positivity
  rw [radial,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_eq_div,
    ← mul_div_assoc,div_lt_iff₀ h]
  linarith

lemma inTube (x : M) (z : V) (hz : D.b * ‖z‖ < 1) : j x + z ∈ range A := by
  let y := (1 - D.b * ‖z‖)⁻¹ • z
  have h : 0 < 1 - D.b * ‖z‖ := by linarith
  have e : radial D.b y = z := by
    unfold radial y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),
      show 1 + D.b * ((1 - D.b * ‖z‖)⁻¹ * ‖z‖) = (1 - D.b * ‖z‖)⁻¹ by field_simp; ring,
      inv_inv,smul_inv_smul₀ h.ne']
  refine ⟨(D.k (x,y)).2,?_⟩
  rw [← e] -- use the tube square at the uncompressed coordinate
  exact congrArg Prod.snd (D.square x y)

def centerPoint (v : N) := A (compressNormal S j (2*D.b) v)
def offset (v : N) := radial D.a (radial (2*D.b) v.val.2)
def step (z : V) := radial D.b (radial (2*D.b) z)

lemma center_eq (v : N) : centerPoint D v = j v.val.1 + offset D v := by
  unfold centerPoint
  rw [compress_formula]
  rfl

lemma centerOpen : IsOpenEmbedding (centerPoint D) :=
  D.emb.comp (openSlice _ (shrinking (normalRadius S j) (mul_nonneg (by norm_num) D.hb.le)) 1)

lemma stepOpen : IsOpenEmbedding (step D) :=
  (radOpen D.hb.le).comp (radOpen (mul_nonneg (by norm_num) D.hb.le))

lemma room (v : N) (z : V) (s t : I) :
    j v.val.1 + (s.val • offset D v + t.val • step D z) ∈ range A := by
  have bound (a : I) (c : ℝ) (hc : 0 ≤ c) (u : V) :
      D.b * ‖a.val • radial c (radial (2*D.b) u)‖ < 1/2 := by
    apply lt_of_le_of_lt _ (smallBound D u)
    apply mul_le_mul_of_nonneg_left _ D.hb.le
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg a.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) a.property.2).trans (normRad hc _)
  apply inTube
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_add_le _ _) D.hb.le)
  rw [mul_add]
  exact (add_lt_add (bound s _ D.ha.le v.val.2) (bound t _ D.hb.le z)).trans_le (by norm_num)

/-- Move the center of the second disk from the embedded base point
to the first ambient point. -/
def firstMove (t : I) (p : N × V) :=
  (centerPoint D p.1, (j p.1.val.1 + t.val • offset D p.1) + step D p.2)

/-- Keeping the difference of the ambient points fixed, translate both
until the second point is the center. The first then has negative offset. -/
def secondMove (t : I) (p : N × V) :=
  (centerPoint D p.1 - t.val • step D p.2,centerPoint D p.1 + (1-t.val) • step D p.2)

lemma offsetCont : Continuous (offset D) := by
  have cv : Continuous (fun v : N => v.val.2) := continuous_subtype_val.snd
  have cr := (radOpen (q := q) (c := 2 * D.b) (mul_nonneg (by norm_num) D.hb.le)).continuous
  exact (radOpen (q := q) D.ha.le).continuous.comp (cr.comp cv)

lemma firstTrack (cj : Continuous j) : Track (firstMove D) := by
  have co := offsetCont D
  have h := shear (fun p : I × N => j p.2.val.1 + p.1.val • offset D p.2)
    ((cj.comp (continuous_subtype_val.comp continuous_snd).fst).add
      ((continuous_subtype_val.comp continuous_fst).smul (co.comp continuous_snd)))
  have k := (fixed ((centerOpen D).prodMap (IsOpenEmbedding.id (X := V)))).comp
    (h.comp (fixed ((IsOpenEmbedding.id (X := N)).prodMap (stepOpen D))))
  convert k using 1
  funext t p
  rfl

lemma secondTrack : Track (secondMove D) := by
  let sw := Homeomorph.prodComm V V
  have h := shear (fun p : I × V => -(p.1.val • p.2))
    (((continuous_subtype_val.comp continuous_fst).smul continuous_snd).neg)
  have k := (fixed (Diagonal.translate (id : V → V) continuous_id).isOpenEmbedding).comp
    ((fixed sw.isOpenEmbedding).comp (h.comp
      (fixed (sw.isOpenEmbedding.comp ((centerOpen D).prodMap (stepOpen D))))))
  convert k using 1
  funext t p
  change (centerPoint D p.1 - t.val • step D p.2,centerPoint D p.1 + (1-t.val) • step D p.2) =
    (-(t.val • step D p.2) + centerPoint D p.1, (-(t.val • step D p.2) + centerPoint D p.1) + step D p.2)
  rw [sub_smul,one_smul]
  exact Prod.ext (by dsimp; abel) (by dsimp; abel)

lemma travel [T2Space M] (cj : Continuous j) :
    Related (initial D ∘ small D 1) (lastTube D 1 ∘ small D 1) := by
  have h₁ (t : I) (p : N × V) : (firstMove D t p).2 ∈ range A := by
    simpa [firstMove,add_assoc] using room D p.1 p.2 t 1
  have h₂ (t : I) (p : N × V) : (secondMove D t p).2 ∈ range A := by
    simpa [secondMove,center_eq,add_assoc] using room D p.1 p.2 1 (σ t)
  choose w hw using h₁ 1
  let m := fun p : N × V => (centerPoint D p.1,w p)
  have e : firstMove D 1 = liftPair D ∘ m :=
    funext fun p => Prod.ext rfl (hw p).symm
  refine (liftRelated D _ m _ (firstTrack D cj) ?_ e h₁).trans
    (liftRelated D m _ _ (secondTrack D) ?_ ?_ h₂)
  · funext p
    apply Prod.ext
    · rfl
    change _ = A (initial D (small D 1 p)).2
    rw [initial_eq]
    simp [firstMove,step,small]
    rfl
  · rw [← e]
    funext p
    simp [firstMove,secondMove,center_eq]
  · funext p
    change (centerPoint D p.1 - (1 : I).val • step D p.2,
      centerPoint D p.1 + (1-(1 : I).val) • step D p.2) =
      ((1 : I).val • centerPoint D p.1 - radial ((1 : I).val * D.b)
        (radial ((1 : I).val * (2*D.b)) p.2),centerPoint D p.1)
    simp [step]

/-- The graph isotopy uses two ambient shears. This directly realizes
the sign of the bundle rotation on the compactified spaces. -/
theorem secondTriangle : TwistedSpec.secondTriangle := by
  intro n q M _ _ S j D cj
  let : T2Space M := by
    refine T2Space.of_injective_continuous ?_ cj
    intro x y h
    have e : addTube S j D.a (normalZero S j x) = addTube S j D.a (normalZero S j y) := by
      simp [addTube,normalZero,h]
    exact congrArg (fun v : NormalTotal S j => v.val.1) (D.emb.injective e)
  let := D.emb.locallyCompactSpace
  have shrinkBoth (f : NormalTotal S j × Euclidean q → Euclidean q × NormalTotal S j)
      (hf : IsOpenEmbedding f) : Related f (f ∘ small D 1) :=
    related _ ((fixed hf).comp (smallTrack D)) (by rw [smallZero]; rfl) rfl
  have h := ((shrinkBoth _ (initOpen D cj)).trans (travel D cj)).trans
    ((shrinkBoth _ (openSlice _ (lastTrack D) 1)).symm.trans
      (related _ (lastTrack D) rfl rfl).symm)
  obtain ⟨F,G,hf,hg,H⟩ := h
  refine ⟨F,G,hf.trans (initial_collapse D).symm,hg.trans ?_,H⟩
  funext p
  cases p with
  | infty => rfl
  | coe p =>
    exact (finite_iff (openSlice _ (lastTrack D) 0).injective p (p.2,-p.1)).mpr
      (by simp [lastTube,radial])

end IndexGeometry.TOP05.TwistedTriangle
