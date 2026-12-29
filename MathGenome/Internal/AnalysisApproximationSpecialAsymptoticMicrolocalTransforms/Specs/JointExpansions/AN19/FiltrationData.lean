import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.OperatorSheaf

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05
universe u
namespace JointExpansions.AN19.FiltrationSpec
open OperatorSpec AnalyticSpec

variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
variable (M N : Modules (operatorSheaf O))

/-- Only values on subopens of B matter for a filtration on B. -/
abbrev Pieces := (U : Opens X) → ℤ → Set (Sections M U)

variable {M N} (F : Pieces O M)

def inPieceAt {U : Opens X} (x : U) (k : ℤ) (m : Sections M U) : Prop :=
  ∃ (V : Opens X) (h : V ≤ U), x.val ∈ V ∧ restrict M h m ∈ F V k

/-- Additive subsheaves, increasing and exhaustive on stalks, with a locally
uniform lower bound. Order zero includes multiplication by functions. -/
def filteredOn (B : Opens X) : Prop :=
  (∀ U : Opens X, U ≤ B → ∀ k : ℤ,
    (0 ∈ F U k) ∧
    (∀ a ∈ F U k, ∀ b ∈ F U k, a - b ∈ F U k) ∧
    (∀ (V : Opens X) (h : V ≤ U), ∀ m ∈ F U k, restrict M h m ∈ F V k) ∧
    (∀ m : Sections M U, (∀ x : U, inPieceAt O F x k m) → m ∈ F U k) ∧
    (∀ l, k ≤ l → F U k ⊆ F U l) ∧
    (∀ m ∈ F U k, ∀ d : ℤ, ∀ P : Scalars (operatorSheaf O) U,
      P ∈ filtration O U d → P • m ∈ F U (k+d))) ∧
  (∀ U : Opens X, U ≤ B → ∀ (m : Sections M U) (x : U), ∃ k, inPieceAt O F x k m) ∧
  (∀ x : B, ∃ V : Opens X, x.val ∈ V ∧ V ≤ B ∧ ∃ b : ℤ,
    ∀ W : Opens X, W ≤ V → ∀ k < b, ∀ m ∈ F W k, m = 0)

variable {r : ℕ}

def shiftedOrder (d : Fin r → ℤ) (U : Opens X) (k : ℤ) :
    Set (Fin r → Scalars (operatorSheaf O) U) :=
  {a | ∀ j, a j ∈ filtration O U (k - d j)}

def generatedPieces {U : Opens X} (d : Fin r → ℤ) (s : Fin r → Sections M U) :
    Pieces O M := fun V k => {m | ∀ x : V, ∃ (W : Opens X) (i : W ≤ V) (j : W ≤ U),
      x.val ∈ W ∧ ∃ a ∈ shiftedOrder O d W k, familyMap M s j a = restrict M i m}

/-- Inverse image along the inclusion of a submodule. -/
def submodulePieces (i : N ⟶ M) : Pieces O N :=
  fun U k => {m | i.val.app (Opposite.op U) m ∈ F U k}

/-- Sheaf image along a quotient map. -/
def quotientPieces (q : M ⟶ N) : Pieces O N :=
  fun U k => {m | ∀ x : U, ∃ (V : Opens X) (h : V ≤ U), x.val ∈ V ∧
    ∃ a ∈ F V k, q.val.app (Opposite.op V) a = restrict N h m}

/-- Degree k generation in F_k/F_(k-1). The coefficients represent
classes in gr_(k-d j) D. The congruence is local at each germ. -/
def generatesGraded {U : Opens X} (d : Fin r → ℤ) (s : Fin r → Sections M U) : Prop :=
  (∀ j, s j ∈ F U (d j)) ∧
  ∀ (V : Opens X) (h : V ≤ U) (k : ℤ), ∀ m ∈ F V k, ∀ x : V,
    ∃ (W : Opens X) (i : W ≤ V), x.val ∈ W ∧ ∃ a ∈ shiftedOrder O d W k,
      restrict M i m - familyMap M s (i.trans h) a ∈ F W (k-1)

def gradedLocallyFG (B : Opens X) : Prop :=
  ∀ x : B, ∃ U : Opens X, x.val ∈ U ∧ U ≤ B ∧
    ∃ (n : ℕ) (d : Fin n → ℤ) (s : Fin n → Sections M U), generatesGraded O F d s

def goodOn (B : Opens X) : Prop := filteredOn O F B ∧ gradedLocallyFG O F B

/-- The principal class of P kills every homogeneous germ, allowing
the neighborhood witnessing zero to depend on the germ. -/
def annihilatesGradedAt {U : Opens X} (x : U) (d : ℕ)
    (P : filtration O U d) : Prop :=
  ∀ (V : Opens X) (h : V ≤ U) (hx : x.val ∈ V) (k : ℤ), ∀ m ∈ F V k,
    inPieceAt O F ⟨x.val,hx⟩ (k+d-1) ((operatorSheaf O).obj.map (homOfLE h).op P.val • m)

/-- Taylor formula of D05-01, testing the degree d symbol on a covector
by applying P to the divided power of its centered linear form. -/
def symbolVanishes {n : ℕ} (e : coordinateChart A n) {U : Opens X}
    (x : U) (ζ : Cn n) (d : ℕ) (P : filtration O U d) : Prop :=
  ∃ (V : Opens X) (hx : x.val ∈ V), V ≤ chartDomain e ∧ V ≤ U ∧
    ∃ f g : Scalars O.ring V,
      (∀ y : V, O.eval V f y =
        (cotangentPairing ζ (e.val y.val - e.val x.val)) ^ d / (d.factorial : ℂ)) ∧
      P.val.val x (TopCat.Presheaf.germ O.ring.obj V x.val hx f) = TopCat.Presheaf.germ O.ring.obj V x.val hx g ∧
      O.eval V g ⟨x.val,hx⟩ = 0

/-- Chartwise zero locus on B. Quantify over all local homogeneous lifts. -/
def characteristicSet {n : ℕ} (e : coordinateChart A n) (B : Opens X) :
    Set (↥(chartDomain e) × Cn n) :=
  {z | z.1.val ∈ B ∧ ∀ (U : Opens X), U ≤ B → ∀ (hx : z.1.val ∈ U)
      (d : ℕ) (P : filtration O U d), annihilatesGradedAt O F ⟨z.1.val,hx⟩ d P →
        symbolVanishes O e ⟨z.1.val,hx⟩ z.2 d P}

-- Binding types
def PiecesType := type_of% (@Pieces.{u})
def inPieceAtType := type_of% (@inPieceAt.{u})
def filteredOnType := type_of% (@filteredOn.{u})
def shiftedOrderType := type_of% (@shiftedOrder.{u})
def generatedPiecesType := type_of% (@generatedPieces.{u})
def submodulePiecesType := type_of% (@submodulePieces.{u})
def quotientPiecesType := type_of% (@quotientPieces.{u})
def generatesGradedType := type_of% (@generatesGraded.{u})
def gradedLocallyFGType := type_of% (@gradedLocallyFG.{u})
def goodOnType := type_of% (@goodOn.{u})
def annihilatesGradedAtType := type_of% (@annihilatesGradedAt.{u})
def symbolVanishesType := type_of% (@symbolVanishes.{u})
def characteristicSetType := type_of% (@characteristicSet.{u})

end JointExpansions.AN19.FiltrationSpec
