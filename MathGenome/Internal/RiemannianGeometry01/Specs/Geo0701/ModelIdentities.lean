import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelFunctions
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option autoImplicit false

noncomputable section

open Filter
open scoped Asymptotics ContDiff Topology

namespace Specs.Geo0701.ModelIdentities

local notation "s" => ModelFunctions.sValue
local notation "c" => ModelFunctions.companionValue
local notation "b" => ModelFunctions.bValue
local notation "I" => ModelFunctions.comparisonIntervalValue
local notation "ct" => ModelFunctions.comparisonCotangentValue
local notation "m" => ModelFunctions.mValue

def contDiff_sType : Prop :=
  ∀ k : ℝ, ContDiff ℝ ∞ (s k)

def s_zeroType : Prop :=
  ∀ k : ℝ, s k 0 = 0

def deriv_s_zeroType : Prop :=
  ∀ k : ℝ, deriv (s k) 0 = 1

def hasDerivAt_sType : Prop :=
  ∀ k t : ℝ, HasDerivAt (s k) (c k t) t

def hasDerivAt_deriv_sType : Prop :=
  ∀ k t : ℝ, HasDerivAt (deriv (s k)) (-k * s k t) t

def s_energyType : Prop :=
  ∀ k t : ℝ, deriv (s k) t ^ 2 + k * s k t ^ 2 = 1

def s_posType : Prop :=
  ∀ {k t : ℝ}, t ∈ I k → 0 < s k t

def s_div_tendstoType : Prop :=
  ∀ k : ℝ, Tendsto (fun t => s k t / t) (𝓝[>] (0 : ℝ)) (𝓝 1)

def contDiffOn_comparisonCotangentType : Prop :=
  ∀ k : ℝ, ContDiffOn ℝ ∞ (ct k) (I k)

def hasDerivAt_comparisonCotangentType : Prop :=
  ∀ {k t : ℝ}, t ∈ I k → HasDerivAt (ct k) (-(ct k t)^2 - k) t

def hasDerivAt_comparisonCotangent_inv_sqType : Prop :=
  ∀ {k t : ℝ}, t ∈ I k → HasDerivAt (ct k) (-1 / (s k t)^2) t

def strictAntiOn_comparisonCotangentType : Prop :=
  ∀ k : ℝ, StrictAntiOn (ct k) (I k)

def comparisonCotangent_sub_inv_isBigOType : Prop :=
  ∀ k : ℝ, (fun t => ct k t - 1 / t) =O[𝓝[>] (0 : ℝ)] (fun t => t)

def comparisonCotangent_reflectType : Prop :=
  ∀ {k t : ℝ}, 0 < k → t ∈ I k → ct k ((b k).toReal - t) = -ct k t

def contDiff_mType : Prop :=
  ∀ k : ℝ, ContDiff ℝ ∞ (m k)

def even_mType : Prop :=
  ∀ k : ℝ, Function.Even (m k)

def m_zeroType : Prop :=
  ∀ k : ℝ, m k 0 = 0

def hasDerivAt_mType : Prop :=
  ∀ k t : ℝ, HasDerivAt (m k) (s k t) t

def hasDerivAt_deriv_mType : Prop :=
  ∀ k t : ℝ, HasDerivAt (deriv (m k)) (deriv (s k) t) t

def hasDerivAt_deriv_m_one_subType : Prop :=
  ∀ k t : ℝ, HasDerivAt (deriv (m k)) (1 - k * m k t) t

def strictMonoOn_mType : Prop :=
  ∀ k : ℝ, StrictMonoOn (m k) {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < b k}

end Specs.Geo0701.ModelIdentities
